/* test_obj_type_release_cleanup.c - a legal create/bind/unref sequence must leave the pool consistent
 *                                    (audit #708 D3)
 *
 * ## 缺陷（审核 #708 D3，实测）
 *
 * `lz2_obj_unref` 有一条"**类型被降到 0 引用**"的分支。它清了字段，但比普通释放路径**漏了四件事**：
 *
 *     `obj_name_remove` \u21d2 \u540d\u5b57\u6876\u952e**\u6c38\u4e45\u7559\u7740**\uff08\u800c `name_hash` \u5b57\u6bb5\u88ab\u6e05\u96f6 \u21d2 \u90a3\u6761\u952e\u518d\u4e5f\u6ca1\u4eba\u80fd\u6458\uff09
 *     `idx_remove_cid`  \u21d2 cid \u952e\u7559\u5728\u7d22\u5f15\u91cc\uff08`find_cid` \u547d\u4e2d\u9648\u65e7\u952e \u21d2 \u9000\u56de\u5168\u626b\uff09
 *     `arena_id`\u3001`kind_pin` \u672a\u6e05
 *
 * `[\u5b9e\u6d4b]` \u4e00\u4e2a**\u5b8c\u5168\u5408\u6cd5**\u7684\u5e8f\u5217\u4e4b\u540e\u4e0d\u53d8\u91cf\u574f\u6389\uff1a
 *
 *     create_type(NAME) \u2192 set name \u2192 create(20) \u2192 bind_instance \u2192 unref(ty) \u2192 unref(inst)
 *     \u4e4b\u540e `count()=0` \u4f46 **`invariant`=INTERNAL**\u3001**`survey live=1`**
 *
 * \u590d\u7528\u8be5\u69fd\u540e `invariant` \u56de OK \u21d2 \u6b8b\u7559\u786e\u8ba4\u662f `name_hash`\u3002R710 \u628a\u90a3\u56db\u4ef6\u4e8b\u8865\u9f50\u3002
 *
 * ## \u5224\u636e
 *
 *   1  \u5e8f\u5217\u6bcf\u4e00\u6b65\u90fd\u6210\u529f\uff08`\u521b\u5efa\u7c7b\u578b/\u547d\u540d/\u521b\u5efa\u5b9e\u4f8b/\u7ed1\u5b9a/\u4e24\u6b21 unref`\uff09
 *   2  \u7c7b\u578b\u7684 `refcount` \u8d70 2 \u2192 1 \u2192 0\uff08\u8bf4\u660e\u90a3\u6761\u5206\u652f\u786e\u5b9e\u88ab\u8d70\u5230\uff09
 *   3  \u4e4b\u540e **`count() == 0`**
 *   4  \u4e4b\u540e **`invariant == LZ_OK`**\uff08\u4fee\u524d\uff1aINTERNAL\uff09
 *   5  \u4e4b\u540e **`survey` \u7684 live == 0**\uff08\u4fee\u524d\uff1a1\uff09\uff0c\u4e14 anomalies == 0
 *   6  \u540c\u4e00\u4e2a\u6c60**\u7ee7\u7eed\u7528**\uff08\u518d create \u4e00\u4e2a/\u518d\u547d\u540d\uff09\u4ecd\u7136\u4e00\u5207\u6b63\u5e38
 */
#include "obj.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

#define POOL_CAP 16u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 15];
static _Alignas(8) unsigned char g_ctl[4096];

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term nm = 0;
    lz2_handle ty = LZ2_HANDLE_NONE;
    lz2_handle inst = LZ2_HANDLE_NONE;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;
    (void)lz2_sort(&g_a, 3u, &nm);
    p = lz2_obj_pool_placement_new(g_ctl);
    if (p == NULL || lz2_obj_pool_init(p, g_slots, sizeof g_slots, POOL_CAP) != LZ_OK) return 2;

    /* ---- 1: the legal sequence ---- */
    ck(lz2_obj_create_type(p, (uint8_t)LZ2_OBJ_INFO_NAME, &ty) == LZ_OK, "1: create_type");
    ck(lz2_obj_set_name(&g_a, p, ty, nm) == LZ_OK, "1: set the NAME on the type");
    ck(lz2_obj_create(p, 20u, 0u, &inst) == LZ_OK, "1: create an instance");
    ck(lz2_obj_bind_instance(p, inst, ty) == LZ_OK, "1: bind_instance");
    ck(lz2_obj_refcount(p, ty) == 2u, "2: the type is held twice (creator + instance)");

    ck(lz2_obj_unref(p, ty) == LZ_OK, "1: unref(ty) -- the type now lives only because of the instance");
    ck(lz2_obj_refcount(p, ty) == 1u, "2: refcount 2 -> 1");
    ck(lz2_obj_invariant(p) == LZ_OK, "3: invariant OK while both are still live");

    ck(lz2_obj_unref(p, inst) == LZ_OK, "1: unref(inst) -- this also releases the type (refcount -> 0)");

    /* ---- 3/4/5: the consistency the defect broke ---- */
    printf("  after the legal kill: count=%u used=%u room=%u invariant=%d\n",
           (unsigned)lz2_obj_count(p), (unsigned)lz2_obj_used(p), (unsigned)lz2_obj_room(p),
           (int)lz2_obj_invariant(p));
    ck(lz2_obj_count(p) == 0u, "3: count() == 0 (nothing is live)");
    ck(lz2_obj_invariant(p) == LZ_OK,
       "**4: invariant is OK after a legal create/bind/unref sequence** (before R710: INTERNAL)");

    {
        uint32_t live = 999u;
        uint32_t anom = 999u;

        ck(lz2_obj_survey(p, NULL, NULL, &live, &anom) == LZ_OK, "5: survey returns OK");
        printf("  survey: live=%u anomalies=%u\n", (unsigned)live, (unsigned)anom);
        ck(live == 0u, "**5: survey's live count agrees with count() == 0** (before R710: 1)");
        ck(anom == 0u, "5: and no anomalies are reported");
    }

    /* ---- 6: the pool stays usable ---- */
    {
        lz2_handle h2 = LZ2_HANDLE_NONE;
        lz2_term nm2 = 0;

        (void)lz2_sort(&g_a, 4u, &nm2);
        ck(lz2_obj_create(p, 20u, (uint32_t)LZ2_OBJ_INFO_NAME, &h2) == LZ_OK,
           "6: the same pool still accepts a new object (slots were returned)");
        ck(lz2_obj_set_name(&g_a, p, h2, nm2) == LZ_OK, "6: and a name can still be set on it");
        ck(lz2_obj_invariant(p) == LZ_OK, "6: invariant is still OK");
        (void)lz2_obj_unref(p, h2);
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}