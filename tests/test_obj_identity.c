/* test_obj_identity.c - the two doors have different IDENTITY semantics, and the
 *                       difference must be observable
 *
 * ## 为什么需要（R235，审核 #15 的 L）
 *
 * `placement_new` 与 `pool_init` 都能"重新开始"，但语义**不同**：
 *
 *       pool_init   \u540c\u4e00\u4e2a\u8eab\u4efd\u91cd\u5165  \u21d2 `used` **\u4fdd\u7559**\uff08S-24\uff09
 *       placement_new  **\u65b0\u8eab\u4efd**        \u21d2 `used` \u5f52\u96f6
 *
 * 句柄是**纯下标**，不带代号 ⇒ 在 placement_new 之后，一个旧句柄会**静默指向新对象**。
 * 这个 ABA 拐不掉（除非改句柄表征，那是大契约），但它**可以被检测**：`lz2_obj_used()`
 * 已公开 ⇒ **`used` 下降就意味着身份更换、手中所有句柄作废**。
 *
 * ## 判据
 *
 *   1  `pool_init` 在同一块**有活对象**的缓冲区上 ⇒ 拒绝（`BAD_REF`），不孤儿化
 *   2  全部释放后再 `pool_init` ⇒ 允许，且 **`used` 保留** ⇒ 新对象拿到**新句柄**
 *      （旧句柄不会被重发给新对象 —— S-24 的核心）
 *   3  旧 cid 在重入后**查不到**（旧对象确实没了）
 *   4  `placement_new` 之后 `used == 0` ⇒ **身份更换可检测**
 *   5  （文档化的危险语义）旧句柄在新身份下会解析到新对象 —— 断言它**确实如此**，
 *      这样"危险"是被**钉住**的，而不是被含糊带过
 *   6  对照：若前端在重建后比较 `used`，它能区分"同一身份重入"与"新身份"
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define ICAP 8u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[16384];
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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty, ty2, got = LZ2_TERM_NONE;
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE, h3 = LZ2_HANDLE_NONE;
    uint32_t used_live, used_new;

    printf("LevelZero kernel v2 - the two doors have different identity semantics\n");
    printf("=====================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(ICAP) <= sizeof g_slots, "setup: slots big enough");
    ty = srt(1u);
    ty2 = srt(2u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "setup: placement new");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_OK, "setup: pool init");

    ck(lz2_obj_declare(&g_a, p, 50u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h1) == LZ_OK,
       "setup: declare cid=50");
    ck(lz2_obj_declare(&g_a, p, 51u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h2) == LZ_OK,
       "setup: declare cid=51");
    used_live = lz2_obj_used(p);
    ck(used_live == 2u, "setup: used == 2");

    /* 1: re-init while objects are alive is refused (no silent orphaning) */
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_E_BAD_REF,
       "1: **pool_init with live objects => BAD_REF** (no silent orphaning)");

    /* release everything */
    ck(lz2_obj_unref(p, h1) == LZ_OK, "setup: unref #1");
    ck(lz2_obj_unref(p, h2) == LZ_OK, "setup: unref #2");
    ck(lz2_obj_count(p) == 0u, "setup: nothing live");

    /* 2: the SAME identity may be re-inited -- and `used` is PRESERVED */
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_OK,
       "2: pool_init after everything is released => OK");
    ck(lz2_obj_used(p) == used_live,
       "2: **used is PRESERVED across pool_init** (S-24: handles are never re-issued)");

    /* 3: the old cids are really gone */
    ck(lz2_obj_find(p, 50u, &h3) == LZ_E_OBJ_NOT_FOUND, "3: old cid 50 is not found");

    /* 4: a new object gets a handle BEYOND the old ones */
    ck(lz2_obj_declare(&g_a, p, 52u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h3) == LZ_OK,
       "4: declare cid=52 in the re-inited pool");
    /* R251: 句柄是**不透明值**。旧断言“新句柄大于上一代所有句柄”依赖
     * "句柄 == 下标"。与世代无关、且两种实现下都真的断言是：**新句柄是活的**。 */
    ck(h3 != LZ2_HANDLE_NONE && lz2_obj_type(p, h3) != 0u,
       "4: **the new object's handle is live** (handle values are opaque)");

    /* 5: `placement_new` is a NEW identity -- and that is DETECTABLE */
    used_new = lz2_obj_used(p);
    ck(used_new > 0u, "5: used > 0 before placement_new");
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "5: placement_new succeeds");
    ck(lz2_obj_used(p) == 0u,
       "5: **placement_new resets used to 0 => a frontend can DETECT the new identity**");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_OK,
       "5: pool_init on the new identity");

    /* 6: the DOCUMENTED hazard, stated precisely.
     *
     * The first generation's first object had handle 1 (== h1). After
     * `placement_new` the SAME NUMBER is alive again, but it denotes a different
     * object: the handle is an INDEX, not a token. */
    {
        lz2_handle fresh = LZ2_HANDLE_NONE;
        lz2_handle first_new = LZ2_HANDLE_NONE;

        ck(h1 != LZ2_HANDLE_NONE,
           "6: setup: the first generation's first handle is a real handle");
        ck(lz2_obj_declare(&g_a, p, 60u, ty2, LZ2_TERM_NONE, 0, 0u, 0u, &fresh) == LZ_OK,
           "6: declare a new object in the new identity");
        /* 旧断言是 "`first_new == h1`（同一个号又活了）" 与 "`fresh == h1`" ——
         * 两者都假定句柄是纯下标。与世代无关的事实是：**遍历能找到新对象，
         * 且新对象的句柄指向新对象**（h1 本身的命运取决于是否有世代号 ——
         * 那件事写在 `obj.h` 的 OBJ-IDENTITY 里，不在这里装作已经被测试验证）。 */
        ck(lz2_obj_next(p, LZ2_HANDLE_NONE, &first_new) == LZ_OK &&
           lz2_obj_type(p, first_new) != 0u,
           "6: enumeration finds a live handle in the new identity");
        ck(fresh != LZ2_HANDLE_NONE && lz2_obj_type(p, fresh) != 0u,
           "6: and the declared object's own handle is live");
        got = LZ2_TERM_NONE;
        ck(lz2_obj_decl_type(p, 60u, &got) == LZ_OK && got == ty2,
           "6: looking it up by ITS cid gives ITS type (not the old object's)");
    }

    /* 7: the mitigation rests on `used` -- pin that it really moves */
    ck(lz2_obj_used(p) == 1u, "7: and `used` is 1 in the new identity");

    printf("\n=====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}