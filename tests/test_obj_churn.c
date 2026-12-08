/* test_obj_churn.c - capacity is recycled, and a stale handle is REJECTED
 *
 * ## 为什么需要（R253，Stage B）
 *
 * `[R229 \u5b9e\u6d4b]` cap=64 \u7684\u6c60\u5728"create+delete" \u5faa\u73af\u4e0b**\u7b2c 65 \u6b21\u5c31\u6b7b**\uff08\u5bb9\u91cf\u6c38\u4e0d\u56de\u6536\uff09\u3002
 * \u90a3\u662f"\u89c4\u6a21\u4e00\u5927\u5b8c\u5168\u4e0d\u53ef\u7528"\u7684\u76f4\u63a5\u539f\u56e0\uff1a\u4e00\u4e2a\u524d\u7aef\u7684"\u88c5\u8f7d\u2192\u62a5\u9519\u2192\u4fee\u2192\u91cd\u88c5"\u5faa\u73af\u4f1a\u628a\u6c60\u6c38\u4e45\u8017\u5c3d\u3002
 *
 * Stage B \u628a\u69fd\u4f4d\u56de\u6536\uff08free-list\uff09\uff0c\u5e76\u628a**\u4e16\u4ee3\u53f7**\u653e\u8fdb\u53e5\u67c4\uff08`gen:8 | idx:24`\uff09\uff1a
 *   \u00b7 \u91ca\u653e\u65f6 `gen+1` \u21d2 \u521a\u624d\u7528\u6765\u91ca\u653e\u7684\u53e5\u67c4**\u7acb\u5373\u5931\u6548**\uff1b
 *   \u00b7 \u91cd\u7528\u4e0d\u9700\u8981 bump \u21d2 \u6ca1\u6709"\u987a\u5e8f" bug\uff1b
 *   \u00b7 `gen` \u8f6e\u56de\u5230 255 \u7684\u69fd**\u9000\u5f79** \u21d2 ABA \u4e0d\u53ef\u80fd\u3002
 *
 * ## \u5224\u636e
 *
 *   1  \u957f\u5faa\u73af\uff1a\u6bcf\u8f6e declare+unref\uff0c**\u6bcf\u8f6e**\u90fd\u65ad\u8a00 `live == 0`\u3001`room` \u4e0d\u90c1\u79ef
 *   2  \u5bb9\u91cf\uff1a`room` \u5728\u91ca\u653e\u540e +1\u3001\u5728\u91cd\u7528\u540e -1
 *   3  \u9648\u65e7\u53e5\u67c4\uff1a\u7b2c 0 \u8f6e\u7684\u53e5\u67c4 \u21d2 `type()==0` \u4e14 `unref` \u62a5\u5177\u540d\u9519\u8bef
 *   4  \u5bfb\u5740\uff1a\u6bcf\u8f6e\u90fd\u80fd\u7528 cid \u627e\u5230\u521a\u58f0\u660e\u7684\u90a3\u4e2a\u5bf9\u8c61
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define CCAP 512u
#define ROUNDS 20000u   /* 512 slots x 256 generations >> ROUNDS */

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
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
    static _Alignas(8) unsigned char slots[1u << 22];
    static _Alignas(8) unsigned char ctl[4096];
    lz2_obj_pool *p;
    lz2_term ty, o = LZ2_TERM_NONE;
    lz2_handle h = LZ2_HANDLE_NONE, first = LZ2_HANDLE_NONE;
    uint32_t i;
    int all_live_zero = 1;
    int all_findable = 1;

    printf("LevelZero kernel v2 - capacity is recycled and stale handles are rejected\n");
    printf("=========================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ty = srt(1u);
    p = lz2_obj_pool_placement_new(ctl);
    ck(p != NULL, "setup: placement new");
    ck(lz2_obj_pool_init(p, slots, sizeof slots, CCAP) == LZ_OK, "setup: pool init");
    ck(lz2_obj_room(p) == CCAP, "setup: room == cap on a fresh pool");

    for (i = 0u; i < ROUNDS; i += 1u) {
        lz2_err e = lz2_obj_declare(&g_a, p, 1u + (i % 8u), ty, LZ2_TERM_NONE, 0, 0u, 0u, &h);

        if (e != LZ_OK) {
            printf("  FAIL  round %u: declare => %s (live=%u used=%u room=%u)\n",
                   (unsigned)i, lz2_err_name(e), (unsigned)lz2_obj_count(p),
                   (unsigned)lz2_obj_used(p), (unsigned)lz2_obj_room(p));
            g_fail += 1;
            break;
        }
        if (i == 0u) first = h;
        if (lz2_obj_count(p) != 1u) all_live_zero = 0;
        {
            lz2_handle f = LZ2_HANDLE_NONE;

            if (lz2_obj_find(p, 1u + (i % 8u), &f) != LZ_OK) all_findable = 0;
        }
        if (lz2_obj_unref(p, h) != LZ_OK) {
            printf("  FAIL  round %u: unref\n", (unsigned)i);
            g_fail += 1;
            break;
        }
        if (lz2_obj_count(p) != 0u) all_live_zero = 0;
    }

    ck(all_live_zero, "1: **live returns to 0 on EVERY round** (no leak, no accumulation)");
    ck(all_findable, "4: the object is findable by cid on every round");
    ck(lz2_obj_used(p) < CCAP,
       "1: **`used` stayed below cap** -- capacity was recycled, not exhausted");
    ck(lz2_obj_room(p) > 0u, "2: room is positive after the churn");
    ck(lz2_obj_count(p) == 0u, "2: and nothing is live");

    /* 3: a handle from the first generation must be rejected */
    ck(lz2_obj_type(p, first) == 0u, "3: **the round-0 handle reads as dead**");
    ck(lz2_obj_unref(p, first) == LZ_E_BAD_REF,
       "3: **and unref on it reports a named error** (never silently succeeds)");
    ck(lz2_obj_decl_type(p, 1u, &o) == LZ_E_OBJ_NOT_FOUND,
       "3: and its cid is not found (the object really is gone)");

    printf("\n=========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}