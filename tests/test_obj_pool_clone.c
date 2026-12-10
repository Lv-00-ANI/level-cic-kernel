/* test_obj_pool_clone.c - a cloned pool belongs to its new arena and keeps working
 *
 * ## Why this exists
 *
 * Parallel checking wants "build one environment, hand a copy to each worker". Term
 * storage can be copied byte for byte because a handle is an index, not a pointer. The
 * object pool could not: every entry records `arena_id` (a pointer) and `epoch` (the
 * arena's generation), and every payload write validates both. A byte copy keeps the old
 * pointer and is rejected on first use.
 *
 * `lz2_obj_pool_clone` copies the slots and indexes and then rebinds ownership to the
 * destination arena. These criteria hold it to that:
 *
 *   1  the clone reports the same live count, used count and retired mask
 *   2  the clone is self-consistent by the same invariant the original satisfies
 *   3  a cid that resolves in the original also resolves in the clone
 *   4  the clone's entries are owned by the *new* arena, not the old one
 *   5  the two pools are independent: destroying in one leaves the other alone
 *   6  a failed clone (buffer too small) leaves `dst` uninitialised, so it cannot be
 *      mistaken for a usable pool
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define NCAP 8u
#define BUFSZ LZ2_ARENA_MIN(40000u)

static _Alignas(8) unsigned char g_ctl_a[8192];
static _Alignas(8) unsigned char g_ctl_b[8192];
static _Alignas(16) unsigned char g_slots_a[BUFSZ];
static _Alignas(16) unsigned char g_slots_b[BUFSZ];
static _Alignas(16) unsigned char g_arena_a[BUFSZ];
static _Alignas(16) unsigned char g_arena_b[BUFSZ];

static lz2_arena g_a, g_b;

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
    lz2_obj_pool *pa, *pb;
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE, h3 = LZ2_HANDLE_NONE;
    lz2_term ty = 0;
    uint32_t live_a = 0u, live_b = 0u;
    uint32_t found = 0u;
    lz2_err e;

    if (lz2_arena_init(&g_a, g_arena_a, BUFSZ, 40000u) != LZ_OK) return 2;
    if (lz2_arena_init(&g_b, g_arena_b, BUFSZ, 40000u) != LZ_OK) return 2;

    pa = lz2_obj_pool_placement_new(g_ctl_a);
    if (pa == NULL || lz2_obj_pool_init(pa, g_slots_a, BUFSZ, NCAP) != LZ_OK) return 2;
    pb = lz2_obj_pool_placement_new(g_ctl_b);
    if (pb == NULL) return 2;

    /* Build a pool with a few live objects, one of them bound to a cid. */
    ck(lz2_sort(&g_a, 0u, &ty) == LZ_OK, "setup: 一个类型项");
    ck(lz2_obj_declare(&g_a, pa, 11u, ty, LZ2_TERM_NONE, 0, 0u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h1) == LZ_OK, "setup: declare cid=11");
    ck(lz2_obj_create(pa, LZ2_OBJ_TYPE_MIN, 0u, &h2) == LZ_OK, "setup: create #2");
    ck(lz2_obj_create(pa, LZ2_OBJ_TYPE_MIN, 0u, &h3) == LZ_OK, "setup: create #3");

    (void)lz2_obj_survey(pa, NULL, NULL, &live_a, NULL);
    ck(live_a == 3u, "setup: 原件有三个活对象");

    /* ---- clone into a fresh buffer, owned by the OTHER arena ---- */
    e = lz2_obj_pool_clone(pb, g_slots_b, BUFSZ, pa, &g_b);
    ck(e == LZ_OK, "**1: 克隆成功**");

    (void)lz2_obj_survey(pb, NULL, NULL, &live_b, NULL);
    ck(live_b == live_a, "**1: 活对象数相同**");
    ck(lz2_obj_count(pb) == lz2_obj_count(pa), "**1: 计数相同**");

    /* ---- 2: the clone satisfies the same invariant ---- */
    ck(lz2_obj_invariant(pa) == LZ_OK, "2: 原件自洽");
    ck(lz2_obj_invariant(pb) == LZ_OK, "**2: 副本自洽**（归属重绑没有破坏不变式）");

    /* ---- 3: cid lookup works in the clone ---- */
    ck(lz2_obj_find(pa, 11u, &found) == LZ_OK && found == h1, "3: 原件能按 cid 找到");
    found = LZ2_HANDLE_NONE;
    ck(lz2_obj_find(pb, 11u, &found) == LZ_OK, "**3: 副本也能按 cid 找到**");
    ck(found == h1, "**3: 且找到的是同一个句柄**（句柄是索引，复制后仍然有效）");

    /* ---- 4: ownership was rebound to the new arena ---- */
    {
        lz2_term nm = 0, back = 0;

        /* 在副本上、用**新** arena 写一个名字。写入路径会校验条目的
         * `arena_id` / `epoch`：若克隆保留了旧指针，这次写会被拒。
         * 因此"写成功且能读回"就是归属确实重绑的证据。 */
        ck(lz2_sort(&g_b, 5u, &nm) == LZ_OK, "4: 在新 arena 里造一个名字项");
        e = lz2_obj_set_name(&g_b, pb, h1, nm);
        ck(e == LZ_OK, "**4: 副本在新 arena 下可写**（归属已重绑，不是保留了旧指针）");
        ck(lz2_obj_get_info_term(&g_b, pb, h1, (uint8_t)LZ2_OBJ_INFO_NAME, &back) == LZ_OK,
           "**4: 写进去的名字能读回**");
        ck(back == nm, "**4: 读回的是同一个项句柄**");
    }

    /* ---- 5: the two pools are independent ---- */
    ck(lz2_obj_unref(pb, h2) == LZ_OK, "5: 在副本上释放一个对象");
    (void)lz2_obj_survey(pb, NULL, NULL, &live_b, NULL);
    (void)lz2_obj_survey(pa, NULL, NULL, &live_a, NULL);
    ck(live_b == 2u, "5: 副本剩两个");
    ck(live_a == 3u, "**5: 原件仍是三个**（副本上的释放没有波及原件）");

    /* ---- 6: a failed clone leaves the destination unusable ---- */
    {
        lz2_obj_pool *pc = lz2_obj_pool_placement_new(g_ctl_b);
        /* 同一块控制块已被 pb 用过；用一个明显太小的缓冲区触发失败。 */
        lz2_err e2 = lz2_obj_pool_clone(pc, g_slots_b, 16u, pa, &g_b);

        ck(e2 == LZ_E_ARENA_FULL, "**6: 缓冲区太小时克隆被拒**");
        ck(lz2_obj_count(pc) == 0u, "**6: 失败的克隆不会自称可用**（magic 最后写）");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
