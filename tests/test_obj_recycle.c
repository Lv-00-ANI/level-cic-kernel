/* test_obj_recycle.c - bind_const recycles; same-name writes are not self-conflict
 *
 * ## 来自审核 #18 的两条缺陷（R258）
 *
 *   D6  `bind_const` 曾自己手写分配（不走 free-list、不初始化 `gen`）
 *       ⇒ 常量绑定**永不回收**；现在与 `create` 共用同一个 `alloc_slot`。
 *   D12 `locate` 的自指比较用**无世代的下标** ⇒ 在回收槽上重复写同一个名字
 *       会被当成"与自己冲突"而报 BAD_NAME。
 *
 * 两条都用公开 API 可直接观察：前者看 `used` 是否停在 cap 之下，
 * 后者看"同一个对象同名两次"是否都返回 OK。
 */
#include "obj.h"
#include "obj_limits.h"   /* R739: 位宽以权威为准，本文件不再写死 4096 / 20 位 */
#include "term.h"

#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static int g_pass = 0;
static int g_fail = 0;

static void ck(int c, const char *w)
{
    if (c) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", w);
        g_fail += 1;
    }
}

int main(void)
{
    static _Alignas(8) unsigned char slots[1 << 20];
    static _Alignas(8) unsigned char ctl[4096];
    lz2_obj_pool *p;
    lz2_term ty = 0, ind = 0, nm = 0, got = LZ2_TERM_NONE;
    lz2_handle h = LZ2_HANDLE_NONE;
    uint32_t i;
    int ok = 1;

    printf("LevelZero kernel v2 - recycling for bind_const and locate's self check\n");
    printf("=====================================================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u);
    (void)lz2_sort(&g_a, 1u, &ty);
    (void)lz2_sort(&g_a, 2u, &ind);
    (void)lz2_sort(&g_a, 2u, &nm);
    p = lz2_obj_pool_placement_new(ctl);
    ck(p != NULL && lz2_obj_pool_init(p, slots, sizeof slots, 4u) == LZ_OK,
       "setup: cap=4 pool");

    /* ---- D6: bind_const must recycle like create ---- */
    for (i = 0u; i < 40u; i += 1u) {
        if (lz2_obj_bind_const(&g_a, p, 500u + i, ind, &h) != LZ_OK) {
            ok = 0;
            break;
        }
        if (lz2_obj_unref(p, h) != LZ_OK) {
            ok = 0;
            break;
        }
    }
    ck(ok, "D6: **bind_const + unref recycles** (40 cycles on a cap=4 pool)");
    ck(lz2_obj_used(p) < 4u, "D6: `used` stayed below cap");
    ck(lz2_obj_count(p) == 0u, "D6: nothing left live");

    /* ---- D12: the same name twice on the same object ---- */
    {
        lz2_handle a1 = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 1u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &a1) == LZ_OK, "D12: declare");
        ck(lz2_obj_set_name(&g_a, p, a1, nm) == LZ_OK, "D12: first set_name");
        ck(lz2_obj_set_name(&g_a, p, a1, nm) == LZ_OK,
           "D12: **the same name again on the same object is NOT a conflict**");
        ck(lz2_obj_get_info_term(&g_a, p, a1, (uint8_t)LZ2_OBJ_INFO_NAME, &got) == LZ_OK &&
           got == nm, "D12: and the stored name is right");
        ck(lz2_obj_unref(p, a1) == LZ_OK, "D12: cleanup");
    }

    /* ---- D12b: the same, on a RECYCLED slot (gen > 0) ---- */
    {
        lz2_handle b1 = LZ2_HANDLE_NONE, b2 = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 2u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &b1) == LZ_OK, "D12b: declare");
        ck(lz2_obj_set_name(&g_a, p, b1, nm) == LZ_OK, "D12b: name it");
        ck(lz2_obj_unref(p, b1) == LZ_OK, "D12b: release (the slot is now recyclable)");
        ck(lz2_obj_declare(&g_a, p, 3u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &b2) == LZ_OK, "D12b: declare again");
        ck(lz2_obj_set_name(&g_a, p, b2, nm) == LZ_OK,
           "D12b: **naming on a recycled slot works**");
        ck(lz2_obj_set_name(&g_a, p, b2, nm) == LZ_OK,
           "D12b: **and repeating it is not a self-conflict**");
        ck((uint32_t)b2 != (uint32_t)b1, "D12b: the recycled slot got a new generation");
        ck(lz2_obj_unref(p, b2) == LZ_OK, "D12b: cleanup");
    }

    /* ---- D4: the retirement wall, pinned at its new value ----
     *
     * A 32-bit handle must give the generation room out of the index. With gen:12 | idx:20
     * a slot serves **4096** generations before retiring; a cap=1 pool therefore accepts
     * exactly 4096 create+delete cycles and then reports ARENA_FULL with `room == 0` and
     * `live == 0` -- a state that used to be reachable after only 256. */
    {
        static _Alignas(8) unsigned char slim[1 << 16];
        static _Alignas(8) unsigned char ctl2[4096];
        lz2_obj_pool *q = lz2_obj_pool_placement_new(ctl2);
        uint32_t n = 0u;
        lz2_err e = LZ_OK;

        ck(q != NULL && lz2_obj_pool_init(q, slim, sizeof slim, 1u) == LZ_OK,
           "D4: a cap=1 pool");
        for (n = 0u; n < (uint32_t)LZ2_OBJ_REUSE_PER_SLOT + 64u; n += 1u) {   /* R739: derived, was 5000 */
            lz2_handle t = LZ2_HANDLE_NONE;

            e = lz2_obj_bind_const(&g_a, q, 900u + n, ind, &t);
            if (e != LZ_OK) break;
            (void)lz2_obj_unref(q, t);
        }
        ck(n == (uint32_t)LZ2_OBJ_REUSE_PER_SLOT,
       "D4: **exactly LZ2_OBJ_REUSE_PER_SLOT cycles** before the slot retires");
        ck(e == LZ_E_ARENA_FULL, "D4: the one past the last reports ARENA_FULL");
        ck(lz2_obj_room(q) == 0u, "D4: and `room` says 0 -- the exhaustion is not hidden");
        ck(lz2_obj_count(q) == 0u, "D4: with nothing live");
        ck(lz2_obj_invariant(q) == LZ_OK, "D4: the pool stays consistent");
    }

    /* ---- D1 (audit #19): the handle index has a hard ceiling ---- */
    {
        static _Alignas(8) unsigned char tiny[512];

        /* ⚠ **R739**：上限从 `obj_limits.h` 派生（旧写硬编码 `0x100000u` / `0xFFFFFu`）。
         * 它钉的**行为不变**：超过下标空间的 cap 必须被拒（否则句柄截断 ⇒ 两个活对象共享句柄）。 */
        ck(lz2_obj_pool_init(p, tiny, sizeof tiny, (uint32_t)LZ2_OBJ_MAX_CAP + 1u) == LZ_E_BAD_REF,
           "D1: **cap beyond the index space is REFUSED** (was: OK + silent truncation "
           "=> two live objects share a handle, and declare crashes)");
        ck(lz2_obj_pool_init(p, tiny, sizeof tiny, (uint32_t)LZ2_OBJ_MAX_CAP) == LZ_E_ARENA_FULL,
           "D1: the largest legal cap passes the ceiling check (and then fails on size)");
    }

    /* ---- D2 (audit #19): a zero-byte rejection must not brick the pool ---- */
    {
        lz2_obj_pool *q = lz2_obj_pool_placement_new(ctl);
        lz2_obj_io io;
        lz2_handle hd = LZ2_HANDLE_NONE;
        uint32_t used_before = 0u;

        ck(q != NULL && lz2_obj_pool_init(q, slots, 1u << 20, 8u) == LZ_OK,
           "D2: a fresh pool");
        ck(lz2_obj_declare(&g_a, q, 77u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &hd) == LZ_OK,
           "D2: with one declaration");
        used_before = lz2_obj_used(q);
        memset(&io, 0, sizeof io);        /* no read callback at all */
        ck(lz2_obj_load(q, &io) == LZ_E_INTERNAL, "D2: load with a broken io is refused");
        ck(lz2_obj_used(q) == used_before && lz2_obj_count(q) == 1u,
           "D2: **the pool is UNTOUCHED** (used and live preserved -- was: bricked)");
        ck(lz2_obj_find(q, 77u, &hd) == LZ_OK,
           "D2: **and it still works** (was: every call returned INTERNAL)");
    }

    /* ---- D3 (audit #19): reuse must not burn a generation ---- */
    {
        static _Alignas(8) unsigned char slim[1 << 16];
        static _Alignas(8) unsigned char ctl3[4096];
        lz2_obj_pool *r = lz2_obj_pool_placement_new(ctl3);
        uint32_t n = 0u;

        ck(r != NULL && lz2_obj_pool_init(r, slim, sizeof slim, 1u) == LZ_OK,
           "D3: a cap=1 pool");
        /* ★ 确切轮数取决于**哪一个操作先撞墙**（bind 还是 init）：
         * 每槽 `LZ2_OBJ_REUSE_PER_SLOT` 代可用，而两边各自在自己的第一步发现它。判据取**下界**：
         * 旧 bug 下这个数是它的一半（每次 init 白烧一代），所以"上界减一"足以区分。
         *
         * ⚠ **R739**：旧写硬编码 `5000` / `4094` —— 那是 12 位世代（4096）时的数。
         * 现在从 `obj_limits.h` 派生，改位宽时本判据自动跟随，而它钉的**行为**不变。 */
        for (n = 0u; n < (uint32_t)LZ2_OBJ_REUSE_PER_SLOT + 64u; n += 1u) {
            lz2_handle t = LZ2_HANDLE_NONE;

            if (lz2_obj_bind_const(&g_a, r, 900u + n, ind, &t) != LZ_OK) break;
            (void)lz2_obj_unref(r, t);
            if (lz2_obj_pool_init(r, slim, sizeof slim, 1u) != LZ_OK) {
                n -= 1u;          /* this round did not complete */
                break;
            }
        }
        ck(n + 2u >= (uint32_t)LZ2_OBJ_REUSE_PER_SLOT,
           "D3: **create+delete+init alternated still yields a full generation space** (was: half -- "
           "each init burnt a generation for nothing)");
    }

    printf("\n=====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}