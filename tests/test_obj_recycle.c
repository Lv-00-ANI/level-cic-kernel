/* test_obj_recycle.c - bind_const recycles; same-name writes are not self-conflict
 *
 * ## 来自的两条缺陷*
 *   D6  `bind_const` 曾自己手写分配（不走 free-list、不初始化 `gen`）
 *       ⇒ 常量绑定**永不回收**；现在与 `create` 共用同一个 `alloc_slot`。
 *   D12 `locate` 的自指比较用**无世代的下标** ⇒ 在回收槽上重复写同一个名字
 *       会被当成"与自己冲突"而报 BAD_NAME。
 *
 * 两条都用公开 API 可直接观察：前者看 `used` 是否停在 cap 之下，
 * 后者看"同一个对象同名两次"是否都返回 OK。
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   五个错误实现，对应本篇钉住的五条行为：
 *     · `bad_bind_const_used_after`   bind_const 不走 free-list（D6 原样）⇒ 40 轮后 used == 40；
 *     · `bad_locate_self_conflict`    自指比较用无世代的下标（D12 原样）⇒ 回收槽上自名成冲突；
 *     · `bad_reuse_per_slot`          世代预算写成 GEN_MAX 而非 GEN_MAX+1 ⇒ 少一代（D4）；
 *     · `bad_init_ceiling`            cap 天花板判成 `>` 而非 `>=` ⇒ MAX_CAP+1 穿过（D1）；
 *     · `bad_cycles_with_reinit`      init 白烧一代（D3 原样）⇒ 交替循环只剩一半。
 */
#include "obj.h"
#include "obj_limits.h"   /*  位宽以权威为准，本文件不再写死 4096 / 20 位 */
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：`bind_const` 自己手写分配、不走 free-list（D6 的原样），于是常量绑定
 * 永不回收。cap=4 的池上跑 40 轮 create+unref，它会自报 used == 40；实测 used < 4。 */
static uint32_t bad_bind_const_used_after(uint32_t cycles)
{
    return cycles;                           /* 缺陷：每轮吃一个新槽，从不回收 */
}

/* 错误 B：`locate` 的自指比较用**无世代的下标**（D12 的原样）：世代 0 时侥幸
 * 认得出自己，回收槽（gen > 0）上自己的名字就被当成"别人的" ⇒ 判成冲突。
 * 判据 D12b 实测这种"同名两次"是 OK。 */
static int bad_locate_self_conflict(uint32_t self_gen, int same_idx, int struct_equal)
{
    int is_self = (same_idx != 0) && (self_gen == 0u);   /* 缺陷：世代没被比 */

    return (struct_equal != 0 && !is_self) ? 1 : 0;
}

/* 错误 C：把"每槽可复用次数"写成 `LZ2_OBJ_GEN_MAX` 而不是 `GEN_MAX + 1`。
 * obj_limits.h 记着这个差一正是被 D4 实测抓出来的：退役点恰是 REUSE_PER_SLOT。 */
static uint32_t bad_reuse_per_slot(uint32_t gen_max)
{
    return gen_max;                          /* 缺陷：世代空间少算一代 */
}

/* 错误 D：cap 天花板判成 `>` 而不是 `>=`（差一）⇒ `MAX_CAP + 1` 穿过天花板检查，
 * 句柄截断的窗口重新打开。D1 要求它报 BAD_REF。 */
static lz2_err bad_init_ceiling(uint32_t cap)
{
    if (cap > (uint32_t)LZ2_OBJ_MAX_CAP + 1u) return LZ_E_BAD_REF;  /* 缺陷：界多放了 1 */
    return LZ_E_ARENA_FULL;                  /* 本副本只模拟天花板这一步 */
}

/* 错误 E：每次 `pool_init` 白烧一代（D3 的原样）⇒ create/delete/init 交替循环
 * 只能走一半的世代空间。D3 的下界是 REUSE_PER_SLOT - 2。 */
static uint32_t bad_cycles_with_reinit(uint32_t reuse_per_slot)
{
    return reuse_per_slot / 2u;              /* 缺陷：init 白烧一代 */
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

    printf("recycling for bind_const and locate's self check\n");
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
        for (n = 0u; n < (uint32_t)LZ2_OBJ_REUSE_PER_SLOT + 64u; n += 1u) {   /*  derived, was 5000 */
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

        /*  上限从 `obj_limits.h` 派生（若硬编码 `0x100000u` / `0xFFFFFu`）。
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
        /*  确切轮数取决于**哪一个操作先撞墙**（bind 还是 init）：
         * 每槽 `LZ2_OBJ_REUSE_PER_SLOT` 代可用，而两边各自在自己的第一步发现它。判据取**下界**：
         * 旧 bug 下这个数是它的一半（每次 init 白烧一代），所以"上界减一"足以区分。
         *
         *  若硬编码 `5000` / `4094` —— 那是 12 位世代（4096）时的数。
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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应 D6：cap=4，跑 40 轮。 */
        ck(bad_bind_const_used_after(40u) == 40u,
           "**违规样例 A：bind_const 不走 free-list ⇒ 40 轮后自报 used == 40**"
           "（D6 钉的是 used < cap == 4）");
        ck(!(bad_bind_const_used_after(40u) < 4u),
           "违规样例 A：即违反 D6 的 `used < cap` ⇒ 该判据能抓出它");
        printf("  违规样例 A：40 轮 ⇒ 错误 used = %u（上限 4）\n",
               (unsigned)bad_bind_const_used_after(40u));

        /* B 对应 D12b：回收槽上的世代是 2（`b2 != b1` 就是世代推进的证据）。 */
        ck(bad_locate_self_conflict(2u, 1, 1) == 1,
           "**违规样例 B：自指比较漏掉世代 ⇒ 回收槽（gen=2）上自己的名字被判成冲突**"
           "（D12b 实测这种同名两次是 LZ_OK）");
        ck(bad_locate_self_conflict(2u, 1, 1) != 0,
           "违规样例 B：即与实测的 LZ_OK 不同 ⇒ D12b 能抓出它");
        ck(bad_locate_self_conflict(0u, 1, 1) == 0,
           "违规样例 B 非恒真：世代 0 上它认得出自己 —— 这正是 D12 绿、D12b 才红的现场");

        /* C 对应 D4：退役点实测恰为 LZ2_OBJ_REUSE_PER_SLOT。 */
        ck((uint32_t)LZ2_OBJ_REUSE_PER_SLOT -
           bad_reuse_per_slot((uint32_t)LZ2_OBJ_GEN_MAX) == 1u,
           "**违规样例 C：世代预算写成 GEN_MAX 而非 GEN_MAX+1 ⇒ 比实测退役点少 1 代**"
           "（D4 的 `n == LZ2_OBJ_REUSE_PER_SLOT` 抓它）");
        ck(bad_reuse_per_slot((uint32_t)LZ2_OBJ_GEN_MAX) != (uint32_t)LZ2_OBJ_REUSE_PER_SLOT,
           "违规样例 C：即与实测的退役轮数不同 ⇒ D4 能抓出它");
        printf("  违规样例 C：错误预算 = %u，实测退役点 = %u\n",
               (unsigned)bad_reuse_per_slot((uint32_t)LZ2_OBJ_GEN_MAX),
               (unsigned)LZ2_OBJ_REUSE_PER_SLOT);

        /* D 对应 D1：核对天花板那一步（本副本只模拟这一步）。 */
        ck(bad_init_ceiling((uint32_t)LZ2_OBJ_MAX_CAP + 1u) == LZ_E_ARENA_FULL,
           "**违规样例 D：天花板判成 `>` ⇒ `MAX_CAP + 1` 只撞「长度不够」、不撞天花板**"
           "（D1 要求它报 BAD_REF）");
        ck(bad_init_ceiling((uint32_t)LZ2_OBJ_MAX_CAP + 1u) != LZ_E_BAD_REF,
           "违规样例 D：即与实测的 BAD_REF 不同 ⇒ D1 第一条能抓出它");
        ck(bad_init_ceiling((uint32_t)LZ2_OBJ_MAX_CAP) == LZ_E_ARENA_FULL,
           "违规样例 D 非恒真：合法上限本身也是 ARENA_FULL（D1 第二条那一侧，这一半是对的）");

        /* E 对应 D3：交替 create/unref/init 的轮数下界是 REUSE_PER_SLOT - 2。 */
        ck(bad_cycles_with_reinit((uint32_t)LZ2_OBJ_REUSE_PER_SLOT) ==
           (uint32_t)LZ2_OBJ_REUSE_PER_SLOT / 2u,
           "**违规样例 E：init 白烧一代 ⇒ 交替循环只剩一半轮数**（D3 实测走满一代空间）");
        ck(!(bad_cycles_with_reinit((uint32_t)LZ2_OBJ_REUSE_PER_SLOT) + 2u >=
             (uint32_t)LZ2_OBJ_REUSE_PER_SLOT),
           "违规样例 E：即越不过 D3 的下界 `n + 2 >= REUSE_PER_SLOT` ⇒ D3 能抓出它");
        printf("  违规样例 E：交替循环 ⇒ 错误轮数 = %u，判据下界 = %u\n",
               (unsigned)bad_cycles_with_reinit((uint32_t)LZ2_OBJ_REUSE_PER_SLOT),
               (unsigned)LZ2_OBJ_REUSE_PER_SLOT - 2u);
    }

    printf("\n=====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}