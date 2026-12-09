/* test_posjudge_self_guard.c - `self == 0` 守卫的**判别性**判据
 *
 * ## 为什么需要*
 * `test_posjudge_self_alias.c` 的 ① 声称钉住 `self == 0 ⇒ 不得 POS_OK`，但它的夹具是
 * `mk : (Var0 -> Var0)` —— **负位置规则会独立拒绝**这个构造子。于是删掉 `self == 0`
 * 守卫，那条断言**照样通过**（实测：M15 变异体在 63 项里全绿）。
 *
 * 这是"**假绿**"：断言是真的，但它靠的是**另一条规则**，对本条守卫零判别力。
 *
 * ## 判别性夹具
 *
 *   构造子 `mk : Sort 0` —— **完全不含 `Var 0`**，所以负位置规则必然放行。
 *   ⇒ 此时唯一能拒绝它的就是 `self == 0` 那条守卫。
 *
 * ## 判据（两侧都要）
 *
 *   1  `self == 0`    ⇒ **UNKNOWN**（拿不到约定标识；删守卫的变异体会给 POS_OK）
 *   2  `self = 0x1234` ⇒ **POS_OK**（对照：证明 1 不是"恒拒绝"）
 *   3  再确认 2 的夹具**真的**不含自引用：`mk : Sort0` 的域是 `Sort 0`
 *      ⇒ 若有人在 `self` 无关的情形下也拒绝，本判据会红
 *
 * ## 违规样例（末尾 `[违规样例]` 一节里的 `bad_*`）
 *
 *   1 的守卫被删（M15 那个变异）⇒ 错误实现答 `POS_OK`；
 *   另有"只在夹具真含自引用时才拒绝"的错误实现（正是本判据要排除的假绿形态）
 *   与"恒拒绝"的错误实现（被 2 抓出）。
 */
#include "posjudge.h"
#include "sig.h"
#include "term.h"

#include <stdio.h>

#define SCAP 20000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(SCAP)];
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

static lz2_table tbl(const lz2_term *vals, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_fill(&g_a, &t, (uint32_t)vals[i]);
    }
    return t;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：`self == 0` 守卫被删（M15 变异体）。
 *  本夹具 `mk : Sort 0` 不含 `Var 0` ⇒ 负位置规则必然放行 ⇒ 这条守卫是唯一防线。 */
static lz2_pos_result bad_guard_no_zero(uint32_t self, uint32_t ind)
{
    if (self == LZ2_POS_SELF_ANON) return LZ2_POS_UNKNOWN;
    if (self == ind) return LZ2_POS_UNKNOWN;
    return LZ2_POS_OK;               /* 缺陷：self == 0 放行 */
}

/* 错误 B：守卫挂在"夹具里真能看见自引用"这个前提之后。
 *  这正是本判据存在的理由：旧夹具 `mk : (Var0 -> Var0)` 让负位置规则独立拒绝，
 *  于是删掉守卫也全绿；把这种"假绿"写成实现，判别性夹具下它就放行了。 */
static lz2_pos_result bad_guard_only_with_selfref(uint32_t self, int selfref_present)
{
    if (self == 0u && selfref_present != 0) return LZ2_POS_UNKNOWN;
    return LZ2_POS_OK;               /* 缺陷：夹具不含自引用时放行 self == 0 */
}

/* 错误 C：把"拒绝"当默认值（恒拒绝）。判据 2 的对照：无关的 `self = 0x1234`
 *  **必须** `POS_OK`，否则"1 要求 UNKNOWN"可以靠恒拒绝作弊。 */
static lz2_pos_result bad_guard_reject_all(uint32_t self, uint32_t ind)
{
    (void)self;
    (void)ind;
    return LZ2_POS_UNKNOWN;          /* 缺陷：健康输入也拒绝 */
}

int main(void)
{
    lz2_term ty;
    lz2_term ind = 0;
    lz2_term pv[1], cv[1];
    lz2_table no_idx;
    lz2_pos_result r;
    lz2_err e;

    printf("the `self == 0` guard, with a discriminating fixture\n");
    printf("==========================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, SCAP) == LZ_OK, "setup: arena");
    ty = srt(1u);

    /* `mk : Sort 0` -- a constructor that mentions NO binder at all, so the
     * negative-position rule cannot reject it; only the `self` guard can. */
    no_idx.mark = (size_t)-1;
    no_idx.head = 0u;
    (void)lz2_table_new(&g_a, &no_idx);
    pv[0] = ty;
    cv[0] = srt(0u);
    e = lz2_ind_indexed(&g_a, tbl(pv, 1u), no_idx, tbl(cv, 1u), &ind);
    ck(e == LZ_OK, "setup: Ind built with ctor `mk : Sort 0` (no binder referenced)");
    if (e != LZ_OK) {
        printf("\nPASS %d/%d\n", g_pass, g_pass + g_fail);
        return 1;
    }

    /* 1: the guard itself -- and with this fixture nothing else can reject it */
    r = lz2_check_positivity(&g_a, ind, 0u);
    ck(r == LZ2_POS_UNKNOWN,
       "1: **`self == 0` => UNKNOWN** (deleting the guard makes this POS_OK)");

    /* 2: control -- an unrelated self id must be accepted */
    r = lz2_check_positivity(&g_a, ind, 0x1234u);
    ck(r == LZ2_POS_OK,
       "2: `self = 0x1234` => POS_OK (so 1 is not an 'always reject' cheat)");

    /* 3: and the fixture really is strictly positive on its own merits */
    r = lz2_check_positivity(&g_a, ind, (uint32_t)ind);
    ck(r != LZ2_POS_OK, "3: `self == ind` => not POS_OK (the alias guard still works)");

    /* 4: a healthy Ind with a different self id still passes -- twice, to show
     *    the guard does not poison later calls */
    r = lz2_check_positivity(&g_a, ind, 0x9999u);
    ck(r == LZ2_POS_OK, "4: a second unrelated self id also => POS_OK");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_pos_result r_zero = lz2_check_positivity(&g_a, ind, 0u);
        lz2_pos_result r_ok = lz2_check_positivity(&g_a, ind, 0x1234u);

        /* A：M15 变异体（`self == 0` 守卫被删）。正确实测是 UNKNOWN。 */
        ck(bad_guard_no_zero(0u, (uint32_t)ind) == LZ2_POS_OK,
           "**违规样例 A：删掉 `self == 0` 守卫 ⇒ 错误实现答 POS_OK**（M15 变异体）");
        ck(bad_guard_no_zero(0u, (uint32_t)ind) != r_zero &&
           r_zero == LZ2_POS_UNKNOWN,
           "违规样例 A：与实测的 UNKNOWN **不同** ⇒ **判据 1** 抓出它");
        printf("  违规样例 A：self=0 错误实现 -> %d（实测 %d）\n",
               (int)bad_guard_no_zero(0u, (uint32_t)ind), (int)r_zero);

        /* B：假绿形态 —— 只有"夹具里真含自引用"时才拒绝。 */
        ck(bad_guard_only_with_selfref(0u, 0) == LZ2_POS_OK,
           "**违规样例 B：只在含自引用的夹具上拒绝 ⇒ 判别性夹具（`mk : Sort0`）下答 POS_OK**");
        ck(bad_guard_only_with_selfref(0u, 0) != r_zero,
           "违规样例 B：与实测的 UNKNOWN **不同** ⇒ **判据 1** 抓出它"
           "（旧夹具 `mk : (Var0 -> Var0)` 正是这种假绿）");
        ck(bad_guard_only_with_selfref(0u, 1) == LZ2_POS_UNKNOWN,
           "违规样例 B 非恒真：夹具真含自引用时它确实拒绝（这一半是对的）");

        /* C：对应判据 2（防"恒拒绝"作弊）。 */
        ck(bad_guard_reject_all(0x1234u, (uint32_t)ind) == LZ2_POS_UNKNOWN,
           "**违规样例 C：恒拒绝的错误实现把健康 `self = 0x1234` 答成 UNKNOWN**");
        ck(bad_guard_reject_all(0x1234u, (uint32_t)ind) != r_ok &&
           r_ok == LZ2_POS_OK,
           "违规样例 C：与实测的 POS_OK **不同** ⇒ **判据 2** 抓出它");

        /* 非恒真对照：删守卫的错误实现并不影响健康输入。 */
        ck(bad_guard_no_zero(0x1234u, (uint32_t)ind) == LZ2_POS_OK,
           "违规样例 A 非恒真：无关的 self id 仍然放行（这一半是对的）");
    }

    printf("\n==========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}