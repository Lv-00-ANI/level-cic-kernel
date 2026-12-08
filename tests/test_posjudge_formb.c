/* test_posjudge_formb.c — 形态 B 的正性判定（Round 137）
 *
 * ## 背景
 *
 * `ctors[]` 表元有两种互斥含义（R21 就识别出、R134/R136 定位到）：
 *
 *     形态 A：表元 = **参数类型**         （如 `Sort1` 表示"参数类型是 Type"）
 *     形态 B：表元 = **完整构造子类型**   （如 `Ind` 表示 `O : Nat`）
 *
 * `[R117/R131/R132]` 形态 B 才能被 `infer(Construct)` 推断 ⇒ 递归归纳必须用形态 B。
 * 但 `pos_param_ty` 只收到**极性**，看不到**形状** ⇒ 形态 B 被误判。
 *
 * `[R136 实测]` 即便是最简单的形态 B（`Bool := tt | ff`，零递归）也被判
 * `NOT_POSITIVE` ⇒ 缺陷在"ctor 表元就是 Ind 自己"这一步，不在 Pi 极性。
 *
 * ## 修法（R137）
 *
 * **形态优先于极性**：参数类型**就是** `ind` ⇒ 值位置 ⇒ `POS_OK`。
 * 位置两处：形态 B 的域、形态 A 的整项（零元形态 B 落在这里）。
 * 依据是 `posjudge.c` L2109-2119 的**自述**（那段注释早已写明正确修法）。
 *
 * ## 判据（成对）
 *
 *   ① `Nat := O | S Nat`（形态 B）        ⇒ **POS_OK**
 *   ② `mk : (T -> T) -> T`（参数是函数）  ⇒ **拒绝**（Coop: Non strictly positive）
 *   ③ `Bool := tt | ff`（形态 B，无递归） ⇒ **POS_OK**
 *   ④ 形态 A（`ctors = [Sort1,Sort1]`）   ⇒ **POS_OK**（不受影响）
 *
 * ①② 成对（该放的放、不该放的拒）、①③ 成对（有无递归都对）、
 * ④ 是"形态 A 未被影响"的硬证据。
 */
#include "posjudge.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 21];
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

static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    }
    return t;
}

int main(void)
{
    lz2_term none[1], ct[2], s1 = 0;
    lz2_table emp;
    lz2_term nat = 0, spi = 0, bad = 0, bl = 0, fa = 0;

    printf("LevelZero 内核 v2 · 形态 B 的正性判定\n");
    printf("====================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u);
    none[0] = LZ2_TERM_NONE;
    emp = tbl(none, 0u);
    (void)lz2_sort(&g_a, 1u, &s1);

    /* ① Nat := O | S Nat —— 形态 B */
    ck(lz2_ind_begin(&g_a, &nat) == LZ_OK, "A: begin Nat");
    (void)lz2_pi(&g_a, nat, nat, 0u, &spi);
    ct[0] = nat;
    ct[1] = spi;
    ck(lz2_ind_set_tables(&g_a, nat, emp, emp, tbl(ct, 2u)) == LZ_OK,
       "A: set_tables([O, S])");
    ck(lz2_check_positivity_backfilled(&g_a, nat) == LZ2_POS_OK,
       "① **Nat := O | S Nat ⇒ POS_OK**（修前 NOT_POSITIVE）");

    /* ② mk : (T -> T) -> T —— 参数是函数 ⇒ 必须拒绝 */
    ck(lz2_ind_begin(&g_a, &bad) == LZ_OK, "B: begin Bad");
    {
        lz2_term inner = 0, badty = 0;
        (void)lz2_pi(&g_a, bad, bad, 0u, &inner);      /* T -> T   */
        (void)lz2_pi(&g_a, inner, bad, 0u, &badty);    /* (T->T)->T */
        ct[0] = badty;
        ck(lz2_ind_set_tables(&g_a, bad, emp, emp, tbl(ct, 1u)) == LZ_OK,
           "B: set_tables([(T->T)->T])");
    }
    ck(lz2_check_positivity_backfilled(&g_a, bad) != LZ2_POS_OK,
       "② **mk : (T -> T) -> T ⇒ 拒绝**（不得因为①的放宽而放行）");

    /* ③ Bool := tt | ff —— 形态 B，无递归 */
    ck(lz2_ind_begin(&g_a, &bl) == LZ_OK, "C: begin Bool");
    ct[0] = bl;
    ct[1] = bl;
    ck(lz2_ind_set_tables(&g_a, bl, emp, emp, tbl(ct, 2u)) == LZ_OK,
       "C: set_tables([tt, ff])");
    ck(lz2_check_positivity_backfilled(&g_a, bl) == LZ2_POS_OK,
       "③ **Bool := tt | ff ⇒ POS_OK**（修前 NOT_POSITIVE）");

    /* ④ 形态 A —— 必须与修前一致 */
    ct[0] = s1;
    ct[1] = s1;
    ck(lz2_ind(&g_a, emp, emp, tbl(ct, 2u), &fa) == LZ_OK, "D: 建形态 A 的 Ind");
    ck(lz2_check_positivity(&g_a, fa, 7u) == LZ2_POS_OK,
       "④ 形态 A（[Sort1,Sort1]）⇒ POS_OK（与修前一致）");

    printf("\n====================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
