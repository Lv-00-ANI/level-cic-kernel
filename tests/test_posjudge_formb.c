/* test_posjudge_formb.c — 形态 B 的正性判定（）
 *
 * ## 背景
 *
 * `ctors` 表元有两种互斥含义：
 *
 *     形态 A：表元 = **参数类型**         （如 `Sort1` 表示"参数类型是 Type"）
 *     形态 B：表元 = **完整构造子类型**   （如 `Ind` 表示 `O : Nat`）
 *
 * `` 形态 B 才能被 `infer(Construct)` 推断 ⇒ 递归归纳必须用形态 B。
 * 但 `pos_param_ty` 只收到**极性**，看不到**形状** ⇒ 形态 B 被误判。
 *
 * `` 即便是最简单的形态 B（`Bool := tt | ff`，零递归）也被判
 * `NOT_POSITIVE` ⇒ 缺陷在"ctor 表元就是 Ind 自己"这一步，不在 Pi 极性。
 *
 * ## 修法*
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
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   三个错误实现，对应"形状优先 / 合取 / 只认一种形态"三处：
 *     · `bad_param_verdict` 去掉形状优先规则 ⇒ 参数类型就是 ind 也被降到 NOT_POSITIVE
 *                          （判据 ①③ 红）；
 *     · `bad_pos_join`     写成"有一侧 OK 就是 OK" ⇒ 负位置/判不了被 OK 吞掉
 *                          （判据 ② 红：它的域是负位置、返回类型是正位置）；
 *     · `bad_requires_binding_form` 只认形态 B ⇒ 形态 A 的表元拿不到判决（判据 ④ 红）。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A（修前）：只看极性、不看形状 ⇒ "参数类型就是 ind" 被 `pos_param_ty(POS)`
 * 降到 NOT_POSITIVE。判据 ①（`S : Nat -> Nat`）与 ③（`tt/ff` 的表元就是 `Bool`）
 * 都走这条降级。 */
static lz2_pos_result bad_param_verdict(int dom_is_ind, lz2_pol pol)
{
    (void)dom_is_ind;                            /* 缺陷：形状优先规则缺位 */
    if (pol == LZ2_POL_POS) return LZ2_POS_NOT_POSITIVE;
    if (pol == LZ2_POL_NEG) return LZ2_POS_NEGATIVE;
    return LZ2_POS_OK;
}

/* 错误 B：`pos_join` 写成"有一侧 OK 就是 OK" ⇒ 负位置/判不了被 OK 吞掉。
 * 判据 ② `(T -> T) -> T` 正需要这个合取才能被拒：它的域是负位置、返回类型是正位置。 */
static lz2_pos_result bad_pos_join(lz2_pos_result a, lz2_pos_result b)
{
    if (a == LZ2_POS_OK || b == LZ2_POS_OK) return LZ2_POS_OK;   /* 缺陷：合取退化成析取 */
    return a;
}

/* 错误 C：只认形态 B（binding 链）⇒ 形态 A 的表元（`Sort1`、零元构造子的 `Ind`）
 * 拿不到判决。判据 ④ 要求形态 A 仍然是 POS_OK。 */
static lz2_pos_result bad_requires_binding_form(int cterm_is_binding)
{
    return (cterm_is_binding != 0) ? LZ2_POS_OK : LZ2_POS_UNKNOWN;  /* 缺陷：形态 A 弃权 */
}

int main(void)
{
    lz2_term none[1], ct[2], s1 = 0;
    lz2_table emp;
    lz2_term nat = 0, spi = 0, bad = 0, bl = 0, fa = 0;

    printf("形态 B 的正性判定\n");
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

        /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：判据 ①/③ —— 参数类型就是 ind ⇒ 值位置 ⇒ POS_OK。 */
        ck(bad_param_verdict(1, LZ2_POL_POS) == LZ2_POS_NOT_POSITIVE,
           "**违规样例 A：没有形状优先规则时，\"参数类型就是 ind\"被降成 NOT_POSITIVE**"
           "（判据 ① Nat 与 ③ Bool 都要求 POS_OK）");
        ck(bad_param_verdict(1, LZ2_POL_POS) != LZ2_POS_OK,
           "违规样例 A：即与实测的 POS_OK 不同 ⇒ `S : Nat -> Nat` 会被拒");
        ck(bad_param_verdict(0, LZ2_POL_NEG) == LZ2_POS_NEGATIVE,
           "违规样例 A 非恒真：真正落在负位置上的参数类型仍降成 NEGATIVE（这一半是对的）");

        /* B：判据 ② —— 域里的负位置必须与返回类型的正位置合取。 */
        ck(bad_pos_join(LZ2_POS_NEGATIVE, LZ2_POS_OK) == LZ2_POS_OK,
           "**违规样例 B：\"有一侧 OK 就 OK\"把负位置吞掉 ⇒ mk : (T->T)->T 被放行**"
           "（判据 ② 要求拒绝）");
        ck(bad_pos_join(LZ2_POS_NEGATIVE, LZ2_POS_OK) != LZ2_POS_NEGATIVE,
           "违规样例 B：即与实测的 NEGATIVE 不同");
        ck(bad_pos_join(LZ2_POS_UNKNOWN, LZ2_POS_OK) == LZ2_POS_OK,
           "**违规样例 B：判不了(UNKNOWN)也被 OK 吞掉**（全库方向是拒绝侧）");
        ck(bad_pos_join(LZ2_POS_UNKNOWN, LZ2_POS_OK) != LZ2_POS_UNKNOWN,
           "违规样例 B：即与正确的 UNKNOWN 不同");
        ck(bad_pos_join(LZ2_POS_OK, LZ2_POS_OK) == LZ2_POS_OK,
           "违规样例 B 非恒真：两侧都 OK 时答 OK（这一半是对的）");

        /* C：判据 ④ —— 形态 A 必须与修前一致。 */
        ck(bad_requires_binding_form(0) == LZ2_POS_UNKNOWN,
           "**违规样例 C：只认 binding 形态的实现让形态 A 的表元拿不到判决**"
           "（判据 ④ 要求 POS_OK）");
        ck(bad_requires_binding_form(0) != LZ2_POS_OK,
           "违规样例 C：即与实测的 POS_OK 不同 ⇒ 形态 A 的 `[Sort1,Sort1]` 会被拒");
        ck(bad_requires_binding_form(1) == LZ2_POS_OK,
           "违规样例 C 非恒真：形态 B 它照常判（①③ 那一半是对的）");
    }

    printf("\n====================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
