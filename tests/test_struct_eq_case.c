/* test_struct_eq_case.c - `lz2_struct_eq` must compare `Case` correctly
 *
 * ## The defect (R177/R178, found by me, verified by probe)
 *
 * `term.c` handled the two constructors with ONE shared branch:
 *
 *     case LZ2_T_IND:
 *     case LZ2_T_CASE: {   \u2026 treat a, b, c as TABLE HEADS \u2026 }
 *
 * but their field layouts differ:
 *
 *     Ind  : a = params table, b = indices table, c = ctors table
 *     Case : a = motive TERM,   b = scrutinee TERM, c = branches table
 *
 * So for `Case` the code called `lz2_table_view` on a Lam/term handle => the
 * length read failed => `return 0` ("not equal").  Measured:
 *
 *     struct_eq(App,App) = 1     struct_eq(Ind,Ind) = 1     (controls, correct)
 *     **struct_eq(case1,case2) = 0**                        (WRONG)
 *
 * ## Why it matters
 *
 * Every consumer that asks "did anything change?" via `struct_eq` got a
 * spurious "changed" whenever a `Case` with a fresh handle was involved
 * (R171's branch-table `any_changed`, `rw_ind`, `conv`, lift/subst no-change
 * detection).  It also produced TWO false alarms:
 *
 *     \u00b7 R176's "the Fix's F field is corrupted on the beta path"
 *     \u00b7 "plus 2 computes a wrong reduct"
 *
 * Both were artifacts of this comparison; `plus 2` is in fact CORRECT.
 *
 * ## What this test pins
 *
 *   ① identical structure, different handles, `Case`        => 1
 *   ② different branch tables                              => 0
 *   ③ different motive                                     => 0
 *   ④ different scrutinee                                  => 0
 *   ⑤ the fast and slow versions AGREE on all of the above
 *
 * ① is the defect; ②③④ are the "must not become over-permissive" pair;
 * ⑤ guards the twin implementation (`lz2_struct_eq_slow`, which had the same
 * bug and had to be fixed in the same commit).
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 * 三个文件级 `bad_*` 实现，对应"Case 比较写错"的三类缺陷：
 *   · A 仍把 motive / scrutinee 当表头（R177/R178 的原缺陷）⇒ ① 变红；
 *   · B 只比分支表、不比 motive / scrutinee ⇒ ② 过宽，③④ 变红；
 *   · C 只修快版、慢版照旧 ⇒ ⑤ 的对拍变红。
 * 每个错误实现都断言它的**错答案**、它与**实测答案**不同、以及一半正确的
 * 非恒真对照，于是本文件的每一条主要性质都是能被证伪的。
 */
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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

static lz2_term lam(lz2_term d, lz2_term b)
{
    lz2_term t = 0;
    (void)lz2_lam(&g_a, d, b, 0u, &t);
    return t;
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

static lz2_term mkcase(lz2_term motive, lz2_term scrut, const lz2_term *br, uint32_t n)
{
    lz2_term t = 0;
    if (lz2_case(&g_a, motive, scrut, tbl(br, n), &t) != LZ_OK) {
        printf("  setup: lz2_case FAILED\n");
    }
    return t;
}

static int fast_eq(lz2_term x, lz2_term y) { return lz2_struct_eq(&g_a, x, y); }

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A（R177/R178 的原缺陷）：把 `Case` 的 motive / scrutinee 当成"表头"
 * 来比。`Case` 的 `a` / `b` 是项而不是表顶，`lz2_table_view` 在项句柄上取
 * 长度会失败，整次比较于是返回 0（"不相等"）。参数是"这两个字段是不是表头"：
 * 对 `Case` 恒为 0，对 `Ind` 恒为 1。 */
static int bad_eq_case_as_ind(int a_is_table_head, int b_is_table_head)
{
    return (a_is_table_head != 0 && b_is_table_head != 0) ? 1 : 0;
}

/* 错误 B：只比分支表（`c`），不比 motive / scrutinee（`a` / `b`）。
 * 方向是**过宽**：motive 或 scrutinee 不同的两个 `Case` 会被判相等。 */
static int bad_eq_case_branches_only(int same_branches)
{
    return (same_branches != 0) ? 1 : 0;
}

/* 错误 C：只修快版，慢版 `lz2_struct_eq_slow` 仍走"Case 当 Ind"的老路
 * ⇒ 两版对同一对 `Case` 给出相反答案（判据 ⑤ 的对拍变红）。 */
static int bad_slow_keeps_case_bug(int fast_answer)
{
    (void)fast_answer;
    return 0;                    /* 缺陷：慢版对 Case 恒答"不相等" */
}

int main(void)
{
    lz2_term none[1], br[2], br_bad[2];
    lz2_term nat = 0, o = 0, s = 0;
    lz2_term m1 = 0, m2 = 0, m3 = 0;
    lz2_term c1 = 0, c2 = 0, c3 = 0, c4 = 0, c5 = 0;
    lz2_table emp;

    printf("struct_eq \u5bf9 Case \u7684\u6bd4\u8f83\n");
    printf("=========================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u);
    none[0] = LZ2_TERM_NONE;
    emp = tbl(none, 0u);

    ck(lz2_ind_begin(&g_a, &nat) == LZ_OK, "A: begin Nat");
    ck(lz2_construct(&g_a, nat, 0u, emp, &o) == LZ_OK, "A: O");
    ck(lz2_construct(&g_a, nat, 1u, emp, &s) == LZ_OK, "A: S");

    br[0] = o;
    br[1] = o;
    br_bad[0] = o;
    br_bad[1] = s;                       /* \u4e0d\u540c\u7684\u5206\u652f\u8868 */

    m1 = lam(nat, nat);
    m2 = lam(nat, nat);                  /* \u7ed3\u6784\u76f8\u540c\u3001\u53e5\u67c4\u4e0d\u540c */
    m3 = lam(nat, srt(0u));              /* \u771f\u7684\u4e0d\u540c */

    c1 = mkcase(m1, o, br, 2u);
    c2 = mkcase(m2, o, br, 2u);           /* \u2460 \u4e0e c1 \u7ed3\u6784\u76f8\u540c */
    c3 = mkcase(m1, o, br_bad, 2u);       /* \u2461 \u5206\u652f\u8868\u4e0d\u540c */
    c4 = mkcase(m3, o, br, 2u);           /* \u2462 motive \u4e0d\u540c */
    c5 = mkcase(m1, s, br, 2u);           /* \u2463 scrutinee \u4e0d\u540c */

    ck(c1 != 0 && c2 != 0 && c1 != c2, "A: \u4e24\u4e2a Case \u53e5\u67c4\u786e\u5b9e\u4e0d\u540c");

    ck(fast_eq(c1, c2) == 1,
       "\u2460 **\u7ed3\u6784\u76f8\u540c\u3001\u53e5\u67c4\u4e0d\u540c\u7684 Case \u21d2 \u76f8\u7b49**"
       "\uff08\u4fee\u524d\u662f 0\uff1a\u628a motive/scrut \u5f53\u4e86\u8868\u5934\uff09");
    ck(fast_eq(c1, c3) == 0, "\u2461 \u5206\u652f\u8868\u4e0d\u540c \u21d2 **\u4e0d\u76f8\u7b49**\uff08\u4e0d\u5f97\u8fc7\u5bbd\uff09");
    ck(fast_eq(c1, c4) == 0, "\u2462 motive \u4e0d\u540c \u21d2 **\u4e0d\u76f8\u7b49**");
    ck(fast_eq(c1, c5) == 0, "\u2463 scrutinee \u4e0d\u540c \u21d2 **\u4e0d\u76f8\u7b49**");
    ck(fast_eq(c1, c1) == 1, "\u2460' \u81ea\u8eab\u76f8\u7b49");

    /* \u2464 \u5feb\u7248\u4e0e\u6162\u7248\u5fc5\u987b\u4e00\u81f4 */
    ck(lz2_struct_eq_slow(&g_a, c1, c2) == 1,
       "\u2464 **\u6162\u7248 struct_eq_slow \u4e5f\u5f97\u5230\u76f8\u7b49**"
       "\uff08\u4e24\u7248\u5fc5\u987b\u540c\u65f6\u4fee\uff09");
    ck(lz2_struct_eq_slow(&g_a, c1, c3) == 0, "\u2464 \u6162\u7248\uff1a\u5206\u652f\u4e0d\u540c \u21d2 \u4e0d\u76f8\u7b49");

    /* \u2465 \u4e0d\u76f8\u5173\u5bf9\u7167\uff1aApp / Ind \u4e00\u76f4\u662f\u5bf9\u7684 */
    {
        lz2_term a1 = 0, a2 = 0, i1 = 0, i2 = 0;
        (void)lz2_app(&g_a, s, o, &a1);
        (void)lz2_app(&g_a, s, o, &a2);
        ck(fast_eq(a1, a2) == 1, "\u2465 \u5bf9\u7167\uff1aApp \u76f8\u540c");
        (void)lz2_ind(&g_a, emp, emp, tbl(br, 2u), &i1);
        (void)lz2_ind(&g_a, emp, emp, tbl(br, 2u), &i2);
        ck(fast_eq(i1, i2) == 1, "\u2465 \u5bf9\u7167\uff1aInd \u76f8\u540c");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应 ①：c1 与 c2 结构相同、句柄不同。正确答 1；
         * "把 motive / scrut 当表头"的实现答 0。 */
        ck(bad_eq_case_as_ind(0, 0) == 0,
           "**违规样例 A：把 Case 的 motive/scrut 当表头的实现答 0**"
           "（判据 ① 要求两个结构相同的 Case 相等）");
        ck(bad_eq_case_as_ind(0, 0) != fast_eq(c1, c2),
           "违规样例 A：它与实测答案 1 **不同** ⇒ 判据 ① 能抓出它");
        ck(bad_eq_case_as_ind(1, 1) == 1,
           "违规样例 A 非恒真：对 Ind 的三个真表头这一半是对的");

        /* B 对应 ③/④：c1 vs c4 只差 motive，c1 vs c5 只差 scrutinee，
         * 正确答 0；"只比分支表"的实现两个都答 1。 */
        ck(bad_eq_case_branches_only(1) == 1,
           "**违规样例 B：只比分支表的实现把 motive 不同的两个 Case 答 1**"
           "（判据 ③ 要求 0）");
        ck(bad_eq_case_branches_only(1) != fast_eq(c1, c4),
           "违规样例 B：它与实测答案 0 **不同** ⇒ 判据 ③ 能抓出它");
        ck(bad_eq_case_branches_only(1) != fast_eq(c1, c5),
           "违规样例 B：同一错误把 scrutinee 不同的两个 Case 也答 1 ⇒ 判据 ④ 也红");

        /* C 对应 ⑤：慢版若没跟着修，同一对 Case 是 (fast, slow) = (1, 0)。 */
        ck(bad_slow_keeps_case_bug(fast_eq(c1, c2)) == 0 && fast_eq(c1, c2) == 1,
           "**违规样例 C：只修快版时 (快, 慢) = (1, 0)**（判据 ⑤ 要求两版同答）");
        ck(bad_slow_keeps_case_bug(fast_eq(c1, c2)) != lz2_struct_eq_slow(&g_a, c1, c2),
           "违规样例 C：它与实测的慢版答案 1 **不同** ⇒ 判据 ⑤ 能抓出它");
        /* 慢版也必须**区分** motive / scrutinee：只修快版的那类缺陷在慢版上
         * 仍会活下来，而判据 ⑤ 只在"相等对"与"分支不同"两格上对拍。 */
        ck(lz2_struct_eq_slow(&g_a, c1, c4) == 0 &&
           lz2_struct_eq_slow(&g_a, c1, c5) == 0,
           "违规样例 C 补充：慢版也必须区分 motive / scrutinee"
           "（slow(c1,c4)=slow(c1,c5)=0）");
    }

    printf("\n=========================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}