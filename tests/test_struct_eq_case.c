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

int main(void)
{
    lz2_term none[1], br[2], br_bad[2];
    lz2_term nat = 0, o = 0, s = 0;
    lz2_term m1 = 0, m2 = 0, m3 = 0;
    lz2_term c1 = 0, c2 = 0, c3 = 0, c4 = 0, c5 = 0;
    lz2_table emp;

    printf("LevelZero \u5185\u6838 v2 \u00b7 struct_eq \u5bf9 Case \u7684\u6bd4\u8f83\n");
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

    printf("\n=========================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}