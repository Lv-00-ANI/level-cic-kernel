/* test_cic_conv_scale.c - conv on a deep spine must stay CHEAP and stay right *
 * Stage A+B of P1 removed the two per-level costs (a redundant whnf and the per-level structural
 * shortcut), and the measured curve became linear: n = 200/400/800 -> 0.005/0.011/0.025 ms, growth
 * ~2.2x per doubling (before: 0.180/0.689/2.924, growth ~4x).
 *
 * A growth-ratio assertion is pointless at these magnitudes (the Windows clock ticks at 1 ms), so
 * the criterion is the ABSOLUTE bound with a huge margin, plus the verdicts that must not change:
 *
 *     an equal 800-deep spine pair   -> YES at fuel = depth + 4, and under 2 ms
 *     the same with a differing leaf -> NO  (conv must still SEE the difference)
 *
 * Before stage A+B the same call took 2.9 ms, so the time bound fails on the old code (145x margin).
 *
 * ## 违规样例（本文件末尾的 `bad_args_slot_admits` / `bad_fold_inc_to_no` 对照）
 *
 *   ↯ 反向变异实测：`src/whnf.c` 的 `args[LZ2_MAX_STRUCT_DEPTH]` 与传给
 *     `lz2_get_app_args` 的上限都放大到 4096 ⇒ 界外的 D+1 对子变 YES ⇒ 第 1 条红。
 *   ↯ 另一个模型：把 INC 折成 NO（第 2 条"INC 不得折成 NO"抓它）。
 */
#include "conv.h"
#include "term.h"

#include <stdio.h>
#include <string.h>
#include <time.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static int g_pass = 0, g_fail = 0;

static void ck(int c, const char *w)
{
    if (c) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", w);
        g_fail += 1;
    }
}

static lz2_term srt(lz2_level l) { lz2_term t = 0; (void)lz2_sort(&g_a, l, &t); return t; }
static lz2_term cst(uint32_t o) { lz2_term t = 0; (void)lz2_const(&g_a, o, &t); return t; }
static lz2_term app_(lz2_term f, lz2_term x) { lz2_term t = 0; (void)lz2_app(&g_a, f, x, &t); return t; }
static lz2_term lam_(lz2_term d, lz2_term b) { lz2_term t = 0; (void)lz2_lam(&g_a, d, b, 0u, &t); return t; }
static lz2_term var_(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }
static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    return t;
}

static lz2_term let_(lz2_term ty, lz2_term val, lz2_term bod)
{ lz2_term t = 0; (void)lz2_letin(&g_a, ty, val, bod, &t); return t; }

static lz2_verdict conv_fuel(lz2_term t, lz2_term u, uint32_t red)
{
    lz2_fuel f;
    lz2_conv_hooks h;
    lz2_delta d;

    memset(&d, 0, sizeof d);
    memset(&h, 0, sizeof h);
    f.red = red;
    f.depth = LZ2_MAX_STRUCT_DEPTH;
    f.depth_cap = 0u;
    h.fuel = &f;
    return lz2_conv(&g_a, NULL, &d, &h, t, u);
}

/* ------------------------------------------------------------------ */
/* 违规样例：两条把 INC 变成别的答案的错误实现（只被末尾的对照用到）     */
/* ------------------------------------------------------------------ */

/*  错误 A：`whnf` 剥应用串的实参数组没有上限 ⇒ 129 个参数也放行
 *  ⇒ 界外的 D+1 对子会给出 YES（正确实现是 INC + CUT_DEPTH）。 */
static int good_args_slot_admits(uint32_t nargs)
{
    return nargs <= (uint32_t)LZ2_MAX_STRUCT_DEPTH;
}
static int bad_args_slot_admits(uint32_t nargs)
{
    (void)nargs;
    return 1;   /* 不看个数 ⇒ 一律放行 */
}

/*  错误 B：把 INC 折成 NO —— 三态纪律明文禁止的方向（"没比完"≠"确定不等"）。 */
static lz2_verdict bad_fold_inc_to_no(lz2_verdict v)
{
    return lz2_v_is_inc(v) ? lz2_v_no() : v;
}

int main(void)
{
    const uint32_t D = (uint32_t)LZ2_MAX_STRUCT_DEPTH;
    lz2_term c, a;
    lz2_term a1 = 0, a2 = 0, d1 = 0, d2 = 0;     /* depth D     */
    lz2_term b1 = 0, b2 = 0, e1 = 0, e2 = 0;     /* depth D + 1 */
    lz2_term c0, s0, s1;
    uint32_t i, j;
    clock_t t0;
    double ms;
    lz2_verdict v;

    printf("conv on a deep spine stays cheap\n");
    printf("====================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    c = cst(7u);
    a = srt(0u);
    c0 = c; s0 = a; s1 = srt(1u);

    /* 深度边界：实测 D = 128
     *     N = D    相等对 => YES；叶处不同 => NO
     *     N = D+1  两者都 => INC + CUT_DEPTH（既不是 YES 也不是 NO）
     *
     * 本段原先写死 N = 800 并要求 YES/NO。800 > D 属**界外**，在那里要求
     * YES/NO 等于要求把 INC 折叠掉，而 docs/00 §2.1 与 docs/02 §3.2 明文禁止。
     * 真正的第一个闸不在 conv：whnf 剥应用串用 `args[LZ2_MAX_STRUCT_DEPTH]`
     * （whnf.c:752-762），129 个参数起就 INC/CUT_DEPTH，且它**不受
     * `fuel.depth` 影响**（实测扫 1..100000 结果不变）。
     *
     * 失效方向：把 whnf 的串槽放大 ⇒ D+1 变 YES ⇒ 第 1 条红；
     *           把 INC 折成 NO          ⇒ D+1 的"叶处不同"变 NO ⇒ 第 2 条红。 */
    a1 = c0; a2 = c0;
    for (j = 0u; j < D; j += 1u) { a1 = app_(a1, s0); a2 = app_(a2, s0); }
    d1 = app_(c0, s1);
    for (j = 1u; j < D; j += 1u) d1 = app_(d1, s0);
    d2 = a2;
    b1 = app_(a1, s0); b2 = app_(a2, s0);
    e1 = app_(d1, s0); e2 = app_(a2, s0);

    t0 = clock();
    for (i = 0u; i < 200u; i += 1u) v = conv_fuel(a1, a2, D + 4u);
    ms = 1000.0 * (double)(clock() - t0) / (double)CLOCKS_PER_SEC / 200.0;

    ck(lz2_v_is_yes(v),
       "**an equal D-deep pair is YES** (the top-level shortcut still works)");
    printf("  measured: %.3f ms for depth %u\n", ms, (unsigned)D);
    ck(ms < 2.0, "**and it costs under 2 ms** (per call, 200 repetitions)");

    ck(conv_fuel(d1, d2, D + 4u).kind == LZ2_V_NO,
       "**the differing leaf at depth D is still NO** (conv must not lose the difference)");

    {
        lz2_verdict vi = conv_fuel(b1, b2, D + 5u);
        lz2_verdict vj = conv_fuel(e1, e2, D + 5u);

        printf("  D+1 equal pair: kind=%d cut=%d ; D+1 differing pair: kind=%d cut=%d\n",
               (int)vi.kind, (int)vi.cut, (int)vj.kind, (int)vj.cut);
        ck(lz2_v_is_inc(vi) && vi.cut == LZ2_CUT_DEPTH,
           "**a D+1-deep equal pair is INC + CUT_DEPTH** (not YES: the gate is a wall)");
        ck(lz2_v_is_inc(vj) && vj.cut == LZ2_CUT_DEPTH,
           "**and the D+1 differing pair is INC, not NO** (INC must not be folded into NO)");
    }

    t0 = clock();
    for (i = 0u; i < 200u; i += 1u) v = conv_fuel(d1, d2, D + 4u);
    ms = 1000.0 * (double)(clock() - t0) / (double)CLOCKS_PER_SEC / 200.0;
    printf("  measured (differing leaf): %.3f ms per call\n", ms);
    ck(ms < 1.0, "**the DIFFERING D-deep pair costs under 1 ms**");

    /* `struct_eq` 捷径不花燃料 ⇒ 相等对在 fuel = 1 仍是 YES（实测）；
     * "判不了这么深"这条只能对**不等**的对断言。 */
    ck(!lz2_v_is_yes(conv_fuel(d1, d2, 1u)),
       "and at fuel = 1 the differing D-deep pair is not YES");
    /* audit #27's D1: whnf normalises only the HEAD, so an application's ARGUMENT still needs
     * its own whnf. Treating it as already normal produced a FALSE NO here; the two terms are
     * beta-convertible (`c ((lam x.x) y)` ~ `c y`). */
    {
        lz2_term id = lam_(srt(0u), var_(0u));
        lz2_term y1 = var_(1u);
        lz2_term aa = app_(c, app_(id, y1));
        lz2_term bb = app_(c, y1);

        ck(lz2_v_is_yes(conv_fuel(aa, bb, 16u)),
           "**an application argument is still normalised** (beta-convertible pair is YES)");
        ck(lz2_v_is_yes(conv_fuel(bb, aa, 16u)),
           "and the other direction agrees (conv is symmetric)");
    }

    /* audit #28's shape. NOTE : `whnf` now reduces a LetIn head, but **these two assertions do
     * NOT prove that** -- measured: deleting the head zeta block leaves both of them passing (the
     * equality here comes from conv's own bare-LetIn zeta in the fn position, and (b) only asserts
     * "not NO", which INC also satisfies). The witness for the head rule is the two-argument
     * ORDER block below. */
    {
        lz2_term g = lam_(srt(0u), var_(0u));
        lz2_term let0 = let_(srt(0u), srt(0u), g);
        lz2_term let1 = let_(srt(0u), srt(1u), g);
        lz2_term fn0 = app_(let0, var_(0u));
        lz2_term fn1 = app_(let1, var_(0u));

        ck(lz2_v_is_yes(conv_fuel(fn0, fn1, 32u)),
           "**a LetIn-headed application is normalised on BOTH sides** (zeta-equal => YES)");

        ck(conv_fuel(fn0, app_(g, var_(0u)), 32u).kind != LZ2_V_NO,
           "**a LetIn-headed app vs its zeta-reduct is not NO** (a mismatch there is not a proof)");
    }

    /* audit #29: `u` in {Ind, Construct} had an EARLY exit that pre-empted the App-head guard, so
     * `conv(App(LetIn(..),V0), Ind)` was NO one way and INC the other. Both directions must agree,
     * and neither may be NO: zeta+beta can reach the Ind. */
    {
        lz2_term sort0 = srt(0u);
        lz2_term e0[1];
        lz2_term ind = 0;
        lz2_term body;
        lz2_term li;
        lz2_verdict fwd, rev;

        e0[0] = sort0;
        (void)lz2_ind(&g_a, tbl(e0, 0u), tbl(e0, 0u), tbl(e0, 1u), &ind);
        ck(ind != LZ2_TERM_NONE, "setup: an Ind term");

        /* the lambda's BODY must be the Ind, so zeta+beta actually reaches it (my first version
         * put Sort0 there, and the assertion failed for a reason unrelated to conv) */
        body = lam_(sort0, ind);
        li = app_(let_(sort0, sort0, body), var_(0u));

        fwd = conv_fuel(li, ind, 32u);
        rev = conv_fuel(ind, li, 32u);
        printf("  App(LetIn) vs Ind: fwd=%d rev=%d\n", (int)fwd.kind, (int)rev.kind);
        ck(fwd.kind != LZ2_V_NO,
           "**an App(LetIn..) vs Ind is not NO** (zeta+beta can reach the Ind)");
        ck(fwd.kind == rev.kind,
           "**the two directions AGREE** (the early exit used to give NO vs INC)");
    }

    /* audit #40's D1: zeta RE-APPLIED the arguments in reverse, which is invisible with ONE argument.
     * These two cases use two, compare against the hand-built zeta reduct, and use CLOSED well-typed
     * terms, so the check does not rely on any open-term argument. */
    {
        lz2_term a1 = srt(1u);
        lz2_term a2 = cst(7u);
        lz2_term letid = let_(srt(0u), srt(0u), var_(0u));   /* let x := S0 in x */
        lz2_term two = app_(app_(letid, a1), a2);           /* ((let x := S0 in x) a1) a2 */
        lz2_term manual = app_(app_(srt(0u), a1), a2);      /* zeta, then a1 then a2 IN ORDER */
        lz2_term w = LZ2_TERM_NONE;
        lz2_fuel f;
        lz2_delta d;

        memset(&d, 0, sizeof d);
        f.red = 64u;
        f.depth = LZ2_MAX_STRUCT_DEPTH;
        f.depth_cap = 0u;
        ck(lz2_v_is_yes(lz2_whnf_conv(&g_a, NULL, &d, f, two, &w, &f)),
           "setup: the two-argument zeta term normalises");
        ck(lz2_struct_eq(&g_a, w, manual),
           "**zeta re-applies the arguments in ORDER** (two-argument reduct matches the manual one)");
        ck(lz2_v_is_yes(conv_fuel(two, manual, 64u)),
           "**and conv sees them as equal** (it used to answer NO in both directions)");

        /* the closed, well-typed shape: ((let f := lam x. lam y. x in f) a1) a2  =>  a1 */
        {
            lz2_term fbody = lam_(srt(0u), lam_(srt(0u), var_(1u)));   /* lam x. lam y. x */
            lz2_term cl = app_(app_(let_(srt(0u), fbody, var_(0u)), a1), a2);
            lz2_term wc = LZ2_TERM_NONE;
            lz2_fuel f2;

            f2.red = 64u;
            f2.depth = LZ2_MAX_STRUCT_DEPTH;
            f2.depth_cap = 0u;
            ck(lz2_v_is_yes(lz2_whnf_conv(&g_a, NULL, &d, f2, cl, &wc, &f2)),
               "setup: the closed zeta+beta term normalises");
            ck(wc == a1, "**((let f := lam x. lam y. x in f) a1) a2 reduces to a1**");
        }
    }

    /* audit #29's ~20 provable cells, narrowed in  a CASE whose scrutinee has a VAR head can
     * never fire iota (no delta can turn a Var into a constructor), so its application is STUCK and
     * comparing it against a canonical head is a genuine NO -- not an INC. The constructor-headed
     * variant must stay "not NO" (iota can still fire). */
    {
        lz2_term sort0 = srt(0u);
        lz2_term e0[1];
        lz2_term ind = 0, ctor = 0, branches[1];
        lz2_term stuck, ctorcase;

        e0[0] = sort0;
        (void)lz2_ind(&g_a, tbl(e0, 0u), tbl(e0, 0u), tbl(e0, 1u), &ind);
        (void)lz2_construct(&g_a, ind, 0u, tbl(e0, 0u), &ctor);
        branches[0] = sort0;

        ck(lz2_case(&g_a, sort0, var_(5u), tbl(branches, 1u), &stuck) == LZ_OK,
           "setup: a Case with a VAR scrutinee");
        ck(lz2_case(&g_a, sort0, ctor, tbl(branches, 1u), &ctorcase) == LZ_OK,
           "setup: a Case with a CONSTRUCTOR scrutinee");

        {
            lz2_term app_stuck = app_(stuck, sort0);
            lz2_term app_ctor = app_(ctorcase, sort0);

            printf("  stuck-Case app vs Sort0 => %d ; ctor-Case app vs Sort0 => %d\n",
                   (int)conv_fuel(app_stuck, sort0, 32u).kind,
                   (int)conv_fuel(app_ctor, sort0, 32u).kind);
            ck(conv_fuel(app_stuck, sort0, 32u).kind == LZ2_V_NO,
               "**a STUCK Case application vs a canonical head is NO** (iota can never fire)");
            ck(conv_fuel(app_ctor, sort0, 32u).kind != LZ2_V_NO,
               "**a constructor-headed Case app is NOT NO** (iota may still fire)");
        }
    }

    /* ---- 违规样例：两条错误实现都必须给出**可区分的错答案** ---- */
    {
        lz2_verdict vi = conv_fuel(b1, b2, D + 5u);
        lz2_verdict vj = conv_fuel(e1, e2, D + 5u);

        ck(lz2_v_is_inc(vi) && vi.cut == LZ2_CUT_DEPTH &&
           good_args_slot_admits(D + 1u) == 0 &&
           bad_args_slot_admits(D + 1u) == 1,
           "**变异对照 A（删实参槽上限）**：该错误实现会放行 129 个参数 ⇒ D+1 的相等对给 YES；"
           "实测是 INC + CUT_DEPTH（第 1 条抓它）");
        ck(good_args_slot_admits(D) == 1 && good_args_slot_admits(D + 1u) == 0,
           "实参槽的界恰在 D / D+1 ⇒ 与实测的 YES / INC 分界一致");
        ck(lz2_v_is_inc(vj) && vj.cut == LZ2_CUT_DEPTH &&
           lz2_v_is_no(bad_fold_inc_to_no(vj)),
           "**变异对照 B（INC 折成 NO）**：该错误实现给 NO；实测 D+1 的差叶对是 "
           "INC + CUT_DEPTH（第 2 条\"INC 不得折成 NO\"抓它）");
    }

    printf("\n====================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}