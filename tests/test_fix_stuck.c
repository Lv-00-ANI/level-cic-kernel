/* test_fix_stuck.c - `Fix` has NO reduction rule: pin the gap
 *
 * ## Why this test exists
 *
 * `` grep over whnf.c: zero occurrences of `LZ2_T_FIX`. The reducer has a
 * zeta rule (`LetIn`) and an iota rule (`Case`) but NO rule for `Fix`.
 *
 * `` confirmed with a real term:
 *
 *     lz2_fix(...)            = OK, fx = Fix node
 *     App(fx, O)              = App node
 *     whnf(App(fx, O))        = **the same App** (stuck)
 *
 * => a recursive function written with `Fix` type-checks and then never
 *    computes. The kernel can state `plus 2 3 = 5` but cannot check it BY
 *    COMPUTATION.
 *
 * ## What this test pins
 *
 * It pins the CURRENT behaviour (stuck), so that the day a guarded unfolding
 * rule lands, this file FAILS and forces the author to flip the assertion.
 *
 *  DO NOT DELETE this test when that happens. Change it:
 *
 *       ck(w != app, "...")        ->     ck(w == <expected reduct>, "...")
 *
 * A "Fix reduces" implementation that does NOT flip this assertion is a
 * implementation nobody verified.
 *
 * ## Why the rule is not a one-liner
 *
 * A correct CIC `Fix` step is a **guarded** unfolding: `fix f = F[f := fix f]`
 * may only fire when the recursive argument is constructor-headed, because the
 * guard (structural decrease) is what keeps the calculus strongly normalising.
 * Unfolding eagerly turns the kernel into a general recursor and destroys SN.
 */
#include "term.h"
#include "whnf.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 21];
static lz2_delta g_dl;
static uint32_t g_dbuf[64];
static lz2_env g_env;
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

static lz2_term vvar(uint32_t i)
{
    lz2_term t = 0;
    (void)lz2_var(&g_a, i, &t);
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

/* ============================================================================
 *  违规样例（变异对照）：把 `struct_eq` 的 0 一律当成"不同"
 * ============================================================================
 *
 *  R199 的夹具是"两个**结构相同但超宽**的 `Ind`"：`Fix` 的 A 是 #1，实参构造子
 *  的归纳是 #2。`lz2_struct_eq` 对它们返回 **0**，而这个 0 有**两种**含义
 *  （`term.h:806`）："确实不同" 或 "没比完"。只有当两侧都可证足够小
 *  （`lz2_struct_size_bounded` 都在 `LZ2_WHNF_EQ_NODES` 之内）时 0 才可信。
 *
 *  正确规则：0 且**无法**证明两侧很小 ⇒ **INC**（R199 的现有断言：不得 YES）。
 *  错误实现：0 一律当"不同" ⇒ 不展开 ⇒ 卡在 `App` ⇒ `whnf` 返回 **YES**。
 *
 *  ↯ 反向变异实测：把 `src/whnf.c` 里 `if (undecided != 0) { … }` 那段
 *    INC 出口改成 `undecided = 0;` ⇒ 本判据非 0 退出（R199 变红）。
 */
static int bad_guard_by_struct_eq(const lz2_arena *a, lz2_term cind, lz2_term fix_a)
{
    if (cind == fix_a) return 1;            /* 同一句柄：相同（这一半是对的） */
    return lz2_struct_eq(a, cind, fix_a);   /* ← 错误：0 不再追问"是不是没比完" */
}

int main(void)
{
    lz2_term none[1], ct[2], refs[5];
    lz2_term nat = 0, spi = 0, o = 0, fx = 0, app = 0, w = 0;
    lz2_table emp;
    lz2_fuel fo;
    lz2_verdict v;

    printf("Fix \u5f52\u7ea6\u7f3a\u53e3\uff08\u9489\u4f4f\uff09\n");
    printf("=========================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u);
    lz2_delta_init(&g_dl, g_dbuf, 64u);
    g_env.get_type = NULL;
    g_env.get_body = NULL;
    g_env.is_transparent = NULL;
    g_env.get_height = NULL;
    g_env.get_level_arity = NULL;
    g_env.get_recursor = NULL;
    g_env.get_recursor_rule = NULL;
    g_env.is_well_founded = NULL;
    g_env.ctx = NULL;
    none[0] = LZ2_TERM_NONE;
    emp = tbl(none, 0u);

    ck(lz2_ind_begin(&g_a, &nat) == LZ_OK, "A: begin Nat");
    (void)lz2_pi(&g_a, nat, nat, 0u, &spi);
    ct[0] = nat;
    ct[1] = spi;
    ck(lz2_ind_set_tables(&g_a, nat, emp, emp, tbl(ct, 2u)) == LZ_OK,
       "A: Nat := O | S Nat");
    ck(lz2_construct(&g_a, nat, 0u, emp, &o) == LZ_OK, "A: O");

    refs[0] = nat;
    refs[1] = srt(0u);
    refs[2] = srt(0u);
    refs[3] = lam(nat, nat);
    refs[4] = lam(nat, lam(nat, vvar(1u)));   /* λx.λf. x ⇒ 返回**参数** */
    ck(lz2_fix(&g_a, tbl(refs, 5u), &fx) == LZ_OK, "B: \u5efa Fix\uff085 \u4e2a\u5b57\u6bb5\uff09");
    ck(fx != 0 && lz2_get(&g_a, fx)->tag == (uint8_t)LZ2_T_FIX,
       "B: \u5b83\u786e\u5b9e\u662f Fix \u8282\u70b9");

    ck(lz2_app(&g_a, fx, o, &app) == LZ_OK, "C: App(Fix, O)");

    fo = lz2_fuel_default();
    v = lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), app, &w, &fo);
    ck(lz2_v_is_yes(v), "C: whnf \u4e0d\u62a5\u9519\uff08\u5361\u4f4f\u662f\u5408\u6cd5 whnf\uff0c\u4e0d\u662f\u9519\u8bef\uff09");

    /*  \u672c\u6761\u9489\u7684\u662f**\u5f53\u524d\u884c\u4e3a**\u3002\u5b9e\u73b0\u5b88\u536b\u5f0f\u5c55\u5f00\u540e\u5b83**\u5fc5\u987b\u7ffb\u7ea2**\u3002 */
    /*  **R165 已实现**：守卫式展开。本条已按 R164 写下的约定**翻转**。
     * `F = λf. λx. x` ⇒ `App(Fix, O)` 展开为 `F @ Fix @ O` ⇒ β ⇒ **`O`**。 */
    ck(lz2_v_is_yes(v) && w != app,
       "C: **Fix 已展开**（不再原样返回）—— 修前卡在 App");
    ck(lz2_v_is_yes(v) && w != 0 && lz2_struct_eq(&g_a, w, o),
       "C: **展开结果是 O**（F @ Fix @ O ⇒ β ⇒ O）");

    /* ----  反向判据一：实参**不是**构造子头 ⇒ 必须卡住 ----
     *
     * 守卫的全部意义就在这里。若 `Fix` 对**任意**实参都展开，
     * 就不再是结构递减的归约 ⇒ 强规范化被破坏。
     * 用 `Var 0`（自由变量，不是构造子）作为实参。 */
    {
        lz2_term fx2 = 0, app2 = 0, w2 = 0;
        lz2_fuel f2;
        lz2_verdict v2;

        ck(lz2_fix(&g_a, tbl(refs, 5u), &fx2) == LZ_OK, "D: 建第二个 Fix");
        ck(lz2_app(&g_a, fx2, vvar(0u), &app2) == LZ_OK, "D: App(Fix, Var0)");
        f2 = lz2_fuel_default();
        v2 = lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), app2, &w2, &f2);
        ck(lz2_v_is_yes(v2) && w2 == app2,
           "D: **实参不是构造子 ⇒ Fix 不展开（原样卡住）**");
    }

    /* ----  反向判据二：守卫**不良**的 Fix 必须被 fuel 兜住，不得挂死 ----
     *
     * `F = λf. λx. f x` ⇒ `Fix @ O` 展开为 `f x` ⇒ `Fix @ O` ⇒ 无限。
     * 这个 Fix **不是**结构递减的（`x` 不变）。
     * ⇒ 应当返回 `INC`（fuel 耗尽）而**不是**挂死或崩溃。
     *  真正的修法是 `infer` 拒绝这个 Fix（守卫检查）；本条只验证
     *   `whnf` 在它漏过时**不会挂死**。 */
    {
        lz2_term refs2[5];
        lz2_term fx3 = 0, app3 = 0, w3 = 0;
        lz2_fuel f3;
        lz2_verdict v3;

        refs2[0] = nat;
        refs2[1] = srt(0u);
        refs2[2] = srt(0u);
        refs2[3] = lam(nat, nat);
        { lz2_term fx_ = 0; (void)lz2_app(&g_a, vvar(0u), vvar(1u), &fx_);
          refs2[4] = lam(nat, lam(nat, fx_)); }   /* λx.λf. f x */
        ck(lz2_fix(&g_a, tbl(refs2, 5u), &fx3) == LZ_OK, "E: 建守卫不良的 Fix");
        ck(lz2_app(&g_a, fx3, o, &app3) == LZ_OK, "E: App(Fix_bad, O)");
        f3 = lz2_fuel_default();
        f3.red = 8u;                                /* 小预算，保证快 */
        v3 = lz2_whnf_typing(&g_a, &g_env, &g_dl, f3, app3, &w3, &f3);
        ck(!lz2_v_is_yes(v3),
           "E: **守卫不良的 Fix 不得假成功**（fuel 耗尽 ⇒ INC）");
    }

    /* ----  **索引判别**判据----
     *
     * 审核明确要求：必须有一条判据能区分 binder 顺序，
     * 否则两种顺序都可能通过。
     *
     * 规范（term.h:603 / infer.c:3905 / CIC-A5:339）：
     *     F : forall x. (forall y. R y x -> P y) -> P x
     *     ⇒ `Var 1` = x（参数），`Var 0` = f（递归假设）
     *
     * 取 `F = λx. λf. f`（即 `Var 0`）⇒ 展开 `F @ v @ Fix` ⇒ β ⇒ **`Fix` 本身**。
     * 若顺序反了，这里会得到 `v`（`O`）。
     *
     * 这是判据集里**唯一**能拓扑的那一条。 */
    {
        lz2_term refs3[5];
        lz2_term fx4 = 0, app4 = 0, w4 = 0;
        lz2_fuel f4;
        lz2_verdict v4;

        refs3[0] = nat;
        refs3[1] = srt(0u);
        refs3[2] = srt(0u);
        refs3[3] = lam(nat, nat);
        refs3[4] = lam(nat, lam(nat, vvar(0u)));   /* λx.λf. f */
        ck(lz2_fix(&g_a, tbl(refs3, 5u), &fx4) == LZ_OK, "F: 建第四个 Fix");
        ck(lz2_app(&g_a, fx4, o, &app4) == LZ_OK, "F: App(Fix, O)");
        f4 = lz2_fuel_default();
        v4 = lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), app4, &w4, &f4);
        ck(lz2_v_is_yes(v4) && w4 != 0 && lz2_struct_eq(&g_a, w4, fx4),
           "F: **F=λx.λf.f ⇒ 展开结果是 Fix 本身**"
           "（binder 顺序反了会得到 O）");
    }


    /* ----  a 0 from struct_eq means "different" OR
     * "ran out of budget". When the two inductives are structurally EQUAL but too
     * big to compare, the Fix guard must NOT conclude "different" -- that made
     * whnf report YES on a term that still contained a reducible `Fix @ ctor`. ---- */
    {
        lz2_table q1, q2, qct, qemp;
        lz2_term i1 = 0, i2 = 0, qfx = 0, qcn = 0, qw2 = 0;
        lz2_verdict vq;
        lz2_table qrefs;
        uint32_t kk;

        qemp.mark = (size_t)-1;
        qemp.head = 0u;
        (void)lz2_table_new(&g_a, &qemp);

        q1.mark = (size_t)-1;
        q1.head = 0u;
        (void)lz2_table_new(&g_a, &q1);
        q2.mark = (size_t)-1;
        q2.head = 0u;
        (void)lz2_table_new(&g_a, &q2);
        for (kk = 0u; kk < 2100u; kk += 1u) {
            (void)lz2_fill(&g_a, &q1, (uint32_t)vvar(0u));
            (void)lz2_fill(&g_a, &q2, (uint32_t)vvar(0u));
        }
        qct.mark = (size_t)-1;
        qct.head = 0u;
        (void)lz2_table_new(&g_a, &qct);
        (void)lz2_fill(&g_a, &qct, (uint32_t)srt(0u));

        ck(lz2_ind(&g_a, q1, qemp, qct, &i1) == LZ_OK, "R199: wide Ind #1");
        ck(lz2_ind(&g_a, q2, qemp, qct, &i2) == LZ_OK, "R199: wide Ind #2");
        ck(i1 != i2, "R199: distinct handles");

        qrefs.mark = (size_t)-1;
        qrefs.head = 0u;
        (void)lz2_table_new(&g_a, &qrefs);
        (void)lz2_fill(&g_a, &qrefs, (uint32_t)i1);
        (void)lz2_fill(&g_a, &qrefs, (uint32_t)srt(0u));
        (void)lz2_fill(&g_a, &qrefs, (uint32_t)srt(0u));
        (void)lz2_fill(&g_a, &qrefs, (uint32_t)lam(i1, i1));
        (void)lz2_fill(&g_a, &qrefs, (uint32_t)lam(i1, lam(i1, vvar(1u))));
        ck(lz2_fix(&g_a, qrefs, &qfx) == LZ_OK, "R199: Fix with the wide Ind");

        ck(lz2_construct(&g_a, i2, 0u, qct, &qcn) == LZ_OK,
           "R199: zero-ary ctor of the EQUAL-but-big Ind");

        qw2 = 0;
        {
            lz2_term qapp = 0;
            lz2_fuel qfo = lz2_fuel_default();

            ck(lz2_app(&g_a, qfx, qcn, &qapp) == LZ_OK, "R199: App(Fix, ctor)");
            vq = lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), qapp,
                                 &qw2, &qfo);
        }
        ck(lz2_v_is_yes(vq) == 0,
           "R199: **an undecidable inductive comparison gives INC, not YES**");

        /* ==== 违规样例（变异对照）：错误实现必须给出**已知的错误答案** ==== */
        {
            lz2_term cind = LZ2_TERM_NONE;
            uint32_t sz_a = 0u;
            uint32_t sz_b = 0u;
            int bounded_a, bounded_b, bad;

            ck(lz2_try_construct_ind(&g_a, qcn, &cind) == LZ_OK,
               "R199 对照 setup: 取出该构造子的归纳句柄");
            ck(lz2_struct_eq(&g_a, cind, i1) == 0,
               "R199 对照: 两个 Ind 的 struct_eq 给 0（**不**证明相同）");
            bounded_a = lz2_struct_size_bounded(&g_a, cind, LZ2_WHNF_EQ_NODES,
                                                &sz_a);
            bounded_b = lz2_struct_size_bounded(&g_a, i1, LZ2_WHNF_EQ_NODES,
                                                &sz_b);
            ck(bounded_a == 0 || bounded_b == 0,
               "R199 对照: 至少一侧**不可证**足够小 ⇒ 那个 0 不可信 ⇒ 正确结论是 INC");

            bad = bad_guard_by_struct_eq(&g_a, cind, i1);
            ck(bad == 0,
               "**M1 违规样例：把 0 一律当成「不同」 ⇒ 守卫答「不展开」"
               "（正确：判不了 ⇒ INC，不得当作一种结论）**");
            ck(bad != 1,
               "**M1：该错误答案与「展开」不同；它让 whnf 卡住并报 YES，"
               "而 R199 要求非 YES ⇒ 判据 R199 会红**");
        }
    }

    printf("\n=========================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
