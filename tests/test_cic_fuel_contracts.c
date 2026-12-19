/* test_cic_fuel_contracts.c - two judgment contracts that must not be "optimised" away *
 * ## Contract 1: the structural shortcut is part of the RULE, not an optimisation
 *
 * `conv_core_fuel` calls `lz2_struct_eq(tw, uw)` after normalising. Audit #25 measured why it
 * cannot be replaced by a recursive comparison: a structurally identical, handle-distinct pair is
 * YES at **fuel = 1**, while the recursive path needs fuel >= depth (100-deep pair: first YES at
 * fuel 101). The shortcut therefore SAVES FUEL, and removing it changes verdicts at low fuel.
 *
 * ## Contract 2: fuel charges WORK *
 * A Fix unfolding re-applies the whole argument vector, so `whnf` charges `num_args` steps. With
 * K = 40 arguments the first YES is at fuel 41, whereas the pre-R283 `steps += 1` reached YES at
 * fuel 3. That is an observable change -- conservative (no false YES), but it must be pinned so a
 * later "fuel accounting optimisation" cannot silently move it again.
 *
 * ## 违规样例（本文件末尾的两个 `bad_*` 对照）
 *
 *   ↯ 反向变异实测：`src/whnf.c` 的 `steps += (num_args > 0u) ? num_args : 1u;`
 *     改回 `steps += 1u;` ⇒ 阈值从 K+2 掉到 3 ⇒ 契约 2 的断言红。
 *   ↯ 另一个模型：去掉 `conv_core_fuel` 顶层的 `struct_eq` 捷径（把规则当优化）
 *     ⇒ 100 层结构相同对在 fuel = 1 不再是 YES ⇒ 契约 1 的断言红。
 */
#include "conv.h"
#include "term.h"
#include "whnf.h"

#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[1u << 22];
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
static lz2_term var_(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }
static lz2_term pi_(lz2_term d, lz2_term b) { lz2_term t = 0; (void)lz2_pi(&g_a, d, b, 0u, &t); return t; }
static lz2_term lam_(lz2_term d, lz2_term b) { lz2_term t = 0; (void)lz2_lam(&g_a, d, b, 0u, &t); return t; }
static lz2_term app_(lz2_term f, lz2_term x) { lz2_term t = 0; (void)lz2_app(&g_a, f, x, &t); return t; }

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

static lz2_verdict conv_fuel(lz2_term t, lz2_term u, uint32_t red)
{
    lz2_fuel f;
    lz2_conv_hooks h;
    lz2_delta d;

    memset(&d, 0, sizeof d);
    memset(&h, 0, sizeof h);
    memset(&f, 0, sizeof f);
    f.red = red;
    f.depth = LZ2_MAX_STRUCT_DEPTH;
    f.depth_cap = 0u;
    h.fuel = &f;
    return lz2_conv(&g_a, NULL, &d, &h, t, u);
}

static lz2_verdict whnf_fuel(lz2_term t, uint32_t red, lz2_term *out)
{
    lz2_fuel f;
    lz2_delta d;

    memset(&d, 0, sizeof d);
    memset(&f, 0, sizeof f);
    f.red = red;
    f.depth = LZ2_MAX_STRUCT_DEPTH;
    f.depth_cap = 0u;
    return lz2_whnf_conv(&g_a, NULL, &d, f, t, out, &f);
}

/* a chain of `d` binders whose leaf is `leaf` (each binder's domain is Sort 0) */
static lz2_term chain(uint32_t d, lz2_term leaf)
{
    lz2_term t = leaf;
    uint32_t i;

    for (i = 0u; i < d; i += 1u) t = pi_(srt(0u), t);
    return t;
}

/* ------------------------------------------------------------------ */
/* 违规样例：两条"把规则当成优化"的错误实现（只被末尾的对照用到）       */
/* ------------------------------------------------------------------ */

/*  错误 A：没有"结构相同 ⇒ YES"这条捷径 ⇒ 递归比较需要 `fuel >= 深度`
 *  （100 层对子在 fuel = 1 就给不出 YES）。返回 1 = 这一步能判。
 *  正确形态：`.lean` 的同一条规则 —— 顶层 `struct_eq` 命中即 YES，**不花燃料**。 */
static int bad_shortcut_needs_fuel(uint32_t depth, uint32_t fuel)
{
    return fuel >= depth;
}

/*  错误 B（R283 之前）：每次展开只记 1 步，而不是把整个实参向量计费。
 *  `first_yes_at` 是阈值的形状：`cost + 2`（2 = 两侧各一次 whnf 的固定开销），
 *  它由实测的 `first_yes == K + 2` 反推，不是手写的常数。 */
static uint32_t good_unfold_cost(uint32_t num_args) { return num_args; }
static uint32_t bad_unfold_cost(uint32_t num_args) { (void)num_args; return 1u; }
static uint32_t first_yes_at(uint32_t cost) { return cost + 2u; }

int main(void)
{
    const uint32_t D = 100u;
    lz2_term t1, t2, t3, s0;
    uint32_t first_yes_measured = 0u;

    printf("judgment contracts (the shortcut is a rule; fuel charges work)\n");
    printf("==================================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 200000u) == LZ_OK, "setup: arena");
    s0 = srt(0u);

    /* ---- contract 1 ---- */
    t1 = chain(D, s0);                 /* built twice: structurally equal, DIFFERENT handles */
    t2 = chain(D, s0);
    t3 = chain(D, var_(0u));           /* a differing leaf */

    ck(t1 != t2, "1: the two chains have different handles");
    ck(lz2_v_is_yes(conv_fuel(t1, t2, 1u)),
       "1: **a structurally identical deep pair is YES at fuel = 1** (the shortcut saves fuel)");
    ck(lz2_v_is_yes(conv_fuel(t1, t1, 1u)), "1: identity is YES at fuel = 1");
    printf("  conv(equal 100-deep pair): fuel=1 -> %s\n",
           lz2_v_is_yes(conv_fuel(t1, t2, 1u)) ? "YES" : "not YES");

    ck(!lz2_v_is_yes(conv_fuel(t1, t3, 1u)),
       "1: **a differing leaf is NOT YES at fuel = 1** (so the shortcut is not 'always yes')");
    /* the leaf really differs (S0 vs Var0), so with enough fuel conv must conclude NOT equal --
     * the pair is not "equal but slow", it is "different". Pinning NO here also catches the
     * failure mode where a shortcut concludes YES for terms that merely LOOK alike at the head. */
    ck(conv_fuel(t1, t3, D + 5u).kind == LZ2_V_NO,
       "1: **the differing leaf is NO once fuel suffices** (the shortcut did not mask a difference)");

    /* ---- contract 2 ---- */
    {
        const uint32_t K = 40u;
        lz2_term dd, F, FX, FA, ctor, ind;
        lz2_term v5[5], e0[1], cc[1];
        lz2_term o = 0;
        lz2_verdict v;
        uint32_t i, first_yes = 0u;

        dd = pi_(srt(0u), srt(0u));
        e0[0] = dd;
        (void)lz2_ind(&g_a, tbl(e0, 0u), tbl(e0, 0u), tbl(e0, 1u), &ind);
        cc[0] = srt(0u);
        (void)lz2_construct(&g_a, ind, 0u, tbl(cc, 0u), &ctor);
        F = lam_(srt(0u), lam_(srt(0u), var_(1u)));
        v5[0] = ind; v5[1] = srt(0u); v5[2] = srt(0u); v5[3] = srt(0u); v5[4] = F;
        (void)lz2_fix(&g_a, tbl(v5, 5u), &FX);
        FA = app_(FX, ctor);
        for (i = 1u; i < K; i += 1u) FA = app_(FA, srt(0u));

        for (i = 1u; i <= K + 5u; i += 1u) {
            if (lz2_v_is_yes(whnf_fuel(FA, i, &o))) { first_yes = i; break; }
        }
        first_yes_measured = first_yes;
        /* The construction appends K-1 dummy args to `Fix @ ctor`, i.e. K application NODES.
         * R283 charges `num_args` per unfolding, so the threshold is K + 2 here (audit #25 measured
         * K + 1 on its own arity -- the exact constant depends on the fixture, the PROPERTY is that
         * fuel is charged per argument and not per unfolding, which would give 3). */
        printf("  whnf(Fix@ctor, K=%u app nodes): first YES at fuel = %u (pre-R283: 3)\n",
               (unsigned)K, (unsigned)first_yes);
        ck(first_yes == K + 2u,
           "2: **the first YES is at fuel = K+2** (fuel charges the argument vector as WORK)");
        v = whnf_fuel(FA, K + 1u, &o);
        ck(!lz2_v_is_yes(v), "2: and one below the threshold it is not YES");
        ck(v.kind == LZ2_V_INC, "2: the verdict below the threshold is INCONCLUSIVE, not a false NO");
    }

    /* ---- 违规样例：两条"把规则当成优化"的错误实现必须给出可区分的错答案 ---- */
    {
        const uint32_t K2 = 40u;

        /*  契约 1：删掉结构捷径之后，100 层结构相同对在 fuel = 1 给不出 YES。
         *  实测它**是** YES ⇒ 该错误实现与实测相反。 */
        ck(bad_shortcut_needs_fuel(D, 1u) == 0 &&
           lz2_v_is_yes(conv_fuel(t1, t2, 1u)),
           "**变异对照（删结构捷径）**：该错误实现在 fuel = 1 给不出 YES "
           "（它要 fuel >= 深度）；实测 100 层结构相同对在 fuel = 1 是 YES（契约 1 抓它）");

        /*  契约 2：每次展开只记 1 步 ⇒ 阈值从 `K + 2` 掉到 3。 */
        ck(first_yes_at(good_unfold_cost(K2)) == first_yes_measured &&
           first_yes_at(bad_unfold_cost(K2)) == 3u &&
           first_yes_at(bad_unfold_cost(K2)) != first_yes_measured,
           "**变异对照（每次展开只记 1 步）**：该错误实现的阈值是 fuel = 3；"
           "实测 first_yes = K + 2（按实参个数计费）⇒ 契约 2 抓它");
    }

    printf("\n==================================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}