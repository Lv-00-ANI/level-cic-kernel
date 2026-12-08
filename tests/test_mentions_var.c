/* test_mentions_var.c - R495: the fast path must agree with a binder-aware reference walk.
 *
 * Why this test exists (audit #490): `lz2_mentions_var` has an O(1) fast path driven by the cached
 * `free_min` field (R482). A WRONG `free_min` makes the fast path answer 0 where the truth is 1, which makes
 * `inf_app` skip a substitution that must happen -- a SILENT type error. The suite was 96/96 green while the
 * sign of `fm_under_binder` was inverted.
 *
 * So: differential test. Reference = a plain recursive walk with no cache; subject = the real function.
 * Deterministic corpus (xorshift seed), depth-bounded, plus the audit's three counterexamples.
 */
#include "subst.h"
#include "term.h"

#include <stdio.h>

#define TERMS 400u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(200000u)];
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

/* ---------- reference: full walk, binder-aware, no cache ---------- */
static int ref_mentions(lz2_term t, uint32_t k, uint32_t depth)
{
    const struct lz2_tnode *n = lz2_get(&g_a, t);

    if (n == NULL) {
        return 1;                       /* unreadable -> assume it mentions (conservative) */
    }
    switch (n->tag) {
    case LZ2_T_VAR:
        return ((uint32_t)n->a == k + depth) ? 1 : 0;
    case LZ2_T_SORT:
    case LZ2_T_CONST:
        return 0;
    case LZ2_T_LAM:
    case LZ2_T_PI:
        if (ref_mentions((lz2_term)n->a, k, depth) != 0) {
            return 1;
        }
        return ref_mentions((lz2_term)n->b, k, depth + 1u);
    case LZ2_T_APP:
        return (ref_mentions((lz2_term)n->a, k, depth) != 0) ||
               (ref_mentions((lz2_term)n->b, k, depth) != 0);
    default:
        return 1;                       /* table shapes: conservative, and the fast path also says 1 */
    }
}

/* ---------- deterministic term generator ---------- */
static uint32_t g_rng = 0x1234567u;

static uint32_t rnd(uint32_t n)
{
    g_rng ^= g_rng << 13;
    g_rng ^= g_rng >> 17;
    g_rng ^= g_rng << 5;
    return (n == 0u) ? 0u : (g_rng % n);
}

static lz2_term gen(uint32_t depth)
{
    uint32_t pick = rnd((depth >= 4u) ? 3u : 6u);
    lz2_term t = LZ2_TERM_NONE;
    lz2_term x = LZ2_TERM_NONE;
    lz2_term y = LZ2_TERM_NONE;

    switch (pick) {
    case 0u:
        (void)lz2_var(&g_a, rnd(4u), &t);
        return t;
    case 1u:
        (void)lz2_sort(&g_a, rnd(3u), &t);
        return t;
    case 2u:
        (void)lz2_const(&g_a, rnd(4u), &t);
        return t;
    case 3u:
        x = gen(depth + 1u);
        y = gen(depth + 1u);
        (void)lz2_app(&g_a, x, y, &t);
        return t;
    case 4u:
        x = gen(depth + 1u);
        y = gen(depth + 1u);
        (void)lz2_pi(&g_a, x, y, 0u, &t);
        return t;
    default:
        x = gen(depth + 1u);
        y = gen(depth + 1u);
        (void)lz2_lam(&g_a, x, y, 0u, &t);
        return t;
    }
}

int main(void)
{
    static const uint32_t KS[5] = { 0u, 1u, 2u, 3u, 0xFFFFu };
    uint32_t i;
    uint32_t j;
    uint32_t mismatches = 0;

    printf("LevelZero kernel v2 - the mentions_var fast path vs a reference walk\n");
    printf("==================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 200000u) == LZ_OK, "setup: arena");

    /* the audit's counterexamples, first and explicitly */
    {
        lz2_term s0 = LZ2_TERM_NONE, v1 = LZ2_TERM_NONE;
        lz2_term pi1 = LZ2_TERM_NONE, lam1 = LZ2_TERM_NONE, pi2 = LZ2_TERM_NONE;

        (void)lz2_sort(&g_a, 0u, &s0);
        (void)lz2_var(&g_a, 1u, &v1);
        (void)lz2_pi(&g_a, s0, v1, 0u, &pi1);
        (void)lz2_lam(&g_a, s0, v1, 0u, &lam1);
        (void)lz2_pi(&g_a, s0, pi1, 0u, &pi2);

        ck(lz2_mentions_var(&g_a, pi1, 0u) == 1u,
           "audit counterexample: Pi(S0,Var1) mentions root var 0 (fast path must say 1)");
        ck(lz2_mentions_var(&g_a, lam1, 0u) == 1u,
           "audit counterexample: Lam(S0,Var1) mentions root var 0");
        ck(lz2_mentions_var(&g_a, pi2, 0u) == 0u,
           "nested: Pi(S0,Pi(S0,Var1)) does NOT mention root var 0");
    }

    /* differential over a deterministic corpus */
    for (i = 0u; i < TERMS; i += 1u) {
        lz2_term t = gen(0u);

        for (j = 0u; j < 5u; j += 1u) {
            int fast = lz2_mentions_var(&g_a, t, KS[j]);
            int ref = ref_mentions(t, KS[j], 0u);

            if (fast != ref) {
                mismatches += 1u;
                if (mismatches <= 3u) {
                    printf("  mismatch term#%u k=%u : fast=%d ref=%d\n",
                           (unsigned)i, (unsigned)KS[j], fast, ref);
                }
            }
        }
    }
    ck(mismatches == 0u, "the fast path agrees with the reference walk on the whole corpus");

    printf("\n==================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return (g_fail == 0) ? 0 : 1;
}