/* test_cic_auto_fix.c - the AUTO Fix (R = wf = 0) must be liftable and keep its sentinel (R305)
 *
 * `refs` legally stores 0 for R and wf: the AUTO form. Before R305 `rw_fix` rejected any 0 field,
 * so a Fix containing a free Var could not be lifted at all -- and before R302 the closed-term scan
 * hid that by claiming the term was closed (so it was never lifted either, silently unshifted).
 *
 * The criterion: the lift succeeds, the two zeros SURVIVE as zeros, and the free Var in F moves.
 */
#include "subst.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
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

int main(void)
{
    lz2_term v[5], fx = 0, lifted = 0, s0;

    printf("LevelZero kernel v2 - the AUTO Fix survives a lift\n");
    printf("================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    s0 = srt(0u);

    /* A = S0, R = 0 (AUTO), wf = 0 (AUTO), P = S0, F = Var 0 (free, so lift must act) */
    v[0] = s0;
    v[1] = LZ2_TERM_NONE;
    v[2] = LZ2_TERM_NONE;
    v[3] = s0;
    v[4] = var_(0u);
    ck(lz2_fix(&g_a, tbl(v, 5u), &fx) == LZ_OK, "the AUTO Fix is built");

    ck(lz2_lift(&g_a, fx, 1u, &lifted) == LZ_OK,
       "**lift accepts it** (before R305 this was a named BAD_REF)");
    ck(lifted != LZ2_TERM_NONE, "and produced a term");

    {
        lz2_table r2;
        lz2_term k5[5];
        uint32_t i;
        int ok = 1;

        ck(lz2_try_fix_refs(&g_a, lifted, &r2) == LZ_OK, "the lifted term is still a Fix");
        for (i = 0u; i < 5u; i += 1u) {
            if (lz2_table_get(&g_a, r2, i, &k5[i]) != LZ_OK) ok = 0;
        }
        ck(ok, "its fields can be read back");
        ck(k5[1] == LZ2_TERM_NONE && k5[2] == LZ2_TERM_NONE,
           "**the AUTO sentinel survives** (R and wf are still 0)");
        ck(k5[4] != v[4], "**the free Var in F was shifted** (a different node)");
        /* lift only shifts FREE vars, so the closed leaves A and P are unchanged -- and
         * "unchanged" here means the SAME handle, because a closed subtree is not rebuilt. */
        ck(k5[0] == v[0] && k5[3] == v[3],
           "the closed fields A and P keep their handles (only the free Var moved)");
    }

    printf("\n================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}