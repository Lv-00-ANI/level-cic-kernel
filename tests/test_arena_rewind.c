/* test_arena_rewind.c - R566: a FAILED inductive declaration must not leak arena nodes.
 *
 * Why this test exists (audit #468, closed in R565): every failed `lz2_declare_inductive` used to leave
 * +4 nterms / +1 ntbl behind. The reason was not a forgotten cleanup: the arena has no rollback primitive
 * (`lz2_table_discard` rolls back only the table region, and the existing node-rollback function deliberately
 * refuses FILLED nodes -- and the backfilled `Ind` is filled). R565 added `lz2_arena_rewind` and a thin wrapper
 * that checkpoints the two counters and rewinds them on failure.
 *
 * The test asserts the counters are unchanged after a refusal, that the arena invariant still holds, and that a
 * subsequent legitimate declaration still succeeds -- because a rollback that corrupts the arena would be worse
 * than the leak it fixes.
 */
#include "sig.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(8000u)];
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

int main(void)
{
    lz2_term s0 = 0, t = 0, ind = 0, o = 0;

    printf("LevelZero kernel v2 - a refused declaration must leave the arena untouched\n");
    printf("=====================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_buf, sizeof g_buf, 8000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_pi(&g_a, s0, s0, 0u, &t);        /* ill-shaped ctor entry: Pi(S0,S0) */
    (void)lz2_const(&g_a, 7u, &o);

    {
        lz2_table tp, ti, tc;
        lz2_term tn0, tn1;
        uint32_t tb0, tb1;
        lz2_err e;

        ck(lz2_table_new(&g_a, &tp) == LZ_OK, "refused case: params");
        ck(lz2_table_new(&g_a, &ti) == LZ_OK, "refused case: indices");
        ck(lz2_table_new(&g_a, &tc) == LZ_OK, "refused case: ctors");
        ck(lz2_fill(&g_a, &tc, (uint32_t)t) == LZ_OK, "refused case: one ctor");
        ck(lz2_ind(&g_a, tp, ti, tc, &ind) == LZ_OK, "refused case: lz2_ind builds it");

        tn0 = g_a.nterms;
        tb0 = g_a.ntbl;
        e = lz2_declare_inductive_c(&g_a, ind, 7u, &o);
        tn1 = g_a.nterms;
        tb1 = g_a.ntbl;

        ck(e != LZ_OK, "**the declaration is refused**");
        ck(tn0 == tn1, "**nterms is unchanged (no leaked nodes)**");
        ck(tb0 == tb1, "**ntbl is unchanged (no leaked table entries)**");
    }

    ck(lz2_arena_invariant(&g_a) == LZ_OK, "the arena invariant still holds after a rewind");

    {
        lz2_term s1 = 0, c2 = 0, ind2 = 0, o2 = 0;
        lz2_table p2, i2, k2;
        lz2_err e3;

        (void)lz2_sort(&g_a, 0u, &s1);
        (void)lz2_const(&g_a, 9u, &c2);
        (void)lz2_table_new(&g_a, &p2);
        (void)lz2_table_new(&g_a, &i2);
        (void)lz2_table_new(&g_a, &k2);
        (void)lz2_fill(&g_a, &k2, (uint32_t)s1);
        (void)lz2_fill(&g_a, &k2, (uint32_t)c2);
        (void)lz2_ind(&g_a, p2, i2, k2, &ind2);
        e3 = lz2_declare_inductive_c(&g_a, ind2, 9u, &o2);
        ck(e3 == LZ_OK, "a NAT-style declaration still succeeds after the rewind");
    }

    printf("\n=====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return (g_fail == 0) ? 0 : 1;
}