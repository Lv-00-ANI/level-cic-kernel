/* test_recursor_reject.c -- reverse controls for canonical recursor rules.
 *
 * The installation path has no "submit candidate rules" entry.  The optional
 * audit API lz2_recursor_spec_check must nevertheless reject candidates that
 * are not the canonical recursor, including a candidate whose rule RHS is
 * well typed and definitionally equal by eta-expansion: type correctness
 * alone is not the criterion.  Metadata, shape and type mutations are also
 * pinned here.
 */
#include "recursor.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define BUFSZ LZ2_ARENA_MIN(400000u)

static _Alignas(16) unsigned char g_buf[BUFSZ];
static lz2_arena g_a;
static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) g_pass += 1;
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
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

static lz2_term pi(lz2_term d, lz2_term c)
{
    lz2_term t = 0;
    (void)lz2_pi(&g_a, d, c, 0u, &t);
    return t;
}

static lz2_term lam(lz2_term d, lz2_term b)
{
    lz2_term t = 0;
    (void)lz2_lam(&g_a, d, b, 0u, &t);
    return t;
}

static lz2_term ap(lz2_term f, lz2_term a)
{
    lz2_term t = 0;
    (void)lz2_app(&g_a, f, a, &t);
    return t;
}

static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    t.owner = NULL;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u)
        (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    return t;
}

static lz2_term make_nat(void)
{
    lz2_term nat = 0, succ = 0, ct[2];

    if (lz2_ind_decl_begin(&g_a, srt(1), &nat) != LZ_OK) return 0;
    succ = pi(nat, nat);
    ct[0] = nat;
    ct[1] = succ;
    if (lz2_ind_set_tables(&g_a, nat, tbl(NULL, 0u), tbl(NULL, 0u),
                           tbl(ct, 2u)) != LZ_OK) return 0;
    return nat;
}

/* Eta-expand a rule RHS: with leading lambdas x0..x_{n-1}, replace the body
 * by (rhs x0 ... x_{n-1}).  This has the same type and is definitionally
 * equal to the original, but is not syntactically the canonical template. */
static lz2_term eta_expand(lz2_term rhs)
{
    lz2_term doms[16];
    lz2_term cur = rhs;
    lz2_term applied = rhs;
    uint32_t n = 0u, i;

    while (cur != LZ2_TERM_NONE && lz2_get(&g_a, cur) != NULL &&
           lz2_get(&g_a, cur)->tag == (uint8_t)LZ2_T_LAM) {
        lz2_term dom = LZ2_TERM_NONE, bod = LZ2_TERM_NONE;
        if (n >= 16u) return LZ2_TERM_NONE;
        if (lz2_try_binding_dom(&g_a, cur, &dom) != LZ_OK ||
            lz2_try_binding_bod(&g_a, cur, &bod) != LZ_OK)
            return LZ2_TERM_NONE;
        doms[n] = dom;
        n += 1u;
        cur = bod;
    }
    /* At depth n, binder i (outermost = 0) is Var(n-1-i). */
    for (i = 0u; i < n; i += 1u)
        applied = ap(applied, vvar(n - 1u - i));
    for (i = n; i > 0u; i -= 1u)
        applied = lam(doms[i - 1u], applied);
    return applied;
}

int main(void)
{
    lz2_term nat;
    lz2_recursor_rule canon[8];
    lz2_recursor_rule scratch[8];
    lz2_recursor_rule bad[8];
    lz2_recursor_spec sp;
    lz2_recursor_spec bad_sp;
    lz2_err e;
    uint32_t nctors = 2u;

    if (lz2_arena_init(&g_a, g_buf, BUFSZ, 60000u) != LZ_OK) return 2;
    nat = make_nat();
    if (nat == 0) return 2;

    memset(&sp, 0, sizeof sp);
    memset(canon, 0, sizeof canon);
    e = lz2_recursor_spec_build(&g_a, nat, 900u, 0u, canon, 8u, &sp);
    ck(e == LZ_OK, "setup: canonical Nat recursor");
    if (e != LZ_OK) { printf("PASS 0/1\n"); return 1; }

    memset(scratch, 0, sizeof scratch);
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &sp, canon, nctors,
                                scratch, 8u);
    ck(e == LZ_OK, "canonical spec + rules: check returns OK");

    /* ---- a well-typed, definitionally equal but noncanonical rule ---- */
    memcpy(bad, canon, sizeof bad);
    bad_sp = sp;
    bad[1].rhs = eta_expand(canon[1].rhs);
    ck(bad[1].rhs != LZ2_TERM_NONE && bad[1].rhs != canon[1].rhs,
       "setup: eta-expanded succ rule is a different term");
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &bad_sp, bad, nctors,
                                scratch, 8u);
    ck(e == LZ_E_RECURSOR_MISMATCH,
       "type-correct eta-expanded rule is rejected (typing alone is not canonical)");

    /* ---- an ill-typed fake: use the zero rule for the succ constructor ---- */
    memcpy(bad, canon, sizeof bad);
    bad_sp = sp;
    bad[1].rhs = canon[0].rhs;
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &bad_sp, bad, nctors,
                                scratch, 8u);
    ck(e == LZ_E_RECURSOR_MISMATCH, "fake rule (wrong minor index / arity) is rejected");

    /* ---- metadata mutations ---- */
    memcpy(bad, canon, sizeof bad);
    bad[1].nfields = 2u;
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &bad_sp, bad, nctors,
                                scratch, 8u);
    ck(e == LZ_E_RECURSOR_MISMATCH, "wrong nfields is rejected");

    memcpy(bad, canon, sizeof bad);
    bad[1].ctor_index = 0u;
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &bad_sp, bad, nctors,
                                scratch, 8u);
    ck(e == LZ_E_RECURSOR_MISMATCH, "wrong ctor_index is rejected");

    /* ---- type mutation ---- */
    memcpy(bad, canon, sizeof bad);
    bad_sp = sp;
    bad_sp.type = nat;
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &bad_sp, bad, nctors,
                                scratch, 8u);
    ck(e == LZ_E_RECURSOR_MISMATCH, "wrong recursor type is rejected");

    /* ---- shape mutation ---- */
    memcpy(bad, canon, sizeof bad);
    bad_sp = sp;
    bad_sp.shape.k = 1u;
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &bad_sp, bad, nctors,
                                scratch, 8u);
    ck(e == LZ_E_RECURSOR_MISMATCH, "wrong k bit is rejected");

    /* ---- rule count ---- */
    memcpy(bad, canon, sizeof bad);
    bad_sp = sp;
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &bad_sp, bad, nctors - 1u,
                                scratch, 8u);
    ck(e == LZ_E_RECURSOR_MISMATCH, "too few supplied rules is rejected");

    /* ---- scratch capacity is a precondition (not a mismatch) ---- */
    e = lz2_recursor_spec_check(&g_a, nat, 900u, 0u, &sp, canon, nctors,
                                scratch, 1u);
    ck(e == LZ_E_INTERNAL, "too-small scratch capacity is INTERNAL");

    printf("recursor reject: %d passed, %d failed\n", g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
