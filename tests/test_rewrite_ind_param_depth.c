/* test_rewrite_ind_param_depth.c -- rewrite.c rw_ind internal binder depths.
 *
 * The params table entry j is a type under j previous parameter binders; an
 * indices entry j is a type under all n_params parameters plus j previous
 * indices.  Lifting the Ind node by one outer binder must therefore leave
 * those internal references alone and shift only genuine outer free variables.
 *
 * The pre-fix rewrite used the Ind's outer offset for every table entry and
 * corrupted dependent parameter/index references (e.g. Eq's param a : A).
 */
#include "term.h"
#include "rewrite.h"
#include "subst.h"

#include <stdio.h>

static unsigned char g_buf[1u << 22];
static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) g_pass += 1;
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static lz2_table mk_tbl(lz2_arena *a, const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;
    if (lz2_table_new(a, &t) != LZ_OK) { g_fail += 1; return t; }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(a, &t, v[i]) != LZ_OK) g_fail += 1;
    }
    return t;
}

static int ind_table_elem(lz2_arena *a, lz2_term ind, int which,
                          uint32_t idx, lz2_term *out)
{
    lz2_table tb;
    lz2_err e;
    e = (which == 0) ? lz2_try_ind_params(a, ind, &tb)
      : (which == 1) ? lz2_try_ind_indices(a, ind, &tb)
                     : lz2_try_ind_ctors(a, ind, &tb);
    if (e != LZ_OK) return 0;
    if (lz2_table_get(a, tb, idx, out) != LZ_OK) return 0;
    return 1;
}

static int is_var_idx(lz2_arena *a, lz2_term t, uint32_t expect)
{
    uint32_t i = 0u;
    if (lz2_try_bvar_idx(a, t, &i) != LZ_OK) return 0;
    return i == expect;
}

int main(void)
{
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_term s0 = 0, v0 = 0, v1 = 0;
    lz2_term pv[2], iv[2], cv[1];
    lz2_table pt, it, ct;
    lz2_term ind = 0, out = 0, got = 0;
    lz2_err e;

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 200000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;
    ck(lz2_sort(a, 0u, &s0) == LZ_OK && lz2_var(a, 0u, &v0) == LZ_OK &&
       lz2_var(a, 1u, &v1) == LZ_OK, "make Sort0, Var0, Var1");
    cv[0] = s0;
    ct = mk_tbl(a, cv, 1u);

    /* [1] params[1] = Var0 refers to the previous parameter: lift(1) keeps
     * Var0 (the pre-fix code shifted it to Var1). */
    pv[0] = s0; pv[1] = v0;
    pt = mk_tbl(a, pv, 2u);
    it = mk_tbl(a, NULL, 0u);
    ck(lz2_ind(a, pt, it, ct, &ind) == LZ_OK, "Ind(dependent params=[Sort0,Var0])");
    out = 0;
    e = lz2_lift(a, ind, 1u, &out);
    ck(e == LZ_OK, "lift Ind with dependent parameters");
    ck(ind_table_elem(a, out, 0, 1u, &got) && is_var_idx(a, got, 0u),
       "dependent params[1] remains Var0 after lift");
    ck(ind_table_elem(a, out, 0, 0u, &got) &&
       lz2_struct_eq(a, got, s0), "dependent params[0] Sort0 is unchanged");

    /* [2] indices[0] = Var1 under two parameters is internal (A of the second
     * parameter): lift(1) keeps Var1 (pre-fix shifted to Var2). */
    iv[0] = v1;
    it = mk_tbl(a, iv, 1u);
    ck(lz2_ind(a, pt, it, ct, &ind) == LZ_OK,
       "Ind(params=[Sort0,Var0], indices=[Var1])");
    out = 0;
    e = lz2_lift(a, ind, 1u, &out);
    ck(e == LZ_OK, "lift Ind with index under two parameters");
    ck(ind_table_elem(a, out, 1, 0u, &got) && is_var_idx(a, got, 1u),
       "index over parameter A remains Var1 after lift");

    /* [3] indices[1] = Var1 under one parameter and one previous index is
     * internal: lift(1) keeps Var1 (pre-fix shifted it to Var2). */
    {
        lz2_term pv1[1];
        pv1[0] = s0;
        pt = mk_tbl(a, pv1, 1u);
        iv[0] = s0; iv[1] = v1;
        it = mk_tbl(a, iv, 2u);
        ck(lz2_ind(a, pt, it, ct, &ind) == LZ_OK,
           "Ind(params=[Sort0], indices=[Sort0,Var1])");
        out = 0;
        e = lz2_lift(a, ind, 1u, &out);
        ck(e == LZ_OK, "lift Ind with dependent second index");
        ck(ind_table_elem(a, out, 1, 1u, &got) && is_var_idx(a, got, 1u),
           "second index over parameter A remains Var1 after lift");
    }

    /* [4] control: params[0] = Var0 in a one-parameter Ind is an outer free
     * variable (zero previous parameters), so lift(1) still shifts it to Var1. */
    {
        pv[0] = v0;
        pt = mk_tbl(a, pv, 1u);
        it = mk_tbl(a, NULL, 0u);
        ck(lz2_ind(a, pt, it, ct, &ind) == LZ_OK,
           "Ind(params=[Var0]) with an outer free variable");
        out = 0;
        e = lz2_lift(a, ind, 1u, &out);
        ck(e == LZ_OK, "lift Ind with outer free param variable");
        ck(ind_table_elem(a, out, 0, 0u, &got) && is_var_idx(a, got, 1u),
           "outer free params[0] shifts Var0 -> Var1");
    }

    printf("rewrite Ind param depth: %d passed, %d failed\n", g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
