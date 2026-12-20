/* test_infer_ind_dependent_sort.c -- `inf_walk_sig` must bind a constructor
 * parameter variable at its domain, not at its domain's sort.
 *
 * The Array shape is: `I (α : Sort 1) : Sort 1` with constructor
 * `mk : List α -> I α` (a non-recursive field that uses the parameter value).
 * Under the old code the binder `α` was pushed as `α : Sort 2`; inferring the
 * field `List α` then compared `Sort 2` against `List`'s domain `Sort 1` and
 * returned STUCK.  The raw `I` and its derived recursor type must both infer
 * YES.
 */
#define main test_recursor_p2_original_main
#include "test_recursor_p2.c"
#undef main

static lz2_term make_list1(void)
{
    lz2_term list = 0, nil = 0, cons = 0;
    lz2_term sort1 = srt(1);
    lz2_term ptab[1], ct[2];

    if (lz2_ind_decl_begin(&g_a, pi(sort1, sort1), &list) != LZ_OK)
        return 0;
    ptab[0] = sort1;
    nil = pi(sort1, ap(list, vvar(0)));
    cons = pi(sort1, pi(vvar(0), pi(ap(list, vvar(1)), ap(list, vvar(2)))));
    ct[0] = nil;
    ct[1] = cons;
    if (lz2_ind_set_tables(&g_a, list, tbl(ptab, 1u), tbl(NULL, 0u),
                           tbl(ct, 2u)) != LZ_OK)
        return 0;
    return list;
}

static lz2_term make_arrayish(lz2_term list1)
{
    lz2_term ind = 0, mk = 0;
    lz2_term sort1 = srt(1);
    lz2_term ptab[1], ct[1];

    if (lz2_ind_decl_begin(&g_a, pi(sort1, sort1), &ind) != LZ_OK)
        return 0;
    ptab[0] = sort1;
    mk = pi(sort1, pi(ap(list1, vvar(0)), ap(ind, vvar(1))));
    ct[0] = mk;
    if (lz2_ind_set_tables(&g_a, ind, tbl(ptab, 1u), tbl(NULL, 0u),
                           tbl(ct, 1u)) != LZ_OK) {
        return 0;
    }
    return ind;
}

int main(void)
{
    lz2_term list1, arr = 0;
    lz2_recursor_spec spec;
    lz2_recursor_rule rules[8];
    lz2_err e;

    if (lz2_arena_init_ex(&g_a, g_buf, BUFSZ, 80000u, 4096u, 128u) != LZ_OK)
        return 2;
    g_th = lz2_theta_placement_new(g_thbuf);
    if (g_th == NULL || lz2_theta_init(g_th, g_thtypes, g_thnames, 64u) != LZ_OK)
        return 2;

    list1 = make_list1();
    arr = make_arrayish(list1);
    ck(list1 != 0, "concrete List0 : Sort1 -> Sort1 builds");
    ck(arr != 0, "Array-shaped I (alpha : Sort1) with field List0 alpha builds");
    ck(infer_yes(NULL, NULL, (lz2_lscope){0u}, list1) == 1,
       "raw Ind List0 infers YES at scope 0");

    memset(&spec, 0, sizeof spec);
    memset(rules, 0, sizeof rules);
    e = lz2_recursor_spec_build_ex(&g_a, arr, 9001u, 9002u, 0u, rules, 8u,
                                   &spec);
    ck(e == LZ_OK, "recursor spec for Array-shaped I builds");
    ck(spec.shape.nparams == 1u && spec.shape.nindices == 0u &&
       spec.shape.nctors == 1u, "Array-shaped I shape is (p=1,i=0,c=1)");
    ck(infer_yes(NULL, NULL, (lz2_lscope){0u}, arr) == 1,
       "raw Ind Array-shaped I infers YES (alpha is bound at Sort1)");
    ck(e == LZ_OK && infer_yes(NULL, NULL, (lz2_lscope){0u}, spec.type) == 1,
       "Array-shaped I recursor type infers YES at scope 0");

    printf("infer Ind dependent sort binder: %d passed, %d failed\n",
           g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
