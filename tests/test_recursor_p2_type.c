/* test_recursor_p2_type.c -- scoped inference of universe-polymorphic
 * recursor types (P2 type-checking closure).
 *
 * Reuses the indexed / universe-polymorphic fixtures and environment from
 * test_recursor_p2.c (its main is renamed and not run here).
 *
 * The kernel API requires the caller to use a scoped inference entry and a
 * resolver that maps Const(ind_obj) to the inductive template:
 *   - Eq.rec type: scope 0 rejected; scope 1 infers YES, derived type Sort 0;
 *   - List.{u}.rec type: scope 1 rejected; scope 2 infers YES with a symbolic
 *     Sort level (an expression over u_motive and u_ind, not concrete).
 *
 * The Const-headed result convention of Construct is checked separately in
 * test_universe_ind (Construct(Const(77)@{1}, ...) keeps Const as result
 * head), including its universe argument.
 */
#define main test_recursor_p2_original_main
#include "test_recursor_p2.c"
#undef main

static lz2_verdict p2t_resolve(void *ctx, uint32_t cid, lz2_term *out)
{
    const fx *f = (const fx *)ctx;
    if (cid == f->ind_obj) { *out = f->ind; return lz2_v_yes(); }
    return lz2_v_inc(LZ2_CUT_LOOKUP, LZ2_TERM_NONE);
}

static int p2t_infer_sort(const lz2_env *env, const lz2_resolver *res,
                          lz2_lscope sc, lz2_term t, lz2_lvl *out_lvl)
{
    lz2_delta d;
    uint32_t db[16];
    lz2_term out = LZ2_TERM_NONE;
    lz2_verdict v;
    lz2_lvl lv = 0u;
    lz2_delta_init(&d, db, 16u);
    v = lz2_infer_r_scoped(&g_a, env, g_th, &d, lz2_fuel_default(), sc, t,
                           &out, NULL, res);
    if (!lz2_v_is_yes(v) || !lz2_is_sort(&g_a, out) ||
        lz2_try_sort_level(&g_a, out, &lv) != LZ_OK) {
        return 0;
    }
    *out_lvl = lv;
    return 1;
}

int main(void)
{
    lz2_term nat, eq, eq_arity = 0, list, list_arity = 0;
    lz2_recursor_rule er[2], lr[2];
    lz2_recursor_spec es, ls;
    lz2_env env;
    fx f;
    lz2_err e;

    if (lz2_arena_init_ex(&g_a, g_buf, BUFSZ, 80000u, 4096u, 128u) != LZ_OK)
        return 2;
    g_th = lz2_theta_placement_new(g_thbuf);
    if (g_th == NULL || lz2_theta_init(g_th, g_thtypes, g_thnames, 64u) != LZ_OK)
        return 2;
    nat = make_nat();
    eq = make_eq(&eq_arity);
    list = make_list_u(&list_arity);
    ck(nat != 0 && eq != 0 && list != 0, "setup: Nat, Eq, List.{u}");
    if (nat == 0 || eq == 0 || list == 0) return 2;

    memset(&es, 0, sizeof es);
    memset(&ls, 0, sizeof ls);
    memset(er, 0, sizeof er);
    memset(lr, 0, sizeof lr);
    e = lz2_recursor_spec_build_ex(&g_a, eq, IND_EQ, REC_EQ, 1u, er, 2u, &es);
    ck(e == LZ_OK, "Eq recursor spec builds");
    e = lz2_recursor_spec_build_ex(&g_a, list, IND_LIST, REC_LIST, 1u, lr, 2u, &ls);
    ck(e == LZ_OK, "List.{u} recursor spec builds");

    memset(&f, 0, sizeof f);
    f.rec_obj = REC_EQ; f.ind_obj = IND_EQ; f.indicator = 1u;
    f.ind = eq; f.ind_type = eq_arity; f.rec_arity = 1u;
    f.rec_type = es.type; f.shape = es.shape; f.rules = er;
    {
        lz2_resolver r = { p2t_resolve, &f };
        lz2_lvl lv = 99u;
        fx_env(&f, &env);
        ck(infer_yes(&env, &r, (lz2_lscope){0u}, es.type) == 0,
           "Eq.rec type: wrong scope 0 is rejected");
        ck(p2t_infer_sort(&env, &r, (lz2_lscope){1u}, es.type, &lv) && lv == 0u,
           "Eq.rec type infers YES at scope 1, derived type Sort 0");
    }

    memset(&f, 0, sizeof f);
    f.rec_obj = REC_LIST; f.ind_obj = IND_LIST; f.indicator = 1u;
    f.ind = list; f.ind_type = list_arity; f.rec_arity = 2u;
    f.rec_type = ls.type; f.shape = ls.shape; f.rules = lr;
    {
        lz2_resolver r = { p2t_resolve, &f };
        lz2_lvl lv = 0u;
        fx_env(&f, &env);
        ck(infer_yes(&env, &r, (lz2_lscope){1u}, ls.type) == 0,
           "List.{u}.rec type: wrong scope 1 is rejected");
        ck(p2t_infer_sort(&env, &r, (lz2_lscope){2u}, ls.type, &lv) &&
           LZ2_LVL_IS_HANDLE(lv),
           "List.{u}.rec type infers YES at scope 2, symbolic Sort level");
    }

    printf("recursor P2 type: %d passed, %d failed\n", g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
