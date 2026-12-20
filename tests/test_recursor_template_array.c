/* test_recursor_template_array.c -- template recursor for an Array-shaped
 * inductive whose constructor field is a *different* polymorphic family:
 *
 *   I.{u} (α : Sort u) : Sort u
 *     | mk : P.{u} α -> I.{u} α
 *
 * `P` is represented by `Const(other_obj)@{param0}` in the template (not by a
 * raw Ind).  The field is ordinary/non-recursive, so the recursor type must
 * contain the field and its minor rule must have one field and no IH.  This is
 * the field shape that rc_classify_field used to reject as UNSUPPORTED.
 */
#define main test_recursor_p2_original_main
#include "test_recursor_p2.c"
#undef main

typedef struct template_array_env {
    uint32_t self_obj;
    uint32_t other_obj;
    lz2_term self_ind;
    lz2_term self_arity;
    lz2_term other_arity;
} template_array_env;

static lz2_lookup ta_get_type(void *ctx, uint32_t obj, lz2_term *out)
{
    const template_array_env *e = (const template_array_env *)ctx;
    if (obj == e->self_obj) { *out = e->self_arity; return LZ2_LOOKUP_OK; }
    if (obj == e->other_obj) { *out = e->other_arity; return LZ2_LOOKUP_OK; }
    return LZ2_LOOKUP_MISSING;
}

static lz2_lookup ta_get_body(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx; (void)obj; (void)out;
    return LZ2_LOOKUP_NO_BODY;
}

static int ta_transparent(void *ctx, uint32_t obj)
{
    (void)ctx; (void)obj;
    return 0;
}

static lz2_lookup ta_get_arity(void *ctx, uint32_t obj, uint32_t *out)
{
    const template_array_env *e = (const template_array_env *)ctx;
    if (obj == e->self_obj || obj == e->other_obj) {
        *out = 1u;
        return LZ2_LOOKUP_OK;
    }
    return LZ2_LOOKUP_MISSING;
}

static lz2_verdict ta_resolve(void *ctx, uint32_t cid, lz2_term *out)
{
    const template_array_env *e = (const template_array_env *)ctx;
    if (cid == e->self_obj) { *out = e->self_ind; return lz2_v_yes(); }
    return lz2_v_inc(LZ2_CUT_LOOKUP, LZ2_TERM_NONE);
}

static lz2_term make_other_const(void)
{
    lz2_lvl u = 0u;
    lz2_lvl args[1];
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_level_param(&g_a, 0u, &u) != LZ_OK) return 0;
    args[0] = u;
    if (lz2_const_lvls(&g_a, (lz2_lscope){1u}, 9302u, args, 1u, &t) != LZ_OK)
        return 0;
    return t;
}

int main(void)
{
    lz2_lvl u = 0u;
    lz2_term sortu, ind = 0, other = 0, mk = 0;
    lz2_term ptab[1], ct[1];
    lz2_recursor_spec spec;
    lz2_recursor_rule rules[8];
    lz2_env env;
    template_array_env te;
    lz2_resolver res;
    lz2_err e;

    if (lz2_arena_init_ex(&g_a, g_buf, BUFSZ, 80000u, 4096u, 128u) != LZ_OK)
        return 2;
    g_th = lz2_theta_placement_new(g_thbuf);
    if (g_th == NULL || lz2_theta_init(g_th, g_thtypes, g_thnames, 64u) != LZ_OK)
        return 2;

    if (lz2_level_param(&g_a, 0u, &u) != LZ_OK) return 2;
    sortu = scoped_sort((lz2_lscope){1u}, u);
    other = make_other_const();
    ck(other != 0, "other-family Const(other_obj)@{u} builds");

    /* I.{u} : Sort u -> Sort u, ctor mk : P.{u} α -> I α. */
    if (lz2_ind_decl_begin(&g_a, pi(sortu, sortu), &ind) != LZ_OK) return 2;
    ptab[0] = sortu;
    mk = pi(sortu, pi(ap(other, vvar(0)), ap(ind, vvar(1))));
    ct[0] = mk;
    ck(lz2_ind_set_tables(&g_a, ind, tbl(ptab, 1u), tbl(NULL, 0u),
                          tbl(ct, 1u)) == LZ_OK,
       "Array-shaped template Ind with other-family field builds");
    ck(lz2_term_level_scope_check(&g_a, (lz2_lscope){1u}, ind) == LZ_OK,
       "template Ind has only level param 0");

    memset(&spec, 0, sizeof spec);
    memset(rules, 0, sizeof rules);
    e = lz2_recursor_spec_build_ex(&g_a, ind, 9301u, 9303u, 1u, rules, 8u,
                                   &spec);
    ck(e == LZ_OK, "template Array-shaped recursor spec builds");
    ck(e == LZ_OK && spec.shape.nparams == 1u && spec.shape.nindices == 0u &&
       spec.shape.nctors == 1u && spec.shape.k == 0u,
       "shape is (p=1,i=0,c=1,k=0)");
    ck(e == LZ_OK && spec.level_arity == 2u,
       "Type-valued template has fresh motive level + inductive level");
    ck(e == LZ_OK && rules[0].nfields == 1u && rules[0].ctor_index == 0u,
       "other-family field is a normal field (one field, no IH)");

    memset(&env, 0, sizeof env);
    env.get_type = ta_get_type;
    env.get_body = ta_get_body;
    env.is_transparent = ta_transparent;
    env.get_level_arity = ta_get_arity;
    env.ctx = &te;
    memset(&te, 0, sizeof te);
    te.self_obj = 9301u;
    te.other_obj = 9302u;
    te.self_ind = ind;
    te.self_arity = pi(sortu, sortu);
    te.other_arity = pi(sortu, sortu);
    res.fn = ta_resolve;
    res.ctx = &te;

    ck(e == LZ_OK && infer_yes(&env, &res, (lz2_lscope){spec.level_arity},
                               spec.type) == 1,
       "template Array-shaped recursor type infers YES at scope 2");

    printf("template Array other-family field: %d passed, %d failed\n",
           g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
