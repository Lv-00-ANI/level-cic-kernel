/* test_recursor_p2.c -- indexed inductives and universe-level recursors.
 *
 * Covers the P2 builder / whnf-iota extension:
 *   - Nat.le (Prop, index, recursive field): type, rules, infer, iota with an
 *     IH whose recursive call carries the field's computed index;
 *   - Eq (universe-polymorphic Prop, parameters + index, no fields): small
 *     elimination, level_arity == ind_level_arity, explicit Const(ind_obj),
 *     shape/rules and iota; its full type infers YES at scope 1 with derived
 *     type Sort 0 (scoped type criterion: test_recursor_p2_type.c);
 *   - List over a universe parameter (Type-valued): fresh motive universe,
 *     level_arity == k+1, level arguments of Ind/Construct/self calls shifted,
 *     recursive iota at concrete level arguments; its full type infers YES at
 *     scope 2 with a symbolic Sort level (test_recursor_p2_type.c);
 *   - rejection of malformed index shapes, missing ind_obj, out-of-scope level
 *     parameters, and mutated specs/rules via spec_check_ex.
 */
#include "infer.h"
#include "recursor.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"

#include <stdio.h>
#include <string.h>

#define BUFSZ LZ2_ARENA_MIN(800000u)
#define REC_LE 920u
#define REC_EQ 921u
#define REC_LIST 922u
#define IND_EQ 710u
#define IND_LIST 711u
#define IND_BADLEVEL 712u

static _Alignas(16) unsigned char g_buf[BUFSZ];
static _Alignas(8) unsigned char g_thbuf[8192];
static lz2_term g_thtypes[64], g_thnames[64];
static lz2_arena g_a;
static lz2_theta *g_th;
static int g_pass = 0, g_fail = 0;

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

static lz2_term scoped_sort(lz2_lscope sc, lz2_lvl l)
{
    lz2_term t = 0;
    (void)lz2_sort_scoped(&g_a, sc, l, &t);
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

static lz2_term apn(lz2_term f, const lz2_term *a, uint32_t n)
{
    uint32_t i;
    for (i = 0u; i < n; i += 1u) f = ap(f, a[i]);
    return f;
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

static lz2_term con(uint32_t ind, uint32_t idx, const lz2_term *args, uint32_t n)
{
    lz2_term t = 0;
    (void)lz2_construct(&g_a, ind, idx, tbl(args, n), &t);
    return t;
}

/* ---- fixtures ---- */

static lz2_term make_nat(void)
{
    lz2_term nat = 0, succ = 0, ct[2];
    if (lz2_ind_decl_begin(&g_a, srt(1), &nat) != LZ_OK) return 0;
    succ = pi(nat, nat);
    ct[0] = nat; ct[1] = succ;
    if (lz2_ind_set_tables(&g_a, nat, tbl(NULL, 0u), tbl(NULL, 0u),
                           tbl(ct, 2u)) != LZ_OK) return 0;
    return nat;
}

/* Nat.le n m : Prop.  Parameters: n.  Index: m.  Constructors:
 *   refl : Pi n, le n n
 *   step : Pi n m, le n m -> le n (succ m)      (fields m, h; h recursive)
 */
static lz2_term make_le(lz2_term nat)
{
    lz2_term le = 0, refl = 0, step = 0, succm;
    lz2_term ptab[1] = {nat}, itab[1] = {nat}, ct[2];
    lz2_term htype, result;

    if (lz2_ind_decl_begin(&g_a, pi(nat, pi(nat, srt(0))), &le) != LZ_OK)
        return 0;
    refl = pi(nat, ap(ap(le, vvar(0)), vvar(0)));
    succm = con(nat, 1u, (lz2_term[]){vvar(1)}, 1u);
    htype = ap(ap(le, vvar(1)), vvar(0));            /* at depth 2 */
    result = ap(ap(le, vvar(2)), succm);             /* at depth 3 */
    step = pi(nat, pi(nat, pi(htype, result)));
    ct[0] = refl; ct[1] = step;
    if (lz2_ind_set_tables(&g_a, le, tbl(ptab, 1u), tbl(itab, 1u),
                           tbl(ct, 2u)) != LZ_OK) return 0;
    return le;
}

/* Universe-polymorphic Eq (Prop).  Parameters A : Sort u, a : A.  Index b : A.
 * ctor refl : Pi A a, Eq A a a.  k = 1. */
static lz2_term make_eq(lz2_term *out_arity)
{
    lz2_term eq = 0, refl = 0, sortu;
    lz2_term ptab[2], itab[1], ct[1];
    lz2_term eq_p1 = vvar(0), eq_i1 = vvar(1);
    lz2_lvl u = 0u;
    if (lz2_level_param(&g_a, 0u, &u) != LZ_OK) return 0;
    sortu = scoped_sort((lz2_lscope){1u}, u);
    if (lz2_ind_decl_begin(&g_a,
            pi(sortu, pi(eq_p1, pi(eq_i1, srt(0)))), &eq) != LZ_OK)
        return 0;
    ptab[0] = sortu; ptab[1] = eq_p1;
    itab[0] = eq_i1;
    refl = pi(sortu, pi(eq_p1,
              apn(eq, (lz2_term[]){eq_i1, eq_p1, eq_p1}, 3u)));
    ct[0] = refl;
    if (lz2_ind_set_tables(&g_a, eq, tbl(ptab, 2u), tbl(itab, 1u),
                           tbl(ct, 1u)) != LZ_OK) return 0;
    if (out_arity != NULL)
        *out_arity = pi(sortu, pi(eq_p1, pi(eq_i1, srt(0))));
    return eq;
}

/* List.{u} A : Sort u, u polymorphic, Type-valued.  k = 1, no indices. */
static lz2_term make_list_u(lz2_term *out_arity)
{
    lz2_term list = 0, nil = 0, cons = 0, sortu;
    lz2_term ptab[1], ct[2];
    lz2_lvl u = 0u;
    if (lz2_level_param(&g_a, 0u, &u) != LZ_OK) return 0;
    sortu = scoped_sort((lz2_lscope){1u}, u);
    if (lz2_ind_decl_begin(&g_a, pi(sortu, sortu), &list) != LZ_OK)
        return 0;
    ptab[0] = sortu;
    nil = pi(sortu, ap(list, vvar(0)));
    cons = pi(sortu, pi(vvar(0), pi(ap(list, vvar(1)), ap(list, vvar(2)))));
    ct[0] = nil; ct[1] = cons;
    if (lz2_ind_set_tables(&g_a, list, tbl(ptab, 1u), tbl(NULL, 0u),
                           tbl(ct, 2u)) != LZ_OK) return 0;
    if (out_arity != NULL) *out_arity = pi(sortu, sortu);
    return list;
}

/* An indexed inductive whose sole constructor returns it applied to only one
 * of its two indices: the builder must reject the result shape. */
static lz2_term make_badix(lz2_term nat)
{
    lz2_term bi = 0, ct;
    lz2_term ptab[1] = {nat}, itab[1] = {nat};
    if (lz2_ind_decl_begin(&g_a, pi(nat, pi(nat, srt(0))), &bi) != LZ_OK)
        return 0;
    ct = pi(nat, ap(bi, vvar(0)));        /* missing second index */
    if (lz2_ind_set_tables(&g_a, bi, tbl(ptab, 1u), tbl(itab, 1u),
                           tbl(&ct, 1u)) != LZ_OK) return 0;
    return bi;
}

/* A one-level parametric Prop whose parameter domain uses param 1: after the
 * builder imports it into a scope of only one level parameter the generated
 * type is out of scope and must be rejected. */
static lz2_term make_badlevel(lz2_term *out_arity)
{
    lz2_term bi = 0, ct;
    lz2_term ptab[1];
    lz2_lvl bad = 0u;
    lz2_term sortbad;
    if (lz2_level_param(&g_a, 1u, &bad) != LZ_OK) return 0;
    sortbad = srt(bad);                    /* unscoped: param 1, k = 1 */
    if (lz2_ind_decl_begin(&g_a, pi(sortbad, srt(0)), &bi) != LZ_OK)
        return 0;
    ptab[0] = sortbad;
    ct = pi(sortbad, ap(bi, vvar(0)));
    if (lz2_ind_set_tables(&g_a, bi, tbl(ptab, 1u), tbl(NULL, 0u),
                           tbl(&ct, 1u)) != LZ_OK) return 0;
    if (out_arity != NULL) *out_arity = pi(sortbad, srt(0));
    return bi;
}

/* ---- test environment / resolver ---- */

typedef struct fx {
    uint32_t rec_obj, ind_obj, indicator, rec_arity;
    lz2_term ind, ind_type, rec_type;
    lz2_recursor_shape shape;
    const lz2_recursor_rule *rules;
} fx;

static lz2_lookup fx_get_type(void *ctx, uint32_t obj, lz2_term *out)
{
    const fx *f = (const fx *)ctx;
    if (obj == f->ind_obj) { *out = f->ind_type; return LZ2_LOOKUP_OK; }
    if (obj == f->rec_obj) { *out = f->rec_type; return LZ2_LOOKUP_OK; }
    return LZ2_LOOKUP_MISSING;
}

static lz2_lookup fx_get_body(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx; (void)obj; (void)out;
    return LZ2_LOOKUP_NO_BODY;
}

static int fx_transparent(void *ctx, uint32_t obj)
{
    (void)ctx; (void)obj;
    return 0;
}

static lz2_lookup fx_get_arity(void *ctx, uint32_t obj, uint32_t *out)
{
    const fx *f = (const fx *)ctx;
    if (obj == f->ind_obj) { *out = f->indicator; return LZ2_LOOKUP_OK; }
    if (obj == f->rec_obj) { *out = f->rec_arity; return LZ2_LOOKUP_OK; }
    *out = 0u;
    return LZ2_LOOKUP_OK;
}

static lz2_lookup fx_get_recursor(void *ctx, uint32_t obj, lz2_recursor_shape *out)
{
    const fx *f = (const fx *)ctx;
    if (obj != f->rec_obj) return LZ2_LOOKUP_NO_BODY;
    *out = f->shape;
    return LZ2_LOOKUP_OK;
}

static lz2_lookup fx_get_rule(void *ctx, uint32_t obj, uint32_t ci,
                              uint32_t *nf, lz2_term *rhs)
{
    const fx *f = (const fx *)ctx;
    if (obj != f->rec_obj || f->rules == NULL || ci >= f->shape.n_rules)
        return LZ2_LOOKUP_NO_BODY;
    *nf = f->rules[ci].nfields;
    *rhs = f->rules[ci].rhs;
    return LZ2_LOOKUP_OK;
}

static void fx_env(const fx *f, lz2_env *env)
{
    memset(env, 0, sizeof *env);
    env->get_type = fx_get_type;
    env->get_body = fx_get_body;
    env->is_transparent = fx_transparent;
    env->get_level_arity = fx_get_arity;
    env->get_recursor = fx_get_recursor;
    env->get_recursor_rule = fx_get_rule;
    env->ctx = (void *)f;
}

/* ---- inference / reduction helpers ---- */

static int infer_yes(const lz2_env *env, const lz2_resolver *res, lz2_lscope sc,
                     lz2_term t)
{
    lz2_delta d;
    uint32_t db[16];
    lz2_term out = LZ2_TERM_NONE;
    lz2_verdict v;
    lz2_delta_init(&d, db, 16u);
    v = lz2_infer_r_scoped(&g_a, env, g_th, &d, lz2_fuel_default(), sc, t,
                           &out, NULL, res);
    return lz2_v_is_yes(v) ? 1 : 0;
}

static int whnf_yes(const lz2_env *env, lz2_term t, lz2_term *out)
{
    lz2_delta d;
    uint32_t db[16];
    lz2_verdict v;
    lz2_delta_init(&d, db, 16u);
    v = lz2_whnf_typing(&g_a, env, &d, lz2_fuel_default(), t, out, NULL);
    return lz2_v_is_yes(v) ? 1 : 0;
}

static int same(lz2_term x, lz2_term y)
{
    int decided = 0;
    return lz2_struct_eq_decided(&g_a, x, y, &decided) != 0;
}

static lz2_term rec_term(uint32_t rec, const lz2_lvl *lv, uint32_t nlv,
                         const lz2_term *args, uint32_t nargs)
{
    lz2_term t = 0;
    if (nlv == 0u) (void)lz2_const(&g_a, rec, &t);
    else (void)lz2_const_lvls(&g_a, (lz2_lscope){nlv}, rec, lv, nlv, &t);
    return apn(t, args, nargs);
}

int main(void)
{
    lz2_term nat = 0, le = 0, eq = 0, list = 0, badix = 0, badlvl = 0;
    lz2_term eq_arity = 0, list_arity = 0, badlvl_arity = 0;
    lz2_recursor_rule rules_le[2], rules_eq[2], rules_list[2];
    lz2_recursor_spec sp_le, sp_eq, sp_list;
    lz2_err e;
    lz2_lvl lv[4];
    lz2_env env;
    fx f;

    if (lz2_arena_init_ex(&g_a, g_buf, BUFSZ, 80000u, 4096u, 128u) != LZ_OK)
        return 2;
    g_th = lz2_theta_placement_new(g_thbuf);
    if (g_th == NULL || lz2_theta_init(g_th, g_thtypes, g_thnames, 64u) != LZ_OK)
        return 2;

    nat = make_nat();
    le = make_le(nat);
    eq = make_eq(&eq_arity);
    list = make_list_u(&list_arity);
    badix = make_badix(nat);
    badlvl = make_badlevel(&badlvl_arity);
    ck(nat != 0 && le != 0 && eq != 0 && list != 0 && badix != 0 && badlvl != 0,
       "setup: Nat, Nat.le, Eq, List.{u}, bad index, bad level fixture");
    if (nat == 0 || le == 0 || eq == 0 || list == 0 || badix == 0 || badlvl == 0)
        return 2;

    /* ================= Nat.le (Prop small elimination, k=0) ================= */
    memset(&sp_le, 0, sizeof sp_le);
    memset(rules_le, 0, sizeof rules_le);
    e = lz2_recursor_spec_build_ex(&g_a, le, 0u, REC_LE, 0u, rules_le, 2u, &sp_le);
    ck(e == LZ_OK, "Nat.le: P2 builder succeeds (indexed Prop, k=0)");
    ck(sp_le.level_arity == 0u && sp_le.shape.nparams == 1u &&
       sp_le.shape.nmotives == 1u && sp_le.shape.nminors == 2u &&
       sp_le.shape.nindices == 1u && sp_le.shape.nctors == 2u &&
       sp_le.shape.n_rules == 2u,
       "Nat.le: shape nparams=1 motives=1 minors=2 indices=1 ctors=2");
    ck(rules_le[0].nfields == 0u && rules_le[1].nfields == 2u,
       "Nat.le: refl has 0 fields, step has 2 fields (m and h)");
    ck(infer_yes(NULL, NULL, (lz2_lscope){0u}, sp_le.type),
       "Nat.le.rec type infers YES (indexed motive, no env)");
    ck(lz2_recursor_spec_build(&g_a, le, REC_LE, 0u, rules_le, 2u, &sp_le) ==
       LZ_E_RECURSOR_UNSUPPORTED,
       "Nat.le: old P1 entry still rejects Prop-valued inductive");

    /* Iota for Nat.le.rec at n = 0, major = le.step 0 0 (le.refl 0). */
    {
        lz2_term zero = con(nat, 0u, NULL, 0u);
        lz2_term refl0 = con(le, 0u, (lz2_term[]){zero}, 1u);
        lz2_term step0 = con(le, 1u, (lz2_term[]){zero, zero, refl0}, 3u);
        lz2_term le_n_m = ap(ap(le, zero), zero);
        lz2_term motive = lam(nat, lam(le_n_m, nat));
        lz2_term minor0 = zero;
        lz2_term minor1 = lam(nat, lam(le_n_m, lam(nat, vvar(0))));
        lz2_term succ0 = con(nat, 1u, (lz2_term[]){zero}, 1u);
        lz2_term args[6], out = LZ2_TERM_NONE;
        args[0] = zero; args[1] = motive; args[2] = minor0; args[3] = minor1;
        args[4] = succ0; args[5] = step0;
        memset(&f, 0, sizeof f);
        f.rec_obj = REC_LE; f.ind_obj = 0u; f.rec_arity = 0u;
        f.shape = sp_le.shape; f.rules = rules_le;
        fx_env(&f, &env);
        ck(whnf_yes(&env, rec_term(REC_LE, NULL, 0u, args, 6u), &out) &&
           same(out, zero),
           "Nat.le.rec iota: step major with recursive IH computes the field index");
    }

    /* ================= Eq (Prop, k=1) ================= */
    memset(&sp_eq, 0, sizeof sp_eq);
    memset(rules_eq, 0, sizeof rules_eq);
    e = lz2_recursor_spec_build_ex(&g_a, eq, IND_EQ, REC_EQ, 1u, rules_eq, 2u,
                                   &sp_eq);
    ck(e == LZ_OK, "Eq: P2 builder succeeds (Prop, level parameter, index)");
    ck(sp_eq.level_arity == 1u && sp_eq.shape.nparams == 2u &&
       sp_eq.shape.nindices == 1u && sp_eq.shape.nminors == 1u &&
       sp_eq.shape.nctors == 1u && rules_eq[0].nfields == 0u,
       "Eq: level_arity=1, params=2, indices=1, one fieldless rule");
    ck(lz2_recursor_spec_build(&g_a, eq, REC_EQ, 1u, rules_eq, 2u, &sp_eq) ==
       LZ_E_RECURSOR_UNSUPPORTED,
       "Eq: old P1 entry rejects ind_level_arity>0");

    /* Eq.rec iota at a concrete universe argument. */
    {
        lz2_term zero = con(nat, 0u, NULL, 0u);
        lz2_term refl_term = con(eq, 0u, (lz2_term[]){nat, zero}, 2u);
        lz2_term motive = lam(nat, lam(ap(ap(ap(eq, nat), zero), vvar(0)), nat));
        lz2_term minor = refl_term;
        lz2_term args[6], out = LZ2_TERM_NONE;
        args[0] = nat; args[1] = zero; args[2] = motive; args[3] = minor;
        args[4] = zero; args[5] = refl_term;
        memset(&f, 0, sizeof f);
        f.rec_obj = REC_EQ; f.ind_obj = IND_EQ; f.indicator = 1u;
        f.ind = eq; f.ind_type = eq_arity; f.rec_arity = 1u; f.rec_type = sp_eq.type;
        f.shape = sp_eq.shape; f.rules = rules_eq;
        fx_env(&f, &env);
        lv[0] = 1u;
        ck(whnf_yes(&env, rec_term(REC_EQ, lv, 1u, args, 6u), &out) &&
           same(out, refl_term),
           "Eq.rec iota reduces refl at a concrete level argument");
    }

    /* ================= List.{u} (Type, k=1) ================= */
    memset(&sp_list, 0, sizeof sp_list);
    memset(rules_list, 0, sizeof rules_list);
    e = lz2_recursor_spec_build_ex(&g_a, list, IND_LIST, REC_LIST, 1u,
                                   rules_list, 2u, &sp_list);
    ck(e == LZ_OK, "List.{u}: P2 builder succeeds (Type, level parameter)");
    ck(sp_list.level_arity == 2u && sp_list.shape.nparams == 1u &&
       sp_list.shape.nindices == 0u && sp_list.shape.nctors == 2u &&
       sp_list.shape.nminors == 2u && rules_list[1].nfields == 2u,
       "List.{u}: level_arity=2 (fresh motive u + inductive u), fields=2");
    ck(lz2_recursor_spec_build_ex(&g_a, list, 0u, REC_LIST, 1u,
                                  rules_list, 2u, &sp_list) == LZ_E_BAD_REF,
       "List.{u}: missing ind_obj is BAD_REF");
    ck(lz2_recursor_spec_build_ex(&g_a, list, IND_LIST, REC_LIST, 1u,
                                  rules_list, 1u, &sp_list) == LZ_E_INTERNAL,
       "List.{u}: too-small rule capacity is INTERNAL");

    /* List.rec iota at concrete level arguments [1,1], recursive on cons. */
    {
        lz2_term zero = con(nat, 0u, NULL, 0u);
        lz2_term nil_nat = con(list, 0u, (lz2_term[]){nat}, 1u);
        lz2_term cons_nat = con(list, 1u, (lz2_term[]){nat, zero, nil_nat}, 3u);
        lz2_term list_nat = ap(list, nat);
        lz2_term motive = lam(list_nat, nat);
        lz2_term minor_nil = zero;
        lz2_term minor_cons = lam(nat, lam(list_nat, lam(nat, vvar(0))));
        lz2_term args[5], out = LZ2_TERM_NONE;
        args[0] = nat; args[1] = motive; args[2] = minor_nil;
        args[3] = minor_cons; args[4] = cons_nat;
        memset(&f, 0, sizeof f);
        f.rec_obj = REC_LIST; f.ind_obj = IND_LIST; f.indicator = 1u;
        f.ind = list; f.ind_type = list_arity; f.rec_arity = 2u;
        f.rec_type = sp_list.type; f.shape = sp_list.shape; f.rules = rules_list;
        fx_env(&f, &env);
        lv[0] = 1u; lv[1] = 1u;
        ck(whnf_yes(&env, rec_term(REC_LIST, lv, 2u, args, 5u), &out) &&
           same(out, zero),
           "List.{u}.rec iota recurses through IH at concrete level arguments");
        /* Wrong level-argument count for the recursor is rejected before iota. */
        {
            lz2_delta d; uint32_t db[16]; lz2_verdict v;
            lz2_term badout = LZ2_TERM_NONE, badrec = 0;
            (void)lz2_const(&g_a, REC_LIST, &badrec);
            badrec = apn(badrec, args, 5u);
            lz2_delta_init(&d, db, 16u);
            v = lz2_whnf_typing(&g_a, &env, &d, lz2_fuel_default(), badrec,
                                &badout, NULL);
            ck(!lz2_v_is_yes(v) && lz2_v_has_err(v),
               "List.{u}.rec with missing level arguments is BAD_REF");
        }
    }

    /* ================= rejects / reverse controls ================= */
    ck(lz2_recursor_spec_build_ex(&g_a, badix, 0u, REC_LE, 0u, rules_le, 2u,
                                  &sp_le) != LZ_OK,
       "bad index count in a constructor result is rejected");
    ck(lz2_recursor_spec_build_ex(&g_a, badlvl, IND_BADLEVEL, 930u, 1u,
                                  rules_le, 2u, &sp_le) != LZ_OK,
       "out-of-scope level parameter template is rejected");

    {
        lz2_recursor_spec bad;
        lz2_recursor_rule badrules[2], scratch[2];
        memset(&bad, 0, sizeof bad);
        memset(badrules, 0, sizeof badrules);
        e = lz2_recursor_spec_build_ex(&g_a, list, IND_LIST, REC_LIST, 1u,
                                       badrules, 2u, &bad);
        ck(e == LZ_OK, "setup: candidate for check_ex");
        if (e == LZ_OK) {
            e = lz2_recursor_spec_check_ex(&g_a, list, IND_LIST, REC_LIST, 1u,
                                           &bad, badrules, 2u, scratch, 2u);
            ck(e == LZ_OK, "spec_check_ex accepts the canonical candidate");
            {
                lz2_recursor_spec badsp = bad;
                badsp.level_arity = bad.level_arity + 1u;
                e = lz2_recursor_spec_check_ex(&g_a, list, IND_LIST, REC_LIST, 1u,
                                               &badsp, badrules, 2u, scratch, 2u);
                ck(e == LZ_E_RECURSOR_MISMATCH, "check_ex rejects a wrong level_arity");
            }
            {
                memcpy(badrules, scratch, sizeof badrules);
                badrules[0].rhs = srt(0);
                e = lz2_recursor_spec_check_ex(&g_a, list, IND_LIST, REC_LIST, 1u,
                                               &bad, badrules, 2u, scratch, 2u);
                ck(e == LZ_E_RECURSOR_MISMATCH, "check_ex rejects a mutated rule RHS");
            }
            {
                memset(badrules, 0, sizeof badrules);
                e = lz2_recursor_spec_build_ex(&g_a, list, IND_LIST, REC_LIST, 1u,
                                               badrules, 2u, &bad);
                ck(e == LZ_OK, "setup: fresh rules for wrong-obj check");
                if (e == LZ_OK) {
                    e = lz2_recursor_spec_check_ex(&g_a, list, 999u, REC_LIST, 1u,
                                                   &bad, badrules, 2u, scratch, 2u);
                    ck(e == LZ_E_RECURSOR_MISMATCH,
                       "check_ex rejects a candidate generated with another ind_obj");
                }
            }
        }
    }

    printf("recursor P2: %d passed, %d failed\n", g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
