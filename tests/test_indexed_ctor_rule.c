/* test_indexed_ctor_rule.c -- standard-CIC constructor signatures for indexed families
 *
 * The kernel used to require every constructor of an indexed family to bind the
 * parameters *and* the indices, and to return `I params indices` with the indices
 * aligned to those binders.  Standard CIC only binds parameters and fields; the
 * indices are computed terms in the result type.  This file pins the new rule on
 * Eq, Nat.le and Vec:
 *
 *   1  all three declarations infer (and `infer(Ind)` accepts them)
 *   2  constructors have their computed result indices
 *   3  `Construct` types substitute params+fields and expose the computed index
 *   4  `lz2_construct_indices` returns that index for symbolic constructor args
 *   5  `Case` eliminates a concrete indexed constructor and iota reduces it
 *   6  malformed constructors are still rejected (shape, alignment, count, scope)
 *   7  reverse controls: the old rule (binders >= n_sig) rejects Eq.refl, and a
 *      deliberately loose rule (ignoring the index count) accepts a constructor
 *      the kernel rejects.
 *
 * Old-style signatures (where the index is also a binder) remain accepted: they are
 * a special case of "bind params+fields" because the index binder is simply one of
 * the fields.  No existing criterion needed rewriting.
 */
#include "infer.h"
#include "sig.h"
#include "subst.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"

#include <stddef.h>
#include <stdio.h>

#define CAP 200000u
#define ENV_C10 10u
#define ENV_C11 11u
#define ENV_C12 12u

static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(CAP)];
static _Alignas(8) unsigned char g_thbuf[LZ2_THETA_MAX_BYTES];
static lz2_term g_tt[64];
static uint32_t g_nn[64];
static lz2_arena g_a;
static lz2_theta *g_th;
static lz2_delta g_dl;
static uint32_t g_dlbuf[64];
static lz2_env g_env;
static lz2_term g_out;
static lz2_term g_s0, g_s1, g_s2, g_s3;
static lz2_term g_eq, g_le, g_vec;
static lz2_term g_c10, g_c11, g_c12;

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) g_pass += 1;
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void ck_err(lz2_err got, lz2_err want, const char *what)
{
    if (got == want) g_pass += 1;
    else {
        printf("  FAIL  %s (want=%s got=%s)\n", what, lz2_err_name(want),
               lz2_err_name(got));
        g_fail += 1;
    }
}

static lz2_term srt(lz2_level l)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_sort(&g_a, l, &t) != LZ_OK) printf("  FAIL sort\n");
    return t;
}
static lz2_term vvar(uint32_t i)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_var(&g_a, i, &t) != LZ_OK) printf("  FAIL var\n");
    return t;
}
static lz2_term ap(lz2_term f, lz2_term x)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_app(&g_a, f, x, &t) != LZ_OK) printf("  FAIL app\n");
    return t;
}
static lz2_term pii(lz2_term d, lz2_term c)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_pi(&g_a, d, c, 0u, &t) != LZ_OK) printf("  FAIL pi\n");
    return t;
}
static lz2_term lamm(lz2_term d, lz2_term b)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_lam(&g_a, d, b, 0u, &t) != LZ_OK) printf("  FAIL lam\n");
    return t;
}
static lz2_term cconst(uint32_t id)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_const(&g_a, id, &t) != LZ_OK) printf("  FAIL const\n");
    return t;
}
static lz2_table tbl(const lz2_term *vals, uint32_t n)
{
    lz2_table t;
    uint32_t i;
    t.mark = (size_t)-1;
    t.head = 0u;
    if (lz2_table_new(&g_a, &t) != LZ_OK) printf("  FAIL table_new\n");
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(&g_a, &t, (uint32_t)vals[i]) != LZ_OK) printf("  FAIL fill\n");
    }
    return t;
}
static uint32_t tlen(lz2_table t)
{
    uint32_t n = 0u;
    if (lz2_table_len_ex(&g_a, t, &n) != LZ_OK) return (uint32_t)-1;
    return n;
}
static lz2_term telem(lz2_table t, uint32_t i)
{
    uint32_t v = 0u;
    if (lz2_table_get(&g_a, t, i, &v) != LZ_OK) return LZ2_TERM_NONE;
    return (lz2_term)v;
}
static lz2_verdict inf_with(lz2_term t, lz2_term *out)
{
    lz2_verdict v;
    *out = LZ2_TERM_NONE;
    v = lz2_infer(&g_a, &g_env, g_th, &g_dl, lz2_fuel_default(), t, out, NULL);
    return v;
}
static lz2_verdict reduce_with(lz2_term t, lz2_term *out)
{
    *out = LZ2_TERM_NONE;
    return lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), t, out,
                           NULL);
}
static lz2_verdict mk_ctor(lz2_term ind, uint32_t idx, const lz2_term *args,
                           uint32_t nargs, lz2_term *out)
{
    lz2_table ta;
    uint32_t i;
    ta.mark = (size_t)-1;
    ta.head = 0u;
    if (lz2_table_new(&g_a, &ta) != LZ_OK) return lz2_v_err(LZ_E_ARENA_FULL, 0u);
    for (i = 0u; i < nargs; i += 1u) {
        if (lz2_fill(&g_a, &ta, (uint32_t)args[i]) != LZ_OK) {
            lz2_table_discard(&g_a, &ta);
            return lz2_v_err(LZ_E_ARENA_FULL, 0u);
        }
    }
    if (lz2_construct(&g_a, ind, idx, ta, out) != LZ_OK) {
        lz2_table_discard(&g_a, &ta);
        return lz2_v_err(LZ_E_BAD_REF, 0u);
    }
    return lz2_v_yes();
}

/* ---- environment: constants whose types are not closed terms in the empty
 * universe (a : Prop, x : A, xs : Vec A n). ---- */
static lz2_lookup env_type(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx;
    if (out == NULL) return LZ2_LOOKUP_MISSING;
    if (obj == ENV_C10) { *out = g_s0; return LZ2_LOOKUP_OK; }
    if (obj == ENV_C11) { *out = g_s0; return LZ2_LOOKUP_OK; }
    if (obj == ENV_C12) {
        *out = ap(ap(g_vec, g_s0), g_s1);
        return LZ2_LOOKUP_OK;
    }
    return LZ2_LOOKUP_MISSING;
}
static lz2_lookup env_body(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx; (void)obj;
    if (out != NULL) *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_NO_BODY;
}
static int env_tr(void *ctx, uint32_t obj) { (void)ctx; (void)obj; return 0; }
static uint32_t env_h(void *ctx, uint32_t obj) { (void)ctx; (void)obj; return 0u; }

/* ---- reverse-control models ------------------------------------------------ */
/* The old rule: every constructor must bind at least n_params + n_indices, so a
 * standard constructor such as Eq.refl (2 binders, 3 result positions) is refused. */
static int bad_old_rule_accepts(uint32_t n_binds, uint32_t n_sig)
{
    return n_binds >= n_sig;
}
/* A loose "standard" rule that only checks the result is an application spine and
 * forgets the exact position count. */
static int bad_loose_accepts(lz2_term ctor)
{
    lz2_term cur = ctor;
    while (lz2_is_pi(&g_a, cur)) {
        lz2_term b = LZ2_TERM_NONE;
        if (lz2_try_binding_bod(&g_a, cur, &b) != LZ_OK) return 0;
        cur = b;
    }
    return lz2_is_app(&g_a, cur) ? 1 : 0;
}

int main(void)
{
    lz2_term arity, sig;
    lz2_term pv[2], iv[2], cv[2];
    lz2_err e;
    lz2_verdict v;
    lz2_term refl_inst, step_inst, nil_inst, cons_inst;
    lz2_term args[4];

    printf("standard-CIC constructor signatures for indexed families\n");
    printf("=======================================================\n\n");

    e = lz2_arena_init(&g_a, g_buf, sizeof g_buf, CAP);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;
    lz2_delta_init(&g_dl, g_dlbuf, 64u);
    g_th = lz2_theta_placement_new(g_thbuf);
    ck(g_th != NULL, "theta_placement_new");
    if (g_th == NULL) return 1;
    ck(lz2_theta_init(g_th, g_tt, g_nn, 64u) == LZ_OK, "theta_init");

    g_s0 = srt(0u);
    g_s1 = srt(1u);
    g_s2 = srt(2u);
    g_s3 = srt(3u);
    g_c10 = cconst(ENV_C10);
    g_c11 = cconst(ENV_C11);
    g_c12 = cconst(ENV_C12);

    g_env.get_type = env_type;
    g_env.get_body = env_body;
    g_env.is_transparent = env_tr;
    g_env.get_height = env_h;
    g_env.get_level_arity = NULL;
    g_env.get_recursor = NULL;
    g_env.get_recursor_rule = NULL;
    g_env.is_well_founded = NULL;
    g_env.ctx = NULL;

    /* ================================================================== */
    printf("[1] declare Eq, Nat.le, Vec in standard form\n");
    /* ================================================================== */
    /* Eq : Pi(A:Sort1). Pi(a:A). Pi(b:A). Sort1; params=[A,a], index=[b].
     * params/indices table payloads must be allocated before the Ind node. */
    {
        lz2_term eq_p1 = vvar(0u);
        lz2_term eq_i1 = vvar(1u);
        arity = pii(g_s1, pii(eq_p1, pii(eq_i1, g_s1)));
        ck(lz2_ind_decl_begin(&g_a, arity, &g_eq) == LZ_OK && g_eq != 0,
           "Eq decl_begin");
        sig = pii(g_s1, pii(eq_p1,
                             ap(ap(ap(g_eq, eq_i1), eq_p1), eq_p1)));
        pv[0] = g_s1; pv[1] = eq_p1;
        iv[0] = eq_i1;
        cv[0] = sig;
        e = lz2_ind_set_tables(&g_a, g_eq, tbl(pv, 2u), tbl(iv, 1u),
                               tbl(cv, 1u));
        ck_err(e, LZ_OK, "Eq set_tables (refl : (A) (a) -> Eq A a a)");
    }

    /* Nat.le : Pi(n:Sort2). Pi(m:Sort2). Sort1; params=[n], index=[m]. */
    arity = pii(g_s2, pii(g_s2, g_s1));
    ck(lz2_ind_decl_begin(&g_a, arity, &g_le) == LZ_OK && g_le != 0,
       "Nat.le decl_begin");
    {
        lz2_term refl = pii(g_s2, ap(ap(g_le, vvar(0u)), vvar(0u)));
        lz2_term step = pii(g_s2, pii(g_s2, pii(
            ap(ap(g_le, vvar(1u)), vvar(0u)),
            ap(ap(g_le, vvar(2u)), ap(g_s3, vvar(1u))))));
        pv[0] = g_s2;
        iv[0] = g_s2;
        cv[0] = refl;
        cv[1] = step;
        e = lz2_ind_set_tables(&g_a, g_le, tbl(pv, 1u), tbl(iv, 1u),
                               tbl(cv, 2u));
        ck_err(e, LZ_OK, "Nat.le set_tables (refl, step with computed m+1)");
    }

    /* Vec : Pi(A:Sort1). Pi(n:Sort2). Sort1; params=[A], index=[n]. */
    arity = pii(g_s1, pii(g_s2, g_s1));
    ck(lz2_ind_decl_begin(&g_a, arity, &g_vec) == LZ_OK && g_vec != 0,
       "Vec decl_begin");
    {
        lz2_term nil = pii(g_s1, ap(ap(g_vec, vvar(0u)), g_s0));
        lz2_term cons = pii(g_s1, pii(g_s2, pii(vvar(1u), pii(
            ap(ap(g_vec, vvar(2u)), vvar(1u)),
            ap(ap(g_vec, vvar(3u)), ap(g_s3, vvar(2u)))))));
        pv[0] = g_s1;
        iv[0] = g_s2;
        cv[0] = nil;
        cv[1] = cons;
        e = lz2_ind_set_tables(&g_a, g_vec, tbl(pv, 1u), tbl(iv, 1u),
                               tbl(cv, 2u));
        ck_err(e, LZ_OK, "Vec set_tables (nil; cons with index S n)");
    }

    /* ================================================================== */
    printf("\n[2] infer(Ind) accepts the standard declarations\n");
    /* ================================================================== */
    {
        lz2_term r;
        v = inf_with(g_eq, &r);
        ck(lz2_v_is_yes(v), "infer(Eq) = YES (n_binds 2 < n_sig 3)");
        v = inf_with(g_le, &r);
        ck(lz2_v_is_yes(v), "infer(Nat.le) = YES");
        v = inf_with(g_vec, &r);
        ck(lz2_v_is_yes(v), "infer(Vec) = YES");
    }

    /* ================================================================== */
    printf("\n[3] Construct types use the computed result index\n");
    /* ================================================================== */
    /* Eq.refl [Sort0, c10] : Eq Sort0 c10 c10. */
    args[0] = g_s0;
    args[1] = g_c10;
    v = mk_ctor(g_eq, 0u, args, 2u, &refl_inst);
    ck(lz2_v_is_yes(v), "build Construct(Eq, refl, [Sort0, c10])");
    {
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term want = ap(ap(ap(g_eq, g_s0), g_c10), g_c10);
        v = inf_with(refl_inst, &ty);
        ck(lz2_v_is_yes(v), "infer(Eq.refl [Sort0,c10]) = YES");
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, ty, want),
           "Eq.refl type = Eq Sort0 c10 c10 (computed index = param a)");
    }

    /* Nat.le.refl [n=Sort1] : Nat.le Sort1 Sort1. */
    args[0] = g_s1;
    v = mk_ctor(g_le, 0u, args, 1u, &refl_inst);
    ck(lz2_v_is_yes(v), "build Construct(Nat.le, refl, [Sort1])");
    {
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term want = ap(ap(g_le, g_s1), g_s1);
        v = inf_with(refl_inst, &ty);
        ck(lz2_v_is_yes(v), "infer(Nat.le.refl n) = YES");
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, ty, want),
           "Nat.le.refl n : Nat.le n n");
    }

    /* Nat.le.step [n=Sort1, m=Sort1, h=refl Sort1] : Nat.le Sort1 (S Sort1). */
    v = mk_ctor(g_le, 0u, args, 1u, &refl_inst);
    ck(lz2_v_is_yes(v), "rebuild h : Nat.le Sort1 Sort1");
    args[0] = g_s1;
    args[1] = g_s1;
    args[2] = refl_inst;
    v = mk_ctor(g_le, 1u, args, 3u, &step_inst);
    ck(lz2_v_is_yes(v), "build Construct(Nat.le, step, [n,m,h])");
    {
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term want = ap(ap(g_le, g_s1), ap(g_s3, g_s1));
        v = inf_with(step_inst, &ty);
        ck(lz2_v_is_yes(v), "infer(Nat.le.step n m h) = YES");
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, ty, want),
           "Nat.le.step : Nat.le n (m+1)");
    }

    /* Vec.nil [A=Sort0] : Vec Sort0 0. */
    args[0] = g_s0;
    v = mk_ctor(g_vec, 0u, args, 1u, &nil_inst);
    ck(lz2_v_is_yes(v), "build Construct(Vec, nil, [Sort0])");
    {
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term want = ap(ap(g_vec, g_s0), g_s0);
        v = inf_with(nil_inst, &ty);
        ck(lz2_v_is_yes(v), "infer(Vec.nil A) = YES");
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, ty, want),
           "Vec.nil A : Vec A 0");
    }

    /* Vec.cons [A=Sort0, n=Sort1, x=c11, xs=c12] : Vec Sort0 (S Sort1). */
    args[0] = g_s0;
    args[1] = g_s1;
    args[2] = g_c11;
    args[3] = g_c12;
    v = mk_ctor(g_vec, 1u, args, 4u, &cons_inst);
    ck(lz2_v_is_yes(v), "build Construct(Vec, cons, [A,n,x,xs])");
    {
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term want = ap(ap(g_vec, g_s0), ap(g_s3, g_s1));
        v = inf_with(cons_inst, &ty);
        ck(lz2_v_is_yes(v), "infer(Vec.cons A n x xs) = YES");
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, ty, want),
           "Vec.cons A n x xs : Vec A (S n)");
    }

    /* ================================================================== */
    printf("\n[4] lz2_construct_indices computes the standard result index\n");
    /* ================================================================== */
    {
        lz2_table oi;
        lz2_term got;

        args[0] = g_c10; /* refl's two binders are A, a */
        args[1] = g_c10;
        oi = tbl(NULL, 0u);
        e = lz2_construct_indices(&g_a, g_eq, 0u, args, 2u, &oi);
        got = telem(oi, 0u);
        ck(e == LZ_OK && tlen(oi) == 1u && lz2_struct_eq(&g_a, got, args[1]),
           "Eq.refl indices = [a]");

        args[0] = g_s1;
        oi = tbl(NULL, 0u);
        e = lz2_construct_indices(&g_a, g_le, 0u, args, 1u, &oi);
        got = telem(oi, 0u);
        ck(e == LZ_OK && lz2_struct_eq(&g_a, got, g_s1),
           "Nat.le.refl index = n");

        args[0] = g_s1;
        args[1] = g_s1;
        args[2] = refl_inst;
        oi = tbl(NULL, 0u);
        e = lz2_construct_indices(&g_a, g_le, 1u, args, 3u, &oi);
        got = telem(oi, 0u);
        ck(e == LZ_OK && lz2_struct_eq(&g_a, got, ap(g_s3, g_s1)),
           "Nat.le.step index = m+1");

        args[0] = g_s0;
        args[1] = g_s1;
        args[2] = g_c11;
        args[3] = g_c12;
        oi = tbl(NULL, 0u);
        e = lz2_construct_indices(&g_a, g_vec, 1u, args, 4u, &oi);
        got = telem(oi, 0u);
        ck(e == LZ_OK && lz2_struct_eq(&g_a, got, ap(g_s3, g_s1)),
           "Vec.cons index = S n (computed from field n)");
    }

    /* ================================================================== */
    printf("\n[5] Case eliminates concrete indexed constructors\n");
    /* ================================================================== */
    /* Eq: motive lam(b:Sort0). lam(w:Eq Sort0 c10 b). Sort1 */
    {
        lz2_term motive = lamm(g_s0, lamm(
            ap(ap(ap(g_eq, g_s0), g_c10), vvar(0u)), g_s1));
        lz2_term br = lamm(g_s1, lamm(vvar(0u), g_s0));
        lz2_table bt = tbl(&br, 1u);
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;

        args[0] = g_s0;
        args[1] = g_c10;
        v = mk_ctor(g_eq, 0u, args, 2u, &refl_inst);
        ck(lz2_v_is_yes(v), "replay Eq.refl for Case");
        ck_err(lz2_case(&g_a, motive, refl_inst, bt, &cs), LZ_OK,
               "build Case over Eq.refl");
        v = inf_with(cs, &ty);
        ck(lz2_v_is_yes(v), "infer(Case over Eq.refl) = YES");
    }
    /* Nat.le: two branches; scrut is refl so only branch 0 is checked. */
    {
        lz2_term motive = lamm(g_s2, lamm(
            ap(ap(g_le, g_s1), vvar(0u)), g_s1));
        lz2_term brs[2];
        lz2_table bt;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;

        brs[0] = lamm(g_s2, g_s0);
        brs[1] = lamm(g_s2, lamm(g_s2, lamm(
            ap(ap(g_le, vvar(1u)), vvar(0u)), g_s0)));
        bt = tbl(brs, 2u);
        args[0] = g_s1;
        v = mk_ctor(g_le, 0u, args, 1u, &refl_inst);
        ck(lz2_v_is_yes(v), "replay Nat.le.refl for Case");
        ck_err(lz2_case(&g_a, motive, refl_inst, bt, &cs), LZ_OK,
               "build Case over Nat.le.refl (2 branches)");
        v = inf_with(cs, &ty);
        ck(lz2_v_is_yes(v), "infer(Case over Nat.le.refl) = YES");

        /* A wrong reachable branch body must still be rejected. */
        brs[0] = lamm(g_s2, g_s1); /* expected Sort1, gives Sort2 */
        bt = tbl(brs, 2u);
        ck_err(lz2_case(&g_a, motive, refl_inst, bt, &cs), LZ_OK,
               "build bad-branch Case over Nat.le.refl");
        v = inf_with(cs, &ty);
        ck(!lz2_v_is_yes(v), "wrong branch body on the chosen constructor is rejected");
    }
    /* Vec: scrut is cons, so branch 1 is checked and branch 0 is skipped. */
    {
        lz2_term motive = lamm(g_s2, lamm(
            ap(ap(g_vec, g_s0), vvar(0u)), g_s1));
        lz2_term brs[2];
        lz2_table bt;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;

        brs[0] = lamm(g_s1, g_s0);
        brs[1] = lamm(g_s1, lamm(g_s2, lamm(vvar(1u), lamm(
            ap(ap(g_vec, vvar(2u)), vvar(1u)), g_s0))));
        bt = tbl(brs, 2u);
        args[0] = g_s0;
        args[1] = g_s1;
        args[2] = g_c11;
        args[3] = g_c12;
        v = mk_ctor(g_vec, 1u, args, 4u, &cons_inst);
        ck(lz2_v_is_yes(v), "replay Vec.cons for Case");
        ck_err(lz2_case(&g_a, motive, cons_inst, bt, &cs), LZ_OK,
               "build Case over Vec.cons (2 branches)");
        v = inf_with(cs, &ty);
        ck(lz2_v_is_yes(v), "infer(Case over Vec.cons) = YES");
    }

    /* ================================================================== */
    printf("\n[6] iota reduction uses the computed-index constructor args\n");
    /* ================================================================== */
    /* Nat.le.step: case returns m; result must be Sort1. */
    {
        lz2_term motive = lamm(g_s2, lamm(ap(ap(g_le, g_s1), vvar(0u)), g_s1));
        lz2_term brs[2];
        lz2_table bt;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term out = LZ2_TERM_NONE;

        brs[0] = lamm(g_s2, g_s0);
        brs[1] = lamm(g_s2, lamm(g_s2, lamm(
            ap(ap(g_le, vvar(1u)), vvar(0u)), vvar(1u))));
        bt = tbl(brs, 2u);
        args[0] = g_s1;
        v = mk_ctor(g_le, 0u, args, 1u, &refl_inst);
        ck(lz2_v_is_yes(v), "replay Nat.le.refl for step iota");
        args[0] = g_s1; args[1] = g_s1; args[2] = refl_inst;
        v = mk_ctor(g_le, 1u, args, 3u, &step_inst);
        ck(lz2_v_is_yes(v), "replay Nat.le.step for iota");
        ck_err(lz2_case(&g_a, motive, step_inst, bt, &cs), LZ_OK,
               "build iota Case over Nat.le.step");
        v = reduce_with(cs, &out);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, out, g_s1),
           "iota Nat.le.step returns its m field (computed-index args in order)");
    }
    /* Vec.cons: case returns n (Var2 of A,n,x,xs) => Sort1. */
    {
        lz2_term motive = lamm(g_s2, lamm(ap(ap(g_vec, g_s0), vvar(0u)), g_s1));
        lz2_term brs[2];
        lz2_table bt;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term out = LZ2_TERM_NONE;

        brs[0] = lamm(g_s1, g_s0);
        brs[1] = lamm(g_s1, lamm(g_s2, lamm(vvar(1u), lamm(
            ap(ap(g_vec, vvar(2u)), vvar(1u)), vvar(2u)))));
        bt = tbl(brs, 2u);
        args[0] = g_s0; args[1] = g_s1; args[2] = g_c11; args[3] = g_c12;
        v = mk_ctor(g_vec, 1u, args, 4u, &cons_inst);
        ck(lz2_v_is_yes(v), "replay Vec.cons for iota");
        ck_err(lz2_case(&g_a, motive, cons_inst, bt, &cs), LZ_OK,
               "build iota Case over Vec.cons");
        v = reduce_with(cs, &out);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, out, g_s1),
           "iota Vec.cons returns its n field (computed index S n)");
    }
    /* Eq.refl: case returns a => c10. */
    {
        lz2_term motive = lamm(g_s0, lamm(
            ap(ap(ap(g_eq, g_s0), g_c10), vvar(0u)), g_s1));
        lz2_term br = lamm(g_s1, lamm(vvar(0u), vvar(0u)));
        lz2_table bt = tbl(&br, 1u);
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term out = LZ2_TERM_NONE;

        args[0] = g_s0; args[1] = g_c10;
        v = mk_ctor(g_eq, 0u, args, 2u, &refl_inst);
        ck(lz2_v_is_yes(v), "replay Eq.refl for iota");
        ck_err(lz2_case(&g_a, motive, refl_inst, bt, &cs), LZ_OK,
               "build iota Case over Eq.refl");
        v = reduce_with(cs, &out);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, out, g_c10),
           "iota Eq.refl returns its a field");
    }

    /* ================================================================== */
    printf("\n[7] malformed constructors are still rejected\n");
    /* ================================================================== */
    /* (a) result body is not an application spine: Pi(A).Sort1. */
    {
        lz2_term bad = pii(g_s1, g_s1);
        lz2_term out = LZ2_TERM_NONE;
        pv[0] = g_s1; iv[0] = g_s2; cv[0] = bad;
        ck_err(lz2_ind_indexed(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u),
                               &out), LZ_E_BAD_REF,
               "non-spine result rejected at shape layer");
        ck_err(lz2_ind(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u), &out),
               LZ_OK, "build bad Ind directly for infer");
        v = inf_with(out, &g_out);
        ck(!lz2_v_is_yes(v), "infer rejects non-spine result");
    }
    /* (b) parameter position does not name the parameter binder. */
    {
        lz2_term c900 = cconst(900u);
        lz2_term bad = pii(g_s1, ap(ap(c900, g_s0), vvar(0u)));
        lz2_term out = LZ2_TERM_NONE;
        pv[0] = g_s1; iv[0] = g_s2; cv[0] = bad;
        ck_err(lz2_ind_indexed(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u),
                               &out), LZ_E_BAD_REF,
               "misaligned parameter position rejected at shape layer");
        ck_err(lz2_ind(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u), &out),
               LZ_OK, "build misaligned Ind directly for infer");
        v = inf_with(out, &g_out);
        ck(!lz2_v_is_yes(v), "infer rejects misaligned parameter position");
    }
    /* (c) wrong index count: 1 position but params+indices = 2. */
    {
        lz2_term c900 = cconst(900u);
        lz2_term bad = pii(g_s1, ap(c900, vvar(0u)));
        lz2_term out = LZ2_TERM_NONE;
        pv[0] = g_s1; iv[0] = g_s2; cv[0] = bad;
        ck_err(lz2_ind_indexed(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u),
                               &out), LZ_E_BAD_REF,
               "wrong index count rejected at shape layer");
        ck_err(lz2_ind(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u), &out),
               LZ_OK, "build wrong-count Ind directly for infer");
        v = inf_with(out, &g_out);
        ck(!lz2_v_is_yes(v), "infer rejects wrong index count");
    }
    /* (d) bad index: a free variable outside the constructor's binders. */
    {
        lz2_term c900 = cconst(900u);
        lz2_term bad = pii(g_s1, ap(ap(c900, vvar(0u)), vvar(5u)));
        lz2_term out = LZ2_TERM_NONE;
        pv[0] = g_s1; iv[0] = g_s2; cv[0] = bad;
        ck_err(lz2_ind_indexed(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u),
                               &out), LZ_E_BAD_REF,
               "out-of-scope index rejected at shape layer");
        ck_err(lz2_ind(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u), &out),
               LZ_OK, "build out-of-scope Ind directly for infer");
        v = inf_with(out, &g_out);
        ck(!lz2_v_is_yes(v), "infer rejects out-of-scope index");
    }

    /* ================================================================== */
    printf("\n[8] reverse controls\n");
    /* ================================================================== */
    {
        /* Eq.refl: 2 binders, 2 params + 1 index.  The old rule refuses it. */
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term eq_refl;
        ck(bad_old_rule_accepts(2u, 3u) == 0,
           "old rule (binds >= n_sig) refuses Eq.refl (2 < 3)");
        args[0] = g_s0; args[1] = g_c10;
        v = mk_ctor(g_eq, 0u, args, 2u, &eq_refl);
        ck(lz2_v_is_yes(v), "build Eq.refl again");
        v = inf_with(eq_refl, &ty);
        ck(lz2_v_is_yes(v), "standard rule accepts Eq.refl => old rule was too narrow");
        ck(bad_old_rule_accepts(2u, 3u) == 0 && lz2_v_is_yes(v),
           "old-rule and standard-rule answers differ => existing/new criteria catch it");

        /* A loose rule that ignores the position count accepts a bad constructor. */
        {
            lz2_term c900 = cconst(900u);
            lz2_term bad = pii(g_s1, ap(c900, vvar(0u)));
            lz2_term out = LZ2_TERM_NONE;
            ck(bad_loose_accepts(bad) == 1,
               "loose rule (spine only, no count check) accepts 1-position result");
            pv[0] = g_s1; iv[0] = g_s2; cv[0] = bad;
            e = lz2_ind_indexed(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u),
                                &out);
            ck(e == LZ_E_BAD_REF,
               "kernel rejects the wrong index count that the loose rule accepts");
            ck(bad_loose_accepts(bad) == 1 && e == LZ_E_BAD_REF,
               "loose-rule and kernel answers differ => count criterion catches it");
        }
    }

    printf("\n=======================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
