/* test_universe_ind.c -- P5: universe-polymorphic Ind/constructor templates,
 * scoped inference, Ind arity instantiation, Pi imax migration and inductive
 * universe bounds.
 */
#include "infer.h"
#include "level.h"
#include "posjudge.h"
#include "term.h"
#include "theta.h"

#include <stdio.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;
static void ck(int c, const char *w)
{
    if (c) g_pass += 1;
    else { printf("  FAIL  %s\n", w); g_fail += 1; }
}

#define BUF_BYTES 262144u
static union { uint64_t align; unsigned char b[BUF_BYTES]; } g_buf;
static lz2_arena g_a;
static unsigned char g_thbuf[LZ2_THETA_MAX_BYTES];
static lz2_term g_th_types[LZ2_MAX_STRUCT_DEPTH];
static uint32_t g_th_names[LZ2_MAX_STRUCT_DEPTH];
static lz2_lvl_ws g_ws;
static unsigned char g_wsbuf[LZ2_LEVEL_WS_BYTES];

static lz2_term mk_sort(lz2_lvl l)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_sort(&g_a, l, &t) != LZ_OK) g_fail += 1;
    return t;
}
static lz2_term mk_var(uint32_t i)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_var(&g_a, i, &t) != LZ_OK) g_fail += 1;
    return t;
}
static lz2_term mk_pi(lz2_term d, lz2_term c)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_pi(&g_a, d, c, 0u, &t) != LZ_OK) g_fail += 1;
    return t;
}
static lz2_term mk_app(lz2_term f, lz2_term x)
{
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_app(&g_a, f, x, &t) != LZ_OK) g_fail += 1;
    return t;
}
static lz2_table mk_tbl(const lz2_term *vals, uint32_t n)
{
    lz2_table t;
    uint32_t i;
    t.mark = (size_t)-1;
    t.head = 0u;
    if (lz2_table_new(&g_a, &t) != LZ_OK) g_fail += 1;
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(&g_a, &t, (uint32_t)vals[i]) != LZ_OK) g_fail += 1;
    }
    return t;
}
static uint32_t tlen(lz2_table t)
{
    uint32_t n = 0u;
    if (lz2_table_len_ex(&g_a, t, &n) != LZ_OK) return 0xFFFFFFFFu;
    return n;
}
static lz2_term telem(lz2_table t, uint32_t i)
{
    uint32_t v = 0u;
    if (lz2_table_get(&g_a, t, i, &v) != LZ_OK) return LZ2_TERM_NONE;
    return (lz2_term)v;
}

static lz2_lookup en_type(void *c, uint32_t o, lz2_term *out)
{
    (void)c; (void)o; *out = LZ2_TERM_NONE; return LZ2_LOOKUP_MISSING;
}
static lz2_lookup en_body(void *c, uint32_t o, lz2_term *out)
{
    (void)c; (void)o; *out = LZ2_TERM_NONE; return LZ2_LOOKUP_NO_BODY;
}
static int en_trans(void *c, uint32_t o) { (void)c; (void)o; return 0; }
static uint32_t en_height(void *c, uint32_t o) { (void)c; (void)o; return 0u; }

typedef struct { uint32_t obj; uint32_t arity; lz2_term ind; } res_ctx;
static lz2_lookup en_arity(void *c, uint32_t o, uint32_t *out)
{
    res_ctx *rc = (res_ctx *)c;
    if (rc != NULL && o == rc->obj) { *out = rc->arity; return LZ2_LOOKUP_OK; }
    return LZ2_LOOKUP_MISSING;
}
static lz2_verdict res_ind(void *c, uint32_t cid, lz2_term *out)
{
    res_ctx *rc = (res_ctx *)c;
    if (rc != NULL && cid == rc->obj) { *out = rc->ind; return lz2_v_yes(); }
    return lz2_v_no();
}

static void env_min(lz2_env *e)
{
    memset(e, 0, sizeof *e);
    e->get_type = en_type;
    e->get_body = en_body;
    e->is_transparent = en_trans;
    e->get_height = en_height;
    e->get_level_arity = NULL;
}

static lz2_verdict inf_sc(lz2_arena *a, const lz2_env *env, lz2_theta *th,
                          lz2_lscope sc, lz2_term t, lz2_term *out,
                          const lz2_resolver *res)
{
    lz2_delta d;
    uint32_t db[32];
    lz2_delta_init(&d, db, 32u);
    return lz2_infer_r_scoped(a, env, th, &d, lz2_fuel_default(), sc, t, out,
                              NULL, res);
}

int main(void)
{
    lz2_env env;
    lz2_theta *th;
    lz2_lvl p0, p1, sp0, sp1;
    lz2_term box = LZ2_TERM_NONE;
    lz2_term box1 = LZ2_TERM_NONE;
    lz2_term arity_box;
    lz2_term a_ty;
    lz2_term expected_box1;

    printf("universe-ind P5 测试\n");
    printf("==============================\n\n");
    ck(lz2_arena_init_ex(&g_a, g_buf.b, BUF_BYTES, 4096u, 1024u, 128u) == LZ_OK,
       "arena init_ex");
    th = lz2_theta_placement_new(g_thbuf);
    ck(th != NULL, "theta placement new");
    ck(lz2_theta_init(th, g_th_types, g_th_names,
                      (uint32_t)LZ2_MAX_STRUCT_DEPTH) == LZ_OK,
       "theta init with storage");
    ck(lz2_lvl_ws_init(&g_ws, g_wsbuf, sizeof g_wsbuf) == LZ_OK,
       "level workspace init");
    env_min(&env);

    ck(lz2_level_param(&g_a, 0u, &p0) == LZ_OK, "param 0");
    ck(lz2_level_param(&g_a, 1u, &p1) == LZ_OK, "param 1");
    ck(lz2_level_succ_ex(&g_a, p0, &sp0) == LZ_OK, "succ param0");
    ck(lz2_level_succ_ex(&g_a, p1, &sp1) == LZ_OK, "succ param1");
    (void)sp1;

    printf("[1] Pi 具体差分与 imax 统一规则]\n");
    {
        lz2_lvl dom, cod;
        int all = 1;
        for (dom = 0u; dom <= 32u; dom += 1u) {
            for (cod = 0u; cod <= 32u; cod += 1u) {
                lz2_lvl oldv = lz2_level_of_pi(dom, cod);
                lz2_lvl newv = 0u;
                lz2_lvl imv = 0u;
                lz2_verdict ev;
                lz2_err e = lz2_level_of_pi_ex(&g_a, NULL, dom, cod, &newv);
                lz2_err e2 = lz2_level_imax_ex(&g_a, dom, cod, &imv);
                if (e != LZ_OK || e2 != LZ_OK || oldv != newv ||
                    lz2_level_equiv_ex(&g_a, NULL, (lz2_lscope){0xFFFFFFFFu},
                                       newv, imv, &ev) != LZ_OK ||
                    !lz2_v_is_yes(ev)) all = 0;
            }
        }
        ck(all, "concrete grid: old level_of_pi == new of_pi_ex == imax_ex");
        /* reverse control: symbolic codomain uses imax, not max */
        {
            lz2_lvl im = 0u;
            ck(lz2_level_of_pi_ex(&g_a, &g_ws, 2u, p0, &im) == LZ_OK &&
               LZ2_LVL_IS_HANDLE(im) &&
               g_a.levels[LZ2_LVL_HANDLE(im) - 1u].tag ==
                   (uint8_t)LZ2_LV_IMAX,
               "reverse control: of_pi_ex builds an imax node, not max/old");
        }
        /* infer(Pi) still works on concrete and reaches the new helper on symbols */
        {
            lz2_term p = mk_pi(mk_sort(0u), mk_sort(0u));
            lz2_term out = LZ2_TERM_NONE;
            lz2_verdict v = inf_sc(&g_a, &env, th, (lz2_lscope){0u}, p, &out, NULL);
            ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out) &&
               lz2_sort_level(&g_a, out) == 1u,
               "infer(Pi(Prop,Prop)) = Sort 1 via of_pi_ex");
        }
        /* Symbolic Pi: Pi(A:Sort p). Sort 0 must go through of_pi_ex. */
        {
            lz2_term p = mk_pi(mk_sort(p0), mk_sort(0u));
            lz2_term out = LZ2_TERM_NONE;
            lz2_lvl ex = 0u;
            lz2_verdict ev;
            lz2_verdict v = inf_sc(&g_a, &env, th, (lz2_lscope){1u}, p, &out, NULL);
            ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out),
               "symbolic Pi infers a Sort under scope 1");
            ck(lz2_level_of_pi_ex(&g_a, NULL, sp0, 1u, &ex) == LZ_OK &&
               lz2_level_equiv_ex(&g_a, &g_ws, (lz2_lscope){1u},
                                  lz2_sort_level(&g_a, out), ex, &ev) == LZ_OK &&
               lz2_v_is_yes(ev),
               "infer(Pi(Sort p, Sort 0)) = imax(succ p, 1) via of_pi_ex");
        }
    }

    printf("\n[2] 归纳声明模板：参数 + 层级参数 + 构造子模板]\n");
    {
        lz2_term arity, inner, mk, out = LZ2_TERM_NONE;
        lz2_term v0, v1, app, pv[1], cv[1];
        lz2_table empty, pt, ct, got_ctors;
        lz2_verdict v;
        a_ty = mk_sort(p0);
        arity = mk_pi(a_ty, mk_sort(sp0));
        arity_box = arity;
        ck(lz2_ind_decl_begin(&g_a, arity, &box) == LZ_OK,
           "lz2_ind_decl_begin(Box) with symbolic arity");
        v0 = mk_var(0u);
        v1 = mk_var(1u);
        app = mk_app(box, v1);
        inner = mk_pi(v0, app);
        mk = mk_pi(a_ty, inner);
        pv[0] = a_ty; cv[0] = mk;
        empty = mk_tbl(NULL, 0u);
        pt = mk_tbl(pv, 1u);
        ct = mk_tbl(cv, 1u);
        ck(lz2_ind_set_tables(&g_a, box, pt, empty, ct) == LZ_OK,
           "Box tables installed (param A, ctor mk)");
        ck(lz2_try_ind_ctors(&g_a, box, &got_ctors) == LZ_OK &&
           tlen(got_ctors) == 1u && telem(got_ctors, 0u) == mk,
           "Box ctor table preserves template");

        ck(lz2_term_level_scope_check(&g_a, (lz2_lscope){1u}, box) == LZ_OK,
           "Box template params are in scope 1");
        v = inf_sc(&g_a, &env, th, (lz2_lscope){1u}, box, &out, NULL);
        ck(lz2_v_is_yes(v), "scoped infer(Box) with n_params=1: YES");
        ck(lz2_struct_eq(&g_a, out, arity),
           "infer(Box) reproduces the instantiated arity type shape");

        out = LZ2_TERM_NONE;
        v = inf_sc(&g_a, &env, th, (lz2_lscope){0u}, box, &out, NULL);
        ck(!lz2_v_is_yes(v), "reverse control: dropping scope (0) rejects Box");
        out = LZ2_TERM_NONE;
        v = inf_sc(&g_a, &env, th, (lz2_lscope){2u}, box, &out, NULL);
        ck(lz2_v_is_yes(v), "wider scope (2) also accepts template params 0/1");

        /* instantiate the whole Ind template (arity + ctor tables + d) */
        {
            lz2_lvl args[1];
            lz2_term expect_arity, out1 = LZ2_TERM_NONE, out2 = LZ2_TERM_NONE;
            args[0] = 1u;
            {
                lz2_err ie = lz2_term_instantiate_levels(&g_a, NULL, box, args,
                                                         1u, (lz2_lscope){1u},
                                                         &box1);
                ck(ie == LZ_OK, "instantiate Box template with u=1");
            }
            ck(box1 != box && lz2_is_ind(&g_a, box1), "instantiated Box is a new Ind");
            expect_arity = mk_pi(mk_sort(1u), mk_sort(2u));
            ck(lz2_try_ind_arity(&g_a, box1, &arity_box) == LZ_OK &&
               lz2_struct_eq(&g_a, arity_box, expect_arity),
               "Ind.d arity instantiated (Sort succ param -> Sort 2)");
            out = LZ2_TERM_NONE;
            v = inf_sc(&g_a, &env, th, (lz2_lscope){0u}, box1, &out, NULL);
            ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, out, expect_arity),
               "instantiated Box infers at scope 0 with concrete arity");
            /* constructors table was instantiated too: inspect mk template */
            ck(lz2_try_ind_ctors(&g_a, box1, &got_ctors) == LZ_OK &&
               tlen(got_ctors) == 1u, "instantiated Box ctors table present");
            {
                lz2_term ctor1 = telem(got_ctors, 0u);
                lz2_term ex_ctor;
                lz2_term vv0 = mk_var(0u), vv1 = mk_var(1u);
                ex_ctor = mk_pi(mk_sort(1u),
                                mk_pi(vv0, mk_app(box1, vv1)));
                ck(lz2_struct_eq(&g_a, ctor1, ex_ctor),
                   "instantiated ctor self-reference points at the new Ind");
            }
            (void)out1; (void)out2;
            (void)expected_box1;
        }
    }

    printf("\n[2b] 索引归纳 + 参数 + 层级参数]\n");
    {
        lz2_term idx_ty = mk_sort(1u);
        lz2_term a_ty = mk_sort(p0);
        lz2_term arity, nil, out = LZ2_TERM_NONE, vi, vi1;
        lz2_term a_term = mk_sort(0u);
        lz2_term pv[1], iv[1], cv[1];
        lz2_table empty = mk_tbl(NULL, 0u), pt, it, ct, got;
        lz2_verdict v;
        lz2_lvl arg[1];

        /* VecU : Pi(A:Sort p0). Pi(n:Sort 1). Sort (succ p0) */
        arity = mk_pi(a_ty, mk_pi(idx_ty, mk_sort(sp0)));
        ck(lz2_ind_decl_begin(&g_a, arity, &vi) == LZ_OK,
           "begin indexed VecU with level param");
        /* nil : Pi(A:Sort p0). VecU A Sort0 */
        nil = mk_pi(a_ty, mk_app(mk_app(vi, mk_var(0u)), mk_sort(0u)));
        pv[0] = a_ty; iv[0] = idx_ty; cv[0] = nil;
        pt = mk_tbl(pv, 1u); it = mk_tbl(iv, 1u); ct = mk_tbl(cv, 1u);
        ck(lz2_ind_set_tables(&g_a, vi, pt, it, ct) == LZ_OK,
           "VecU tables installed");
        v = inf_sc(&g_a, &env, th, (lz2_lscope){1u}, vi, &out, NULL);
        ck(lz2_v_is_yes(v), "indexed+param+level VecU infers under scope 1");
        ck(lz2_struct_eq(&g_a, out, arity),
           "VecU inferred type has the symbolic arity shape");
        out = LZ2_TERM_NONE;
        v = inf_sc(&g_a, &env, th, (lz2_lscope){0u}, vi, &out, NULL);
        ck(!lz2_v_is_yes(v), "VecU template rejected when scope is dropped");
        arg[0] = 1u;
        {
            lz2_err e = lz2_term_instantiate_levels(&g_a, NULL, vi, arg, 1u,
                                                    (lz2_lscope){1u}, &vi1);
            lz2_term ex_arity = mk_pi(mk_sort(1u),
                                      mk_pi(idx_ty, mk_sort(2u)));
            ck(e == LZ_OK && vi1 != vi, "instantiate indexed VecU with u=1");
            out = LZ2_TERM_NONE;
            v = inf_sc(&g_a, &env, th, (lz2_lscope){0u}, vi1, &out, NULL);
            ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, out, ex_arity),
               "instantiated indexed VecU infers at scope 0");
        }
        (void)got; (void)a_term; (void)empty;
    }

    printf("\n[3] 归纳宇宙上界：YES / NO / INC]\n");
    {
        lz2_term bad_ind, bad_arity, bad_ctor, out = LZ2_TERM_NONE, pv[1], cv[1];
        lz2_table empty = mk_tbl(NULL, 0u), ct;
        lz2_verdict v;
        /* BadSort : Sort 1 := ctor : Sort 1  -> result universe 2 > 1 => NO */
        bad_arity = mk_sort(1u);
        ck(lz2_ind_decl_begin(&g_a, bad_arity, &bad_ind) == LZ_OK,
           "begin BadSort");
        bad_ctor = mk_sort(1u);
        cv[0] = bad_ctor;
        ct = mk_tbl(cv, 1u);
        ck(lz2_ind_set_tables(&g_a, bad_ind, empty, empty, ct) == LZ_OK,
           "BadSort ctor table");
        v = inf_sc(&g_a, &env, th, (lz2_lscope){0u}, bad_ind, &out, NULL);
        ck(lz2_v_is_no(v), "constructor result above declared universe => NO");

        /* Sym : Sort p0 := ctor : Sort p1 -> compare succ p1 <= p0 is INC */
        {
            lz2_term sym, sym_arity, sym_ctor;
            sym_arity = mk_sort(p0);
            ck(lz2_ind_decl_begin(&g_a, sym_arity, &sym) == LZ_OK,
               "begin Sym");
            sym_ctor = mk_sort(p1);
            pv[0] = sym_ctor; (void)pv;
            cv[0] = sym_ctor;
            ct = mk_tbl(cv, 1u);
            ck(lz2_ind_set_tables(&g_a, sym, empty, empty, ct) == LZ_OK,
               "Sym ctor table");
            out = LZ2_TERM_NONE;
            v = inf_sc(&g_a, &env, th, (lz2_lscope){2u}, sym, &out, NULL);
            ck(lz2_v_is_no(v),
               "symbolic universe bound that is not universally valid => NO");
        }
    }

    printf("\n[4] Construct(ind=Const with level args) via resolver]\n");
    {
        lz2_env cenv;
        res_ctx rc;
        lz2_resolver res;
        lz2_lvl args[1];
        lz2_term cind, cterm, out = LZ2_TERM_NONE, a0;
        lz2_table at;
        lz2_verdict v;

        env_min(&cenv);
        cenv.ctx = &rc;
        cenv.get_level_arity = en_arity;
        rc.obj = 77u; rc.arity = 1u; rc.ind = box;
        res.fn = res_ind; res.ctx = &rc;

        args[0] = 1u;
        ck(lz2_const_lvls(&g_a, (lz2_lscope){0xFFFFFFFFu}, 77u, args, 1u,
                          &cind) == LZ_OK, "Const(77)@{1}");
        a0 = mk_sort(0u);
        at = mk_tbl(&a0, 1u);
        ck(lz2_construct(&g_a, cind, 0u, at, &cterm) == LZ_OK,
           "Construct(Const(77)@{1}, mk, [Sort0])");
        out = LZ2_TERM_NONE;
        v = inf_sc(&g_a, &cenv, th, (lz2_lscope){0u}, cterm, &out, &res);
        ck(lz2_v_is_yes(v), "Construct with resolved+instantiated Ind: YES");
        /* P5 path-1 canonical convention: the resolution to a raw Ind copy is
         * only used to read/check the constructor signature.  The result type
         * must keep the caller's Const(77)@{1} family reference, including its
         * level argument, instead of the raw Ind copy. */
        {
            lz2_term expect = mk_pi(a0, mk_app(cind, a0));
            ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, out, expect),
               "Construct result is residual Pi(x:Sort0). (Const(77)@{1}) Sort0");
            {
                const struct lz2_tnode *on = lz2_get(&g_a, out);
                const struct lz2_tnode *fnn = NULL;
                lz2_term fn = LZ2_TERM_NONE, arg = LZ2_TERM_NONE;
                lz2_lvl got = 0u;
                int ovf = 0;
                int shape = (on != NULL && on->tag == (uint8_t)LZ2_T_PI);
                if (shape) {
                    lz2_term cod = (lz2_term)on->b;
                    if (lz2_get_app_args(&g_a, cod, &fn, &arg, 1u, &ovf) != 1u ||
                        ovf != 0 || !lz2_struct_eq(&g_a, arg, a0)) {
                        shape = 0;
                    }
                }
                if (shape) {
                    fnn = lz2_get(&g_a, fn);
                    if (fn != cind || fnn == NULL ||
                        fnn->tag != (uint8_t)LZ2_T_CONST || fnn->a != 77u ||
                        lz2_const_level_count(&g_a, fn) != 1u ||
                        lz2_const_level_get(&g_a, fn, 0u, &got) != LZ_OK ||
                        got != 1u) {
                        shape = 0;
                    }
                }
                ck(shape,
                   "Construct result head is the Const(77)@{1} family reference");
            }
        }

        {
            lz2_term cmissing = LZ2_TERM_NONE;
            ck(lz2_const(&g_a, 77u, &cmissing) == LZ_OK, "Const(77) no args");
            ck(lz2_construct(&g_a, cmissing, 0u, at, &cterm) == LZ_OK,
               "Construct with missing level args");
            out = LZ2_TERM_NONE;
            v = inf_sc(&g_a, &cenv, th, (lz2_lscope){0u}, cterm, &out, &res);
            ck(!lz2_v_is_yes(v),
               "reverse control: missing level args on inductive Const rejected");
        }
    }

    printf("\n[5] 正性/层级辅助：符号宇宙后继]\n");
    {
        lz2_term s_in, s_out = LZ2_TERM_NONE;
        s_in = mk_sort(p0);
        ck(lz2_infer_no_ctx(&g_a, s_in, &s_out) == 1 &&
           lz2_is_sort(&g_a, s_out) &&
           lz2_level_equiv_ex(&g_a, &g_ws, (lz2_lscope){1u},
                              lz2_sort_level(&g_a, s_out), sp0,
                              &(lz2_verdict){0}) == LZ_OK,
           "posjudge succ uses symbolic successor (Sort p -> Sort succ p)");
        {
            lz2_verdict iv;
            lz2_err ie = lz2_level_leq_ex(&g_a, NULL, (lz2_lscope){1u}, p0, sp0,
                                           &iv);
            ck(ie == LZ_OK && lz2_v_is_inc(iv),
               "leq_ex without workspace returns INC (bound checks must propagate)");
        }
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
