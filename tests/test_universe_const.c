/* test_universe_const.c -- P4: Const level arguments, environment arity,
 * template instantiation, infer/whnf/conv and delta signatures.
 */
#include "conv.h"
#include "infer.h"
#include "level.h"
#include "name_eval.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"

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
static union { uint64_t align; unsigned char b[BUF_BYTES]; } g_clone_buf;
static lz2_arena g_a;
static lz2_arena g_b;
static unsigned char g_thbuf[LZ2_THETA_MAX_BYTES];

typedef struct {
    uint32_t obj;
    uint32_t arity;
    lz2_term type_tmpl;
    lz2_term body_tmpl;
    int has_body;
    int transparent;
} cdecl_t;

typedef struct {
    cdecl_t d[16];
    int n;
    int arity_mode;   /* 0 = normal, 1 = return MISSING */
} tenv_t;

static tenv_t g_te;
static ne_node g_ne_nodes[20000];
static char g_ne_names[65536];

static cdecl_t *te_find(uint32_t obj)
{
    int i;
    for (i = 0; i < g_te.n; i += 1) if (g_te.d[i].obj == obj) return &g_te.d[i];
    return NULL;
}

static lz2_lookup te_type(void *ctx, uint32_t obj, lz2_term *out)
{
    cdecl_t *d;
    (void)ctx;
    if (out == NULL) return LZ2_LOOKUP_MISSING;
    d = te_find(obj);
    if (d == NULL || d->type_tmpl == LZ2_TERM_NONE) return LZ2_LOOKUP_MISSING;
    *out = d->type_tmpl;
    return LZ2_LOOKUP_OK;
}

static lz2_lookup te_body(void *ctx, uint32_t obj, lz2_term *out)
{
    cdecl_t *d;
    (void)ctx;
    if (out == NULL) return LZ2_LOOKUP_MISSING;
    d = te_find(obj);
    if (d == NULL) return LZ2_LOOKUP_MISSING;
    if (!d->has_body) return LZ2_LOOKUP_NO_BODY;
    *out = d->body_tmpl;
    return LZ2_LOOKUP_OK;
}

static int te_trans(void *ctx, uint32_t obj)
{
    cdecl_t *d;
    (void)ctx;
    d = te_find(obj);
    return (d != NULL) ? d->transparent : 0;
}

static lz2_lookup te_arity(void *ctx, uint32_t obj, uint32_t *out)
{
    cdecl_t *d;
    (void)ctx;
    if (out == NULL) return LZ2_LOOKUP_MISSING;
    if (g_te.arity_mode == 1) return LZ2_LOOKUP_MISSING;
    d = te_find(obj);
    if (d == NULL) return LZ2_LOOKUP_MISSING;
    *out = d->arity;
    return LZ2_LOOKUP_OK;
}

static uint32_t te_height(void *ctx, uint32_t obj) { (void)ctx; (void)obj; return 0u; }

static void env_setup(lz2_env *e, int with_arity)
{
    memset(e, 0, sizeof *e);
    e->get_type = te_type;
    e->get_body = te_body;
    e->is_transparent = te_trans;
    e->get_height = te_height;
    e->get_level_arity = with_arity ? te_arity : NULL;
    e->get_recursor = NULL;
    e->get_recursor_rule = NULL;
    e->is_well_founded = NULL;
    e->ctx = &g_te;
}

static lz2_lvl P(uint32_t i)
{
    lz2_lvl l = 0u;
    ck(lz2_level_param(&g_a, i, &l) == LZ_OK, "param");
    return l;
}
static lz2_lvl S(lz2_lvl l)
{
    lz2_lvl o = 0u;
    ck(lz2_level_succ_ex(&g_a, l, &o) == LZ_OK, "succ");
    return o;
}
static lz2_lvl MX(lz2_lvl u, lz2_lvl v)
{
    lz2_lvl o = 0u;
    ck(lz2_level_max_ex(&g_a, u, v, &o) == LZ_OK, "max");
    return o;
}
static lz2_term MkSort(lz2_lvl l)
{
    lz2_term t = 0u;
    ck(lz2_sort(&g_a, l, &t) == LZ_OK, "sort");
    return t;
}
static lz2_term MkConst(uint32_t obj, const lz2_lvl *args, uint32_t n)
{
    lz2_term t = 0u;
    lz2_lscope sc;
    sc.n_params = 0xFFFFFFFFu;
    ck(lz2_const_lvls(&g_a, sc, obj, args, n, &t) == LZ_OK, "const_lvls");
    return t;
}
static lz2_term MkLegacyConst(uint32_t obj)
{
    lz2_term t = 0u;
    ck(lz2_const(&g_a, obj, &t) == LZ_OK, "legacy const");
    return t;
}
static lz2_term MkPi(lz2_term dom, lz2_term cod)
{
    lz2_term t = 0u;
    ck(lz2_pi(&g_a, dom, cod, 0u, &t) == LZ_OK, "pi");
    return t;
}

static lz2_verdict inf(lz2_arena *a, const lz2_env *env, lz2_theta *th,
                       lz2_term t, lz2_term *out)
{
    lz2_delta d;
    uint32_t db[32];
    lz2_delta_init(&d, db, 32u);
    return lz2_infer(a, env, th, &d, lz2_fuel_default(), t, out, NULL);
}

static lz2_verdict whnf1(lz2_arena *a, const lz2_env *env, lz2_delta *d,
                         lz2_term t, lz2_term *out)
{
    return lz2_whnf_conv(a, env, d, lz2_fuel_default(), t, out, NULL);
}

static lz2_verdict conv1(const lz2_env *env, lz2_term t, lz2_term u)
{
    lz2_delta d;
    uint32_t db[32];
    lz2_fuel f = lz2_fuel_default();
    lz2_conv_hooks h;
    memset(&h, 0, sizeof h);
    h.fuel = &f;
    lz2_delta_init(&d, db, 32u);
    return lz2_conv(&g_a, env, &d, &h, t, u);
}

int main(void)
{
    lz2_env env, env_no;
    lz2_theta *th;
    lz2_lvl p0, p1, s_p0;
    lz2_term sort1, sort0, s_succ_p0;
    lz2_term U_ty, F_ty, F_body, G_ty, G_body, O_ty, Pair_ty, A0_ty, A0_body;
    lz2_term nested, N_ty;

    printf("universe-const 测试\n");
    printf("==============================\n\n");

    ck(lz2_arena_init_ex(&g_a, g_buf.b, BUF_BYTES, 4096u, 1024u, 128u) == LZ_OK,
       "arena init_ex");
    th = lz2_theta_placement_new(g_thbuf);
    ck(th != NULL, "theta placement new");

    p0 = P(0u);
    p1 = P(1u);
    s_p0 = S(p0);
    sort1 = MkSort(1u);
    sort0 = MkSort(0u);
    s_succ_p0 = MkSort(s_p0);       /* Sort (succ param0) */
    U_ty = s_succ_p0;               /* U@{u} : Sort (succ u) */
    F_ty = sort1;
    F_body = sort0;                 /* ignores u */
    G_ty = sort1;
    G_body = s_succ_p0;             /* depends on u */
    O_ty = sort1;

    /* Pair@{a,b} : Pi(A : Sort a). Sort b */
    {
        lz2_term d = MkSort(p0), c = MkSort(p1);
        Pair_ty = MkPi(d, c);
    }
    A0_ty = sort1;
    A0_body = sort0;

    /* Nested Const template: obj 77 @ {param0, succ param0} */
    {
        lz2_lvl na[2];
        lz2_lscope sc;
        lz2_term nc = 0u;
        na[0] = p0; na[1] = s_p0;
        sc.n_params = 2u;
        ck(lz2_const_lvls(&g_a, sc, 77u, na, 2u, &nc) == LZ_OK,
           "nested Const template");
        nested = nc;
        N_ty = nc;
    }

    memset(&g_te, 0, sizeof g_te);
    g_te.n = 7;
    g_te.d[0] = (cdecl_t){1u, 1u, U_ty, 0u, 0, 0};
    g_te.d[1] = (cdecl_t){2u, 1u, F_ty, F_body, 1, 1};
    g_te.d[2] = (cdecl_t){3u, 1u, G_ty, G_body, 1, 1};
    g_te.d[3] = (cdecl_t){4u, 1u, O_ty, 0u, 0, 0};
    g_te.d[4] = (cdecl_t){6u, 2u, Pair_ty, 0u, 0, 0};
    g_te.d[5] = (cdecl_t){8u, 0u, A0_ty, A0_body, 1, 1};
    g_te.d[6] = (cdecl_t){9u, 1u, N_ty, 0u, 0, 0};
    env_setup(&env, 1);
    env_setup(&env_no, 0);

    /* ---------------- 1. Const level API ---------------- */
    printf("[1] Const 实参链 API]\n");
    {
        lz2_lvl args[2];
        lz2_term t = 0u, t2 = 0u, legacy, empty = 0u;
        lz2_lvl lv = 0u, buf[4];
        uint32_t n = 0u;
        args[0] = 0u; args[1] = 2u;
        t = MkConst(50u, args, 2u);
        ck(lz2_const_level_count(&g_a, t) == 2u, "count of 2 arguments");
        ck(lz2_const_level_get(&g_a, t, 0u, &lv) == LZ_OK && lv == 0u,
           "argument 0");
        ck(lz2_const_level_get(&g_a, t, 1u, &lv) == LZ_OK && lv == 2u,
           "argument 1");
        ck(lz2_const_level_get(&g_a, t, 2u, &lv) == LZ_E_BAD_REF,
           "out-of-range argument rejected");
        ck(lz2_try_const_levels(&g_a, t, buf, 4u, &n) == LZ_OK && n == 2u &&
           buf[0] == 0u && buf[1] == 2u, "try_const_levels copies in order");
        n = 0u;
        ck(lz2_try_const_levels(&g_a, t, buf, 1u, &n) == LZ_E_ARENA_FULL &&
           n == 2u, "too-small buffer reports ARENA_FULL with count");
        t2 = MkConst(50u, args, 2u);
        ck(lz2_const_level_signature(&g_a, t) ==
           lz2_const_level_signature(&g_a, t2) &&
           lz2_const_level_signature(&g_a, t) != 0u,
           "same level arguments have the same signature");
        args[1] = 3u;
        t2 = MkConst(50u, args, 2u);
        ck(lz2_const_level_signature(&g_a, t) !=
           lz2_const_level_signature(&g_a, t2),
           "different level arguments have different signatures");
        legacy = MkLegacyConst(50u);
        ck(lz2_const_level_count(&g_a, legacy) == 0u &&
           lz2_const_level_signature(&g_a, legacy) == 0u,
           "legacy Const has no arguments/signature");
        ck(lz2_const_lvls(&g_a, (lz2_lscope){1u}, 50u, NULL, 0u, &empty) == LZ_OK,
           "explicit empty argument list");
        ck(lz2_const_level_count(&g_a, empty) == 0u, "explicit empty list count 0");
        ck(lz2_const_level_get(&g_a, sort0, 0u, &lv) == LZ_E_BAD_REF,
           "non-Const rejected by level getter");
        {
            lz2_lvl bad[1];
            lz2_term bt = 0u;
            bad[0] = p1;
            ck(lz2_const_lvls(&g_a, (lz2_lscope){1u}, 50u, bad, 1u, &bt) ==
               LZ_E_BAD_REF, "scope check rejects param 1 under scope 1");
        }
    }

    /* ---------------- 2. instantiate levels ---------------- */
    printf("\n[2] lz2_term_instantiate_levels]\n");
    {
        lz2_lvl args[2];
        lz2_term tmpl, out = 0u, expect, before;
        uint32_t n0, n1;
        /* Sort (max param0 (succ param1)) with args [0,1] -> Sort 2 */
        {
            lz2_lvl lv = MX(p0, S(p1));
            tmpl = MkSort(lv);
        }
        args[0] = 0u; args[1] = 1u;
        ck(lz2_term_instantiate_levels(&g_a, NULL, tmpl, args, 2u,
                                       (lz2_lscope){2u}, &out) == LZ_OK,
           "instantiate Sort template");
        expect = MkSort(2u);
        ck(lz2_struct_eq(&g_a, out, expect),
           "Sort template instantiated to Sort 2");
        /* nested Const arguments */
        args[0] = 0u; args[1] = 1u;
        ck(lz2_term_instantiate_levels(&g_a, NULL, nested, args, 2u,
                                       (lz2_lscope){2u}, &out) == LZ_OK,
           "instantiate nested Const");
        {
            lz2_lvl la = 0u, lb = 0u;
            ck(lz2_const_level_count(&g_a, out) == 2u &&
               lz2_const_level_get(&g_a, out, 0u, &la) == LZ_OK && la == 0u &&
               lz2_const_level_get(&g_a, out, 1u, &lb) == LZ_OK && lb == 1u,
               "nested Const arguments substituted");
        }
        /* no-param template returns the same handle without allocation */
        before = MkSort(3u);
        {
            uint32_t nt0 = g_a.nterms;
            out = 0u;
            ck(lz2_term_instantiate_levels(&g_a, NULL, before, NULL, 0u,
                                           (lz2_lscope){0u}, &out) == LZ_OK &&
               out == before && g_a.nterms == nt0,
               "no-param template is returned unchanged (no allocation)");
        }
        /* scope/arity errors */
        {
            lz2_lvl badargs[1];
            badargs[0] = 0u;
            out = 0u;
            ck(lz2_term_instantiate_levels(&g_a, NULL, tmpl, badargs, 1u,
                                           (lz2_lscope){2u}, &out) == LZ_E_BAD_REF,
               "argument count != template scope rejected");
            out = 0u;
            ck(lz2_term_instantiate_levels(&g_a, NULL, tmpl, badargs, 1u,
                                           (lz2_lscope){1u}, &out) == LZ_E_BAD_REF,
               "out-of-range template param rejected");
        }
        (void)n0; (void)n1;
    }

    /* ---------------- 3. environment arity + infer ---------------- */
    printf("\n[3] infer(Const)：arity 0/1/2、缺/多参数]\n");
    {
        lz2_lvl args[2], lv = 0u;
        lz2_term t, ty = 0u, expected;
        lz2_verdict v;
        /* arity 0 */
        t = MkLegacyConst(8u);
        v = inf(&g_a, &env, th, t, &ty);
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, ty) &&
           lz2_sort_level(&g_a, ty) == 1u, "arity 0 legacy Const infers");
        /* arity 1, missing args */
        t = MkLegacyConst(1u);
        v = inf(&g_a, &env, th, t, &ty);
        ck(!lz2_v_is_yes(v), "arity 1 missing arguments is not accepted");
        /* arity 1, too many args */
        args[0] = 0u; args[1] = 1u;
        t = MkConst(1u, args, 2u);
        v = inf(&g_a, &env, th, t, &ty);
        ck(!lz2_v_is_yes(v), "arity 1 with two arguments is not accepted");
        /* arity 1, correct arg 1 -> Sort 2 */
        args[0] = 1u;
        t = MkConst(1u, args, 1u);
        v = inf(&g_a, &env, th, t, &ty);
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, ty) &&
           lz2_sort_level(&g_a, ty) == 2u,
           "arity 1 template instantiated: U@{1} : Sort 2");
        args[0] = 0u;
        t = MkConst(1u, args, 1u);
        v = inf(&g_a, &env, th, t, &ty);
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, ty) &&
           lz2_sort_level(&g_a, ty) == 1u,
           "arity 1 template instantiated: U@{0} : Sort 1");
        /* arity 2: Pair@{0,2} : Pi(Sort0, Sort2) */
        args[0] = 0u; args[1] = 2u;
        t = MkConst(6u, args, 2u);
        v = inf(&g_a, &env, th, t, &ty);
        expected = MkPi(MkSort(0u), MkSort(2u));
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, ty, expected),
           "arity 2 template instantiated: Pair@{0,2}");
        /* missing arity callback => arity 0 => arguments rejected */
        t = MkConst(1u, args, 1u);
        v = inf(&g_a, &env_no, th, t, &ty);
        ck(!lz2_v_is_yes(v), "environment without arity rejects argued Const");
        /* arity callback failure is not arity 0 */
        g_te.arity_mode = 1;
        t = MkLegacyConst(1u);
        v = inf(&g_a, &env, th, t, &ty);
        ck(!lz2_v_is_yes(v), "arity query failure is not treated as arity 0");
        g_te.arity_mode = 0;
        /* type template with nested Const args */
        args[0] = 2u;
        t = MkConst(9u, args, 1u);
        v = inf(&g_a, &env, th, t, &ty);
        ck(lz2_v_is_yes(v) && lz2_is_const(&g_a, ty) &&
           lz2_const_level_count(&g_a, ty) == 2u &&
           lz2_const_level_get(&g_a, ty, 0u, &lv) == LZ_OK && lv == 2u &&
           lz2_const_level_get(&g_a, ty, 1u, &lv) == LZ_OK && lv == 3u,
           "infer type template instantiates nested Const arguments");
    }

    /* ---------------- 4. whnf template instantiation ---------------- */
    printf("\n[4] whnf(Const) 模板实例化与 Δ]\n");
    {
        lz2_lvl args[2];
        lz2_term t, out = 0u;
        lz2_verdict v;
        lz2_delta d;
        uint32_t db[32];
        /* body ignores universe: F@{0} and F@{1} both reduce to Sort 0 */
        args[0] = 0u;
        t = MkConst(2u, args, 1u);
        lz2_delta_init(&d, db, 32u);
        v = whnf1(&g_a, &env, &d, t, &out);
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out) &&
           lz2_sort_level(&g_a, out) == 0u, "F@{0} unfolds to Sort 0");
        args[0] = 1u;
        t = MkConst(2u, args, 1u);
        lz2_delta_init(&d, db, 32u);
        v = whnf1(&g_a, &env, &d, t, &out);
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out) &&
           lz2_sort_level(&g_a, out) == 0u, "F@{1} unfolds to Sort 0");
        /* body depends on universe: G@{0}->Sort1, G@{1}->Sort2, same delta */
        {
            lz2_term g0, g1, out0 = 0u, out1 = 0u, out2 = 0u;
            args[0] = 0u; g0 = MkConst(3u, args, 1u);
            args[0] = 1u; g1 = MkConst(3u, args, 1u);
            lz2_delta_init(&d, db, 32u);
            v = whnf1(&g_a, &env, &d, g0, &out0);
            ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out0) &&
               lz2_sort_level(&g_a, out0) == 1u,
               "G@{0} unfolds to Sort 1");
            v = whnf1(&g_a, &env, &d, g1, &out1);
            ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out1) &&
               lz2_sort_level(&g_a, out1) == 2u,
               "same delta, G@{1} still unfolds to Sort 2");
            /* same signature on a fresh Const node is blocked by delta */
            args[0] = 0u;
            g0 = MkConst(3u, args, 1u);
            v = whnf1(&g_a, &env, &d, g0, &out2);
            ck(lz2_v_is_yes(v) && lz2_is_const(&g_a, out2),
               "same object+signature already in delta is not unfolded again");
        }
        /* missing args in whnf: error/INC, never silently unfold template */
        t = MkLegacyConst(3u);
        lz2_delta_init(&d, db, 32u);
        v = whnf1(&g_a, &env, &d, t, &out);
        ck(!lz2_v_is_yes(v), "whnf missing level args is not YES");
    }

    /* ---------------- 5. conv of Const with level args ---------------- */
    printf("\n[5] conv(Const)：对象号 + 实参三值，体忽略/依赖宇宙]\n");
    {
        lz2_lvl args0[1], args1[1];
        lz2_term o0, o0b, o1, f0, f1, g0, g1, bad;
        lz2_verdict v;
        args0[0] = 0u; args1[0] = 1u;
        o0 = MkConst(4u, args0, 1u);
        o0b = MkConst(4u, args0, 1u);
        o1 = MkConst(4u, args1, 1u);
        ck(lz2_v_is_yes(conv1(&env, o0, o0b)),
           "opaque Const same object and args: YES");
        ck(lz2_v_is_no(conv1(&env, o0, o1)),
           "opaque Const same object different args: NO");
        /* equivalent arguments by normalization: 0 vs raw imax param0 0 */
        {
            lz2_lvl raw = 0u;
            lz2_term t1, t2;
            lz2_lvl a0[1], a1[1];
            ck(lz2_level_node_new(&g_a, LZ2_LV_IMAX, p0, 0u, &raw) == LZ_OK,
               "raw imax parameter node");
            a0[0] = 0u; a1[0] = raw;
            t1 = MkConst(4u, a0, 1u);
            t2 = MkConst(4u, a1, 1u);
            ck(lz2_v_is_yes(conv1(&env, t1, t2)),
               "level arguments compared by definitional equivalence");
        }
        f0 = MkConst(2u, args0, 1u);
        f1 = MkConst(2u, args1, 1u);
        ck(lz2_v_is_yes(conv1(&env, f0, f1)),
           "body ignores universe: F@{0} == F@{1}");
        g0 = MkConst(3u, args0, 1u);
        g1 = MkConst(3u, args1, 1u);
        ck(lz2_v_is_no(conv1(&env, g0, g1)),
           "body depends on universe: G@{0} != G@{1}");
        /* missing args => INC, not YES/NO (two distinct Const nodes so the
         * handle-identity shortcut cannot answer) */
        bad = MkLegacyConst(4u);
        {
            lz2_term bad2 = MkLegacyConst(4u);
            v = conv1(&env, bad, bad2);
            ck(lz2_v_is_inc(v), "conv with missing level args is INC, not NO/YES");
            v = conv1(&env, bad, bad);
            ck(lz2_v_is_inc(v),
               "conv reflexive shortcut does not accept missing level args");
        }
        /* different object numbers are still not equal */
        ck(lz2_v_is_no(conv1(&env, MkConst(4u, args0, 1u),
                             MkConst(1u, args0, 1u))),
           "different object numbers are NO");
    }

    /* ---------------- 6. clone preserves Const level arguments ---------------- */
    printf("\n[6] clone 保留 Const 实参链与模板]\n");
    {
        lz2_lvl args[2];
        lz2_term t, ty = 0u;
        lz2_verdict v;
        args[0] = 1u; args[1] = 2u;
        t = MkConst(6u, args, 2u);
        ck(lz2_arena_clone(&g_b, g_clone_buf.b, BUF_BYTES, &g_a) == LZ_OK,
           "arena clone");
        ck(lz2_arena_invariant(&g_b) == LZ_OK, "cloned arena invariant");
        ck(lz2_const_level_count(&g_b, t) == 2u, "cloned Const keeps 2 arguments");
        {
            lz2_lvl la = 0u, lb = 0u;
            ck(lz2_const_level_get(&g_b, t, 0u, &la) == LZ_OK && la == 1u &&
               lz2_const_level_get(&g_b, t, 1u, &lb) == LZ_OK && lb == 2u,
               "cloned Const keeps argument values");
        }
        /* infer in the clone using the same template term handles */
        v = inf(&g_b, &env, th, t, &ty);
        {
            lz2_term d = 0u, c = 0u, ex = 0u;
            lz2_term s1 = 0u, s2 = 0u;
            ck(lz2_sort(&g_b, 1u, &s1) == LZ_OK &&
               lz2_sort(&g_b, 2u, &s2) == LZ_OK &&
               lz2_pi(&g_b, s1, s2, 0u, &ex) == LZ_OK, "expected Pi in clone");
            (void)d; (void)c;
            ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_b, ty, ex),
               "template instantiation works after clone");
        }
    }

    /* ---------------- 7. name evaluator crosscheck ---------------- */
    printf("\n[7] name_eval 同步：Const 层级实参与实例化]\n");
    {
        ne_arena na;
        lz2_lvl args[1];
        lz2_term t;
        ck(ne_init(&na, g_ne_nodes, 20000u, g_ne_names, sizeof g_ne_names) == LZ_OK,
           "name arena init");
        args[0] = 0u;
        t = MkConst(2u, args, 1u);
        ck(ne_crosscheck(&g_a, &na, &env, t, NULL) == LZ_OK,
           "name/index agree on F@{0}");
        args[0] = 1u;
        t = MkConst(3u, args, 1u);
        ck(ne_crosscheck(&g_a, &na, &env, t, NULL) == LZ_OK,
           "name/index agree on G@{1}");
        args[0] = 1u;
        t = MkConst(4u, args, 1u);
        ck(ne_crosscheck(&g_a, &na, &env, t, NULL) == LZ_OK,
           "name/index agree on opaque Const with level args");
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
