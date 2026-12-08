#include "infer.h"
#include "sig.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"
#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 20];
static _Alignas(8) unsigned char g_thstore[LZ2_THETA_MAX_BYTES];
static lz2_term g_tt[64];
static uint32_t g_nn[64];
static lz2_term g_bind = 0;

static lz2_term srt(lz2_level l) { lz2_term t = 0; (void)lz2_sort(&g_a, l, &t); return t; }
static lz2_term vvar(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }
static lz2_term lam2(lz2_term d, lz2_term b) { lz2_term t = 0; (void)lz2_lam(&g_a, d, b, 0u, &t); return t; }
static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t; uint32_t i;
    t.mark = (size_t)-1; t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    return t;
}
static lz2_lookup gty(void *c, uint32_t o, lz2_term *out) { (void)c; (void)o; (void)out; return LZ2_LOOKUP_MISSING; }
static lz2_lookup gbd(void *c, uint32_t o, lz2_term *out) { (void)c; (void)out; return (o == 900u) ? LZ2_LOOKUP_NO_BODY : LZ2_LOOKUP_MISSING; }
static int gtr(void *c, uint32_t o) { (void)c; (void)o; return 0; }
static uint32_t ght(void *c, uint32_t o) { (void)c; (void)o; return 0u; }
static lz2_verdict rfn(void *c, uint32_t id, lz2_term *out)
{
    (void)c;
    if (id != 900u) return lz2_v_no();
    *out = g_bind;
    return lz2_v_yes();
}

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

int main(void)
{
    lz2_theta *th;
    lz2_delta dl;
    uint32_t dbuf[64];
    lz2_term vc = 0, mot = 0, cs = 0, out = 0;
    lz2_term empty[1], cb[1], bs[1];
    lz2_env env;
    lz2_resolver r;
    lz2_fuel f;
    lz2_verdict v;
    lz2_err e;
    uint32_t d = 0u;

    printf("LevelZero 内核 v2 · 零参数归纳的 Case（D3 的判据）\n");
    printf("==============================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u);
    th = lz2_theta_placement_new(g_thstore);
    ck(th != NULL, "\u0398 placement_new");
    if (th == NULL) { printf("PASS 0/1\n"); return 1; }
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    lz2_delta_init(&dl, dbuf, 64u);

    e = lz2_const(&g_a, 900u, &vc);
    ck(e == LZ_OK, "\u5e38\u91cf Const(900)");

    /* Ind(params=[], indices=[], ctors=[Const900]) —— Bool 形态 */
    empty[0] = LZ2_TERM_NONE;
    cb[0] = vc;
    e = lz2_ind_indexed(&g_a, tbl(empty, 0u), tbl(empty, 0u), tbl(cb, 1u), &g_bind);
    ck(e == LZ_OK, "Bool \u5f62\u6001 Ind \u5efa\u6210\uff080 params / 0 indices / 1 ctor\uff09");
    ck(g_bind != LZ2_TERM_NONE, "Ind \u53e5\u67c4\u6709\u6548");

    /* \u0398 = [w : Const900]\uff08\u88f8\u5e38\u91cf\uff0c\u4e0d\u662f\u5e94\u7528\u4e32\uff09 */
    e = lz2_theta_push_ex(&g_a, th, vc, 0u, &d);
    ck(e == LZ_OK && d == 1u, "\u0398 = [w : Const900]\uff08\u6df1\u5ea6 1\uff09");

    /* motive = \u03bb(w : Const900). \u03bb(y : Prop). Prop
     *   \u21d2 m_w = \u03a0(w:Const900). \u03a0(y:Prop). Sort1
     *   \u21d2 n_indices=0\uff0c\u2175 \u5265 1 \u5c42 \u21d2 body = Sort1 \u21d2 T_k = Sort1
     *   \u21d2 n_binds=0 \u21d2 want = \u03a0^0. T_k = Sort1
     *   \u21d2 **\u5206\u652f\u5fc5\u987b\u662f\u7c7b\u578b\u4e3a Sort1 \u7684\u88f8\u9879**\uff08Sort 0\uff09\uff0c\u4e0d\u662f \u03bb\uff01 */
    mot = lam2(vc, srt(1u))   /* R612：去一层 Π（正确深度，audit #593 D-1） */;
    bs[0] = srt(0u);
    e = lz2_case(&g_a, mot, vvar(0u), tbl(bs, 1u), &cs);
    ck(e == LZ_OK, "Bool \u5f62\u6001 Case \u5efa\u6210");
    if (e != LZ_OK) { printf("PASS %d/%d\n", g_pass, g_pass + g_fail); return 1; }

    env.get_type = gty;
    env.get_body = gbd;
    env.is_transparent = gtr;
    env.get_height = ght;
    env.ctx = NULL;
    r.fn = rfn;
    r.ctx = NULL;
    f = lz2_fuel_default();

    /* \u2605\u2605 D3 \u7684\u6838\u5fc3\u5224\u636e */
    v = lz2_infer_r(&g_a, &env, th, &dl, f, cs, &out, NULL, &r);
    ck(lz2_v_is_yes(v),
       "**infer(\u96f6\u53c2\u6570\u5f52\u7eb3\u7684 Case) = YES**"
       "\uff08\u4fee\u524d AUTO \u5206\u652f\u4e0d\u95ee\u89e3\u6790\u5668 \u21d2 STUCK\uff09");
    if (lz2_v_is_yes(v)) {
        ck(lz2_get_app_num_args(&g_a, out) == 1u,
           "\u96f6\u7d22\u5f15 \u21d2 `App(motive, scrut)`\uff081 \u4e2a\u5e94\u7528\u53c2\u6570\uff09");
    } else {
        printf("  verdict: %s", lz2_v_is_no(v) ? "NO" : "INC");
        if (lz2_v_has_err(v)) printf("   err=%s", lz2_err_name(v.err));
        if (lz2_v_is_inc(v)) printf("   cut=%d", (int)v.cut);
        printf("\n");
    }

    /* \u65e0\u89e3\u6790\u5668 \u21d2 \u56de\u9000\u5230\u539f\u884c\u4e3a\uff08\u96f6\u884c\u4e3a\u53d8\u5316\u7684\u8bc1\u636e\uff09 */
    {
        lz2_term o2 = 0;
        lz2_fuel f2 = lz2_fuel_default();
        lz2_verdict v2 = lz2_infer(&g_a, &env, th, &dl, f2, cs, &o2, NULL);
        ck(!lz2_v_is_yes(v2),
           "\u65e0\u89e3\u6790\u5668 \u21d2 \u4e0d\u5f97 YES\uff08AUTO \u5206\u652f\u56de\u9000\u5230 STUCK\uff09");
    }

    printf("\n==============================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
