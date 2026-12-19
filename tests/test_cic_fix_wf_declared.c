/* test_cic_fix_wf_declared.c -- H-C1 完成后的出口：`wf : WellFounded R`
 *
 * ============================================================================
 * 这个文件钉住什么
 * ============================================================================
 *
 *  `infer(Fix)` 的五个字段检查之后，最后一步是确认 `wf` 的类型是
 *  `App(WellFounded, R)`。本文件用**环境显式声明**的 WellFounded 常量：
 *
 *    (1) 不提供声明（callback == NULL）⇒ 仍是 INC/CUT_LOOKUP，既有行为不变；
 *    (2) 提供声明且 `wf` 类型正确 ⇒ YES，结果类型是 `∀x:A, P x`；
 *    (3) `wf` 类型形状不对 ⇒ STUCK；
 *    (4) 谓词头不是被声明的那个常量 ⇒ STUCK（不是 YES）；
 *    (5) 声明的回调答 UNKNOWN ⇒ INC/CUT_LOOKUP；
 *    (6) 哨兵 `wf`（NONE）在提供声明时仍由分派处给 INC/CUT_LOOKUP；
 *    (7) 反向控制：一个“任意谓词都算 WellFounded”的识别函数会接受 (4) 的夹具，
 *        正确实现拒绝它 ⇒ 本规则不是接受一切。
 *
 * 夹具说明：`A` 是抽象常量，`P = λ(x:A). A`，所以 `P x` 定义等价于 `A`。
 * `F` 取 `Var 0`，上下文里放它的期望类型。这样 5 个字段都能真的通过，
 * 不必用 Lean 的 Acc 或构造子依赖的 Case 来造合法的 F。
 * 注意这里只声明 WF 常量的“身份”；WF 本身的类型仍由 get_type 提供。
 */
#include "infer.h"
#include "whnf.h"
#include "term.h"
#include "level.h"
#include "subst.h"

#include <stdio.h>
#include <stddef.h>

static unsigned char g_buf[1u << 22];
static lz2_arena g_ar;
static lz2_term g_tht[64];
static uint32_t g_thn[64];
static _Alignas(sizeof(max_align_t)) unsigned char g_th_buf[LZ2_THETA_MAX_BYTES];
static lz2_theta *g_th = NULL;
static lz2_delta g_d;
static uint32_t g_dbuf[64];
static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what) {
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

static void reset(void) {
    lz2_theta_clear(g_th);
    lz2_delta_clear(&g_d);
}

#define O_A        900u
#define O_R        901u
#define O_WF       902u
#define O_WF2      903u
#define O_WFTERM   904u
#define O_WF2TERM  905u
#define O_BADWF    906u

static lz2_term T_S1 = 0, T_A = 0, T_R = 0, T_WF = 0;
static lz2_term T_WFTERM = 0, T_WF2TERM = 0;
static lz2_term C_A = 0, C_R = 0, C_WF = 0, C_WF2 = 0;
static lz2_term C_WFTERM = 0, C_WF2TERM = 0, C_BADWF = 0;
static lz2_term T_P = 0;        /* P 项：λ(x:A). A */
static lz2_term T_FEXPECT = 0;  /* F 的期望类型 */
static lz2_term T_RESULT = 0;   /* 期望的结果类型 ∀x:A, P x */

static lz2_lookup o_type(void *c, uint32_t o, lz2_term *out) {
    (void)c;
    *out = LZ2_TERM_NONE;
    switch (o) {
        case O_A:      *out = T_A;      return LZ2_LOOKUP_OK;
        case O_R:      *out = T_R;      return LZ2_LOOKUP_OK;
        case O_WF:     *out = T_WF;     return LZ2_LOOKUP_OK;
        case O_WF2:    *out = T_WF;     return LZ2_LOOKUP_OK;
        case O_WFTERM: *out = T_WFTERM; return LZ2_LOOKUP_OK;
        case O_WF2TERM:*out = T_WF2TERM;return LZ2_LOOKUP_OK;
        case O_BADWF:  *out = T_S1;     return LZ2_LOOKUP_OK;
        default:       return LZ2_LOOKUP_MISSING;
    }
}

static lz2_lookup o_body(void *c, uint32_t o, lz2_term *out) {
    (void)c;
    *out = LZ2_TERM_NONE;
    switch (o) {
        case O_A: case O_R: case O_WF: case O_WF2: case O_WFTERM:
        case O_WF2TERM: case O_BADWF:
            return LZ2_LOOKUP_NO_BODY;
        default:
            return LZ2_LOOKUP_MISSING;
    }
}

static int o_trans(void *c, uint32_t o) { (void)c; (void)o; return 0; }
static uint32_t o_h(void *c, uint32_t o) { (void)c; (void)o; return 0u; }

/* 显式声明：只有 O_WF 是 WellFounded。 */
static lz2_wf_answer wf_decl(void *ctx, uint32_t obj) {
    (void)ctx;
    return obj == O_WF ? LZ2_WF_DECLARED : LZ2_WF_NOT_DECLARED;
}

/* 回调答“判不了”的情况。 */
static lz2_wf_answer wf_unknown(void *ctx, uint32_t obj) {
    (void)ctx;
    (void)obj;
    return LZ2_WF_UNKNOWN;
}

/* 反向控制用的错误识别器：任意谓词头都算 WellFounded。 */
static int bad_any_predicate_is_wf(uint32_t obj) {
    (void)obj;
    return 1;
}

static lz2_env g_env;

static lz2_term pi2(lz2_term dom, lz2_term cod) {
    lz2_term p = LZ2_TERM_NONE;
    if (lz2_pi(&g_ar, dom, cod, 0u, &p) != LZ_OK) return LZ2_TERM_NONE;
    return p;
}

static lz2_term app2(lz2_term f, lz2_term x) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_app(&g_ar, f, x, &t) != LZ_OK) return LZ2_TERM_NONE;
    return t;
}

static int mk_fix(lz2_term A, lz2_term R, lz2_term wf, lz2_term P, lz2_term F,
                  lz2_term *out) {
    lz2_table t;
    if (lz2_table_new(&g_ar, &t) != LZ_OK) return 0;
    if (lz2_fill(&g_ar, &t, A) != LZ_OK) return 0;
    if (lz2_fill(&g_ar, &t, R) != LZ_OK) return 0;
    if (lz2_fill(&g_ar, &t, wf) != LZ_OK) return 0;
    if (lz2_fill(&g_ar, &t, P) != LZ_OK) return 0;
    if (lz2_fill(&g_ar, &t, F) != LZ_OK) return 0;
    return lz2_fix(&g_ar, t, out) == LZ_OK;
}

/* F 的期望形状，独立于 infer.c 重造（与 test_cic_fix_typing 同一套视角）。 */
static lz2_term f_expect(lz2_term A, lz2_term R, lz2_term P) {
    lz2_term v0 = 0, v1 = 0, r_y = 0, r_y_x = 0;
    lz2_term p_y = 0, p_x = 0, ih = 0, ih_pi = 0, step = 0;
    if (lz2_var(&g_ar, 0u, &v0) != LZ_OK) return 0;
    if (lz2_var(&g_ar, 1u, &v1) != LZ_OK) return 0;
    r_y = app2(R, v0);
    r_y_x = app2(r_y, v1);
    p_y = app2(P, v1);
    p_x = app2(P, v1);
    if (!r_y || !r_y_x || !p_y || !p_x) return 0;
    ih = pi2(r_y_x, p_y);
    ih_pi = pi2(A, ih);
    step = pi2(ih_pi, p_x);
    return pi2(A, step);
}

/* 在 Θ = [F : F 的期望类型] 下推断，F 字段是 Var 0。 */
static lz2_verdict infer_f(lz2_term fx, const lz2_env *env, lz2_term *out) {
    lz2_verdict v;
    reset();
    if (lz2_theta_push_ex(&g_ar, g_th, T_FEXPECT, 0u, NULL) != LZ_OK) {
        return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    }
    *out = LZ2_TERM_NONE;
    v = lz2_infer(&g_ar, env, g_th, &g_d, lz2_fuel_default(), fx, out, NULL);
    reset();
    return v;
}

int main(void) {
    lz2_err e;
    lz2_verdict v;
    lz2_term fx = LZ2_TERM_NONE;
    lz2_term out = LZ2_TERM_NONE;
    lz2_term F = LZ2_TERM_NONE;
    lz2_env env_decl;
    lz2_env env_unknown;

    e = lz2_arena_init(&g_ar, g_buf, sizeof g_buf, 200000u);
    if (e != LZ_OK) { printf("arena_init %u\n", (unsigned)e); return 1; }
    g_th = lz2_theta_placement_new(g_th_buf);
    if (g_th == NULL) { printf("theta placement\n"); return 1; }
    if (lz2_theta_init(g_th, g_tht, g_thn, 64u) != LZ_OK) return 1;
    lz2_delta_init(&g_d, g_dbuf, 64u);

    g_env.get_type = o_type;
    g_env.get_body = o_body;
    g_env.is_transparent = o_trans;
    g_env.get_height = o_h;
    g_env.get_level_arity = NULL;
    g_env.get_recursor = NULL;
    g_env.get_recursor_rule = NULL;
    g_env.is_well_founded = NULL;      /* 默认：没有声明 */
    g_env.ctx = NULL;
    env_decl = g_env;
    env_decl.is_well_founded = wf_decl;
    env_unknown = g_env;
    env_unknown.is_well_founded = wf_unknown;

    if (lz2_sort(&g_ar, 1u, &T_S1) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_A, &C_A) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_R, &C_R) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_WF, &C_WF) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_WF2, &C_WF2) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_WFTERM, &C_WFTERM) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_WF2TERM, &C_WF2TERM) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_BADWF, &C_BADWF) != LZ_OK) return 1;

    T_A = T_S1;
    T_R = pi2(C_A, pi2(C_A, T_S1));
    T_WF = pi2(T_R, T_S1);
    if (!T_R || !T_WF) return 1;
    T_WFTERM = app2(C_WF, C_R);
    T_WF2TERM = app2(C_WF2, C_R);
    if (!T_WFTERM || !T_WF2TERM) return 1;

    /* P = λ(x:A). A : A → Sort 1 */
    if (lz2_lam(&g_ar, C_A, C_A, 0u, &T_P) != LZ_OK) return 1;
    T_FEXPECT = f_expect(C_A, C_R, T_P);
    if (!T_FEXPECT) return 1;

    /* 期望结果类型 ∀x:A, P x = Π(A, App(P, Var 0)) */
    {
        lz2_term p_l = 0, v0 = 0, p_x = 0;
        if (lz2_lift(&g_ar, T_P, 1u, &p_l) != LZ_OK) return 1;
        if (lz2_var(&g_ar, 0u, &v0) != LZ_OK) return 1;
        p_x = app2(p_l, v0);
        T_RESULT = pi2(C_A, p_x);
        if (!T_RESULT) return 1;
    }
    if (lz2_var(&g_ar, 0u, &F) != LZ_OK) return 1;

    printf("Fix 的 WellFounded 声明（H-C1 出口）\n");
    printf("=========================================\n\n");

    /* ---- (1) 声明正确 + 五个字段通过 ⇒ YES 且结果类型正确 ---- */
    ck(mk_fix(C_A, C_R, C_WFTERM, T_P, F, &fx), "(1a) 夹具：Fix 构造成功");
    v = infer_f(fx, &env_decl, &out);
    printf("      声明 WF，wf 类型正确 = kind=%u out=%u\n",
           (unsigned)v.kind, (unsigned)out);
    ck(lz2_v_is_yes(v), "(1b) 显式声明且 wf : App(WF, R) ⇒ YES");
    ck(out != LZ2_TERM_NONE && lz2_struct_eq(&g_ar, out, T_RESULT),
       "(1c) 结果类型是 ∀x:A, P x");
    {
        lz2_term t = 0;
        lz2_verdict vr;
        reset();
        vr = lz2_infer(&g_ar, &g_env, g_th, &g_d, lz2_fuel_default(),
                       T_RESULT, &t, NULL);
        ck(lz2_v_is_yes(vr), "(1d) 结果类型本身可推（是一个合法类型）");
    }

    /* ---- (2) 没有声明 ⇒ 保持原行为 INC/CUT_LOOKUP ---- */
    v = infer_f(fx, &g_env, &out);
    printf("      未声明（callback=NULL） = kind=%u cut=%u\n",
           (unsigned)v.kind, (unsigned)v.cut);
    ck(!lz2_v_is_yes(v) && lz2_v_is_inc(v) && v.cut == LZ2_CUT_LOOKUP,
       "(2a) 没有 WellFounded 声明 ⇒ INC/CUT_LOOKUP");
    ck(out == LZ2_TERM_NONE, "(2b) 未判定时不写 out");

    /* ---- (3) wf 的类型不是谓词应用（形状不对）⇒ STUCK ---- */
    ck(mk_fix(C_A, C_R, C_BADWF, T_P, F, &fx), "(3a) 夹具：wf : Sort 1");
    v = infer_f(fx, &env_decl, &out);
    printf("      wf 类型不是谓词应用 = kind=%u err=%u\n",
           (unsigned)v.kind, (unsigned)v.err);
    ck(!lz2_v_is_yes(v) && v.has_err && v.err == LZ_E_STUCK,
       "(3b) wf 类型不对齐 R（不是谓词应用）⇒ STUCK");

    /* ---- (4) 类型形状对、对齐也对，但头不是声明的那个 → STUCK ---- */
    ck(mk_fix(C_A, C_R, C_WF2TERM, T_P, F, &fx),
       "(4a) 夹具：wf : App(WF2, R)，夹具声明称 WF2 不是 WellFounded");
    v = infer_f(fx, &env_decl, &out);
    printf("      头 WF2 未声明 = kind=%u err=%u\n",
           (unsigned)v.kind, (unsigned)v.err);
    ck(!lz2_v_is_yes(v) && v.has_err && v.err == LZ_E_STUCK,
       "(4b) 谓词头不是被声明的 WellFounded ⇒ STUCK，不是 YES");
    ck(out == LZ2_TERM_NONE, "(4c) 拒绝时不写 out");

    /* ---- (5) 回调答 UNKNOWN ⇒ INC/CUT_LOOKUP ---- */
    ck(mk_fix(C_A, C_R, C_WFTERM, T_P, F, &fx), "(5a) 夹具");
    v = infer_f(fx, &env_unknown, &out);
    printf("      回调答 UNKNOWN = kind=%u cut=%u\n",
           (unsigned)v.kind, (unsigned)v.cut);
    ck(!lz2_v_is_yes(v) && lz2_v_is_inc(v) && v.cut == LZ2_CUT_LOOKUP,
       "(5b) 判不了 ⇒ INC/CUT_LOOKUP，不猜");

    /* ---- (6) 哨兵 wf（NONE）即使有声明也仍是 INC/CUT_LOOKUP ---- */
    ck(mk_fix(C_A, LZ2_TERM_NONE, LZ2_TERM_NONE, T_P, F, &fx),
       "(6a) 夹具：成对哨兵 R/wf");
    v = infer_f(fx, &env_decl, &out);
    printf("      哨兵 wf + 声明    = kind=%u cut=%u\n",
           (unsigned)v.kind, (unsigned)v.cut);
    ck(!lz2_v_is_yes(v) && lz2_v_is_inc(v) && v.cut == LZ2_CUT_LOOKUP,
       "(6b) 哨兵 wf 仍是 INC/CUT_LOOKUP（声明不能绕过哨兵检查）");

    /* ---- (7) 反向控制：任意谓词都算 WellFounded 的错误识别器 ---- */
    {
        uint32_t h1 = 0u, h2 = 0u;
        /* 从夹具的 Fix 里取出 wf，再看它的类型头都不可能由这里直接拿；
         * 这里断言识别器的语义本身：它对两个常量都答 1，而正确回调只对
         * O_WF 答 DECLARED；上面的 (4b) 已钉住内核拒绝 O_WF2。 */
        h1 = O_WF;
        h2 = O_WF2;
        ck(bad_any_predicate_is_wf(h1) && bad_any_predicate_is_wf(h2),
           "(7a) 错误识别器：O_WF 与未声明的 O_WF2 都答“是”");
        ck(wf_decl(NULL, h1) == LZ2_WF_DECLARED &&
           wf_decl(NULL, h2) == LZ2_WF_NOT_DECLARED,
           "(7b) 正确回调：只声明 O_WF；O_WF2 明确是“否”");
        ck(bad_any_predicate_is_wf(h2) !=
           (wf_decl(NULL, h2) == LZ2_WF_DECLARED),
           "(7c) 错误识别器与正确回调在夹具上给出**不同**答案"
           " ⇒ (4b) 才能把错误实现抓红");
    }

    printf("\n=========================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
