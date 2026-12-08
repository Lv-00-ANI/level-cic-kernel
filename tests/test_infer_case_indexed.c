/* work/probe_s2b.c — 用 lz2_infer_r + 解析器验证 indexed Case 是否走通。
 *
 * 与 probe_s2.c 同一个夹具，只是把 `infer` 换成 `lz2_infer_r`，
 * 并给一个把 `Const(900)` 解析成 `Vec` 的 `Ind` 句柄的解析器。
 *
 * 判据：
 *   · 若 `infer_r` 走到 `inf_case_tail` ⇒ out 的应用参数个数 == n_indices + 1
 *     （修前 n_indices=0 时是 1；这里 n_indices=1 ⇒ 期望 2）
 *   · 若仍被拒 ⇒ 打印 err/cut，说明还有别的阻塞点
 */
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
static lz2_term g_vec = 0;

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    if (lz2_sort(&g_a, l, &t) != LZ_OK) printf("  FAIL sort\n");
    return t;
}
static lz2_term vvar(uint32_t i)
{
    lz2_term t = 0;
    if (lz2_var(&g_a, i, &t) != LZ_OK) printf("  FAIL var\n");
    return t;
}
static lz2_term ap(lz2_term f, lz2_term x)
{
    lz2_term t = 0;
    if (lz2_app(&g_a, f, x, &t) != LZ_OK) printf("  FAIL app\n");
    return t;
}
static lz2_term pii(lz2_term d, lz2_term c)
{
    lz2_term t = 0;
    if (lz2_pi(&g_a, d, c, 0u, &t) != LZ_OK) printf("  FAIL pi\n");
    return t;
}
static lz2_term lam(lz2_term d, lz2_term b)
{
    lz2_term t = 0;
    if (lz2_lam(&g_a, d, b, 0u, &t) != LZ_OK) printf("  FAIL lam\n");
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

/* ---- env：`Const(900)` 存在但不透明 + 有类型 ---- */
static lz2_term p_c900_ty = 0;
static lz2_lookup p_get_type(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx;
    if (obj != 900u) return LZ2_LOOKUP_MISSING;
    if (p_c900_ty == 0) {
        p_c900_ty = pii(srt(1u), pii(srt(2u), srt(0u)));
    }
    if (out) *out = p_c900_ty;
    return LZ2_LOOKUP_OK;
}
static lz2_lookup p_get_body(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx; (void)out;
    return (obj == 900u) ? LZ2_LOOKUP_NO_BODY : LZ2_LOOKUP_MISSING;
}
static int p_is_transp(void *ctx, uint32_t obj) { (void)ctx; (void)obj; return 0; }
static uint32_t p_height(void *ctx, uint32_t obj) { (void)ctx; (void)obj; return 0u; }

/* ---- 解析器：`Const(900)` -> `Vec` 的 Ind 句柄 ---- */
static lz2_verdict res_fn(void *ctx, uint32_t const_id, lz2_term *out)
{
    (void)ctx;
    if (const_id != 900u) return lz2_v_no();
    *out = g_vec;
    return lz2_v_yes();
}

/* ============================================================================
 * ★★★ **`Case` 分支的精确约定**（2026-11 读 `inf_case_target` /
 *      `inf_case_branch_type` 之后写下的 —— 我在这里猜错过 6 次，所以留下规格）
 * ============================================================================
 *
 * ## 三个量
 *
 *     n_binds  = 构造子签名的 `Π` 层数          （`inf_ctor_sig` 给出）
 *     T_k      = `inf_case_target(...)`          （motive 的余域 + 索引代换）
 *     want     = `Π^{n_binds}. T_k`              （`inf_case_branch_type` 重建）
 *
 * ## 分支项 `b` 必须满足
 *
 *     `infer(b) ≡ want`
 *
 * ⇒ **`b` 必须恰好是 `n_binds` 个 binder 的 λ-链**，其**体**只要求"类型是 `T_k`"。
 * ⇒ **`n_binds == 0` 时 `b` 不是 λ**，而是一个**类型为 `T_k` 的普通项**。
 *
 * ## 我踩过的 6 次（每条都对应上面某一句）
 *
 *     ① 把**构造子的类型**当分支传 ⇒ `infer` 给 `Sort`，`want` 是 `Π` ⇒ 不等
 *        （本文件的 indexed 夹具：`bs[0]` 必须是 `lam(...)` 而不是 `nil_sig`）
 *     ② motive 的 `w` binder 域里把索引写成 `Var1`（应为 `Var0`）
 *        ⇒ `ȳ := ī` 代换碰不到它 ⇒ `conv` 必 NO
 *     ③ `Ind` 的构造子表里放 `Const` 却让它的**体** `MISSING` ⇒ `whnf` 报 `BAD_REF`
 *     ④ 被消去项类型的头部用 `Const(id)` 而 `s_ty` 用 `Ind` 句柄 ⇒ 不同节点
 *     ⑤ `Θ` 从前一个夹具**残留** ⇒ 索引/变量编号全歪
 *     ⑥ 零参数归纳用 1 个 binder 的分支（本轮）⇒ `want` 是非 Pi，不等
 *
 * ## ★ 逐行读 `inf_case_target` 之后的**精确**结论（Round 49）
 *
 * ```text
 * T_k 的构造（L2210-2295，逐行）：
 *     body   = inf_pi_at(m_w, n_indices+1) 的**返回 body**
 *     with_y = subst_{n_a}(body, rev)        n_a = 0 ⇒ 恒等
 *     cons   = Construct(ind, k, ā)          ā[i] = Var(n_binds-1-i)
 *     T_k    = subst_1(with_y, [cons])
 *
 * 零参数夹具（n_a = n_indices = n_binds = 0）：
 *     m_w    = Π(w:Const900). Π(y:Prop). Sort1
 *     body   = Sort1                     ← 剥 1 层后取 Π(y:Prop).Sort1 的 body
 *     T_k    = Sort1                     ← Sort1 里无 Var0，代换不变
 *     want   = Π^0. T_k = Sort1
 *     br_ty  = infer(Sort 0) = Sort 1
 * ⇒ inf_ty_eq(Sort1, Sort1) **应当 YES**
 * ```
 *
 * ⇒ 那么 `[STUCK] infer.c:1325`（`inf_ty_eq` 的 conv 说 NO）**既不在 ②、也不在 ⑦**
 *   —— 它来自 `inf_ctor_sig` / `inf_case_matches` / `inf_case_instantiate`
 *   内部对 `inf_ty_eq` 的调用。
 *
 * ⇒ **下一轮：在那三个函数里给 `inf_ty_eq` 的调用加标记**，
 *   而不是继续调夹具或猜 `T_k`（我已经猜错 3 次，而逐行读一次就确定了）。
 * ============================================================================ */

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}


/* ★ 解析器返回 err（D2 的对照） */
static lz2_verdict res_fn_err(void *ctx, uint32_t const_id, lz2_term *out)
{
    (void)ctx; (void)const_id; (void)out;
    return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
}

int main(void)
{
    lz2_theta *th;
    lz2_delta dl;
    uint32_t dbuf[64];
    lz2_term ty0, nat, vc = 0, nil_sig, motive, scrut, out = 0, cs = 0;
    lz2_term pv[1], iv[1], cv[1], bs[1];
    lz2_env env;
    lz2_resolver res;
    lz2_fuel f;
    lz2_verdict v;
    lz2_err e;

    printf("LevelZero 内核 v2 · indexed Case（S-2 的判据）\n");
    printf("============================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u);
    th = lz2_theta_placement_new(g_thstore);
    ck(th != NULL, "\u0398 placement_new");
    if (th == NULL) { printf("PASS 0/1\n"); return 1; }
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    lz2_delta_init(&dl, dbuf, 64u);

    ty0 = srt(1u);
    nat = srt(2u);
    e = lz2_const(&g_a, 900u, &vc);
    ck(e == LZ_OK, "\u5e38\u91cf Const(900)");

    /* nil : Pi(A:Type0). Pi(i:Nat). Const900 A i */
    nil_sig = pii(ty0, pii(nat, ap(ap(vc, vvar(1u)), vvar(0u))));

    pv[0] = ty0;
    iv[0] = nat;
    cv[0] = nil_sig;
    e = lz2_ind_indexed(&g_a, tbl(pv, 1u), tbl(iv, 1u), tbl(cv, 1u), &g_vec);
    ck(e == LZ_OK, "\u5efa indexed Vec\uff081 param + 1 index + 1 ctor\uff09");
    ck(g_vec != LZ2_TERM_NONE, "Vec \u53e5\u67c4\u6709\u6548");
    printf("  Vec \u53e5\u67c4 = %u\n\n", (unsigned)g_vec);

    {
        uint32_t d = 0u;
        e = lz2_theta_push_ex(&g_a, th, ap(ap(vc, srt(3u)), srt(4u)), 0u, &d);
        ck(e == LZ_OK, "\u0398 = [w : Const900 Sort3 Sort4]");
        ck(d == 1u, "\u0398 \u6df1\u5ea6 = 1");
    }
    scrut = vvar(0u);

    /* motive = lam(n:Nat). lam(w : Const900 Sort3 Var0). lam(y:Prop). Prop
     *   \u2605 \u5728 `w` \u7684 binder \u57df\u4f4d\u7f6e\uff0c`n` \u662f `Var0`\u3002 */
    {
        lz2_term w_ty = ap(ap(vc, srt(3u)), vvar(0u));
        lz2_term inner = lam(w_ty, srt(1u))   /* R612：去一层 Π（正确深度，audit #593 D-1） */;
        motive = lam(nat, inner);
    }

    /* \u2605 \u5206\u652f\u662f **\u03bb-\u9879**\uff0c\u4e0d\u662f\u6784\u9020\u5b50\u7684\u7c7b\u578b */
    bs[0] = lam(ty0, lam(nat, srt(0u)));

    e = lz2_case(&g_a, motive, scrut, tbl(bs, 1u), &cs);
    ck(e == LZ_OK, "\u5efa Case\uff08indexed motive + 1 \u5206\u652f\uff09");
    if (e != LZ_OK) { printf("PASS %d/%d\n", g_pass, g_pass + g_fail); return 1; }

    env.get_type = p_get_type;
    env.get_body = p_get_body;
    env.is_transparent = p_is_transp;
    env.get_height = p_height;
    env.ctx = NULL;
    res.fn = res_fn;
    res.ctx = NULL;

    f = lz2_fuel_default();
    v = lz2_infer_r(&g_a, &env, th, &dl, f, cs, &out, NULL, &res);

    /* \u2605\u2605 S-2 \u7684\u6838\u5fc3\u5224\u636e */
    ck(lz2_v_is_yes(v),
       "**infer(indexed Case) = YES**\uff08\u4fee\u524d\u6c38\u8fdc\u62d2\u7edd\uff09");
    if (lz2_v_is_yes(v)) {
        uint32_t n = lz2_get_app_num_args(&g_a, out);
        ck(n == 2u,
           "**\u7ed3\u679c\u662f `App(App(motive, \u012b), scrut)`**\uff08n_indices=1 \u21d2 2 \u4e2a\u5e94\u7528\u53c2\u6570\uff09");
        printf("  out \u5e94\u7528\u53c2\u6570\u4e2a\u6570 = %u\uff08\u671f\u671b 2\uff09\n", (unsigned)n);
    } else {
        printf("  verdict: %s", lz2_v_is_no(v) ? "NO" : "INC");
        if (lz2_v_has_err(v)) printf("   err=%s", lz2_err_name(v.err));
        if (lz2_v_is_inc(v)) printf("   cut=%d", (int)v.cut);
        printf("\n");
    }

    /* \u65e0\u89e3\u6790\u5668 \u21d2 \u56de\u9000\u5230\u539f\u884c\u4e3a\uff08INC/LOOKUP\uff09\u2014\u2014 \u8fd9\u662f\u96f6\u884c\u4e3a\u53d8\u5316\u7684\u8bc1\u636e */
    /* ★ **RESOLVER-ERR**（agent-11 的 D2）：解析器返回 `err` **不得**上传。
     *
     * 契约：`NO` / err ⇒ 当作没解析出来 ⇒ 回退到原行为。
     * `[实测]` 修前 `lz2_v_err` 的 kind **就是 INC** ⇒ 先命中 `is_inc` 分支
     * ⇒ 产物带 `cut=CUT_UNKNOWN`，而 `term.h` 明写「UNKNOWN 出现即为缺陷」。
     */
    {
        lz2_term o3 = 0;
        lz2_fuel f3 = lz2_fuel_default();
        lz2_resolver r3;
        lz2_verdict v3;

        r3.fn = res_fn_err;
        r3.ctx = NULL;
        v3 = lz2_infer_r(&g_a, &env, th, &dl, f3, cs, &o3, NULL, &r3);
        ck(lz2_v_is_inc(v3) && v3.cut == LZ2_CUT_LOOKUP,
           "解析器返回 err ⇒ 回退到 INC/CUT_LOOKUP（**不是** CUT_UNKNOWN）");
        ck(!lz2_v_has_err(v3),
           "回退后的 verdict **不带 err**（err 是调用者的错，不是判定的结论）");
    }

    {
        lz2_term out2 = 0;
        lz2_fuel f2 = lz2_fuel_default();
        lz2_verdict v2 = lz2_infer(&g_a, &env, th, &dl, f2, cs, &out2, NULL);
        ck(lz2_v_is_inc(v2) && v2.cut == LZ2_CUT_LOOKUP,
           "\u65e0\u89e3\u6790\u5668 \u21d2 INC/CUT_LOOKUP\uff08\u65e7\u5165\u53e3\u884c\u4e3a\u4e0d\u53d8\uff09");
    }

    printf("\n============================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
