/* test_construct_residual.c -- `inf_construct_residual`（AUDIT-C1 的 #5
 *
 * ============================================================================
 *  它钉住什么
 * ============================================================================
 *
 * `inf_construct_residual`（`infer.c:1741`）处理**未饱和**的 `Construct`：
 * `nargs != n_sig` 时，它的类型 = 实例化后的 `ind` 再套上**剩余的 Π 链**。
 *
 * 实测 `AUDIT-C1` 曾报：把 `infer.c:1788` 的
 *     `lz2_theta_push_ex(c->a, c->th, cur, 0u, NULL)`
 * 改成 `1u` ⇒ `run_all_c` 仍全绿 ⇒ 判为**零判据**（MUT#8b）。
 *
 *  **该结论已被更正（复核）**：
 *   `lz2_theta_push_ex(a, th, type, **name**, depth_out)`（`infer.h:133-134`）
 *   的第 4 参是 **`name`（绑定名）**，只写进 `th->names`（`infer.c:182`）。
 *   而 `inf_construct_residual` **从不读 `names`**（只用 `theta_lookup_ex` 读 `types`）。
 *   ⇒ `0u → 1u` 改的是**绑定名占位值** ⇒ 语义完全等价 ⇒ 变异不变是**正确行为**。
 *   ⇒ **不是零判据，是「测错字段」。**
 *   ⇒ 原始发现**保留在此**（「审计误报」本身是有价值的记录，见 AXIOMS §6.2f）。
 *
 * ============================================================================
 *  夹具（`sig.c:215` 的 ④ 规则：pos[j] == Var(n_binds-1-j)）
 * ============================================================================
 *
 * ```
 *   params = [Sort 1]   indices = [Sort 1]   ⇒ n_sig = 2
 *   ctor = Pi(A:S1). Pi(n:S1). Pi(x:Var1). Pi(xs:Var2). App(App(Var3,Var3),Var2)
 *          n_binds = 4
 *          pos[0] = Var3 = Var(n_binds-1-0) ✓
 *           **必须两个 V(3)**：`App(App(V3,V3),V2)`，不是 `App(V3,V2)`
 * ```
 *
 * ============================================================================
 *  三分判据
 * ============================================================================
 *
 * | nargs | 路径 | 期望 |
 * |---|---|---|
 * | 0 | `inf_construct_residual` | YES，结果 tag = `Pi`（全 Π 链）|
 * | 1 | `inf_construct_residual` | YES，结果 tag = `Pi`（部分应用）|
 * | 2 | 主路径（`nargs == n_sig`）| 记录实际 verdict |
 *
 * ⇒ 判据钉**产物**（kind + tag），不钉"代码到达"。
 *
 * ============================================================================
 *  违规样例（文件内反向控制）
 * ============================================================================
 *
 * `bad_residual_skip_pi` 是**漏掉剩余 Π 链**的错误实现：把已给实参 App 到家族上
 * 就返回，不再为 `k ∈ [nargs, n_binds)` 套 `Pi`。它给出的产物 tag 是 `Ind`
 * （nargs=0）或 `App`（nargs=1），而判据要求 `Pi`。
 *   ↯ 反向变异实测：`src/infer.c` 的 `inf_construct_residual` 把
 *     `for (k = nargs; k < n_binds; …)` 改成 `for (k = n_binds; …)`（循环不执行）
 *     ⇒ 本判据红（nargs=0 的结果变成 `Ind`）。
 */

#include <stdio.h>
#include <string.h>
#include "term.h"
#include "level.h"
#include "whnf.h"
#include "pos.h"
#include "infer.h"

#define TCAP 1024u

static unsigned char g_buf[LZ2_ARENA_MIN(TCAP) + 524288u];
static lz2_arena g_a;
static lz2_term g_tt[128], g_nn[128];
static unsigned char g_thbuf[512];
static int g_fail = 0;
static int g_pass = 0;

static lz2_term S(uint32_t n) { lz2_term t = 0; (void)lz2_sort(&g_a, n, &t); return t; }
static lz2_term V(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }
static lz2_term PI(lz2_term d, lz2_term c) { lz2_term t = 0; (void)lz2_pi(&g_a, d, c, 0u, &t); return t; }
static lz2_term AP(lz2_term f, lz2_term x) { lz2_term t = 0; (void)lz2_app(&g_a, f, x, &t); return t; }

static void ck(int cond, const char *lbl)
{
    if (cond) { g_pass += 1; printf("  OK    %s\n", lbl); }
    else { g_fail += 1; printf("  FAIL  %s\n", lbl); }
}

static const char *TG(lz2_arena *a, lz2_term t)
{
    const struct lz2_tnode *n = lz2_get(a, t);
    if (n == NULL) return "?";
    switch ((lz2_tag)n->tag) {
    case LZ2_T_SORT: return "Sort";
    case LZ2_T_VAR: return "Var";
    case LZ2_T_CONST: return "Const";
    case LZ2_T_PI: return "Pi";
    case LZ2_T_LAM: return "Lam";
    case LZ2_T_APP: return "App";
    case LZ2_T_IND: return "Ind";
    case LZ2_T_CONSTRUCT: return "Construct";
    case LZ2_T_CASE: return "Case";
    case LZ2_T_FIX: return "Fix";
    case LZ2_T_LETIN: return "LetIn";
    default: return "?";
    }
}

/* 环境：所有常量都"无类型"（本测试只用 Ind/Construct，不碰 Const） */
static lz2_env env_g;

static lz2_lookup env_type(void *c, uint32_t o, lz2_term *out)
{ (void)c; (void)o; if (out) *out = LZ2_TERM_NONE; return LZ2_LOOKUP_MISSING; }
static lz2_lookup env_body(void *c, uint32_t o, lz2_term *out)
{ (void)c; (void)o; if (out) *out = LZ2_TERM_NONE; return LZ2_LOOKUP_NO_BODY; }
static int env_tr(void *c, uint32_t o) { (void)c; (void)o; return 0; }
static uint32_t env_h(void *c, uint32_t o) { (void)c; (void)o; return 0u; }


/* `lz2_infer` 的 8 参包装（`infer.h:252`）。 */
static lz2_verdict infer_one(lz2_theta *th, lz2_term t, lz2_term *out)
{
    lz2_delta d;
    uint32_t db[16];
    lz2_delta_init(&d, db, 16u);
    *out = LZ2_TERM_NONE;
    return lz2_infer(&g_a, &env_g, th, &d, lz2_fuel_default(), t, out, NULL);
}

/* 违规样例：`inf_construct_residual` 漏掉"剩余 Π 链"。
 *
 * 错误实现照原样：`acc = ind`，只把已给的 `nargs` 个实参 App 上去，然后返回 ——
 * 没有 `for (k = nargs; k < n_binds)` 那一层 `Pi` 包装。
 *   nargs = 0 ⇒ 结果就是 `ind`（tag = Ind）
 *   nargs = 1 ⇒ 结果是 `App(ind, a0)`（tag = App）
 * 判据要求两者都是 `Pi`（剩余 Π 链）⇒ 该实现确实给出错误产物。 */
static lz2_term bad_residual_skip_pi(lz2_term ind, uint32_t nargs, const lz2_term *args)
{
    lz2_term acc = ind;
    uint32_t k;

    for (k = 0u; k < nargs; k += 1u) {
        acc = AP(acc, args[k]);
    }
    return acc;
}

int main(void)
{
    lz2_theta *th;
    lz2_table tp, ti, tc, ta0, ta1, ta2;
    lz2_term ind = 0, ctor = 0, t = 0, ty = 0;
    lz2_verdict v;
    lz2_err e;

    e = lz2_arena_init(&g_a, g_buf, sizeof g_buf, TCAP);
    if (e != LZ_OK) { printf("arena init 失败 e=%d\n", (int)e); return 1; }

    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 128u);

    env_g.get_type = env_type;
    env_g.get_body = env_body;
    env_g.is_transparent = env_tr;
    env_g.get_height = env_h;
    env_g.get_level_arity = NULL;
    env_g.get_recursor = NULL;
    env_g.get_recursor_rule = NULL;
    env_g.is_well_founded = NULL;
    env_g.ctx = NULL;

    printf("inf_construct_residual 判据（AUDIT-C1 #5）\n\n");

    /* ---------------- 构造 Ind ---------------- */
    (void)lz2_table_new(&g_a, &tp);
    (void)lz2_table_new(&g_a, &ti);
    (void)lz2_table_new(&g_a, &tc);
    (void)lz2_fill(&g_a, &tp, (uint32_t)S(1u));     /* params  = [Sort 1] */
    (void)lz2_fill(&g_a, &ti, (uint32_t)S(1u));     /* indices = [Sort 1] */

    {
        /*  **两个 V(3)**：pos[0] 必须是 Var(n_binds-1-0) = Var 3 */
        lz2_term b = AP(AP(V(3u), V(3u)), V(2u));
        b = PI(V(2u), b);      /* Pi(xs : Var2) */
        b = PI(V(1u), b);      /* Pi(x  : Var1) */
        b = PI(S(1u), b);      /* Pi(n  : Sort1) */
        b = PI(S(1u), b);      /* Pi(A  : Sort1) */
        (void)lz2_fill(&g_a, &tc, (uint32_t)b);
    }

    e = lz2_ind(&g_a, tp, ti, tc, &ind);
    printf("  [setup] lz2_ind => %d, ind=%u\n", (int)e, (unsigned)ind);
    if (e != LZ_OK) { printf("  夹具构造失败，中止\n"); return 1; }

    e = lz2_try_ind_ctors(&g_a, ind, &tc);
    if (e != LZ_OK) { printf("  try_ind_ctors 失败 e=%d\n", (int)e); return 1; }
    e = lz2_table_get(&g_a, tc, 0u, &ctor);
    if (e != LZ_OK) { printf("  table_get 失败 e=%d\n", (int)e); return 1; }
    printf("  [setup] ctor=%u\n\n", (unsigned)ctor);

    /* ---------------- 三分 ---------------- */
    (void)lz2_table_new(&g_a, &ta0);                              /* nargs = 0 */
    (void)lz2_table_new(&g_a, &ta1);
    (void)lz2_fill(&g_a, &ta1, (uint32_t)S(1u));                  /* nargs = 1 */
    (void)lz2_table_new(&g_a, &ta2);
    (void)lz2_fill(&g_a, &ta2, (uint32_t)S(1u));
    (void)lz2_fill(&g_a, &ta2, (uint32_t)S(1u));                  /* nargs = 2 */

    /* ---- nargs = 0：全未应用 ⇒ 结果应是完整 Π 链 ---- */
    e = lz2_construct(&g_a, ind, 0u, ta0, &t);
    if (e != LZ_OK) { printf("  construct(0) 失败 e=%d\n", (int)e); return 1; }
    v = infer_one(th, t, &ty);
    printf("  [nargs=0] kind=%d cut=%d err=%d ty_tag=%s\n",
           (int)v.kind, (int)v.cut, (int)v.err, TG(&g_a, ty));
    ck(lz2_v_is_yes(v), "nargs=0（全未应用）⇒ **YES**");
    ck(lz2_v_is_yes(v) && TG(&g_a, ty)[0] == 'P',
       "nargs=0 ⇒ 结果 tag = **Pi**（完整 Π 链）← 钉产物");

    /* ---- nargs = 1：部分应用 ⇒ 走 inf_construct_residual ---- */
    e = lz2_construct(&g_a, ind, 0u, ta1, &t);
    if (e != LZ_OK) { printf("  construct(1) 失败 e=%d\n", (int)e); return 1; }
    v = infer_one(th, t, &ty);
    printf("  [nargs=1] kind=%d cut=%d err=%d ty_tag=%s\n",
           (int)v.kind, (int)v.cut, (int)v.err, TG(&g_a, ty));
    ck(lz2_v_is_yes(v), "nargs=1（部分应用）⇒ **YES** ← 走 inf_construct_residual");
    ck(lz2_v_is_yes(v) && TG(&g_a, ty)[0] == 'P',
       "nargs=1 ⇒ 结果 tag = **Pi**（剩余 Π 链）← **核心判据**");

    /* ---- nargs = 2：饱和 ⇒ 走主路径 ---- */
    e = lz2_construct(&g_a, ind, 0u, ta2, &t);
    if (e != LZ_OK) { printf("  construct(2) 失败 e=%d\n", (int)e); return 1; }
    v = infer_one(th, t, &ty);
    printf("  [nargs=2] kind=%d cut=%d err=%d ty_tag=%s\n",
           (int)v.kind, (int)v.cut, (int)v.err, TG(&g_a, ty));
    /* 如实记录（不预设） */
    printf("      （如实记录：kind=%d 是本夹具下的实测值）\n", (int)v.kind);

    /* ---- 反向控制：漏掉剩余 Π 链的错误实现必须给出「非 Pi」 ----
     *
     * 用与判据 1/2 相同的测量方式（结果 tag），断言错误实现给出已知的错答案，
     * 且该答案与正确实现的答案**不同**。若 `inf_construct_residual` 真被改成
     * "只 App 实参、不套剩余 Pi"，判据 2 就会红。 */
    {
        lz2_term a1 = S(1u);
        lz2_term t1 = 0;
        lz2_term good = LZ2_TERM_NONE;
        lz2_term bad0 = bad_residual_skip_pi(ind, 0u, NULL);
        lz2_term bad1 = bad_residual_skip_pi(ind, 1u, &a1);
        lz2_verdict v1 = lz2_v_inc(LZ2_CUT_UNKNOWN, 0u);

        ck(TG(&g_a, bad0)[0] == 'I',
           "反向控制：漏掉 Π 链时 nargs=0 给出 Ind（判据要的是 Pi）");
        ck(TG(&g_a, bad1)[0] == 'A',
           "反向控制：漏掉 Π 链时 nargs=1 给出 App（判据要的是 Pi）");

        /* 同一夹具上正确实现的答案（重新推一次，nargs = 1）。 */
        if (lz2_construct(&g_a, ind, 0u, ta1, &t1) == LZ_OK) {
            v1 = infer_one(th, t1, &good);
        }
        ck(lz2_v_is_yes(v1) && TG(&g_a, good)[0] == 'P' &&
           TG(&g_a, bad1)[0] != TG(&g_a, good)[0],
           "反向控制：正确实现是 Pi，错误实现是 App ⇒ 两者不同，判据能抓出它");
    }

    printf("\n  通过 %d / 失败 %d\n", g_pass, g_fail);
    lz2_theta_clear(th);
    return g_fail == 0 ? 0 : 1;
}
