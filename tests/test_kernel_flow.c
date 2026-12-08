/* LevelZero 内核 v2 · 总流程测试（§7A.4 L4 / K-7A.12）
 *
 * 钉住三件事：
 *   ① 生命周期：init / 预算 / Θ 深度可读、可设、不串
 *   ② 三个入口的 Verdict **原样透传**（三态不打折）
 *   ③ Δ 在每次顶层调用前被清（R-δ-ONCE 的边界）
 */
#include "kernel_flow.h"

#include <stddef.h>
#include <stdio.h>

static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what)
{
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void ck_err(lz2_err got, lz2_err want, const char *what)
{
    if (got == want) { g_pass += 1; }
    else {
        printf("  FAIL  %s（期望 %s，实际 %s）\n", what,
               lz2_err_name(want), lz2_err_name(got));
        g_fail += 1;
    }
}

static _Alignas(8) unsigned char g_abuf[1u << 20];
static _Alignas(8) unsigned char g_kbuf[1024];
static _Alignas(8) unsigned char g_thbuf[1024];
static lz2_term g_tt[64];
static uint32_t g_nn[64];


/* ---------------- D5 的透明常量环境 ----------------
 *
 * `conv(Sort0, Sort1)` **不产生 Δ** ⇒ D5（Δ 不跨调用）不可观测。
 * 需要一个会触发 **δ 展开**的常量：`Const(4)` 透明、体 = `Sort 0`。
 * `conv(Const4, Sort0)` 展开它 ⇒ Δ 里会有一条 ⇒ 返回后必须清空。
 */
#define D5_CID 4u

static lz2_term d5_sort0 = 0;
static lz2_term d5_sort1 = 0;

static lz2_lookup d5_get_type(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx;
    if (obj != D5_CID) return LZ2_LOOKUP_MISSING;
    if (out) *out = d5_sort1;
    return LZ2_LOOKUP_OK;
}

static lz2_lookup d5_get_body(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx;
    if (obj != D5_CID) return LZ2_LOOKUP_NO_BODY;
    if (out) *out = d5_sort0;
    return LZ2_LOOKUP_OK;
}

static int d5_is_transparent(void *ctx, uint32_t obj)
{
    (void)ctx;
    return (obj == D5_CID) ? 1 : 0;
}

static uint32_t d5_get_height(void *ctx, uint32_t obj)
{
    (void)ctx;
    return (obj == D5_CID) ? 1u : 0u;
}

int main(void)
{
    lz2_arena a;
    lz2_kernel *k;
    lz2_verdict v;
    lz2_err e;
    lz2_term s0 = 0, s1 = 0, t = 0;

    printf("LevelZero 内核 v2 · kernel_flow 测试\n");
    printf("====================================\n\n");

    e = lz2_arena_init(&a, g_abuf, sizeof g_abuf, 20000u);
    ck_err(e, LZ_OK, "arena_init");

    /* ---------------- 构造与生命周期 ---------------- */
    printf("[生命周期]\n");
    ck(lz2_kernel_sizeof() > 0u, "kernel_sizeof() > 0");
    k = lz2_kernel_placement_new(g_kbuf);
    ck(k != NULL, "placement_new(对齐缓冲) 成功");
    ck(lz2_kernel_placement_new(NULL) == NULL, "placement_new(NULL) = NULL");

    e = lz2_kernel_init(k, &a, NULL, g_thbuf, g_tt, g_nn, 64u);
    ck_err(e, LZ_OK, "init（空 env —— 合法语义，不是错误路径）");
    ck(lz2_kernel_theta_depth(k) == 0u, "初始 Θ 深度 = 0");
    ck(lz2_kernel_fuel_spent(k) == 0u, "初始 spent = 0");

    ck_err(lz2_kernel_init(NULL, &a, NULL, g_thbuf, g_tt, g_nn, 64u),
           LZ_E_INTERNAL, "init(NULL k) ⇒ INTERNAL");
    ck_err(lz2_kernel_init(k, NULL, NULL, g_thbuf, g_tt, g_nn, 64u),
           LZ_E_INTERNAL, "init(NULL arena) ⇒ INTERNAL");
    ck_err(lz2_kernel_init(k, &a, NULL, NULL, g_tt, g_nn, 64u),
           LZ_E_INTERNAL, "init(NULL theta buf) ⇒ INTERNAL");

    /* 重新初始化（前面的失败没破坏上下文） */
    ck_err(lz2_kernel_init(k, &a, NULL, g_thbuf, g_tt, g_nn, 64u), LZ_OK,
           "重新 init");

    /* ---------------- 三个入口 ---------------- */
    printf("\n[入口：infer / check / conv]\n");
    ck_err(lz2_sort(&a, 0u, &s0), LZ_OK, "建 Sort 0");
    ck_err(lz2_sort(&a, 1u, &s1), LZ_OK, "建 Sort 1");

    t = LZ2_TERM_NONE;
    v = lz2_kernel_infer(k, s0, &t);
    ck(lz2_v_is_yes(v), "infer(Sort0) = YES");
    {
        /* ⚠ 不能比句柄：`infer` 会**新建**一个 `Sort 1` 节点，
         * 与我手建的 `s1` 是不同句柄（arena 不做 hash-consing）。
         * ⇒ 比**层级**（那是语义），不比句柄（那是表示）。 */
        uint32_t lvl = 99u;
        ck_err(lz2_try_sort_level(&a, t, &lvl), LZ_OK,
               "infer(Sort0) 的类型确实是 Sort");
        ck(lvl == 1u, "而且是 Sort 1（层级 1）");
    }

    v = lz2_kernel_check(k, s0, s0);
    ck(lz2_v_is_no(v), "check(Sort0 : Sort0) = **NO**（三态不打折：不是 INC）");

    v = lz2_kernel_check(k, s0, s1);
    ck(lz2_v_is_yes(v), "check(Sort0 : Sort1) = YES");

    v = lz2_kernel_conv(k, s0, s0);
    ck(lz2_v_is_yes(v), "conv(Sort0, Sort0) = YES（结构相同）");

    v = lz2_kernel_conv(k, s0, s1);
    ck(lz2_v_is_no(v), "conv(Sort0, Sort1) = **NO**（确定不等）");

    /* ---------------- 预算 ---------------- */
    printf("\n[预算]\n");
    {
        lz2_fuel f = lz2_fuel_default();
        f.red = 0u;
        ck_err(lz2_kernel_set_fuel(k, f), LZ_OK, "set_fuel(red=0)");
        t = LZ2_TERM_NONE;
        v = lz2_kernel_infer(k, s0, &t);
        ck(lz2_v_is_inc(v), "预算 0 ⇒ infer 给 INC（不是 YES，也不是错误码）");
        ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_FUEL,
           "且 cut = CUT_FUEL（K-3.6b：超预算是 INC + Cut，不是错误码）");
    }
    {
        lz2_fuel f = lz2_fuel_default();
        ck_err(lz2_kernel_set_fuel(k, f), LZ_OK, "恢复默认预算");
        t = LZ2_TERM_NONE;
        v = lz2_kernel_infer(k, s0, &t);
        ck(lz2_v_is_yes(v), "恢复后 infer 又 YES");
        ck(lz2_kernel_fuel_spent(k) > 0u,
           "spent > 0（`infer` 会真的扣预算 —— 这是 A14-01 的燃料闸门）");
    }

    /* ---------------- D1：预算**不跨调用**累积 ----------------
     *
     * `[实测，改前]` `set_fuel(red=4)` 之后连调 6 次 `infer(Sort0)`：
     *     #1..4 => YES   fuel.red = 3,2,1,0
     *     #5    => INC cut=FUEL      ← 只活 4 次
     *     #6    => INC cut=FUEL
     *     check(Sort0:Sort1) 之后    => INC cut=FUEL   ← 连 check 一起被毒化
     *
     * 而 `kernel_flow.h` 写的是「`set_fuel` 设**下一次**调用的预算初值」
     * 且「每个入口都**不**改变 `k` 的预算」。
     * 根因：`lz2_kernel_infer` 把下层交回的剩余量**写回**了 `k->fuel`。
     * 修法：初值（`fuel`）与剩余量（`last_fuel`）分成两个字段。
     */
    printf("\n[D1：预算不跨调用]\n");
    {
        lz2_fuel f = lz2_fuel_default();
        uint32_t i;
        int all_yes = 1;
        f.red = 4u;
        ck_err(lz2_kernel_set_fuel(k, f), LZ_OK, "set_fuel(red=4)");
        for (i = 0u; i < 6u; i += 1u) {
            t = LZ2_TERM_NONE;
            if (!lz2_v_is_yes(lz2_kernel_infer(k, s0, &t))) all_yes = 0;
        }
        ck(all_yes,
           "red=4 下**连续 6 次** infer 全部 YES（预算是每次调用的初值，不累积）");

        /* 反向对照：预算是真的在生效 —— red=0 必须立刻 INC */
        f = lz2_fuel_default();
        f.red = 0u;
        ck_err(lz2_kernel_set_fuel(k, f), LZ_OK, "set_fuel(red=0)");
        t = LZ2_TERM_NONE;
        v = lz2_kernel_infer(k, s0, &t);
        ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_FUEL,
           "red=0 ⇒ INC + CUT_FUEL（预算仍然真的在生效）");

        /* 恢复默认 */
        ck_err(lz2_kernel_set_fuel(k, lz2_fuel_default()), LZ_OK, "恢复默认预算");
        t = LZ2_TERM_NONE;
        ck(lz2_v_is_yes(lz2_kernel_infer(k, s0, &t)), "恢复后 infer 又 YES");
    }

    /* ---------------- D2：check 的 spent 有意义 ---------------- */
    printf("\n[D2：check 的 spent]\n");
    {
        uint32_t sp;
        v = lz2_kernel_check(k, s0, s1);
        ck(lz2_v_is_yes(v), "D2 夹具：check(Sort0:Sort1) = YES");
        sp = lz2_kernel_fuel_spent(k);
        ck(sp > 0u,
           "**check 之后 spent > 0**（修前恒 0 —— 因为 lz2_check 没有预算出口）");

        v = lz2_kernel_check(k, s0, s0);
        ck(lz2_v_is_no(v), "D2 夹具：check(Sort0:Sort0) = NO");
        ck(lz2_kernel_fuel_spent(k) > 0u,
           "**check 失败时 spent 也有意义**（早退路径同样交预算）");
    }

    /* ---------------- D5：Δ 不跨调用 ---------------- */
    printf("\n[D5：Δ 调用后必须清空]\n");
    {
        ck(lz2_kernel_delta_depth(k) == 0u, "D5 起点：Δ 深度 0");
        v = lz2_kernel_conv(k, s0, s1);
        ck(lz2_v_is_no(v), "D5 夹具：conv(Sort0, Sort1) = NO");
        ck(lz2_kernel_delta_depth(k) == 0u,
           "**conv 返回后 Δ 深度仍为 0**（K-3.5：调用结束即丢弃）");

        t = LZ2_TERM_NONE;
        v = lz2_kernel_infer(k, s0, &t);
        ck(lz2_v_is_yes(v), "D5 夹具：infer(Sort0) = YES");
        ck(lz2_kernel_delta_depth(k) == 0u, "infer 返回后 Δ 深度仍为 0");

        v = lz2_kernel_check(k, s0, s1);
        ck(lz2_v_is_yes(v), "D5 夹具：check = YES");
        ck(lz2_kernel_delta_depth(k) == 0u, "check 返回后 Δ 深度仍为 0");
        ck(lz2_kernel_delta_depth(NULL) == 0u, "delta_depth(NULL) = 0（不崩）");
    }

    /* ---- D5 的关键子段：**会真的产生 Δ** 的那条路径 ----
     *
     * 上面几条用的是 `Sort` 之间的 conv —— 那种比较**不产生 Δ**，
     * 所以它们钉不住 D5（打坏点实测：变体仍然 56/56）。
     * 这里换成透明常量：`conv(Const4, Sort0)` 会走 δ 展开 ⇒ Δ 里有一条
     * ⇒ 返回后必须被清掉（K-3.5「调用结束即丢弃」）。 */
    printf("\n[D5：δ 展开产生的 Δ 不得残留]\n");
    {
        lz2_env env;
        lz2_term c4 = LZ2_TERM_NONE;

        ck_err(lz2_sort(&a, 0u, &d5_sort0), LZ_OK, "D5 env：Sort 0");
        ck_err(lz2_sort(&a, 1u, &d5_sort1), LZ_OK, "D5 env：Sort 1");
        ck_err(lz2_const(&a, D5_CID, &c4), LZ_OK, "D5 env：Const 4");

        env.get_type = d5_get_type;
        env.get_body = d5_get_body;
        env.is_transparent = d5_is_transparent;
        env.get_height = d5_get_height;
        env.ctx = NULL;

        /* 用带 env 的配置重新初始化（同一个 k，同一个 arena） */
        ck_err(lz2_kernel_init(k, &a, &env, g_thbuf, g_tt, g_nn, 64u), LZ_OK,
               "D5 env：重新 init（透明常量环境）");

        v = lz2_kernel_conv(k, c4, d5_sort0);
        ck(lz2_v_is_yes(v), "conv(Const4, Sort0) = YES（走 δ 展开）");
        ck(lz2_kernel_delta_depth(k) == 0u,
           "**δ 展开之后 Δ 深度仍为 0**（修前这里是 1 —— Δ 跨调用残留）");

        t = LZ2_TERM_NONE;
        v = lz2_kernel_infer(k, c4, &t);
        ck(lz2_v_is_yes(v), "infer(Const4) = YES（env 提供类型）");
        ck(lz2_kernel_delta_depth(k) == 0u, "infer 之后 Δ 深度仍为 0");

        /* 恢复空 env 供后续用例 */
        ck_err(lz2_kernel_init(k, &a, NULL, g_thbuf, g_tt, g_nn, 64u), LZ_OK,
               "D5 env：恢复空 env");
    }

    /* ---------------- CV-RPI-SEM：规则 NO ≠ 过程 NO ----------------
     *
     * `conv = rpi || core`（`conv.h`）⇒ `lz2_conv_rpi` 是**一条规则**：
     * 它的 NO 是"这条析取项没证出来"，**不是**"确定不等"。
     * 而 `lz2_conv` / `lz2_conv_tristate` 是**判定过程**，它们的 NO 才是不等。
     *
     * `[实测]` 一次对抗性审核把这两者混了，把
     * 「conv_rpi(NULL hooks, Sort0, Sort0) => NO」判成"公开 API 撒谎"。
     * 本段把"两者是**不同**的东西"钉住：
     *   · conv_rpi 在缺 hook 时给 NO（规则不适用）
     *   · 同一个 conv 调用（缺 hook）仍给 YES（过程照样判定）
     * ⇒ 若有人把 conv_rpi 的 NO 改成 INC，或把 conv 的回退删掉，这里就红。
     */
    printf("\n[CV-RPI-SEM：规则 NO 与过程 NO 不同]\n");
    {
        lz2_conv_hooks h;
        lz2_verdict vr, vc;
        lz2_fuel lf = lz2_fuel_default();
        lz2_delta ld;
        /* `lz2_kernel` 是**不透明**的 ⇒ 拿不到 `k->fuel` / `k->dl`。
         * 这正是 K-7A.3 想要的（调用者改不了内部状态）。
         * ⇒ 本段用**本地**的 fuel / delta，它们与 `k` 无关。 */
        static uint32_t ldbuf[64];

        h.type_of = NULL;
        h.is_prop = NULL;
        h.ctx = NULL;
        h.fuel = &lf;
        h.binders_entered = NULL;
        lz2_delta_init(&ld, ldbuf, 64u);

        vr = lz2_conv_rpi(&a, NULL, &ld, &h, 0u, s0, s0);
        ck(lz2_v_is_no(vr),
           "conv_rpi(缺 hook, Sort0, Sort0) = NO（**规则不适用**，不是不等）");

        vc = lz2_kernel_conv(k, s0, s0);
        ck(lz2_v_is_yes(vc),
           "conv(缺 hook, Sort0, Sort0) = YES（**过程**照样判定 —— 两者不同）");

        /* 关键安全方向：缺 hook 绝不能比完整 hooks 更宽（不会假 YES） */
        vr = lz2_conv_rpi(&a, NULL, &ld, &h, 0u, s0, s1);
        ck(lz2_v_is_no(vr) || lz2_v_is_inc(vr),
           "conv_rpi(缺 hook, Sort0, Sort1) **不得**给 YES（方向安全）");
    }

    /* ---------------- \u0394 \u5728\u6bcf\u6b21\u8c03\u7528\u524d\u88ab\u6e05 ---------------- */
    printf("\n[Δ 的生命周期]\n");
    {
        /* 两次连续的 conv：若 Δ 不清，第二次会更快"命中已展开"从而行为不同。
         * 这里不做时间比较（不可靠），而是断言**两次结果一致** ——
         * 一个不清 Δ 的实现会在某种常量链上给出不同答案，
         * 而 `test_whnf_entrypoints` 那里已有常量链夹具。
         * 本段的判据是"总流程的边界可观测"：spent 在两次之间被重置。 */
        lz2_verdict v1, v2;
        uint32_t sp1;
        v1 = lz2_kernel_conv(k, s0, s1);
        sp1 = lz2_kernel_fuel_spent(k);
        v2 = lz2_kernel_conv(k, s0, s1);
        ck(lz2_v_is_no(v1) && lz2_v_is_no(v2),
           "连续两次 conv 结论一致");
        ck(sp1 == lz2_kernel_fuel_spent(k),
           "两次的 spent 相同（每次调用前重置，Δ 不跨调用累积）");
    }

    /* ---------------- 参数检查 ---------------- */
    printf("\n[参数检查]\n");
    ck(lz2_v_has_err(lz2_kernel_infer(NULL, s0, &t)),
       "infer(NULL k) ⇒ 带 err 的 verdict");
    ck(lz2_v_has_err(lz2_kernel_infer(k, s0, NULL)),
       "infer(out=NULL) ⇒ 带 err 的 verdict");
    ck(lz2_v_has_err(lz2_kernel_check(NULL, s0, s1)),
       "check(NULL k) ⇒ 带 err 的 verdict");
    ck(lz2_v_has_err(lz2_kernel_conv(NULL, s0, s1)),
       "conv(NULL k) ⇒ 带 err 的 verdict");
    ck(lz2_kernel_theta_depth(NULL) == 0u, "theta_depth(NULL) = 0（不崩）");
    ck(lz2_kernel_fuel_spent(NULL) == 0u, "fuel_spent(NULL) = 0（不崩）");
    ck_err(lz2_kernel_set_fuel(NULL, lz2_fuel_default()), LZ_E_INTERNAL,
           "set_fuel(NULL) ⇒ INTERNAL");

    printf("\n====================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
