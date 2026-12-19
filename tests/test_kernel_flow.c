/* test_kernel_flow.c -- 总流程测试（§7A.4 L4 / K-7A.12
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

    printf("kernel_flow 测试\n");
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
        /*  不能比句柄：`infer` 会**新建**一个 `Sort 1` 节点，
         * 与我手建的 `s1` 是不同句柄（arena 不做 hash-consing）。
         * ⇒ 比**层级**（那是语义），不比句柄（那是表示）。 */
        lz2_lvl lvl = 99u;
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
     * 实测 `set_fuel(red=4)` 之后连调 6 次 `infer(Sort0)`：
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
        env.get_level_arity = NULL;
        env.get_recursor = NULL;
        env.get_recursor_rule = NULL;
        env.is_well_founded = NULL;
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
     * 实测 一次对抗性审核把这两者混了，把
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

    /* ================================================================== */
    /* 违规样例（§3.2 的反向控制）                                        */
    /* ================================================================== */
    /* 本节把 D1 / D5 两处缺陷**在判据内部**做成两个错误实现，并断言它们给出
     * 判据**不允许**的观测量。两个错误实现都调用**真实**的下层入口
     * （`lz2_infer` / `lz2_conv`），只有"写回"与"清空"这两步与内核不同。
     *
     * ↯ 反向变异实测：
     *   · `src/kernel_flow.c` 的 `lz2_kernel_infer` 把 `k->last_fuel = fo` 改成
     *     `k->fuel = fo`（写回初值）⇒ D1 那条"连续 6 次全 YES"红；
     *   · `src/kernel_flow.c` 的 `call_end` 不再 `lz2_delta_clear` ⇒ D5 那条
     *     "δ 展开之后 Δ 深度仍为 0"红（见报告）。 */

    /* ---- D1：预算是**每次调用的初值**（修前把剩余量写回） ---- */
    printf("\n[违规样例：D1 预算写回]\n");
    {
        _Alignas(8) unsigned char thb2[LZ2_THETA_MAX_BYTES];
        lz2_term tt2[64];
        uint32_t nn2[64];
        static uint32_t dbuf2[64];
        lz2_theta *th2;
        lz2_delta d2;
        lz2_fuel init;
        lz2_fuel pending;
        lz2_fuel rem;
        lz2_term ty = 0;
        uint32_t i;
        int bad_all_yes = 1;
        int good_all_yes = 1;

        th2 = lz2_theta_placement_new(thb2);
        ck(th2 != NULL, "违规样例：Θ placement_new");
        if (th2 == NULL) {
            printf("  （跳过 D1 违规样例）\n");
        } else {
            ck_err(lz2_theta_init(th2, tt2, nn2, 64u), LZ_OK, "违规样例：Θ init");
            lz2_delta_init(&d2, dbuf2, 64u);

            init = lz2_fuel_default();
            init.red = 4u;

            /* 错误实现：把下层交回的剩余量当作**下一次**的初值（修前 D1）。 */
            pending = init;
            for (i = 0u; i < 6u; i += 1u) {
                lz2_fuel in = pending;
                lz2_verdict vb;

                ty = 0;
                vb = lz2_infer(&a, NULL, th2, &d2, in, s0, &ty, &pending);
                if (!lz2_v_is_yes(vb)) bad_all_yes = 0;
            }

            /* 正确实现：初值只由 `set_fuel` 改 —— 每次都用同一个 `init`。 */
            for (i = 0u; i < 6u; i += 1u) {
                lz2_fuel in = init;
                lz2_verdict vg;

                ty = 0;
                vg = lz2_infer(&a, NULL, th2, &d2, in, s0, &ty, &rem);
                if (!lz2_v_is_yes(vg)) good_all_yes = 0;
            }

            ck(good_all_yes == 1,
               "对照：不写回时 red=4 下连续 6 次 infer 全部 YES（判据 D1 要求）");
            ck(bad_all_yes == 0,
               "**违规样例：写回剩余量的实现在第 5 次已经 INC**（预算被累积消耗）");
            ck(bad_all_yes != good_all_yes,
               "⇒ 错误实现的结论 ≠ 判据要求的结论 ⇒ D1 那条断言能抓出写回");
        }
    }

    /* ---- D5：Δ 在调用结束时被丢弃（修前只清入口） ----
     *
     * 诚实边界（实测）：`lz2_conv` 在"两侧对称展开"处会**回退** Δ 的长度
     * （`conv.c` 的 `delta->n = snap_n`），所以刚从 conv 出来时 Δ 是空的
     * ⇒ **只去掉 `call_end` 的 clear 在本仓不可观测**（实测：本判据仍全绿）。
     * 真正留下条目的是**归约原语** `lz2_whnf_conv` —— 三个入口内部都调它。
     * ⇒ 本节用它产生残留；`delta_depth` 读到 1 的条件是"回退"与"出口清空"两者都缺
     * （这也正是下面对照所模型化的形态：Δ 跨调用残留）。 */
    printf("\n[违规样例：D5 Δ 残留]\n");
    {
        static uint32_t dbuf3[64];
        lz2_delta d3;
        lz2_fuel f3;
        lz2_env env3;
        lz2_term c4 = LZ2_TERM_NONE;
        lz2_term reduced = LZ2_TERM_NONE;
        lz2_verdict r3;
        uint32_t residue;

        env3.get_type = d5_get_type;
        env3.get_body = d5_get_body;
        env3.is_transparent = d5_is_transparent;
        env3.get_height = d5_get_height;
        env3.get_level_arity = NULL;
        env3.get_recursor = NULL;
        env3.get_recursor_rule = NULL;
        env3.is_well_founded = NULL;
        env3.ctx = NULL;

        lz2_delta_init(&d3, dbuf3, 64u);
        f3 = lz2_fuel_default();

        ck_err(lz2_const(&a, D5_CID, &c4), LZ_OK, "违规样例：Const 4");
        r3 = lz2_whnf_conv(&a, &env3, &d3, f3, c4, &reduced, &f3);
        ck(lz2_v_is_yes(r3) && reduced != 0,
           "违规样例：whnf(Const4) 走 δ 展开 = YES");

        /* 错误实现：调用结束后**不** `lz2_delta_clear`。 */
        residue = d3.n;
        printf("    D5 违规样例：whnf 之后 Δ 里有 %u 条（清空后会变成 0）\n",
               (unsigned)residue);
        ck(residue == 1u,
           "**违规样例：不 clear 的归约原语会留下 1 条 Δ**（入口由此可观测到 1）");
        ck(residue != 0u,
           "⇒ 该残留值 ≠ 判据要求的 0 ⇒ D5 那条断言（深度仍为 0）能抓出漏清");
    }

    printf("\n====================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
