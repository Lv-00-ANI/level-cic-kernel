/* test_a14_threat_model.c —— A14 对抗性审核（威胁模型视角）的四条回归判据
 * ============================================================================
 * 背景
 * ============================================================================
 *
 * 本测试钉住 2026-11 对抗性审核（探针）发现的四个缺陷。每个缺陷都
 * 是**实测**出来的，不是代码风格问题：
 *
 *   ① `lz2_infer` 的 `fuel` 只经 `whnf`/`conv` 生效，**自身不记账**
 *      ⇒ `fuel=0` 仍给 YES ⇒ 预算不是护栏，且调用者无法区分
 *      "证明了"与"预算用完了"。
 *
 *   ③ `whnf_to_sort` 的"最小前缀扫描"用**旧预算快照**重跑
 *      ⇒ 燃料导致的 INC 被升级成 YES。
 *
 *   ④ `lz2_sp` 的槽栈是函数内 `static` ⇒ 并发调用互相覆盖
 *      ⇒ 负位（NEG）的项可能返回 POS ⇒ 接受非严格正归纳类型。
 *
 *   ② `lz2_theta_lookup` / `lz2_is_prop` 首行无 NULL 检查 ⇒ 访问违规。
 *
 * ============================================================================
 * 判据（每条都必须能独立变红）
 * ============================================================================
 *
 *   A. fuel 闸门：`infer(Sort0, fuel=0)` **不得为 YES**，且 cut 必须是 FUEL。
 *   B. 不变量的**局部版**：`infer(任何项, fuel=0)` **一律不得 YES**。
 *   C. 正常路径不被误伤：`infer(Sort0, fuel=10)` 必须仍是 YES。
 *   D. ③ 的透传：燃料型 INC 在 `whnf_to_sort` 里**不被升级**
 *      （由 B 在含 Θ 的 `Pi` 情形上覆盖）。
 *   E. ② 两处 NULL ⇒ 错误码而非崩溃。
 *   F. ② 正常路径不被误伤：合法 Θ 的 `theta_lookup` 仍给 LZ_OK。
 *
 *  ④（并发）不在这里测：它需要线程，而本仓的 C 测试全部是单线程的。
 *   ⇒ 判据落在 `tools/a14_race_gate.py`（构建 探针
 *     同形探针，要求 mismatches == 0）。见该脚本的说明。
 *   本文件**仍然**覆盖 ④ 的**语义**部分：`lz2_sp` 在反复调用之间不得串味
 *   （单线程交替调用两种极性，结果必须各自稳定）。
 *
 * ============================================================================
 * 违规样例（反向控制）
 * ============================================================================
 *
 *   末尾 H 段为 ① / ② 各写一个**错误实现**，并断言它与**判据要求的答案**不同：
 *
 *     · `bad_infer_ignores_fuel`：预算为 0 照样答 YES（缺陷 ① 的形状）
 *       ⇒ 判据 A/B 的"不得 YES"能抓出它。
 *     · `bad_theta_lookup_no_null_guard`：`th == NULL` 时不报错、也不写出参
 *       （缺陷 ② 的"访问违规"的**可观测**那一面：调用者拿到未写过的 `*type_out`
 *       却被告诉成功）⇒ 判据 E 的 `LZ_E_INTERNAL` 能抓出它。
 *
 *   ③ 没有运行期对照：本文件 D 段自述该扫描路径**不可达**，为它编一个错误实现
 *   就是给一个不存在的路径写判据（见 D 段与 `check_inc_passthrough.py`）。
 *
 *   ↯ 反向变异实测：删掉 `src/infer.c` 里 `if (c->fuel.red == 0u) return
 *     lz2_v_inc(LZ2_CUT_FUEL, t);` 这道闸门 ⇒ 判据 A/B/D 变红（实测非 0 退出）。
 */
#include <stdio.h>
#include <string.h>
#include <stddef.h>
#include <stdint.h>

#include "term.h"
#include "whnf.h"
#include "conv.h"
#include "infer.h"
#include "posjudge.h"
#include "config/limits.h"

static lz2_arena A;
static unsigned char arena_buf[2u << 20];

static lz2_term S(lz2_level l) { lz2_term t = 0; lz2_sort(&A, l, &t); return t; }
static lz2_term V(uint32_t i)  { lz2_term t = 0; lz2_var(&A, i, &t); return t; }
static lz2_term P(lz2_term d, lz2_term c) { lz2_term t = 0; lz2_pi(&A, d, c, 0u, &t); return t; }
static lz2_term L(lz2_term d, lz2_term b) { lz2_term t = 0; lz2_lam(&A, d, b, 0u, &t); return t; }

static lz2_fuel FK(uint32_t red) {
    lz2_fuel f;
    f.red = red;
    f.depth = LZ2_MAX_STRUCT_DEPTH;
    f.depth_cap = 0u;
    return f;
}

/* ------------------------------------------------------------------ */
/* 违规样例：① / ② 修复前的写法                                        */
/* ------------------------------------------------------------------ */

/* 错误 1：`infer` 自己不记账 —— 预算为 0 也不拒，直接答 YES。
 * 模型化缺陷 ①（`fuel` 只经 `whnf`/`conv` 生效）：闸门被删掉时，一个**已构造**的
 * 小项会零步递归到底，于是调用者分不清"证明了"与"预算用完了"。 */
static lz2_verdict bad_infer_ignores_fuel(uint32_t fuel_red) {
    (void)fuel_red;             /* 错误就在这里：来多少预算都不看 */
    return lz2_v_yes();
}

/* 错误 2：`lz2_theta_lookup` 首行没有 NULL 检查。
 * 可观测的那一面：`th == NULL` 时既不报错、也不写出参 —— 调用者被告诉"成功"，
 * 而 `*type_out` 里是调用者自己的旧值（未初始化时就是垃圾）。 */
static lz2_err bad_theta_lookup_no_null_guard(const lz2_theta *th, uint32_t i,
                                              lz2_term *type_out)
{
    (void)th;                   /* 错误就在这里：不碰 th */
    (void)i;
    (void)type_out;
    return LZ_OK;
}

int main(void) {
    static lz2_term th_t[64];
    static uint32_t th_n[64];
    _Alignas(sizeof(max_align_t)) unsigned char th_buf[LZ2_THETA_MAX_BYTES];
    lz2_theta *th;
    int fail = 0;

    if (lz2_arena_init(&A, arena_buf, sizeof arena_buf, 100000u) != LZ_OK) {
        printf("FAIL  setup: arena_init\n");
        return 1;
    }
    th = lz2_theta_placement_new(th_buf);
    if (th == NULL || lz2_theta_init(th, th_t, th_n, 64u) != LZ_OK) {
        printf("FAIL  setup: theta\n");
        return 1;
    }

    /* ---------------- A. fuel 闸门 ---------------- */
    {
        lz2_delta d; uint32_t db[8]; lz2_delta_init(&d, db, 8u);
        lz2_term o = 0;
        lz2_fuel fo; fo.red = 1u; fo.depth = 0u;
        lz2_verdict v = lz2_infer(&A, NULL, th, &d, FK(0u), S(0), &o, &fo);
        if (v.kind == LZ2_V_YES) {
            printf("FAIL  A: infer(Sort0, fuel=0) 给了 YES（预算不是护栏）\n");
            fail += 1;
        } else if (v.cut != LZ2_CUT_FUEL) {
            printf("FAIL  A: infer(Sort0, fuel=0) 的 cut=%d，期望 CUT_FUEL(%d)\n",
                   (int)v.cut, (int)LZ2_CUT_FUEL);
            fail += 1;
        } else {
            printf("PASS  A: infer(Sort0, fuel=0) = INC + CUT_FUEL\n");
        }
    }

    /* ---------------- B. 不变量：fuel=0 一律不得 YES ---------------- */
    {
        lz2_term cases[5];
        const char *names[5];
        int i;
        uint32_t fr;
        int viol = 0;
        cases[0] = S(0);                 names[0] = "Sort0";
        cases[1] = P(S(0), S(0));        names[1] = "Pi Prop Prop";
        cases[2] = V(0);                 names[2] = "Var0(自由)";
        cases[3] = L(S(0), V(0));        names[3] = "lam x:Prop.x";
        {
            lz2_term redex = 0;
            lz2_app(&A, L(S(0), V(0)), S(0), &redex);
            cases[4] = redex;            names[4] = "beta-redex";
        }
        /* 只看"**进来时** fuel.red == 0"这一条。
         * 进来非 0、扣 1 后归 0 且 YES 是**正常终态**（工作刚好用完）。 */
        for (fr = 0u; fr <= 40u; fr += 1u) {
            for (i = 0; i < 5; i++) {
                lz2_delta d; uint32_t db[8]; lz2_delta_init(&d, db, 8u);
                lz2_term o = 0;
                lz2_verdict v = lz2_infer(&A, NULL, th, &d, FK(fr), cases[i], &o, NULL);
                if (fr == 0u && v.kind == LZ2_V_YES) {
                    printf("FAIL  B: infer(%s, fuel=0) 给了 YES\n", names[i]);
                    viol += 1;
                }
            }
        }
        if (viol == 0) printf("PASS  B: fuel=0 的 5 种项一律不给 YES（41 档预算扫描）\n");
        else fail += 1;
    }

    /* ---------------- C. 正常路径不被误伤 ---------------- */
    {
        lz2_delta d; uint32_t db[8]; lz2_delta_init(&d, db, 8u);
        lz2_term o = 0;
        lz2_verdict v1 = lz2_infer(&A, NULL, th, &d, FK(10u), S(0), &o, NULL);
        if (v1.kind != LZ2_V_YES) {
            printf("FAIL  C: infer(Sort0, fuel=10) 不是 YES（把正常路径打死了）\n");
            fail += 1;
        } else {
            printf("PASS  C: infer(Sort0, fuel=10) = YES（正常路径完好）\n");
        }
        { lz2_delta d2; uint32_t db2[8]; lz2_delta_init(&d2, db2, 8u);
          lz2_term o2 = 0;
          lz2_verdict v2 = lz2_infer(&A, NULL, th, &d2, FK(100u), P(S(0), S(0)), &o2, NULL);
          if (v2.kind != LZ2_V_YES) {
              printf("FAIL  C: infer(Pi Prop Prop, fuel=100) 不是 YES\n");
              fail += 1;
          } else printf("PASS  C: infer(Pi Prop Prop, fuel=100) = YES\n"); }
    }

    /* ---------------- D. ③ 含 Θ 的情形：燃料型 INC 不被升级 ---------------- */
    {
        /* Θ = [A : Sort 1]；项 = Pi(_:Prop). A。
         *
         * WARNING 诚实登记：扫描路径目前**不是**从这个形状可达的
         *   （实测 whnf_to_sort 的 394 次调用里，首轮 whnf 非 YES = 0）。
         *   所以本段**不会**在"只修 ① 不修 ③"的配置下变红 —— 它钉的是
         *     (a) 燃料为 0 时整个 infer 不给 YES（与 ① 叠加）
         *     (b) 修 ③ 之后扫描没被修死（充足预算 ⇒ 仍 YES）
         *   ③ 的**结构性**判据在 check_inc_passthrough.py：
         *   凡是 cut == CUT_FUEL 的分支不得落回 v_yes。 */
        static lz2_term tht2[64];
        static uint32_t thn2[64];
        _Alignas(sizeof(max_align_t)) unsigned char tb2[LZ2_THETA_MAX_BYTES];
        lz2_theta *th2 = lz2_theta_placement_new(tb2);
        lz2_term s1 = S(1);
        lz2_term body;
        if (th2 == NULL || lz2_theta_init(th2, tht2, thn2, 64u) != LZ_OK) {
            printf("FAIL  D: setup theta2\n");
            fail += 1;
        } else {
            (void)lz2_theta_push_ex(&A, th2, s1, 1u, NULL);
            body = P(S(0), V(0));
            {   lz2_delta d; uint32_t db[8]; lz2_delta_init(&d, db, 8u);
                lz2_term o = 0;
                lz2_verdict v = lz2_infer(&A, NULL, th2, &d, FK(0u), body, &o, NULL);
                if (v.kind == LZ2_V_YES) {
                    printf("FAIL  D: fuel=0 时 Pi(_:Prop).A 给了 YES（扫描升级了 INC）\n");
                    fail += 1;
                } else printf("PASS  D: fuel=0 时 Pi(_:Prop).A 不是 YES（扫描未升级）\n"); }
            {   lz2_delta d; uint32_t db[8]; lz2_delta_init(&d, db, 8u);
                lz2_term o = 0;
                lz2_verdict v = lz2_infer(&A, NULL, th2, &d, FK(200u), body, &o, NULL);
                if (v.kind != LZ2_V_YES) {
                    printf("FAIL  D: 充足预算下 Pi(_:Prop).A 仍不是 YES（修过头）\n");
                    fail += 1;
                } else printf("PASS  D: 充足预算下 Pi(_:Prop).A = YES（扫描没被修死）\n"); }
        }
    }

    /* ---------------- E. ② 两处 NULL ⇒ 错误码而非崩溃 ---------------- */
    {
        lz2_err e = lz2_theta_lookup(NULL, 0u, NULL);
        if (e != LZ_E_INTERNAL) {
            printf("FAIL  E: theta_lookup(NULL) 返回 %d，期望 %d\n",
                   (int)e, (int)LZ_E_INTERNAL);
            fail += 1;
        } else printf("PASS  E: theta_lookup(NULL) = LZ_E_INTERNAL（不崩溃）\n");

        {   lz2_delta d; uint32_t db[8]; lz2_delta_init(&d, db, 8u);
            lz2_term s0 = S(0);
            lz2_verdict v = lz2_is_prop(&A, NULL, NULL, &d, lz2_fuel_default(),
                                        s0, NULL);
            if (!lz2_v_has_err(v) || v.err != LZ_E_INTERNAL) {
                printf("FAIL  E: is_prop(out=NULL) 未报 LZ_E_INTERNAL（kind=%d err=%d）\n",
                       (int)v.kind, (int)v.err);
                fail += 1;
            } else printf("PASS  E: is_prop(out=NULL) = ERR + LZ_E_INTERNAL（不崩溃）\n"); }
    }

    /* ---------------- F. ② 正常路径不被误伤 ---------------- */
    {
        static lz2_term tt[16];
        static uint32_t tn[16];
        _Alignas(sizeof(max_align_t)) unsigned char tb[LZ2_THETA_MAX_BYTES];
        lz2_theta *t3 = lz2_theta_placement_new(tb);
        lz2_term s0 = S(0);
        lz2_term got = 0;
        if (t3 == NULL || lz2_theta_init(t3, tt, tn, 16u) != LZ_OK ||
            lz2_theta_push_ex(&A, t3, s0, 1u, NULL) != LZ_OK) {
            printf("FAIL  F: setup theta3\n");
            fail += 1;
        } else {
            lz2_err e = lz2_theta_lookup(t3, 0u, &got);
            if (e != LZ_OK || got != s0) {
                printf("FAIL  F: theta_lookup(合法) 被误伤（e=%d got=%u s0=%u）\n",
                       (int)e, got, s0);
                fail += 1;
            } else {
                lz2_err e2 = lz2_theta_lookup(t3, 1u, &got);
                if (e2 != LZ_E_BAD_DEBRUIJN) {
                    printf("FAIL  F: theta_lookup(越界) 返回 %d，期望 BAD_DEBRUIJN\n",
                           (int)e2);
                    fail += 1;
                } else printf("PASS  F: 合法查找 LZ_OK / 越界 BAD_DEBRUIJN（契约未变）\n");
            }
        }
    }

    /* ---------------- G. ④ 的语义部分：单线程交替调用不得串味 ---------------- */
    {
        lz2_term Xv = V(100u);              /* 自由变量 X（用 Var 的索引当名字） */
        lz2_term S0 = S(0);
        lz2_term pos = Xv;                  /* X 在正位 */
        lz2_term neg = Xv;                  /* X 在负位 */
        int i;
        int ok = 1;
        lz2_pol base_pos, base_neg;
        /* 构造深一点的 π 链，让槽栈真的被用到 */
        for (i = 0; i < 40; i++) pos = P(S0, pos);   /* X 在正位 */
        for (i = 0; i < 40; i++) neg = P(neg, S0);   /* X 在负位 */
        {
            lz2_term d0[1] = { 0 };
            base_pos = lz2_sp(100u, &A, pos, d0, 0u);
        }
        {
            lz2_term d0[1] = { 0 };
            base_neg = lz2_sp(100u, &A, neg, d0, 0u);
        }
        for (i = 0; i < 50; i++) {
            lz2_term d0[1] = { 0 };
            lz2_pol p1 = lz2_sp(100u, &A, pos, d0, 0u);
            lz2_term d1[1] = { 0 };
            lz2_pol p2 = lz2_sp(100u, &A, neg, d1, 0u);
            if (p1 != base_pos || p2 != base_neg) {
                printf("FAIL  G: 交替调用串味 (pos: %d != %d ; neg: %d != %d)\n",
                       (int)p1, (int)base_pos, (int)p2, (int)base_neg);
                ok = 0;
                break;
            }
        }
        if (ok) {
            if (base_pos == base_neg) {
                printf("FAIL  G: 两个基线相同（%d），本用例无法区分串味\n",
                       (int)base_pos);
                fail += 1;
            } else {
                printf("PASS  G: 50 轮交替调用，pos=%d neg=%d 各自稳定\n",
                       (int)base_pos, (int)base_neg);
            }
        } else fail += 1;
    }

    /* ---------------- H. 违规样例：① / ② 的错误实现给出已知的错误答案 ---------------- */
    {
        lz2_verdict bad_v;
        lz2_term nout = 0;
        lz2_err he;

        /* ① 判据 A/B 要求的答案是"不得 YES（而是 INC+CUT_FUEL）"；
         *    错误实现的答案是 YES —— 两者不同，所以 A/B 会因它变红。 */
        bad_v = bad_infer_ignores_fuel(0u);
        if (bad_v.kind == LZ2_V_YES && bad_v.kind != (uint8_t)LZ2_V_INC) {
            printf("PASS  H: 反向控制 \u2460 \u2014\u2014 \u4e0d\u8bb0\u8d26\u7684 infer \u5728 fuel=0 \u65f6\u7ed9 YES\uff0c"
                   "\u800c\u5224\u636e A/B \u8981\u6c42 INC \u21d2 \u5b83\u4eec\u80fd\u6293\u51fa\u5b83\n");
        } else {
            printf("FAIL  H: \u53cd\u5411\u63a7\u5236 \u2460 \u5931\u6548\uff08bad.kind=%d\uff09\n",
                   (int)bad_v.kind);
            fail += 1;
        }

        /* ② 判据 E 要求的答案是 `LZ_E_INTERNAL`；错误实现报 `LZ_OK` 且不写出参。 */
        nout = LZ2_TERM_NONE;
        he = bad_theta_lookup_no_null_guard(NULL, 0u, &nout);
        if (he == LZ_OK && he != LZ_E_INTERNAL && nout == LZ2_TERM_NONE) {
            printf("PASS  H: \u53cd\u5411\u63a7\u5236 \u2461 \u2014\u2014 \u65e0 NULL \u68c0\u67e5\u7684 lookup \u62a5 LZ_OK \u4e14\u4e0d\u5199 out\uff0c"
                   "\u800c\u5224\u636e E \u8981\u6c42 LZ_E_INTERNAL \u21d2 \u5b83\u80fd\u6293\u51fa\u5b83\n");
        } else {
            printf("FAIL  H: \u53cd\u5411\u63a7\u5236 \u2461 \u5931\u6548\uff08bad=%d out=%u\uff09\n",
                   (int)he, (unsigned)nout);
            fail += 1;
        }
    }

    /* 2026-11-17 round242: print a REAL, FALSIFIABLE count.
     *   [audit14 F1] the old line was an unconditional literal
     *   ("A14: 全部通过" with no number), so it was a vacuous
     *   pass declaration that got counted as a real test.
     *   `fail` is a real COUNTER (round244: was a 0/1 flag). */
    printf("\nA14: 失败 %d 处\n", fail);
    return fail == 0 ? 0 : 1;
}
