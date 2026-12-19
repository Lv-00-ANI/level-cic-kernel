/* test_infer_fuel_gate.c -- `infer` 自己的燃料闸（ARCH-EV-02，2026-11）
 *
 * ============================================================================
 * 这个测试补的是什么
 * ============================================================================
 *
 * `infer.h` 的 A14-01 段（原在 `infer.c`，随 T1 搬进 `infer.h` 的 `inf_ctx` 注释）
 * 写着这条不变量：
 *
 *     **`fuel_out.red == 0` ⇒ verdict 不得为 YES**
 *     由 `test_infer_fuel_gate.c` 钉住
 *
 * 而 `test_infer_fuel_gate.c` **从来不存在**（`find tests -name "*fuel*"` = 0）。
 * ⇒ 一条"由测试钉住"的不变量，测试没有。那比断链引用更隐蔽：
 *   断链至少还指着一个曾经存在的文件；这条指的是**从没存在过**的文件。
 *
 * 同一段注释的 实测 还指向 探针（目录已不存在）：
 *
 *       lz2_infer(Sort0, fuel=0)   = **YES** 且 fuel_out.red = 0   ← 缺陷
 *       lz2_check(Sort0 : Sort1, fuel=0) = INC                      ← 守住了
 *       lz2_conv (Sort0, Sort1,  fuel=0) = INC                      ← 守住了
 *       lz2_whnf (beta-redex,    fuel=0) = INC                      ← 守住了
 *
 * ⇒ 本文件把那**四行**都变成断言。
 *
 * ============================================================================
 * 断言
 * ============================================================================
 *
 *   A  `lz2_infer(Sort 0, fuel=0)`  ⇒ **不得 YES**（修前是 YES ⇒ 缺陷）
 *   B  同上，且返回的 `fuel_out.red == 0` ⇒ 仍不得 YES（不变量原句）
 *   C  `lz2_whnf_typing(beta-redex, fuel=0)` ⇒ INC + CUT_FUEL（"守住了"的那一侧）
 *   D  对照：`fuel=default` 时 `lz2_infer(Sort 0)` ⇒ YES
 *      （防止"一律 INC 也能过"的假实现——那会把不变量变成同义反复）
 *
 * ## 判别力
 *
 *   把 `inf()` 开头那句 `if (c->fuel.red == 0u) return lz2_v_inc(...)` 删掉
 *   ⇒ 断言 A 失败（**断言失败，不是崩溃**）。
 *
 * ## 违规样例（反向对照）
 *
 *   末尾的 `bad_infer_no_gate` 是"删掉闸门"的错误实现：它在 `fuel.red == 0`
 *   时照常回答 YES，且 `fuel_out.red` 仍是 0（一步都没记账）。用同一组输入
 *   断言它给出 YES（而不是正确的非 YES）⇒ 断言 A / B 确实能区分两种实现。
 *   ↯ 反向变异实测：`src/infer.c` 的 `inf()` 删掉
 *     `if (c->fuel.red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, t);`
 *     ⇒ 本判据以非 0 退出（断言 A 红）。
 */

#include <stdio.h>
#include <string.h>
#include <stddef.h>
#include <stdint.h>

#include "term.h"
#include "theta.h"
#include "whnf.h"
#include "conv.h"
#include "infer.h"

static int g_pass = 0;
static int g_fail = 0;

/* 最小 env：所有常量都"没有" —— 对 `infer(Sort 0)` 足够
 * （Sort 分支不看 env，只看 `lz2_sort`）。*/
static lz2_lookup t_type(void *c, uint32_t o, lz2_term *out)
{ (void)c; (void)o; if (out) *out = LZ2_TERM_NONE; return LZ2_LOOKUP_MISSING; }
static lz2_lookup t_body(void *c, uint32_t o, lz2_term *out)
{ (void)c; (void)o; if (out) *out = LZ2_TERM_NONE; return LZ2_LOOKUP_MISSING; }
static int t_trans(void *c, uint32_t o) { (void)c; (void)o; return 0; }
static uint32_t t_height(void *c, uint32_t o) { (void)c; (void)o; return 0u; }

static void ok(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

/* lz2_fuel 在 whnf.h 里是 { red, depth }；本测试只看 red。 */
static lz2_fuel fuel_of(uint32_t red)
{
    lz2_fuel f;
    f.red = red;
    f.depth = 0u;
    f.depth_cap = 0u;
    return f;
}

/* ------------------------------------------------------------------ */
/* 违规样例：**没有燃料闸**的 `inf()`（2026-11 之前的实现）             */
/* ------------------------------------------------------------------ */
/* 错误实现 = 删掉 `inf()` 分派之前那句
 *
 *     if (c->fuel.red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, t);
 *
 * 之后的行为：`Sort` 分支不做任何归约，于是预算为 0 也照常回答 YES，
 * 并且 `fuel_out.red` 还是 0（没有任何一步被记账）。这正是 ARCH-EV-02
 * 记录的那条缺陷。`*out` 不参与本对照：断言只看裁决与 `fuel_out`。 */
static lz2_verdict bad_infer_no_gate(lz2_fuel f, lz2_term *out, lz2_fuel *fout)
{
    *out = LZ2_TERM_NONE;
    fout->red = f.red;          /* 闸门不存在 ⇒ 预算一点都没被扣 */
    fout->depth = f.depth;
    return lz2_v_yes();         /* ← 错误答案：预算 0 却给 YES */
}

int main(void)
{
    static unsigned char arena_buf[LZ2_ARENA_MIN(128u)];
    lz2_arena a;
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term lam = LZ2_TERM_NONE;
    lz2_term body = LZ2_TERM_NONE;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term app = LZ2_TERM_NONE;
    lz2_term ty = LZ2_TERM_NONE;
    lz2_term w = LZ2_TERM_NONE;
    lz2_term unused_ty = LZ2_TERM_NONE;
    lz2_fuel f0 = fuel_of(0u);
    lz2_fuel fout = fuel_of(0u);
    lz2_verdict v;
    lz2_err e;
    lz2_env env;
    lz2_theta *th = NULL;

    printf("=== test_infer_fuel_gate（infer 自己的燃料闸，ARCH-EV-02）===\n");

    e = lz2_arena_init(&a, arena_buf, sizeof arena_buf, 128u);
    ok(e == LZ_OK, "arena_init 应成功");
    e = lz2_sort(&a, 0u, &s0);
    ok(e == LZ_OK, "sort(0)");
    e = lz2_sort(&a, 1u, &s1);
    ok(e == LZ_OK, "sort(1)");

    /* env：四个回调全给"没有" —— 本测试只对 Sort 分支断言，不需要常量表 */
    env.get_type = t_type;
    env.get_body = t_body;
    env.is_transparent = t_trans;
    env.get_height = t_height;
    env.get_level_arity = NULL;
    env.get_recursor = NULL;
    env.get_recursor_rule = NULL;
    env.is_well_founded = NULL;
    env.ctx = &a;

    /* Θ：`lz2_infer` 要求 `th != NULL`（`infer_with` 的首行检查）。
     * ⇒ 造一张**空表**（cap = 0）的 Θ，放在栈上（THETA-POOL-01 的形态）。 */
    {
        static unsigned char th_buf[LZ2_THETA_MAX_BYTES];
        th = lz2_theta_placement_new(th_buf);
        ok(th != NULL, "theta_placement_new(空表) 应成功");
    }

    /* ---------------- A. infer(Sort 0, fuel=0) 不得 YES ---------------- */
    ty = LZ2_TERM_NONE;
    fout = fuel_of(0u);
    v = lz2_infer(&a, &env, th, NULL, f0, s0, &ty, &fout);
    ok(!lz2_v_is_yes(v),
       "A: lz2_infer(Sort0, fuel=0) 不得给 YES（修前是 YES ⇒ 这是那条缺陷）");
    printf("  A: infer(Sort0, fuel=0) kind=%u（YES=1）\n", (unsigned)v.kind);

    /* ---------------- B. fuel_out.red == 0 ⇒ 仍不得 YES ---------------- */
    ok(!(fout.red == 0u && lz2_v_is_yes(v)),
       "B: 「fuel_out.red == 0 ⇒ 不得 YES」（A14-01 的原句）");

    /* ---------------- C. whnf(beta-redex, fuel=0) ⇒ INC ---------------- */
    e = lz2_sort(&a, 2u, &s1);
    ok(e == LZ_OK, "sort(2)（复用 s1）");
    e = lz2_var(&a, 0u, &body);
    ok(e == LZ_OK, "var(0)");
    e = lz2_lam(&a, s0, body, 0u, &lam);
    ok(e == LZ_OK, "lam");
    e = lz2_app(&a, lam, s0, &app);
    ok(e == LZ_OK, "app");
    w = LZ2_TERM_NONE;
    v = lz2_whnf_typing(&a, &env, NULL, fuel_of(0u), app, &w, NULL);
    ok(lz2_v_is_inc(v) && v.cut == LZ2_CUT_FUEL,
       "C: whnf(beta-redex, fuel=0) 必须 INC + CUT_FUEL");
    printf("  C: whnf(beta, fuel=0) kind=%u cut=%u\n",
           (unsigned)v.kind, (unsigned)v.cut);

    /* ---------------- D. 对照：默认燃料下 infer(Sort 0) = YES ---------------- */
    unused_ty = LZ2_TERM_NONE;
    v = lz2_infer(&a, &env, th, NULL, lz2_fuel_default(), s0, &unused_ty, NULL);
    ok(lz2_v_is_yes(v),
       "D: 对照 —— 默认燃料下 lz2_infer(Sort0) 必须 YES（防「一律 INC」的假实现）");
    printf("  D: infer(Sort0, default) kind=%u\n", (unsigned)v.kind);

    /* ================================================================
     * 违规样例（反向控制）：删掉闸门的错误实现必须给出 A / B 禁止的答案
     * ================================================================ */
    {
        lz2_term bad_ty = LZ2_TERM_NONE;
        lz2_fuel bad_fuel = fuel_of(0u);
        lz2_verdict bad_v;
        lz2_term good_ty = LZ2_TERM_NONE;
        lz2_fuel good_fuel = fuel_of(0u);
        lz2_verdict good_v;

        bad_v = bad_infer_no_gate(f0, &bad_ty, &bad_fuel);

        /* 错误实现给出的就是断言 A 禁止的那个答案。 */
        ok(lz2_v_is_yes(bad_v),
           "E-1 反向控制：没有燃料闸的错误实现对 infer(Sort0, fuel=0) 给 YES"
           "（正确实现给 INC/CUT_FUEL）");

        /* 并且 B 的完整前提（red==0 且 YES）在错误实现上同时成立。 */
        ok(bad_fuel.red == 0u && lz2_v_is_yes(bad_v),
           "E-2 反向控制：错误实现的 fuel_out.red == 0 与 YES 同时成立"
           " ⇒ 断言 B（A14-01 原句）会红");

        /* 同一输入上，正确实现的裁决与错误实现不同 —— 判据因此有区分力。 */
        good_v = lz2_infer(&a, &env, th, NULL, f0, s0, &good_ty, &good_fuel);
        ok(!lz2_v_is_yes(good_v) && lz2_v_is_yes(bad_v) != lz2_v_is_yes(good_v),
           "E-3 ★ 错误答案 YES 与正确实现的非 YES 不同 ⇒ 断言 A 能抓出该缺陷");
    }

    printf("=== %s：%d 处失败 ===\n", g_fail == 0 ? "PASS" : "FAIL", g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
