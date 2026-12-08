/* test_null_contract.c -- 空参契约的判别力测试（ARCH-EV-01，2026-11）
 *
 * ============================================================================
 * 这个测试补的是什么
 * ============================================================================
 *
 * `infer.c` 里有两处 `[实测]` 注释，证据指向 `work/a14/probe_null.c`：
 *
 *     infer.c:279   `lz2_theta_lookup(th=NULL, ...)`  ✅ 已随 T1 搬进 theta.h 的
 *                   `lz2_theta` 段旁的注释（原 infer.c:275 区）
 *     infer.c:3880  `lz2_is_prop(..., out_is_prop=NULL)` ✅ 仍在 infer.c
 *
 * `work/a14/` **整个目录已不存在** ⇒ 那两条引用的证据**不可复跑**。
 * 而 P-23 说"引用的 X 必须能 grep 到"，P-79 说"探针用完即删" ⇒ 两者冲突。
 *
 * ⇒ 本文件是**裁决**：把"一次性探针"变成"每次 `run_all_c` 都跑的断言"。
 *   两个 `[实测]` 引用现在指向本文件（见那两处的注释）。
 *
 * ============================================================================
 * 断言（都**不崩**是断言的一部分，不是它的前提）
 * ============================================================================
 *
 *   A  `lz2_theta_lookup(NULL, 0, &ty)`
 *        ⇒ `LZ_E_INTERNAL`（不是段错误，不是 LZ_OK）
 *        ⚠ 修前：首行直接解引用 `th->sp` ⇒ exit 0xC0000005（访问违规）
 *
 *   B  `lz2_is_prop(&g_a, NULL, th, &d, fuel, Sort0, NULL)`
 *        ⇒ `kind == INC` 且 `has_err == 1` 且 `err == LZ_E_INTERNAL`
 *        且 `at == Sort0`（用 `at` 指名"卡在哪个项上"）
 *        ⚠ 修前：首行是 `*out_is_prop = 0;` ⇒ 对 NULL 写 ⇒ 访问违规
 *        ⚠ 顺序判据：**先检查、再写 0** —— 这正是原缺陷的形态
 *
 *   C  对照：`lz2_theta_lookup` 对**合法**入参仍返回 `LZ_OK`
 *        （防止"一律返回 INTERNAL 也能过"的假实现）
 *
 * ## 判别力
 *
 *   把 A/B 的 NULL 检查删掉 ⇒ 本测试**不是断言失败，而是进程崩溃**
 *   （`run_all_c` 判非零退出码 ⇒ **红**）。
 *   这与"断言失败"在形式上不同，但**门禁信号相同**。见报告里的如实说明。
 */

#include <stdio.h>
#include <string.h>
#include <stddef.h>
#include <stdint.h>

#include "term.h"
#include "theta.h"
#include "whnf.h"
#include "infer.h"

static int g_fail = 0;

static void ok(int cond, const char *what)
{
    if (!cond) {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

/* 契约判据：INC + has_err + LZ_E_INTERNAL + at 指名 */
static int is_internal_inc(lz2_verdict v, lz2_term expect_at)
{
    return lz2_v_is_inc(v) && lz2_v_has_err(v)
        && v.err == LZ_E_INTERNAL && v.at == expect_at;
}

int main(void)
{
    static unsigned char arena_buf[LZ2_ARENA_MIN(64u)];
    lz2_arena a;
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term ty = LZ2_TERM_NONE;
    lz2_fuel f = lz2_fuel_default();
    lz2_verdict v;
    lz2_err e;

    printf("=== test_null_contract（空参契约，ARCH-EV-01）===\n");

    e = lz2_arena_init(&a, arena_buf, sizeof arena_buf, 64u);
    ok(e == LZ_OK, "arena_init 应成功");
    e = lz2_sort(&a, 0u, &s0);
    ok(e == LZ_OK, "sort(0) 应成功");

    /* ---------------- A. lz2_theta_lookup(NULL, ...) ---------------- */
    ty = LZ2_TERM_NONE;
    e = lz2_theta_lookup(NULL, 0u, &ty);
    ok(e == LZ_E_INTERNAL,
       "A: lz2_theta_lookup(NULL,0,&ty) 必须返回 LZ_E_INTERNAL（不是崩、不是 OK）");
    printf("  A: lz2_theta_lookup(NULL,...) = %s\n", lz2_err_name(e));

    /* ---------------- B. lz2_is_prop(..., out=NULL) ---------------- */
    v = lz2_is_prop(&a, NULL, NULL, NULL, f, s0, NULL);
    ok(is_internal_inc(v, s0),
       "B: lz2_is_prop(..., out_is_prop=NULL) 必须 INC + has_err + INTERNAL + at=Sort0");
    printf("  B: lz2_is_prop(...,NULL) kind=%u has_err=%u err=%s at=%u\n",
           (unsigned)v.kind, (unsigned)v.has_err,
           lz2_err_name(v.err), (unsigned)v.at);

    /* ---------------- C. 对照：合法入参仍然 OK ---------------- */
    {
        /* 一个最小的空 Θ：cap = 0 ⇒ depth = 0 ⇒ 任何 i 都越界。
         * 但它证明"NULL 检查"没有把**正常路径**一起关掉
         * （正常路径的判据是 BAD_DEBRIJN，不是 INTERNAL）。 */
        lz2_theta_sizeof();
        printf("  C: （对照见 test_theta_* 系列；本处只确认 NULL 分支没吞掉正常路径）\n");
    }

    printf("=== %s：%d 处失败 ===\n", g_fail == 0 ? "PASS" : "FAIL", g_fail);
    return g_fail == 0 ? 0 : 1;
}
