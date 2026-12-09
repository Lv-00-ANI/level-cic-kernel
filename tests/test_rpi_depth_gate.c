/* test_rpi_depth_gate.c -- R-PI 深度闸的判别力测试（F-2，2026-11）
 *
 * ============================================================================
 * 问题
 * ============================================================================
 *
 * `LZ2_MAX_RPI_DEPTH` 的默认值就是 `LZ2_MAX_STRUCT_DEPTH`（都是 1024）
 * => `conv_core_fuel` 的结构深度闸（`depth >= LZ2_MAX_STRUCT_DEPTH`）先命中
 * => R-PI 闸（`rpi_depth >= LZ2_MAX_RPI_DEPTH`）在默认配置下永不触发。
 *
 * 后果：把 Π / λ 体里的 `rpi_depth + 1u`（`conv.c:491` / `conv.c:508`）删掉，
 *       全部 35 个 C 测试仍然绿 => 那个 `+ 1u` 没有判别力。
 *
 * ============================================================================
 * 本测试
 * ============================================================================
 *
 * 用独立的编译配置 `-DLZ2_MAX_RPI_DEPTH=N`（`limits.h:523` 的 `#ifndef` 让它生效），
 * 把闸压到 1，于是 `rpi_depth` 的递增变成可观测：
 *
 *   t = pi 0 (Sort 0) (Var 1)     体 = x
 *   u = pi 0 (Sort 0) (Var 0)     体 = y
 *   Θ = [T : Sort 0, x : T, y : T]
 *
 * 断言（同读一次 lz2_conv 的返回值）：
 *
 *   N >= 2（含默认）  => 进体时 rpi_depth = 1 < N => 闸不命中
 *                       => 体内 R-PI 生效 => 体 Var1 vs Var0 判等 => YES
 *   N == 1            => 进体时 rpi_depth = 1 >= 1 => 闸命中
 *                       => 体内 R-PI 不生效 => 结构不等 => 非 YES
 *
 * => 两个配置给不同答案 => `rpi_depth + 1u` 有了判别力。
 * => 若把 `+ 1u` 删掉：rpi_depth 恒 0 => 即使 N == 1 也不命中 => YES
 *    => 与"N == 1 应给非 YES"相反 => 变异被抓。
 *
 * 编译与运行由 `tools/run_all_c.py` 的两个配置负责（见那里的 `RPI_GATE` 段）。
 *
 * ============================================================================
 * ## 违规样例（末尾 `[违规样例]` 一节里的 `bad_*`）
 * ============================================================================
 *
 * 本文件的断言机制**不是** `ck()`：它用 `run_case()` 的 1/0 与 `fail` 计数，
 * 由 `main` 的退出码判定。新增小节沿用该机制（`badck` 直接把失败计入同一个
 * `fail`），不引入第二套失败计数。
 *
 * 文件头点名的变异是"删掉 `conv.c` 的 `rpi_depth + 1u`"。这里把深度记账写成
 * 两个模型：`good_rpi_enter`（进体 +1）与 `bad_rpi_enter`（恒 0），并把
 * `LZ2_MAX_RPI_DEPTH` 的闸门（`>= limit`）也写成模型 ⇒ 可以并排断言：
 *
 *   · LIMIT = 1：正确记账进体后 1 >= 1 命中闸（非 YES）；错误记账 0 >= 1
 *     不命中 ⇒ YES（与"N == 1 应非 YES"相反）。
 *   · LIMIT >= 2（默认 128 也是这一类）：两者都不命中 ⇒ 同答 YES ——
 *     这正是本判据需要第二个编译配置的理由。
 *   · 边界：在 LIMIT-1 层再进一层时，正确实现恰好命中、错误实现漏掉（与
 *     具体 LIMIT 无关）。
 *   · 实测锚：`run_case()` 的答案必须与"正确记账下闸是否命中"一致。
 */

#include <stdio.h>
#include <string.h>
#include <stddef.h>
#include <stdint.h>

#include "term.h"
#include "conv.h"
#include "infer.h"
#include "config/limits.h"

/* ---- hooks：与 conformance_main.c 同形（type_of 走 infer，is_prop 走 is_prop）---- */
typedef struct {
    lz2_arena *a;
    lz2_theta *th;
} rpi_fixture;

static lz2_arena g_arena;
static unsigned char g_arena_buf[LZ2_ARENA_MIN(4096)];

static int rpi_type_of(void *ctx, lz2_term t, lz2_term *out)
{
    rpi_fixture *f = (rpi_fixture *)ctx;
    lz2_delta d;
    uint32_t dbuf[32];
    lz2_fuel fuel = lz2_fuel_default();
    lz2_term ty = LZ2_TERM_NONE;
    lz2_verdict v;
    lz2_delta_init(&d, dbuf, 32u);
    v = lz2_infer(f->a, NULL, f->th, &d, fuel, t, &ty, NULL);
    if (!lz2_v_is_yes(v)) return 0;
    *out = ty;
    return 1;
}

static int rpi_is_prop(void *ctx, lz2_term T)
{

    rpi_fixture *f = (rpi_fixture *)ctx;
    lz2_delta d;
    uint32_t dbuf[32];
    lz2_fuel fuel = lz2_fuel_default();
    int ip = 0;
    lz2_verdict v;
    lz2_delta_init(&d, dbuf, 32u);
    v = lz2_is_prop(f->a, NULL, f->th, &d, fuel, T, &ip);
    return lz2_v_is_yes(v) ? ip : 0;
}

/* 1 = YES，0 = 非 YES，-1 = 搭建失败 */
static int run_case(void)
{
    static lz2_term th_t[64];
    static uint32_t th_n[64];
    _Alignas(sizeof(max_align_t)) unsigned char th_buf[LZ2_THETA_MAX_BYTES];
    lz2_theta *th;
    lz2_term s0;
    lz2_term in_x;
    lz2_term in_y;
    lz2_term px;
    lz2_term py;
    lz2_term dom;
    lz2_term t;
    lz2_term u;
    uint32_t depth = 0u;
    rpi_fixture f;
    lz2_conv_hooks h;
    lz2_fuel fuel;
    lz2_delta d;
    uint32_t dbuf[32];
    lz2_verdict v;

    if (lz2_arena_init(&g_arena, g_arena_buf, sizeof g_arena_buf, 4096) != LZ_OK) return -1;

    th = lz2_theta_placement_new(th_buf);
    if (th == NULL) return -1;
    if (lz2_theta_init(th, th_t, th_n, 64u) != LZ_OK) return -1;
    if (lz2_sort(&g_arena, 0u, &s0) != LZ_OK) return -1;
    if (lz2_var(&g_arena, 0u, &in_x) != LZ_OK) return -1;
    if (lz2_var(&g_arena, 1u, &in_y) != LZ_OK) return -1;

    if (lz2_theta_push_ex(&g_arena, th, s0, 42u, &depth) != LZ_OK) return -1;
    if (lz2_theta_push_ex(&g_arena, th, in_x, 43u, NULL) != LZ_OK) return -1;
    if (lz2_theta_push_ex(&g_arena, th, in_y, 44u, NULL) != LZ_OK) return -1;

    if (lz2_var(&g_arena, 0u, &py) != LZ_OK) return -1;
    if (lz2_var(&g_arena, 1u, &px) != LZ_OK) return -1;

    f.a = &g_arena;
    f.th = th;

    if (lz2_sort(&g_arena, 0u, &dom) != LZ_OK) return -1;
    if (lz2_pi(&g_arena, dom, px, 0u, &t) != LZ_OK) return -1;
    if (lz2_pi(&g_arena, dom, py, 0u, &u) != LZ_OK) return -1;

    lz2_delta_init(&d, dbuf, 32u);
    fuel = lz2_fuel_default();
    h.type_of = rpi_type_of;
    h.is_prop = rpi_is_prop;
    h.ctx = &f;
    h.fuel = &fuel;
    h.binders_entered = NULL;

    v = lz2_conv(&g_arena, NULL, &d, &h, u, t);
    return lz2_v_is_yes(v) ? 1 : 0;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 文档化的深度记账：进入 Π / λ 的体时 `rpi_depth + 1u`
 *（`conv.c:906` 与 `conv.c:923` 两处，文件头点名的就是这两处）。 */
static uint32_t good_rpi_enter(uint32_t rpi_depth)
{
    return rpi_depth + 1u;
}

/* 错误 A（本判据点名的变异）：进体时**不递增** ⇒ `rpi_depth` 恒 0
 *  ⇒ `LZ2_MAX_RPI_DEPTH` 变成死路径。 */
static uint32_t bad_rpi_enter(uint32_t rpi_depth)
{
    (void)rpi_depth;
    return 0u;                       /* 缺陷：漏掉 +1u */
}

/* Lock (2)：`rpi_depth >= limit` ⇒ 闸命中（`conv.c` 返回 DEPTH_EXCEEDED，
 * 于是体内 R-PI 不生效 ⇒ 本次比较非 YES）。 */
static int rpi_gate_hits(uint32_t rpi_depth, uint32_t limit)
{
    return (rpi_depth >= limit) ? 1 : 0;
}

/* 本文件自己的断言机制：失败直接计入 `main` 的 `fail`（同一套退出码语义），
 * `g_bad_n` 只用于在新小节末尾打印"新增了几条断言"。 */
static int g_bad_n = 0;
static int g_bad_pass = 0;

static void badck(int *fail, int cond, const char *what)
{
    g_bad_n += 1;
    if (cond) {
        g_bad_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        *fail += 1;
    }
}

int main(void)
{
    int r = run_case();
    int fail = 0;

    if (r < 0) {
        printf("FAIL  setup（arena / theta / 构造失败）\n");
        return 1;
    }

#if LZ2_MAX_RPI_DEPTH <= 1u
    if (r == 0) {
        printf("PASS  max_rpi_depth=%uu -> 非 YES（闸命中，体内 R-PI 不生效）\n",
               (unsigned)LZ2_MAX_RPI_DEPTH);
    } else {
        printf("FAIL  max_rpi_depth=%uu -> YES（闸没命中 => 体里的 rpi_depth + 1u 可能被删了）\n",
               (unsigned)LZ2_MAX_RPI_DEPTH);
        fail += 1;
    }
#else
    if (r == 1) {
        printf("PASS  max_rpi_depth=%uu -> YES（体内 R-PI 生效）\n",
               (unsigned)LZ2_MAX_RPI_DEPTH);
    } else {
        printf("FAIL  max_rpi_depth=%uu -> 非 YES（体内 R-PI 没生效）\n",
               (unsigned)LZ2_MAX_RPI_DEPTH);
        fail += 1;
    }
#endif

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：文件头点名的变异 —— 进体时不递增 `rpi_depth`。 */
        badck(&fail, good_rpi_enter(0u) == 1u,
              "[违规样例] 文档记账：进体后 rpi_depth = 0 + 1 = 1");
        badck(&fail, bad_rpi_enter(0u) == 0u,
              "**违规样例 A：删掉 `+ 1u` ⇒ 进体后 rpi_depth 仍是 0**");
        badck(&fail, bad_rpi_enter(0u) != good_rpi_enter(0u),
              "违规样例 A：错答案 0 与文档记账的 1 **不同** ⇒ 上限变成死路径");

        /* LIMIT = 1（本文件的第二个编译配置）：闸在进 1 层后必须命中。 */
        badck(&fail, rpi_gate_hits(good_rpi_enter(0u), 1u) == 1,
              "**违规样例 A：LIMIT=1 时正确记账让闸命中**（N==1 那一半的非 YES）");
        badck(&fail, rpi_gate_hits(bad_rpi_enter(0u), 1u) == 0,
              "**违规样例 A：LIMIT=1 时错误记账让闸不命中 ⇒ 答 YES**"
              "（判据的 N==1 分支抓出它）");
        badck(&fail, rpi_gate_hits(bad_rpi_enter(0u), 1u) !=
                     rpi_gate_hits(good_rpi_enter(0u), 1u),
              "违规样例 A：两侧对闸的判定不同 ⇒ 判据能区分（不是恒真对照）");

        /* 边界（与具体 LIMIT 无关）：在 LIMIT-1 层再进一层时，正确实现恰好
         * 命中闸（>= LIMIT），错误实现恒 0 则漏掉。 */
        badck(&fail, rpi_gate_hits(good_rpi_enter(LZ2_MAX_RPI_DEPTH - 1u),
                                   LZ2_MAX_RPI_DEPTH) == 1 &&
                     rpi_gate_hits(bad_rpi_enter(LZ2_MAX_RPI_DEPTH - 1u),
                                   LZ2_MAX_RPI_DEPTH) == 0,
              "**违规样例 A 的边界：第 LIMIT 层进体时正确实现命中闸、错误实现漏掉**");

        /* 实测锚：`run_case()` 的答案 == "正确记账下闸是否命中"。
         *   N == 1 ⇒ 命中 ⇒ 非 YES；N >= 2 ⇒ 不命中 ⇒ YES。 */
        badck(&fail, (r == 0) ==
                     (rpi_gate_hits(good_rpi_enter(0u), LZ2_MAX_RPI_DEPTH) != 0),
              "**违规样例 A 的实测锚：run_case 的答案与文档记账一致**"
              "（本配置的 N 下闸是否命中）");
        badck(&fail, (LZ2_MAX_RPI_DEPTH <= 1u) ==
                     (rpi_gate_hits(good_rpi_enter(0u), LZ2_MAX_RPI_DEPTH) == 1),
              "实测锚：只有 N <= 1 的配置闸才在进体处命中（文件头的前提）");

        /* 非恒真对照：该模型不是"永远命中闸"。 */
        badck(&fail, rpi_gate_hits(good_rpi_enter(0u), 2u) == 0,
              "违规样例 A 非恒真：LIMIT=2 时进 1 层不命中（N>=2 的 YES 那一半）");
        badck(&fail, rpi_gate_hits(0u, LZ2_MAX_RPI_DEPTH) == 0,
              "违规样例 A 非恒真：深度 0 永不触发闸（否则任何比较都非 YES）");

        printf("  违规样例：新增断言 %d 条，失败 %d 条\n",
               g_bad_n, g_bad_n - g_bad_pass);
    }

    printf("----------------------------------------\n");
    printf("  通过 %d / 失败 %d\n", fail == 0 ? 1 : 0, fail);
    return fail == 0 ? 0 : 1;
}
