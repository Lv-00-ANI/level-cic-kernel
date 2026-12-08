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

    printf("----------------------------------------\n");
    printf("  通过 %d / 失败 %d\n", fail == 0 ? 1 : 0, fail);
    return fail == 0 ? 0 : 1;
}
