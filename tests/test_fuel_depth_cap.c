/* test_fuel_depth_cap.c - `depth_cap` is an absolute ceiling, separate from the budget
 *
 * ## What this pins
 *
 * `lz2_fuel` carries two depth numbers that used to be one:
 *
 *   depth       a **decrementing** budget, spent by `whnf` on its own sub-calls
 *   depth_cap   an **absolute** ceiling, read by `infer` and `conv`
 *
 * Folding them into one field meant the ceiling was whatever the budget had left over.
 * The criteria below hold the two apart:
 *
 *   1  `depth_cap == 0` means "unset" and resolves to the build-time ceiling. This is what
 *      keeps a caller who fills the struct positionally, or who never touches the field,
 *      working. It is the compatibility case and it must be asserted.
 *   2  A `depth_cap` below the build-time ceiling is honoured: a term that is decided with
 *      the default becomes INC/CUT_DEPTH when the ceiling is lowered.
 *   3  A `depth_cap` at or above the ceiling changes nothing -- the ceiling cannot be
 *      raised, because the explicit stacks were sized for it.
 *   4  Lowering `depth_cap` does not make shallow terms undecidable: a bound is not a
 *      blanket refusal.
 *   5  `depth_cap` and `depth` are independent: exhausting the budget (`depth` small) and
 *      lowering the ceiling (`depth_cap` small) are different failures, and the field used
 *      by `infer` is the ceiling.
 */
#include "infer.h"
#include "term.h"

#include <stdio.h>

#define BUFSZ LZ2_ARENA_MIN(80000u)
#define CHAIN 40u

static _Alignas(16) unsigned char g_buf[BUFSZ];
static _Alignas(8) unsigned char g_th_buf[8192];
static lz2_term g_th_types[64];
static lz2_term g_th_names[64];
static lz2_arena g_a;
static lz2_theta *g_th;
static lz2_term g_out;

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

static lz2_term mk_chain(uint32_t n)
{
    lz2_term s0 = 0, cur = 0;

    if (lz2_sort(&g_a, 0u, &s0) != LZ_OK) return 0;
    cur = s0;
    while (n > 0u) {
        lz2_term next = 0;

        if (lz2_pi(&g_a, s0, cur, 0u, &next) != LZ_OK) return 0;
        cur = next;
        n -= 1u;
    }
    return cur;
}

static lz2_verdict infer_cap(lz2_term t, uint32_t cap)
{
    lz2_fuel f;
    lz2_delta d;
    uint32_t db[16];

    f = lz2_fuel_default();
    f.depth_cap = cap;
    lz2_delta_init(&d, db, 16u);
    return lz2_infer(&g_a, NULL, g_th, &d, f, t, &g_out, NULL);
}

int main(void)
{
    lz2_term deep, shallow;
    lz2_verdict v;
    lz2_fuel f;

    if (lz2_arena_init(&g_a, g_buf, BUFSZ, 80000u) != LZ_OK) return 2;
    g_th = lz2_theta_placement_new(g_th_buf);
    if (g_th == NULL) return 2;
    if (lz2_theta_init(g_th, g_th_types, g_th_names, 64u) != LZ_OK) return 2;

    deep = mk_chain(CHAIN);
    shallow = mk_chain(3u);
    ck(deep != 0 && shallow != 0, "setup: 一条深链与一条浅链");

    /* ---- 1: 0 means unset, and resolves to the build-time ceiling ---- */
    v = infer_cap(deep, 0u);
    ck(!lz2_v_has_err(v), "1: depth_cap=0 无错误码");
    ck(v.kind == LZ2_V_YES, "**1: depth_cap=0 时深链判得出来**（0 = 用编译期上限）");

    f = lz2_fuel_default();
    f.depth_cap = 0u;
    ck(lz2_depth_cap(f) == (uint32_t)LZ2_MAX_STRUCT_DEPTH,
       "**1: lz2_depth_cap(0) == 编译期上限**");

    /* ---- 2: a lowered ceiling is honoured ---- */
    v = infer_cap(deep, 8u);
    ck(!lz2_v_has_err(v), "2: depth_cap=8 无错误码");
    ck(v.kind == LZ2_V_INC, "**2: depth_cap=8 时深链变成 INC**");
    ck(v.cut == LZ2_CUT_DEPTH, "**2: 且 cut 是 CUT_DEPTH**");

    v = infer_cap(deep, 16u);
    ck(v.kind == LZ2_V_INC && v.cut == LZ2_CUT_DEPTH, "**2: depth_cap=16 同样是 INC/CUT_DEPTH**");

    /* ---- 3: the ceiling cannot be raised ---- */
    v = infer_cap(deep, 4096u);
    ck(!lz2_v_has_err(v), "3: depth_cap=4096 无错误码");
    ck(v.kind == LZ2_V_YES, "**3: 超过编译期上限的值不改变结果**");
    f = lz2_fuel_default();
    f.depth_cap = 4096u;
    ck(lz2_depth_cap(f) == (uint32_t)LZ2_MAX_STRUCT_DEPTH,
       "**3: lz2_depth_cap(4096) == 编译期上限**（不可抬高）");

    /* ---- 4: a bound is not a blanket refusal ---- */
    v = infer_cap(shallow, 8u);
    ck(!lz2_v_has_err(v), "4: 浅链无错误码");
    ck(v.kind == LZ2_V_YES, "**4: 浅链在 depth_cap=8 下仍然判得出来**");

    /* ---- 5: the two numbers are independent ---- */
    f = lz2_fuel_default();
    ck(f.depth == (uint32_t)LZ2_MAX_STRUCT_DEPTH, "5: 默认的 depth（预算）是编译期上限");
    ck(f.depth_cap == (uint32_t)LZ2_MAX_STRUCT_DEPTH, "5: 默认的 depth_cap（上界）也是");
    f.depth_cap = 4u;                  /* lower the ceiling */
    ck(lz2_depth_cap(f) == 4u, "**5: 降低上界不影响预算字段**");
    ck(f.depth == (uint32_t)LZ2_MAX_STRUCT_DEPTH, "**5: 预算仍是原值**（两个数是独立的）");

    v = infer_cap(deep, 4u);
    ck(v.kind == LZ2_V_INC && v.cut == LZ2_CUT_DEPTH, "**5: depth_cap=4 也给出 INC/CUT_DEPTH**");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
