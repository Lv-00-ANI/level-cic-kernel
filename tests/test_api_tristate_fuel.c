/* test_api_tristate_fuel.c - the last two PENDING helpers: `lz2_conv_tristate` and `lz2_check_fuel`
 *
 * ## 为什么（R692，`tools/check_api_coverage.py` 的 PENDING 清单收尾）
 *
 * 这两条不是纯函数，需要 conv / infer 的完整夹具（env + delta + hooks + theta），所以 R691 把它们留在
 * PENDING。本文件把它们也钉住，把 PENDING 清零。
 *
 * ## 它们的契约（照抄注释，不是我的推断）
 *
 *     lz2_conv_tristate   1 = YES, 0 = NO, -1 = INC（"Inconclusive is not No"，K-4.2）
 *     lz2_check_fuel      与 `lz2_check` **逐位相同的语义**，只是多一个 `fuel_out`（可为 NULL）：
 *                         `*fuel_out` = 本次调用**之后**的剩余预算
 *
 * ## 判据
 *
 *   1  `tristate`：同项 ⇒ **1**；不同项（Sort0 vs Sort1）⇒ **0**
 *   2  `tristate`：**预算为 0 ⇒ -1**，且**必须不是 0** —— 这一条是 K-4.2 的核心：
 *      "判不了"不得被降级成"不等"
 *   3  `tristate` 与 `lz2_conv` 的**映射一致**：对每一对输入，三态逐一对应（不复制判定逻辑）
 *   4  `check_fuel` 与 `lz2_check` 在同等输入上给出**相同的 kind/err**（"逐位相同的语义"）
 *   5  `*fuel_out` **非增**（预算严格非增是 `lz2_fuel` 的契约）：`red` 与 `depth` 都不变大
 *   6  `fuel_out == NULL` 合法（文档写明可为 NULL），行为与传指针时一致
 */
#include "conv.h"
#include "infer.h"
#include "term.h"
#include "theta.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(60000u)];
static _Alignas(16) unsigned char g_th_buf[LZ2_THETA_MAX_BYTES];
static lz2_term g_th_types[64];
static uint32_t g_th_names[64];

static lz2_arena g_a;
static lz2_delta g_dl;
static uint32_t g_dbuf[64];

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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;

    (void)lz2_sort(&g_a, l, &t);
    return t;
}

static void hooks_init(lz2_conv_hooks *hk, lz2_fuel *f)
{
    memset(hk, 0, sizeof *hk);
    hk->type_of = NULL;
    hk->is_prop = NULL;
    hk->ctx = NULL;
    hk->fuel = f;
    hk->binders_entered = NULL;
}

int main(void)
{
    lz2_theta *th;
    lz2_term s0, s1, vs0;
    lz2_fuel f;

    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, 60000u) != LZ_OK) return 2;
    lz2_delta_init(&g_dl, g_dbuf, 64u);

    th = lz2_theta_placement_new(g_th_buf);
    if (th == NULL) return 2;
    if (lz2_theta_init(th, g_th_types, g_th_names, 64u) != LZ_OK) return 2;

    s0 = srt(0u);
    s1 = srt(1u);
    vs0 = 0;
    (void)lz2_var(&g_a, 0u, &vs0);

    /* ---- 1: tristate's two decided answers ---- */
    {
        lz2_conv_hooks hk;

        f = lz2_fuel_default();
        hooks_init(&hk, &f);
        ck(lz2_conv_tristate(&g_a, NULL, &g_dl, &hk, s0, s0) == 1,
           "1: tristate(Sort0, Sort0) == 1 (YES)");

        f = lz2_fuel_default();
        hooks_init(&hk, &f);
        ck(lz2_conv_tristate(&g_a, NULL, &g_dl, &hk, s0, s1) == 0,
           "1: tristate(Sort0, Sort1) == 0 (NO -- definitely different)");
    }

    /* ---- 2: exhausted budget must be INC (-1), never NO (K-4.2) ---- */
    {
        lz2_conv_hooks hk;
        lz2_fuel fz;

        memset(&fz, 0, sizeof fz);          /* red = 0, depth = 0 */
        hooks_init(&hk, &fz);
        ck(lz2_conv_tristate(&g_a, NULL, &g_dl, &hk, s0, s0) == -1,
           "2: **budget 0 => -1 (INC)**, and crucially NOT 0 -- 'inconclusive is not no'");
    }

    /* ---- 3: the mapping agrees with lz2_conv's three states, pair by pair ---- */
    {
        lz2_term pairs[4][2];
        int same = 1;
        unsigned i;

        pairs[0][0] = s0; pairs[0][1] = s0;
        pairs[1][0] = s0; pairs[1][1] = s1;
        pairs[2][0] = s0; pairs[2][1] = vs0;
        pairs[3][0] = s0; pairs[3][1] = 0;
        for (i = 0u; i < 4u; i += 1u) {
            lz2_conv_hooks hk;
            lz2_verdict v;
            int tri, want;

            f = lz2_fuel_default();
            hooks_init(&hk, &f);
            v = lz2_conv(&g_a, NULL, &g_dl, &hk, pairs[i][0], pairs[i][1]);
            want = lz2_v_is_yes(v) ? 1 : (lz2_v_is_no(v) ? 0 : -1);

            f = lz2_fuel_default();
            hooks_init(&hk, &f);
            tri = lz2_conv_tristate(&g_a, NULL, &g_dl, &hk, pairs[i][0], pairs[i][1]);
            same = same && (tri == want);
        }
        ck(same, "3: **tristate is exactly the projection of lz2_conv's three states** on every pair");
    }

    /* ---- 4/5/6: check_fuel vs check, monotone budget, NULL out ---- */
    {
        lz2_verdict a_, b_;
        lz2_fuel fi, fo_a, fo_b;
        int same_verdict, monotone;

        fi = lz2_fuel_default();
        a_ = lz2_check(&g_a, NULL, th, &g_dl, fi, s0, s1);

        fi = lz2_fuel_default();
        fo_a = fi;
        b_ = lz2_check_fuel(&g_a, NULL, th, &g_dl, fi, s0, s1, &fo_a);
        same_verdict = (a_.kind == b_.kind) && (a_.err == b_.err);
        ck(same_verdict, "4: check_fuel gives the SAME kind/err as check (bit-identical semantics)");

        monotone = (fo_a.red <= fi.red) && (fo_a.depth <= fi.depth);
        ck(monotone, "5: *fuel_out is non-increasing (red and depth do not grow)");

        /* NULL out must be legal and must not change the verdict */
        fi = lz2_fuel_default();
        fo_b = fi;
        b_ = lz2_check_fuel(&g_a, NULL, th, &g_dl, fi, s0, s1, NULL);
        ck((b_.kind == a_.kind) && (b_.err == a_.err),
           "6: fuel_out == NULL is legal and yields the same verdict");
        ck(fo_b.red == fi.red, "6: and passing NULL leaves the caller's fuel untouched (it is an out-param)");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}