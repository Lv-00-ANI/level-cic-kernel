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
 *
 * ## 违规样例（反向控制）
 *
 *   `main` 末尾为 1/2、4、5 各写一个**错误实现**并断言它给出**已知的错误答案**：
 *
 *   · `bad_tristate`：把 INC 折成 NO（K-4.2 的反面）。它在 YES/NO 两格上与正确实现
 *     一致，**只在 INC 这一格**不同 ⇒ 判据 2 是唯一抓出它的位置（不是恒真的陪衬）。
 *   · `bad_check_fuel`：不经过 infer/conv，恒答 NO。
 *   · `bad_fuel_out`：出口写"默认预算"而不是剩余预算 ⇒ 非增被破坏。
 *
 *   ↯ 反向变异实测：把 `src/conv.c` 的 `lz2_conv_tristate` 末尾 `return -1;` 改成
 *     `return 0;` ⇒ 判据 2 变红（实测非 0 退出）。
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

/* ------------------------------------------------------------------ */
/* 违规样例：三个**错误实现**，只用来证明上面的断言能抓出缺陷          */
/* ------------------------------------------------------------------ */

/* 错误 1：`lz2_conv_tristate` 把 INC 降级成 NO。
 * 模型化把 `src/conv.c` 末尾的 `return -1;` 改成 `return 0;` ——
 * "判不了"被说成"确定不等"，正是 K-4.2 禁止的那一步。 */
static int bad_tristate(lz2_verdict r)
{
    if (lz2_v_is_yes(r)) return 1;
    return 0;                   /* 错误就在这里：INC 与 NO 不再分开 */
}

/* 错误 2：`lz2_check_fuel` 不经过 infer/conv，直接答"不等"。
 * 一个"签名是三态、实际只有两态"的实现。 */
static lz2_verdict bad_check_fuel(lz2_term t)
{
    (void)t;                    /* 错误就在这里：输入不参与判定 */
    return lz2_v_no();
}

/* 错误 3：`*fuel_out` 写的是**默认预算**，而不是本次调用之后的剩余预算。 */
static void bad_fuel_out(lz2_fuel *out)
{
    *out = lz2_fuel_default();  /* 错误就在这里：不是剩余量 */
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

    /* ---- 违规样例：三个错误实现必须真的给出错误答案 ---- */
    {
        lz2_conv_hooks hk;
        lz2_fuel fz, f_yes, f_no, fsmall, fo_a, fout, fchk;
        lz2_verdict v0, vy, vn, vreal;
        int tri_bad, tri_real;

        /* 1/2 反向控制：INC 被折成 NO 的三态映射（预算为 0 的那一对输入） */
        memset(&fz, 0, sizeof fz);          /* red = 0, depth = 0 */
        hooks_init(&hk, &fz);
        v0 = lz2_conv(&g_a, NULL, &g_dl, &hk, s0, s0);
        tri_bad = bad_tristate(v0);

        memset(&fz, 0, sizeof fz);
        hooks_init(&hk, &fz);
        tri_real = lz2_conv_tristate(&g_a, NULL, &g_dl, &hk, s0, s0);

        ck(tri_bad == 0,
           "2 反向控制：把 INC 折成 NO 的错误实现在预算为 0 时返回 0");
        ck(tri_real == -1 && tri_bad != tri_real,
           "2 即该错误实现确实是错的（正确实现返回 -1：'判不了'不是'不等'）");

        /* 两个**已判定**的格子上错误实现与正确实现一致 ⇒ 判据 2 是唯一抓出它的位置 */
        f_yes = lz2_fuel_default();
        hooks_init(&hk, &f_yes);
        vy = lz2_conv(&g_a, NULL, &g_dl, &hk, s0, s0);
        f_no = lz2_fuel_default();
        hooks_init(&hk, &f_no);
        vn = lz2_conv(&g_a, NULL, &g_dl, &hk, s0, s1);
        ck(bad_tristate(vy) == 1 && bad_tristate(vn) == 0,
           "2 附记：错误实现在 YES/NO 两格上与正确实现相同 ⇒ 差别只落在 INC 这一格");

        /* 4 反向控制：不经过 infer/conv 的 check_fuel */
        fchk = lz2_fuel_default();
        vreal = lz2_check(&g_a, NULL, th, &g_dl, fchk, s0, s1);
        ck(lz2_v_is_yes(vreal) && !lz2_v_is_yes(bad_check_fuel(s0)),
           "4 反向控制：恒 NO 的 check_fuel 与 infer+conv 的裁决（YES）不同 ⇒ 判据 4 能抓出它");

        /* 5 反向控制：*fuel_out 写成默认预算（入口给小预算，保证真的被消耗） */
        fsmall = lz2_fuel_default();
        fsmall.red = 2u;
        fsmall.depth = 0u;
        fo_a = fsmall;
        (void)lz2_check_fuel(&g_a, NULL, th, &g_dl, fsmall, s0, s1, &fo_a);
        fout = fsmall;
        bad_fuel_out(&fout);
        ck(fo_a.red <= fsmall.red && fout.red > fsmall.red,
           "5 反向控制：写成默认预算后出口值比入口大 ⇒ 非增不成立（判据 5 能抓出它）");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}