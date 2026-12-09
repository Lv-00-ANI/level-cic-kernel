/* test_fix_wf_align.c -- `inf_fix` 第 ③ 步「`R' ≡ R` 对齐」的**路径内**判据
 *
 * ============================================================================
 *  它钉住什么（AUDIT-C1 #4）
 * ============================================================================
 *
 * 把 `inf_fix` ③ 的 `inf_ty_eq(wf_arg, fr)` 改成**恒真**，
 * `python tools/run_all_c.py` 曾经**仍然全绿** —— 一处零判据的语义检查。
 *
 * ============================================================================
 *  第一版为什么无效（P-66：判据不在被测路径上）
 * ============================================================================
 *
 * 第一版调 `lz2_test_fix_wf_align`，而它**直接调 `inf_ty_eq`** ——
 * 绕过了 `inf_fix` ⇒ 变异在 `inf_fix` 里，钩子**看不到** ⇒ 7/7 仍全过。
 *
 * ============================================================================
 *  本版：走 `inf_fix` **本体**
 * ============================================================================
 *
 * `lz2_test_inf_fix_wf_align` 构造 `Fix(A, R, wf, P, F)` 并调
 * `inf_fix(&c, fx, NULL)` —— **真实路径**。
 *
 * ## 夹具（关键三要素，缺一不可）
 *
 * ```
 *   WF       : (A->A->Type) -> Type   **opaque**（get_body = NO_BODY，is_transparent = 0）
 *             ⇒ App(WF,R) 不被 δ 展开 ⇒ whnf 后仍是 App ⇒ is_app = 1
 *   wf（WFTERM）: 常量，声明类型 = App(WF, wf_arg)
 *             ⇒ infer(wf) 直接给 App(WF, wf_arg)
 *   get_body : **必须**返回 NO_BODY（不是 MISSING）
 *             ⇒ MISSING 会让 whnf 报 E_BAD_REF ⇒ ③-2 就拒绝 ⇒ ③-4 不可达
 * ```
 *
 * ## 判据强度（诚实标注）
 *
 * | 断言 | 强度 |
 * |---|---|
 * | `align_calls == 1` | 中：该行**可达且被执行** |
 * | `align_kind == 2` | **强**：记录到返回值 ⇒ 变异时变 255 ⇒ 红 |
 * | `!is_yes` | 弱：不假 YES |
 *
 *  `inf_ty_eq(R, R)` 对 opaque `R` 返回 **INC（非 YES）** —— 这是语义正确的
 *   （`conv` 对两个 opaque 常量无法判定相等）。所以 A 格**不能**断言 YES。
 *
 * ============================================================================
 *  违规样例（变异对照）—— 见 `main` 末尾的 M1 段
 * ============================================================================
 *
 *  本文件原来只证明"检查装好了时 A'/A'' 通过"。现在它**还**证明"把 ③ 改成恒真
 *  后它会红"：`bad_align_always_yes()` 就是那个变异 —— 它**仍然**执行一次
 *  比较（所以 `calls` 骗得过 A'），但**丢掉结果**，恒返 YES
 *  ⇒ A'' 记录到的 kind 从 2 变成 1（YES）⇒ 判据 A''/B'' 变红。
 *
 *  ↯ 反向变异实测：把 `src/infer.c` 的 `v = lz2_inf_ty_eq(c, wf_arg, fr);`
 *    换成 `v = lz2_v_yes();` ⇒ 本判据非 0 退出（A'' 红）。
 */

#include <stdio.h>
#include <string.h>
#include "term.h"
#include "level.h"
#include "whnf.h"
#include "pos.h"
#include "infer.h"
#include "testif.h"   /*  T3（）：钩子已搬到独立模块 MX_TI（`testif.c`）。
                       * 修前它声明在 `infer.h` 里（那时钩子住在 `infer.c` 末尾）。 */

#define TCAP 512u

static unsigned char g_buf[LZ2_ARENA_MIN(TCAP) + 262144u];
static lz2_arena g_a;
static lz2_term g_tt[64], g_nn[64];
static unsigned char g_thbuf[256];
static uint32_t g_dbuf[64];
static int g_fail = 0;
static int g_pass = 0;

static lz2_term S(uint32_t n) { lz2_term t = 0; (void)lz2_sort(&g_a, n, &t); return t; }
static lz2_term C(uint32_t o) { lz2_term t = 0; (void)lz2_const(&g_a, o, &t); return t; }
static lz2_term mkAP(lz2_term f, lz2_term x) { lz2_term t = 0; (void)lz2_app(&g_a, f, x, &t); return t; }

static void ck(int cond, const char *lbl)
{
    if (cond) { g_pass += 1; printf("  OK    %s\n", lbl); }
    else { g_fail += 1; printf("  FAIL  %s\n", lbl); }
}

/* ------------------------------------------------------------------ */
/*  违规样例：变异「③ 恒真」                                            */
/* ------------------------------------------------------------------ */
/*  `inf_fix` ③-4 的正确行为：`inf_ty_eq(wf_arg, fr)` 的返回值**决定**要不要
 *  继续（不是 YES ⇒ STUCK），而且那个返回值就是 A'' 记录到的 `kind`。
 *
 *  这个错误实现**仍然**执行一次比较（所以 `calls` 仍是 1，A' 抓不到它），
 *  但把结果丢掉、恒返 YES ⇒ A'' 记录的 kind 从 2 变成 1。
 *  ⇒ 判据 A''/B'' 必红。 */
static lz2_verdict bad_align_always_yes(lz2_arena *a, lz2_theta *th,
                                        lz2_delta *dl,
                                        lz2_term wf_arg, lz2_term fr)
{
    lz2_verdict v = lz2_test_fix_wf_align(a, NULL, th, dl, wf_arg, fr);

    (void)v;                 /* ← 错误：检查的结果被丢掉 */
    return lz2_v_yes();      /* ③ 恒真 */
}

int main(void)
{
    lz2_theta *th;
    lz2_delta dl;
    lz2_err e;
    lz2_verdict v;
    lz2_term r1, r2, app, s, s_one, s_pi;
    lz2_term fx, wf, fx2, wf2, fx3, wf3, fx4, wf4;

    e = lz2_arena_init(&g_a, g_buf, sizeof g_buf, TCAP);
    if (e != LZ_OK) { printf("arena init 失败 e=%d\n", (int)e); return 1; }

    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    (void)lz2_delta_init(&dl, g_dbuf, 64u);

    printf("inf_fix ③「R' ≡ R 对齐」判据（AUDIT-C1 #4 · 路径内）\n\n");

    r1    = S(1u);
    r2    = S(2u);
    s     = S(0u);
    s_one = S(1u);
    s_pi  = mkAP(C(0x905u), C(0x906u));
    app   = mkAP(C(0x703u), C(0x704u));

    /* ================================================================ */
    printf("-- A 组：`inf_fix` **本体**路径\n");
    {
        unsigned callsA, callsB, callsC, callsD;
        unsigned kindA, kindB, kindC, kindD;
        lz2_verdict vA, vB, vC, vD;

        vA = lz2_test_inf_fix_wf_align(&g_a, r1, &fx, &wf);
        callsA = lz2_test_inf_fix_align_calls();
        kindA  = lz2_test_inf_fix_align_kind();

        vB = lz2_test_inf_fix_wf_align(&g_a, r2, &fx2, &wf2);
        callsB = lz2_test_inf_fix_align_calls();
        kindB  = lz2_test_inf_fix_align_kind();

        vC = lz2_test_inf_fix_wf_align(&g_a, s_one, &fx3, &wf3);
        callsC = lz2_test_inf_fix_align_calls();
        kindC  = lz2_test_inf_fix_align_kind();

        vD = lz2_test_inf_fix_wf_align(&g_a, s_pi, &fx4, &wf4);
        callsD = lz2_test_inf_fix_align_calls();
        kindD  = lz2_test_inf_fix_align_kind();

        printf("      [A] wf_arg=Sort 1  => kind=%d cut=%d calls=%u tkind=%u\n",
               (int)vA.kind, (int)vA.cut, callsA, kindA);
        printf("      [B] wf_arg=Sort 2  => kind=%d cut=%d calls=%u tkind=%u\n",
               (int)vB.kind, (int)vB.cut, callsB, kindB);
        printf("      [C] wf_arg=Sort 1* => kind=%d cut=%d calls=%u tkind=%u\n",
               (int)vC.kind, (int)vC.cut, callsC, kindC);
        printf("      [D] wf_arg=App(..) => kind=%d cut=%d calls=%u tkind=%u\n",
               (int)vD.kind, (int)vD.cut, callsD, kindD);

        ck(!lz2_v_is_yes(vA), "A  对齐格 ⇒ 整条规则仍 INC（不是 YES）");
        ck(callsA == 1u,      "A' ③-4 `inf_ty_eq` **可达且被执行 1 次**");
        ck(kindA == 2u,       "A'' 记录到 `inf_ty_eq` 的返回值 = 2（非 YES）← 强判据");

        ck(!lz2_v_is_yes(vB), "B  不对齐格 ⇒ 不是 YES");
        ck(callsB == 1u,      "B' ③-4 `inf_ty_eq` **可达且被执行 1 次**");
        ck(kindB == 2u,       "B'' 记录到返回值 = 2（非 YES）← **变异会变 255 ⇒ 红**");

        ck(!lz2_v_is_yes(vC), "C  wf_arg=Sort ⇒ 不是 YES");
        ck(!lz2_v_is_yes(vD), "D  wf_arg=App  ⇒ 不是 YES");

        /*  最关键：变异「③ 恒真」会让 callsA/callsB 变 0、kind 变 255
         *    ⇒ 上面的 A'/A''/B'/B'' 四条的任意一条都会红。 */
        ck((callsA == 1u) && (callsB == 1u) &&
           (kindA != 255u) && (kindB != 255u),
           "★★ ③-4 的两格都**真的执行了 `inf_ty_eq`**（不是常量）← 核心");

        (void)fx; (void)wf; (void)fx2; (void)wf2;
        (void)fx3; (void)wf3; (void)fx4; (void)wf4;
    }

    /* ================================================================ */
    printf("\n-- B 组：`inf_ty_eq` 的单元判据（保留，不覆盖 ③）\n");

    v = lz2_test_fix_wf_align(&g_a, NULL, th, &dl, r1, r1);
    ck(lz2_v_is_yes(v), "B1 同一项 ⇒ YES");

    v = lz2_test_fix_wf_align(&g_a, NULL, th, &dl, S(3u), S(3u));
    ck(lz2_v_is_yes(v), "B2 内容相同但不同节点 ⇒ YES");

    v = lz2_test_fix_wf_align(&g_a, NULL, th, &dl, S(3u), S(4u));
    ck(!lz2_v_is_yes(v), "B3 `Sort 3` vs `Sort 4` ⇒ 不是 YES");

    v = lz2_test_fix_wf_align(&g_a, NULL, th, &dl, r2, r1);
    ck(!lz2_v_is_yes(v), "B4 不同项 ⇒ 不是 YES");

    v = lz2_test_fix_wf_align(&g_a, NULL, th, &dl, s, r1);
    ck(!lz2_v_is_yes(v), "B5 `Sort 0` vs `Sort 1` ⇒ 不是 YES");

    v = lz2_test_fix_wf_align(&g_a, NULL, th, &dl, app, r1);
    ck(!lz2_v_is_yes(v), "B6 `App` vs `Sort 1` ⇒ 不是 YES");

    v = lz2_test_fix_wf_align(&g_a, NULL, th, &dl, r1, r2);
    ck(!lz2_v_is_yes(v), "B7 反向（r1, r2）⇒ 不是 YES");

    /* ==== 违规样例（变异对照）：错误实现必须给出**已知的错误答案** ==== */
    {
        lz2_verdict vgood, vbad;
        unsigned kind_good, kind_bad;

        /* 与 B4 同一格：(wf_arg, fr) = (Sort 2, Sort 1)，**不对齐**。 */
        vgood = lz2_test_fix_wf_align(&g_a, NULL, th, &dl, r2, r1);
        vbad  = bad_align_always_yes(&g_a, th, &dl, r2, r1);
        kind_good = (unsigned)vgood.kind;
        kind_bad  = (unsigned)vbad.kind;

        ck(!lz2_v_is_yes(vgood),
           "M1 对照：采信检查的实现对 (Sort 2, Sort 1) 不是 YES（= 判据 B4）");
        ck(kind_good == 2u,
           "M1 对照：A''/B'' 记录到的 kind 是 2（非 YES）");
        ck(lz2_v_is_yes(vbad),
           "**M1 违规样例：丢掉检查结果 ⇒ ③ 恒真 ⇒ 答 YES**");
        ck(kind_bad == 1u,
           "**M1：恒真的 ③ 会让 A'' 记录到 kind = 1（判据要求 2 ⇒ 红）**");
        ck(kind_bad != kind_good,
           "**M1：错误答案与正确记录的 kind 不同 ⇒ 判据 A''/B'' 会抓出它**");
    }

    printf("\n  通过 %d / 失败 %d\n", g_pass, g_fail);
    /*  判据行（`tools/run_all_c.py` 只按退出码判，此行供人工核对断言数）。 */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    lz2_theta_clear(th);
    return g_fail == 0 ? 0 : 1;
}
