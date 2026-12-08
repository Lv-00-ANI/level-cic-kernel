/* LevelZero 内核 v2 · **D5（分支可达性）** 的验收测试
 *
 * ★ F-2（2026-11）：**本文件曾被改名成 `probe_d5_reachable.c`，现已改回。**
 *
 * ## 这段历史为什么值得留（`[实测]`，两次更正）
 *
 *   ① 我一度按"**无断言**"判它是探针 —— **错了**：
 *      `chk()` 做 7 次比较、`g_fail` 计数、`main` 的返回码由 `g_fail` 决定
 *      ⇒ 它的断言是真的、活的（`[实测]` 把 `lz2_test_case_matches` 的返回值
 *        反转 ⇒ 7 条里 **7 条全红**，rc=1）。
 *   ② 我随后按"**不打判据行**"仍判它不是测试，并改名 + 登记 `AUX`
 *      ⇒ 那一步的**方向对**（判据行确实是真测试的必要条件），
 *        但**结论错**：缺判据行应当**补判据行**，不是把测试降级成探针。
 *   ③ ⇒ ⇒ 现在的做法：**补判据行 + 留在清单里**（`[实测]` 总数 41 → 42）。
 *
 * ## 名字与格式（判据行）
 *
 *   · 文件名必须以 `test_` 开头：`tools/run_all_c.py` 是**全收** `tests/kernel2`
 *     下的 `.c`（再减 `AUX`）、**不看前缀** ⇒ 名字只影响**可读性**；
 *     但**撤 `AUX` 登记**才是它回到清单的**唯一**机制。
 *   · 末行 `PASS g_pass/(g_pass+g_fail)`：`run_all_c.py` 的
 *     `MANIFEST_PASS_RE` 只认这个格式。**这是判据行，不是装饰** ——
 *     没有它，清单项会被点名为"不像测试"（见 `run_all_c.py` 的注释）。
 *
 * ============================================================================
 * ★ 为什么需要独立测试（而不是走完整 Case）
 * ============================================================================
 *
 *   `inf_case_matches` 是 `static`，而完整 `Case` 路径需要
 *   "indexed 档 + infer(scrut) 成功" 的夹具 —— 本仓今天造不出来：
 *     · Const 头       => 无 Γ => BAD_REF
 *     · 自引用 Ind     => indices 表与签名域在 inf_ind_step ② 里对不上
 *     · AUTO 档        => 能跑通 Case，但 n_indices == 0 => 循环不进
 *
 *   => 用 `LZ2_TEST_BUILD` 的钩子 `lz2_test_case_matches` 直接测 D5
 *   => 钩子**只调** `inf_case_matches`（不是第二份实现，P-47.1）
 *
 * ============================================================================
 * ★ 它钉住的两个缺陷
 * ============================================================================
 *
 *   **H-B10-2**（读代码 + 探针发现）：
 *     修前 `Idx_k` 里是占位 `Var`，而 `actual` 是具体项
 *     => conv(Var, 具体项) = **NO** => 不可达 => **分支体被豁免**
 *     => 类型错的分支体不会被发现 = **静默放行**
 *     => 修后第 1 层判"模式变量 => 恒可达" => **D5-3 / D5-4 钉住它**
 *
 *   **错误分类**（我读代码发现）：
 *     `inf_ty_eq` 的"不等"出口是 `lz2_v_err(LZ_E_STUCK)`
 *     => `kind` 是 **INC** => "确定不等"被当"判不了"截获
 *     => `return lz2_v_no()` 那行**永远不可达** => **D5 完全失效**
 *     => 修后改用 `lz2_conv` 直判
 *     => **D5-2 / D5-7 钉住它**（不等 => NO，不是 INC）
 */


#include <stdio.h>
#include <string.h>
#include "term.h"
#include "level.h"
#include "pos.h"
#include "infer.h"
#include "testif.h"   /* ★ T3（2026-11-13）：钩子已搬到独立模块 MX_TI（`testif.c`）。
                       * 修前它声明在 `infer.h` 里（那时钩子住在 `infer.c` 末尾）。 */

#define TCAP 512u
static unsigned char g_buf[LZ2_ARENA_MIN(TCAP) + 65536u];
static lz2_arena g_a;
static lz2_term g_tt[64], g_nn[64];
static unsigned char g_thbuf[256];
static uint32_t g_dbuf[64];
static int g_fail = 0;
/* ★ F-2：**判据行**的计数器（与 `test_cic_fix_sentinel.c` 同一修法）。
 * 数的是**实际执行**的比较数 ⇒ 以后有人加一条 `chk(` 却让它走不到，
 * 分母不会跟着涨（手写常数 `7` 做不到这一点）。 */
static int g_pass = 0;

static lz2_term S(uint32_t n) { lz2_term t=0; (void)lz2_sort(&g_a,n,&t); return t; }
static lz2_term V(uint32_t i) { lz2_term t=0; (void)lz2_var(&g_a,i,&t); return t; }
static lz2_term AP(lz2_term f, lz2_term x) { lz2_term t=0; (void)lz2_app(&g_a,f,x,&t); return t; }

static const char *N(int g) { return g==1?"YES":(g==0?"NO":"INC"); }

static void chk(const char *lbl, lz2_term ie, lz2_term ae, int expect)
{
    lz2_table tk;
    lz2_term av[1];
    lz2_theta *th;
    lz2_delta dl;
    lz2_verdict v;
    int got;

    (void)lz2_table_new(&g_a, &tk);
    (void)lz2_fill(&g_a, &tk, (uint32_t)ie);
    av[0] = ae;
    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    (void)lz2_delta_init(&dl, g_dbuf, 64u);

    v = lz2_test_case_matches(&g_a, th, &dl, tk, 1u, av);
    if (lz2_v_is_yes(v)) got = 1;
    else if (lz2_v_is_inc(v)) got = -1;
    else got = 0;

    printf("  %-44s => %-4s (expect %-4s) %s\n", lbl, N(got), N(expect),
           (got==expect)?"OK":"**WRONG**");
    if (got != expect) g_fail += 1;
    else g_pass += 1;
    lz2_theta_clear(th);
}

int main(void)
{
    (void)lz2_arena_init(&g_a, g_buf, sizeof g_buf, TCAP);

    chk("D5-1 Idx=Sort0, actual=Sort0  (可达)", S(0u), S(0u), 1);
    chk("D5-2 Idx=Sort0, actual=Sort1  (不可达)", S(0u), S(1u), 0);
    chk("D5-3 Idx=Var0 pattern, actual=Sort0", V(0u), S(0u), 1);
    chk("D5-4 Idx=Var0, actual=Sort1 (H-B10-2)", V(0u), S(1u), 1);
    chk("D5-5 Idx=App(S0,Var0), actual=Var2", AP(S(0u), V(0u)), V(2u), -1);
    chk("D5-6 Idx=App(S0,S0), actual=App(S0,S0)", AP(S(0u),S(0u)), AP(S(0u),S(0u)), 1);
    chk("D5-7 Idx=App(S0,S0), actual=App(S0,S1)", AP(S(0u),S(0u)), AP(S(0u),S(1u)), 0);

    printf("\n  fail = %d\n", g_fail);
    /* ★ F-2：**判据行**（`run_all_c.py` 的 `MANIFEST_PASS_RE` 只认这个格式）。
     * 末行为判据行，rc 仍由 `g_fail` 决定 —— 格式统一，语义不变。 */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
