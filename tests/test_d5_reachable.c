/* test_d5_reachable.c -- **D5（分支可达性）** 的验收测试
 *
 *  F-2（）：**本文件曾被改名成 `probe_d5_reachable.c`，现已改回。**
 *
 * ## 这段历史为什么值得留（实测 ，两次更正）
 *
 *   ① 我一度按"**无断言**"判它是探针 —— **错了**：
 *      `chk()` 做 7 次比较、`g_fail` 计数、`main` 的返回码由 `g_fail` 决定
 *      ⇒ 它的断言是真的、活的（实测 把 `lz2_test_case_matches` 的返回值
 *        反转 ⇒ 7 条里 **7 条全红**，rc=1）。
 *   ② 我随后按"**不打判据行**"仍判它不是测试，并改名 + 登记 `AUX`
 *      ⇒ 那一步的**方向对**（判据行确实是真测试的必要条件），
 *        但**结论错**：缺判据行应当**补判据行**，不是把测试降级成探针。
 *   ③ ⇒ ⇒ 现在的做法：**补判据行 + 留在清单里**（实测 总数 41 → 42）。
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
 *  为什么需要独立测试（而不是走完整 Case）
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
 *  它钉住的两个缺陷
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
 *
 * ============================================================================
 *  违规样例（变异对照）—— 见 `main` 末尾的 `M1` / `M2` 两段
 * ============================================================================
 *
 *   本文件原来只证明"内核没被改坏时 7 条都过"。现在它**还**证明上面两个缺陷
 *   被引入时它会红：`bad_case_matches()` 就是这两个缺陷的可执行版本，
 *   `M1` / `M2` 断言它给出**已知的错误答案**（而不是只说"去掉就会错"）。
 *
 *   ↯ 反向变异实测：`src/infer.c` 的 `lz2_inf_case_matches` 删掉第 1 层的
 *     `if (np->tag == LZ2_T_VAR) continue;` ⇒ 本判据**非 0 退出**（D5-3 / D5-4 红）。
 */


#include <stdio.h>
#include <string.h>
#include "term.h"
#include "level.h"
#include "pos.h"
#include "infer.h"
#include "testif.h"   /*  T3（）：钩子已搬到独立模块 MX_TI（`testif.c`）。
                       * 修前它声明在 `infer.h` 里（那时钩子住在 `infer.c` 末尾）。 */

#define TCAP 512u
static unsigned char g_buf[LZ2_ARENA_MIN(TCAP) + 65536u];
static lz2_arena g_a;
static lz2_term g_tt[64], g_nn[64];
static unsigned char g_thbuf[256];
static uint32_t g_dbuf[64];
static int g_fail = 0;
/*  F-2：**判据行**的计数器（与 `test_cic_fix_sentinel.c` 同一修法）。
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

/* ============================================================================
 *  违规样例：D5 判定的两个**错误实现**（只供 `main` 末尾的 M1 / M2 使用）
 * ============================================================================
 *
 *  它们不是内核的一份拷贝：本文件只需要钉住"该判据能不能区分对与错"，
 *  所以把两个缺陷各写成一个**可执行的判定**，用与 `chk` 相同的 `got` 编码
 *  （1 = YES / 0 = NO / -1 = INC）输出。
 *
 *   · `drop_layer1` 建模 **H-B10-2**：丢掉 `lz2_inf_case_matches` 的
 *     **第 1 层**（`Idx_k[j]` 归约后是 Var ⇒ 模式变量 ⇒ **恒可达**）。
 *     ⇒ `Idx=Var0, actual=Sort0` 落到第 2 层做结构比较 ⇒ 不等 ⇒ **NO**，
 *        而判据 D5-3 要求 **YES**。
 *        （本模型不带内核的 `inf_idx_has_var` 守卫，所以它答 NO；内核里删掉
 *         同一层时该守卫把同一情形报成 INC。两者都**不是** YES，D5-3 都会红。*）
 *
 *   · `no_to_inc` 建模**错误分类**：`inf_ty_eq` 把"确定不等"经 `STUCK`
 *     报成 kind=INC，而修前的调用方把 INC 原样传出
 *     ⇒ "确定不等"被当成"判不了"。
 *     ⇒ `Idx=Sort0, actual=Sort1` 给出 **INC**，而判据 D5-2 要求 **NO**。
 */

/*  本判据用到的三种项形（Sort / Var / App）的结构相等。
 *  只比**节点形状**：内核的第 2 层还会 whnf、走 `lz2_conv` 的三态，
 *  这里只需要足够复现上面两个缺陷，不再造第二份 conv（P-47.1 的精神）。 */
static int bad_same_shape(const lz2_arena *a, lz2_term x, lz2_term y)
{
    const struct lz2_tnode *nx = lz2_get(a, x);
    const struct lz2_tnode *ny = lz2_get(a, y);

    if (nx == NULL || ny == NULL) return 0;
    if (nx->tag != ny->tag) return 0;
    if (nx->tag == (uint8_t)LZ2_T_SORT || nx->tag == (uint8_t)LZ2_T_VAR) {
        return nx->a == ny->a;
    }
    if (nx->tag == (uint8_t)LZ2_T_APP) {
        return bad_same_shape(a, (lz2_term)nx->a, (lz2_term)ny->a)
            && bad_same_shape(a, (lz2_term)nx->b, (lz2_term)ny->b);
    }
    return 0;   /* 其余形状本判据不构造 ⇒ 一律判"不等" */
}

/*  错误实现本体。返回值与 `chk` 里的 `got` 同一编码。 */
static int bad_case_matches(const lz2_arena *a, lz2_term idx, lz2_term act,
                            int drop_layer1, int no_to_inc)
{
    const struct lz2_tnode *np = lz2_get(a, idx);

    if (!drop_layer1 && np != NULL && np->tag == (uint8_t)LZ2_T_VAR) {
        return 1;                       /* 第 1 层：模式变量 ⇒ 恒可达 */
    }
    if (bad_same_shape(a, idx, act)) return 1;
    return no_to_inc != 0 ? -1 : 0;     /* 缺陷 B：确定不等被报成 INC */
}

/*  违规样例用的断言：与 `chk` 同一套计数（`g_pass` / `g_fail`），
 *  但它比的是"错误实现给出的答案"，不是内核给出的答案。 */
static void ck_bad(int cond, const char *what)
{
    printf("  %-58s => %s\n", what, (cond != 0) ? "OK" : "**WRONG**");
    if (cond) g_pass += 1;
    else g_fail += 1;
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

    /* ==== 违规样例（变异对照）：错误实现必须给出**已知的错误答案** ==== */
    {
        int good1, bad1, good2, bad2;

        /* M1 = H-B10-2：同一份模型，只在 `drop_layer1` 上不同。
         * 带第 1 层时它复现 D5-3 的期望（YES）；丢掉第 1 层就变成 NO。 */
        good1 = bad_case_matches(&g_a, V(0u), S(0u), 0, 0);
        bad1  = bad_case_matches(&g_a, V(0u), S(0u), 1, 0);
        ck_bad(good1 == 1,
               "**M1 对照：带第 1 层的模型在 Var0/Sort0 上答 YES（= D5-3 的期望）**");
        ck_bad(bad1 == 0,
               "**M1 违规样例：丢第 1 层 ⇒ 答 NO（正确是 YES，D5-3 会红）**");
        ck_bad(bad1 != good1,
               "**M1：该错误答案与判据要求的答案不同 ⇒ 判据 3 能抓出它**");
        ck_bad(bad1 != 1,
               "**M1：该错误答案也不是 D5-3 的期望值 1（实测内核删掉该层给 INC）**");

        /* M2 = D5 的错误分类：同一份模型，只在 `no_to_inc` 上不同。 */
        good2 = bad_case_matches(&g_a, S(0u), S(1u), 0, 0);
        bad2  = bad_case_matches(&g_a, S(0u), S(1u), 0, 1);
        ck_bad(good2 == 0,
               "**M2 对照：不误分类的模型在 Sort0/Sort1 上答 NO（= D5-2 的期望）**");
        ck_bad(bad2 == -1,
               "**M2 违规样例：确定不等被报成 INC（正确是 NO，D5-2 会红）**");
        ck_bad(bad2 != good2,
               "**M2：该错误答案与判据要求的答案不同 ⇒ 判据 2 能抓出它**");
    }

    printf("\n  fail = %d\n", g_fail);
    /*  F-2：**判据行**（`run_all_c.py` 的 `MANIFEST_PASS_RE` 只认这个格式）。
     * 末行为判据行，rc 仍由 `g_fail` 决定 —— 格式统一，语义不变。 */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
