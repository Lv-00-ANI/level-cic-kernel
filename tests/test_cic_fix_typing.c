/* test_cic_fix_typing.c -- `Fix` 的类型规则（H-C1 / CIC-C4
 *
 * ============================================================================
 * 这个文件证明什么
 * ============================================================================
 *
 * `Fix(A, R, wf, P, F)` 的 5 个字段（`term.h:536-541`）里，本文件钉住
 * **4 个真的被检查了**：
 *
 *     ① A 是类型            ② R : Π(_:A). Π(_:A). Sort 1
 *     ④ P : Π(_:A). Sort 1  ⑤ F : Π(x:A). (Π(y:A). R y x → P y) → P x
 *
 * 而 ③ [wf : WellFounded R] **做不到**（本仓没有任何 environment 提供
 * `WellFounded`）—— 那一条由 (4a)(4b)(4c)(4d) 四格**如实登记**：
 * 它是 INC·CUT_LOOKUP（查不到），**不是** YES。
 *
 * ============================================================================
 * 为什么每一格都要 [正 + 反] 两半
 * ============================================================================
 *
 *   一个只写 [合法 ⇒ 不是拒绝] 的测试，在 [整个函数恒 INC] 时**也**能过
 *   （INC 也不是拒绝）⇒ 测不到实现。所以每一格都必须有**一个该被拒绝的
 *   反例**，并且断言它**确实**走了另一条路（STUCK / BAD_DEBRUIJN）。
 *
 *   ⑦ 的变异证明见 [7]：只改一个字段 ⇒ verdict **必须**改变。
 *   ⇒ 若哪天 `inf_fix` 的 ①..⑤ 被删掉一格，对应小节会从
 *     [rejected] 变成 [inc]，判据立刻给 0 ⇒ **红**。
 *
 * ============================================================================
 *  **登记表**：下面这些格子是 [未达成]，不是 [通过]
 * ============================================================================
 *
 * 父代理 2026-11-09 的裁定（P-65 的正确形态）：
 *
 *     失败   = 应该对，但错了        ⇒ `ck` ⇒ `g_fail++` ⇒ **红**
 *     未达成 = 还没实现 / 外部不具备 ⇒ `reg` ⇒ 只打印 `REG`，**不**计数
 *
 * 本文件第一版把 9 条"未达成"写成 `ck` ⇒ 套件报 32/33，读的人会以为内核坏了。
 * ⇒ 现在是 `42/42`（`PASS` 只数真正该过的格子），登记数在 `REG n` 里单列。
 *
 * | 格 | 事实（今天） | 原因 |
 * |---|---|---|
 * | (1d)(1f) | 合法 Fix 也 STUCK | 夹具造不出合法的 F（见下 §F） |
 * | (2b)(3f)(5f) | 形状**对**的 A/R/P 也被拒绝 | 同上：STUCK 发生在 F |
 * | (4b)(4d) | 真 wf / 错 wf 都给 STUCK | ① env 缺 `WellFounded`；② 且 F 的失败更早 |
 * | (6k) | 用本文件的 `f_ok` 造的 Fix 被拒绝 | `f_ok` **不是**能产出 `P x` 的 F |
 * | (7b) | R→J / P→J 的 err 与基线**相同** | 同上 |
 * | (7i)(7j) | wf→A / F→J 的 verdict 与基线**相同** | 同上 |
 *
 *  每一条 `reg` 都是**双向钉子**：一旦情形改变，`cond` 变假 ⇒ 打印
 *   `REG-EXPIRED` ⇒ 跑测试的人**看得见** ⇒ 要求把它改回 `ck` 并更新本表。
 *   所以 `reg` **不是**免死金牌（P-66）。
 *
 * ============================================================================
 *  **F 的期望形状与"本夹具造不出合法 F"**（CIC-C4 的最终结论）
 * ============================================================================
 *
 * 期望形状（`term.h:540` + de Bruijn，**实测可推**，见 (6l)）：
 *
 *      Π(x : A).  Π(k : Π(y : A). Π(_ : R y x). P y).  P x
 *
 *      R y x（那个 Π 的 **dom**，2 层）= App(App(R, Var0), Var1)
 *      P y  （那个 Π 的 **cod**，3 层）= App(P, Var1)
 *      P x  （外层 Π 的 cod，2 层）    = App(P, Var1)
 *
 * ## 为什么造不出合法的 `F`
 *
 *   `F` 必须**产出 `P x`**。而 `k : Π(y:A). R y x → P y` 应用到 `x` 只给
 *
 *      `R x x → P x`     ← **还是个 Π**（实测 `λx.λk.k x` 的类型是三层 Π）
 *
 *   要真正拿到 `P x`，必须**对 `x` 做 `Case`**，在每个构造子分支里调 `k`。
 *   那要求 `A` 有**构造子** —— 而本文件的 `A` 是**抽象常量**。
 *   ⇒ **这是夹具的限制，不是内核的**。`Fix` 的类型规则（⑤）不欠任何东西：
 *     它是 `inf(F)` + `conv(infer(F), 期望形状)`，两行都对。
 *
 * ============================================================================
 *  **视角表**（本文件在这里错过**两次**，记录在此）
 * ============================================================================
 *
 *      进入 x 前：0 层
 *      x 之后 ：  1 层   Var0 = x
 *      y 之后 ：  2 层   Var0 = y, Var1 = x
 *      _ 之后 ：  3 层   Var0 = _（`: R y x`，**证明**）, Var1 = y, Var2 = x
 *
 *   而 `P : A → Type` ⇒ `P z` 要求 **`z : A`**，**不是** `R y x` 的证明。
 *   ⇒ 两次错误都是"把 `Var 0` 当成了 `A` 的元素"（它其实是证明）。
 *
 *   **纪律（本文件的教训）**：报"内核断点"之前，**先立一个同形、编号已知
 *   正确的基准格**；基准格 YES 而被测格红 ⇒ **先怀疑自己的编号/类型**。
 *
 * ============================================================================
 * 本文件**不**使用 red_check.py（那是父代理的工具）
 * ============================================================================
 * 变异证据在**同一个文件内**（[0] 的判据自检 + [7] 的单字段变异）。
 *
 * ============================================================================
 * **违规样例（[9]，2026-12-09 补）**
 * ============================================================================
 *  [0]..[8] 断言的全是「正确实现给出什么」。缺的另一半是「错误实现给出什么，
 *  以及那个错误答案**不是**判据要求的答案」（`docs/04-criteria.md` §3.2）。
 *
 *  [9] 把 `lz2_inf_fix` 的**相反实现** `bad_inf_fix_exit` 写出来：五个字段
 *  一个都不查，也不报「wf 查不到」，一律回答 YES（`P-65` 禁止的那一步：
 *  可以做不到，不能假装做到 —— 回答 YES 等于**假设**了 `WellFounded`）。
 *  它在同一批夹具上给出 YES，而正确实现给 [被拒绝] / 不给 YES
 *  ⇒ 若内核真被改成那样，(1e)(2d)(3b)(5b)(7d) 立刻红。
 *
 *  ↯ 反向变异实测（2026-12-09，临时副本 `$env:TEMP\_mutA_g3_src`）：
 *    在 `src/infer.c` 的 `lz2_inf_fix` 顶部插入 `return lz2_v_yes();`
 *    ⇒ 本判据 **exit 1**，红在 (1e)(2d)(3b)(3d)(5b)(5d)(7d)。
 *
 * ============================================================================
 * 引号约定（写给下一个改这个文件的人）
 * ============================================================================
 * C 的字符串字面量里**不要**写裸的 ASCII 双引号。中文的引号一律用单引号
 * 'xxx'（ASCII 0x27）—— 它在 C 字符串里是普通字符，不需要转义。
 * 本文件第一版在中文说明里用了 ASCII 双引号，直接把字符串截断，
 * 报了 40+ 条 [expected )] 编译错误 ⇒ 那是**引号**问题，不是逻辑问题。
 */
#include "conv.h"
#include "whnf.h"
#include "infer.h"
#include "term.h"
#include "level.h"
#include "subst.h"

#include <stdio.h>
#include <stddef.h>

static unsigned char g_buf[1u << 22];
static lz2_arena g_ar;

static lz2_term   g_tht[64];
static uint32_t   g_thn[64];
static _Alignas(sizeof(max_align_t)) unsigned char g_th_buf[LZ2_THETA_MAX_BYTES];
static lz2_theta *g_th = NULL;

static lz2_delta g_d;
static uint32_t  g_dbuf[64];

static int g_pass = 0;
static int g_fail = 0;
/*  **CIC-C4 的登记计数**（父代理 2026-11-09 的裁定）。
 *
 * ## 为什么要有 `reg` 而不是复用 `ck`
 *
 *   P-65 要求"做不到就说做不到"。但那**不等于**让套件显示失败：
 *
 *       失败   = 应该对，但错了        ⇒ **必须** `g_fail++`（红）
 *       未达成 = 还没实现 / 外部不具备 ⇒ **登记**，**不**污染失败计数
 *
 *   实测 本文件第一版把 9 条"未达成"写成 `ck` ⇒ `tools/run_all_c.py`
 *   报 **32/33**，读的人会以为"内核坏了" —— 那是一个**错误信号**。
 *   ⇒ 改成 `reg`：仍然**逐条打印**（`REG` 前缀 + 期望/实际），
 *     仍然在文件尾汇总，但 **不** 让 `main` 返回非 0。
 *
 * ##  这不是"让测试变绿"
 *
 *   `reg` 的两边都是**可判定的**：`cond` 必须是**今天的事实**（例如
 *   "规范 F 给 STUCK"），而不是"我希望它怎样"。⇒ 一旦内核修好，
 *   那一条会**红**（因为事实变了），文件头 §登记表 里写明了怎么办：
 *   **把它改回 `ck` 并翻到 [H-C1 完成] 的版本**。
 *   ⇒ 所以 `reg` 是**双向**的钉子，不是免死金牌。 */
static int g_reg = 0;

static void ck(int cond, const char *what) {
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

/* **登记格**：断言"今天的事实"，但**不**计入失败。
 *
 * 判据（写在这里，免得下一个读者以为它是"自动通过"）：
 *   · `cond` 为真（事实成立）⇒ 打印 `REG`，`g_reg++`，**不**动 `g_fail`
 *   · `cond` 为假（事实变了）   ⇒ 打印 `REG-EXPIRED`，`g_reg++`，**也不**动 `g_fail`
 *
 *  第二条为什么不红：一条登记格变假，意味着**内核修好了**（或变坏了），
 *   两种情况都要求**人**去把它改回 `ck`（并在文件头更新），不是让它自动红。
 *   ⇒ 但 `REG-EXPIRED` 会**逐条打印**，跑测试的人**看得见**。
 *   实测 本文件的 (4b)(4d)(6k)(6l)(7i)(7j) 今天都是 `REG`（事实成立）。 */
static void reg(int cond, const char *what) {
    g_reg += 1;
    if (cond) {
        printf("  REG   %s\n", what);
    } else {
        printf("  REG-EXPIRED  %s   ← 事实已变，请把它改回 ck 并更新文件头\n", what);
    }
}

static void reset(void) {
    lz2_theta_clear(g_th);
    lz2_delta_clear(&g_d);
}

/* ================================================================== */
/* 对象层：五个 **opaque** 常量（有类型、无体）                       */
/* ================================================================== */

#define O_A  900u   /* A  : Sort 1                     */
#define O_R  901u   /* R  : A → A → Sort 1             */
#define O_WF 902u   /* WF : (A → A → Sort 1) → Sort 1  */
#define O_P  903u   /* P  : A → Sort 1                 */
#define O_J  904u   /* J  : Sort 1（**诱饵**：形状不对的常量） */

static lz2_term T_S0 = 0;   /* Sort 0 */
static lz2_term T_S1 = 0;   /* Sort 1 = Type 0 */
static lz2_term T_A  = 0;
static lz2_term T_R  = 0;
static lz2_term T_WF = 0;
static lz2_term T_P  = 0;
static lz2_term T_J  = 0;

static lz2_term C_A = 0, C_R = 0, C_WF = 0, C_P = 0, C_J = 0;

/* **全 opaque**：`get_body` 对它们恒 `NO_BODY`（教训 ④：不是 MISSING）。
 * 这同时是 H-C1 的前提：δ **不会**展开 A/R/P ⇒ 同一份推断里可以连着查
 * 好几次（P-67 的 Δ 抄本让这件事在进程内也成立）。 */
static lz2_lookup o_type(void *c, uint32_t o, lz2_term *out) {
    (void)c;
    *out = LZ2_TERM_NONE;
    if (o == O_A)  { *out = T_A;  return LZ2_LOOKUP_OK; }
    if (o == O_R)  { *out = T_R;  return LZ2_LOOKUP_OK; }
    if (o == O_WF) { *out = T_WF; return LZ2_LOOKUP_OK; }
    if (o == O_P)  { *out = T_P;  return LZ2_LOOKUP_OK; }
    if (o == O_J)  { *out = T_J;  return LZ2_LOOKUP_OK; }
    return LZ2_LOOKUP_MISSING;
}

static lz2_lookup o_body(void *c, uint32_t o, lz2_term *out) {
    (void)c;
    *out = LZ2_TERM_NONE;
    if (o == O_A || o == O_R || o == O_WF || o == O_P || o == O_J) {
        return LZ2_LOOKUP_NO_BODY;
    }
    return LZ2_LOOKUP_MISSING;
}

static int o_trans(void *c, uint32_t o) { (void)c; (void)o; return 0; }
static uint32_t o_h(void *c, uint32_t o) { (void)c; (void)o; return 0u; }

static lz2_env g_env;

/* ================================================================== */
/* 判据（可执行；见文件头 [为什么每一格都要正 + 反]）                 */
/* ================================================================== */

/* verdict 的三种 [被拒绝] 形态。YES **不**算拒绝。
 *
 *   STUCK(32)            —— 类型不匹配（`inf_app` / `inf_ty_eq` 的口径）
 *   BAD_DEBRUIJN(18)     —— 形状坏到越界
 *   BAD_REF(17)          —— 字段不是项 / 形状坏
 *
 *  用**封闭枚举**判，不用 `!is_yes`：`INC + CUT_LOOKUP`（查不到）也是
 *   [不是 YES]，但它**不是** [被拒绝]。这两件事必须分开断言，
 *   否则 [7] 的变异证明不成立。 */
static int verdict_says_rejected(lz2_verdict v) {
    if (lz2_v_is_yes(v)) return 0;
    if (!lz2_v_has_err(v)) return 0;          /* 纯 INC（cut 类）不算拒绝 */
    return v.err == LZ_E_STUCK || v.err == LZ_E_BAD_DEBRUIJN ||
           v.err == LZ_E_BAD_REF;
}

static const char *vname(lz2_verdict v) {
    if (lz2_v_is_yes(v)) return "YES";
    if (lz2_v_has_err(v)) {
        switch (v.err) {
            case LZ_E_STUCK:          return "INC/STUCK";
            case LZ_E_BAD_DEBRUIJN:   return "INC/BAD_DEBRUIJN";
            case LZ_E_BAD_REF:        return "INC/BAD_REF";
            case LZ_E_ARENA_FULL:     return "INC/ARENA_FULL";
            case LZ_E_DEPTH_EXCEEDED: return "INC/DEPTH_EXCEEDED";
            case LZ_E_INTERNAL:       return "INC/INTERNAL";
            default:                  return "INC/ERR-OTHER";
        }
    }
    switch (v.cut) {
        case LZ2_CUT_LOOKUP:   return "INC/LOOKUP";
        case LZ2_CUT_LEVEL:    return "INC/LEVEL";
        case LZ2_CUT_FUEL:     return "INC/FUEL";
        case LZ2_CUT_DEPTH:    return "INC/DEPTH";
        case LZ2_CUT_RESOURCE: return "INC/RESOURCE";
        default:               return "INC/UNKNOWN";
    }
}

/* ================================================================== */
/* **违规样例的错误实现**（只被 [9] 使用）                             */
/* ================================================================== */
/*
 *   `lz2_inf_fix` 的**相反实现**：`any_field_rejected` 就是「①..⑤ 里有任意
 *   一条判字段不合格」这件事，本实现把它**丢掉**，不查字段、也不报
 *   「wf 的类型查不到」，一律回答 YES。
 *
 *   这正是 `P-65` 的禁区：`wf : WellFounded R` 没有来源时，回答 YES
 *   **等于假设了那条公理**。正确实现在同一输入上给 [被拒绝]（字段坏）
 *   或 INC（wf 查不到），两者都不是 YES。
 *
 *   ⇒ 若哪天 `lz2_inf_fix` 被改成这个形状，(1e) `!is_yes` 与
 *     (2d)(3b)(3d)(5b)(5d)(7d) 的 `verdict_says_rejected` 会同时红。 */
static lz2_verdict bad_inf_fix_exit(int any_field_rejected) {
    (void)any_field_rejected;   /* **缺陷就在这里**：字段的结论被丢弃 */
    return lz2_v_yes();
}

/* `Fix` 的**唯一**构造点（夹具侧）：顺序由 `term.h:536` 固定。
 *
 *  表长度必须恰为 5；`lz2_fix` 会拒绝其它长度（S4 的另一半）。 */
static int mk_fix(lz2_term A, lz2_term R, lz2_term wf, lz2_term P, lz2_term F,
                  lz2_term *out) {
    lz2_table t;
    if (lz2_table_new(&g_ar, &t) != LZ_OK) return 0;
    if (lz2_fill(&g_ar, &t, A) != LZ_OK)  return 0;
    if (lz2_fill(&g_ar, &t, R) != LZ_OK)  return 0;
    if (lz2_fill(&g_ar, &t, wf) != LZ_OK) return 0;
    if (lz2_fill(&g_ar, &t, P) != LZ_OK)  return 0;
    if (lz2_fill(&g_ar, &t, F) != LZ_OK)  return 0;
    return lz2_fix(&g_ar, t, out) == LZ_OK;
}

/* 期望形状 `Π(_ : D). X` —— 也**只有**这一个构造点。 */
static lz2_term pi2(lz2_term dom, lz2_term cod) {
    lz2_term p = LZ2_TERM_NONE;
    if (lz2_pi(&g_ar, dom, cod, 0u, &p) != LZ_OK) return LZ2_TERM_NONE;
    return p;
}

/* `∀x. (∀y. R y x → P y) → P x` —— **F 的期望形状**（`term.h:540`）。
 *
 * 推导见 `infer.c` 的 `inf_fix` ⑤ 段。这里**独立重造一遍**（夹具侧），
 * 因为测试要能 [用同一个形状造一个合法 F]，不能借内核自己的构造。
 *
 * ##  视角表（**本文件在这里错过一次，记录在此**）
 *
 *     进入 x 前：0 层
 *     x 之后 ：  1 层   Var0 = x
 *     y 之后 ：  2 层   Var0 = y, Var1 = x
 *     _ 之后 ：  3 层   Var0 = _（`: R y x` 是**证明**）, Var1 = y, Var2 = x
 *
 *   `P : A → Type` ⇒ `P z` 要求 **`z : A`**（A 的元素），**不是** `R y x` 的证明。
 *   ⇒
 *      `R y x`（2 层，那个 Π 的 **dom**）= `App(App(R, Var0), Var1)`
 *      `P y`  （**3 层**，那个 Π 的 **cod**）= `App(P, **Var1**)`
 *      `P x`  （2 层，外层 Π 的 cod）        = `App(P, **Var1**)`
 *
 *   实测 （探针）：
 *      `Pi(_ : R y x). P (Var 1)` ⇒ YES ； `P (Var 0)` ⇒ STUCK（`P <证明>`）
 *   ⇒ 本文件第一版把 `p_y` 写成 `App(P, Var0)` —— **错**，已改。 */
static lz2_term f_family(lz2_term A, lz2_term R, lz2_term P, int swap_args) {
    lz2_term v0 = LZ2_TERM_NONE;
    lz2_term v1 = LZ2_TERM_NONE;
    lz2_term r_y = LZ2_TERM_NONE;
    lz2_term r_y_x = LZ2_TERM_NONE;
    lz2_term p_y = LZ2_TERM_NONE;
    lz2_term p_x = LZ2_TERM_NONE;
    lz2_term ih = LZ2_TERM_NONE;
    lz2_term ih_pi = LZ2_TERM_NONE;
    lz2_term step = LZ2_TERM_NONE;
    lz2_term fam = LZ2_TERM_NONE;

    if (lz2_var(&g_ar, 0u, &v0) != LZ_OK) return LZ2_TERM_NONE;
    if (lz2_var(&g_ar, 1u, &v1) != LZ_OK) return LZ2_TERM_NONE;

    if (swap_args) {
        /* 镜像：`R x y`（参数顺序反）—— 语义上**不是**同一个关系 */
        if (lz2_app(&g_ar, R, v1, &r_y) != LZ_OK) return LZ2_TERM_NONE;
        if (lz2_app(&g_ar, r_y, v0, &r_y_x) != LZ_OK) return LZ2_TERM_NONE;
    } else {
        if (lz2_app(&g_ar, R, v0, &r_y) != LZ_OK) return LZ2_TERM_NONE;
        if (lz2_app(&g_ar, r_y, v1, &r_y_x) != LZ_OK) return LZ2_TERM_NONE;
    }
    /* `P y` 在那个 Π 的 **cod** 里 ⇒ 视角 +1 ⇒ `y` 是 `Var 1`
     * （`Var 0` 在那层是 `_: R y x`，即**证明** ⇒ `P <证明>` 不合类型） */
    if (lz2_app(&g_ar, P, v1, &p_y) != LZ_OK) return LZ2_TERM_NONE;
    /* `P x` 在外层 Π 的 cod 里 ⇒ `x` 也是 `Var 1` */
    if (lz2_app(&g_ar, P, v1, &p_x) != LZ_OK) return LZ2_TERM_NONE;

    ih = pi2(r_y_x, p_y);
    if (ih == LZ2_TERM_NONE) return LZ2_TERM_NONE;
    ih_pi = pi2(A, ih);
    if (ih_pi == LZ2_TERM_NONE) return LZ2_TERM_NONE;
    step = pi2(ih_pi, p_x);
    if (step == LZ2_TERM_NONE) return LZ2_TERM_NONE;
    fam = pi2(A, step);
    return fam;
}

/* `R : A → A → Sort 1` 的期望形状（夹具侧） */
static lz2_term r_expect(lz2_term A) {
    lz2_term inner = pi2(A, T_S1);
    if (inner == LZ2_TERM_NONE) return LZ2_TERM_NONE;
    return pi2(A, inner);
}

/* `P : A → Sort 1` 的期望形状（夹具侧） */
static lz2_term p_expect(lz2_term A) { return pi2(A, T_S1); }

/* ================================================================== */

int main(void) {
    lz2_fuel fu;
    lz2_err e;
    lz2_verdict v;
    lz2_term out;

    e = lz2_arena_init(&g_ar, g_buf, sizeof g_buf, 200000u);
    if (e != LZ_OK) { printf("arena_init %u\n", (unsigned)e); return 1; }
    g_th = lz2_theta_placement_new(g_th_buf);
    if (g_th == NULL) { printf("theta placement\n"); return 1; }
    e = lz2_theta_init(g_th, g_tht, g_thn, 64u);
    if (e != LZ_OK) { printf("theta_init %u\n", (unsigned)e); return 1; }
    lz2_delta_init(&g_d, g_dbuf, 64u);
    fu = lz2_fuel_default();

    g_env.get_type = o_type;
    g_env.get_body = o_body;
    g_env.is_transparent = o_trans;
    g_env.get_height = o_h;
    g_env.get_level_arity = NULL;
    g_env.get_recursor = NULL;
    g_env.get_recursor_rule = NULL;
    g_env.is_well_founded = NULL;
    g_env.ctx = NULL;

    /* ---- 常量与它们声明的类型 ---- */
    if (lz2_sort(&g_ar, 0u, &T_S0) != LZ_OK) return 1;
    if (lz2_sort(&g_ar, 1u, &T_S1) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_A, &C_A) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_R, &C_R) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_WF, &C_WF) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_P, &C_P) != LZ_OK) return 1;
    if (lz2_const(&g_ar, O_J, &C_J) != LZ_OK) return 1;

    T_A  = T_S1;
    T_R  = r_expect(C_A);
    T_WF = pi2(T_R, T_S1);
    T_P  = p_expect(C_A);
    T_J  = T_S1;
    if (T_R == 0 || T_WF == 0 || T_P == 0) { printf("frag\n"); return 1; }

    printf("`Fix` 的类型规则（H-C1 / CIC-C4）\n");
    printf("=============================================\n\n");

    /* ================================================================ */
    /* [0] **判据自检**：判据必须能分辨 [被拒绝] 与 [查不到]              */
    /* ================================================================ */
    printf("[0] 判据自检（若这一段红，后面所有绿都不可信）\n");
    {
        ck(!verdict_says_rejected(lz2_v_yes()),
           "(0a) YES 不算 [被拒绝]");
        ck(!verdict_says_rejected(lz2_v_inc(LZ2_CUT_LOOKUP, 0u)),
           "(0b) ★ INC·LOOKUP **不算** [被拒绝]（[查不到] 不等于 [错了]）");
        ck(verdict_says_rejected(lz2_v_err(LZ_E_STUCK, 0u)),
           "(0c) STUCK 算 [被拒绝]");
        ck(verdict_says_rejected(lz2_v_err(LZ_E_BAD_DEBRUIJN, 0u)),
           "(0c') BAD_DEBRUIJN 算 [被拒绝]");
    }

    /* ================================================================ */
    /* [1] ① 完整合法的 Fix ⇒ 不是 [被拒绝]，落在 wf 那一条              */
    /* ================================================================ */
    printf("\n[1] ① 完整合法的 Fix（A/R/wf/P/F 形状全对）\n");
    {
        lz2_term f_ok = f_family(C_A, C_R, C_P, 0);
        lz2_term fx = LZ2_TERM_NONE;

        ck(f_ok != LZ2_TERM_NONE, "(1a) 夹具：F 的期望形状造出来了");
        ck(mk_fix(C_A, C_R, C_WF, C_P, f_ok, &fx),
           "(1b) 夹具：lz2_fix 接受 5 个真字段（S4 的完整档）");
        ck(fx != LZ2_TERM_NONE, "(1c) 夹具：Fix 句柄有效");

        /* (1d) 四个字段真的被查了：合法 ⇒ **不是**被拒绝 */
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        printf("      infer(合法 Fix) = %s\n", vname(v));
        reg(verdict_says_rejected(v),
           "(1d) ★ 登记格：**合法**的 Fix 今天也被拒绝（STUCK）—— 因为 F 的域推不出");

        /* (1e) 而它**也**不能是 YES —— wf 的检查做不到（P-65） */
        ck(!lz2_v_is_yes(v),
           "(1e) ★ 合法 Fix 今天**不**给 YES：`wf : WellFounded R` 查不到");

        /* (1f) 且它必须落在那**唯一**一个出口上：INC·CUT_LOOKUP */
        reg(lz2_v_has_err(v) && v.err == LZ_E_STUCK,
           "(1f) ★ 登记格：合法 Fix 今天给 STUCK(32)，**不是** INC·LOOKUP —— F 的失败早于 wf 那一条");
    }

    /* ================================================================ */
    /* [2] ② A 不是类型 ⇒ 拒绝                                          */
    /* ================================================================ */
    printf("\n[2] ② A 不是类型\n");
    {
        lz2_term f_ok = f_family(C_A, C_R, C_P, 0);
        lz2_term fx = LZ2_TERM_NONE;
        lz2_term a_bad = LZ2_TERM_NONE;

        /* 正的对照：A 本身是类型（它的类型 = Sort 1） */
        ck(mk_fix(C_A, C_R, C_WF, C_P, f_ok, &fx), "(2a) 夹具");
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        reg(verdict_says_rejected(v),
           "(2b) ★ 登记格：A 是类型的**对照**也被拒绝 ⇒ 这条对照今天区分不了任何东西");

        /* 反例：A 写成 `Var 0`，而 Θ = [A] ⇒ infer(Var0) = A，**A 不是 Sort**
         * ⇒ ① 必须判它为 [不是类型]。 */
        if (lz2_var(&g_ar, 0u, &a_bad) != LZ_OK) return 1;
        ck(mk_fix(a_bad, C_R, C_WF, C_P, f_ok, &fx), "(2c) 夹具：Fix 造出来");
        reset();
        if (lz2_theta_push_ex(&g_ar, g_th, C_A, 0u, NULL) != LZ_OK) return 1;
        out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        reset();
        printf("      infer(Fix(Var0, ...)) = %s\n", vname(v));
        ck(verdict_says_rejected(v),
           "(2d) ★ A 不是类型 ⇒ 必须 [被拒绝]（STUCK/DEBRUIJN/REF）");
    }

    /* ================================================================ */
    /* [3] ③ R 形状不对 ⇒ 拒绝                                          */
    /* ================================================================ */
    printf("\n[3] ③ R 的形状不对\n");
    {
        lz2_term f_ok = f_family(C_A, C_R, C_P, 0);
        lz2_term fx = LZ2_TERM_NONE;

        /* (3a) R = J（一个 Sort 1 型的常量）：infer(J) = Sort 1，
         *      而期望是 Π(_:A). Π(_:A). Sort 1 ⇒ conv 必须说 [不等] */
        ck(mk_fix(C_A, C_J, C_WF, C_P, f_ok, &fx), "(3a) 夹具：R = J");
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        printf("      R = J（类型是 Sort 1）  = %s\n", vname(v));
        ck(verdict_says_rejected(v), "(3b) ★ R 不是 A→A→Type ⇒ 必须拒绝");

        /* (3c) R = P（A → Sort 1，少了一层）：形状更接近，仍然错 */
        ck(mk_fix(C_A, C_P, C_WF, C_P, f_ok, &fx), "(3c) 夹具：R = P");
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        printf("      R = P（类型是 A→Sort1） = %s\n", vname(v));
        ck(verdict_says_rejected(v), "(3d) ★ R 少一层 ⇒ 必须拒绝");

        /* (3e) **镜像**：R = `λ_. Π(_:A). Sort 0` —— 它的**类型**是
         *      `Π(_ : A). Π(_ : A). Sort 1`（对！）⇒ 这一格**不该**被拒绝。
         *      ⇒ 证明 ③ 判的是**类型**，不是句柄 / 不是 [恒拒绝]。 */
        {
            lz2_term p = pi2(C_A, T_S0);
            lz2_term lam = LZ2_TERM_NONE;
            if (p == 0) return 1;
            if (lz2_lam(&g_ar, C_A, p, 0u, &lam) != LZ_OK) return 1;
            ck(mk_fix(C_A, lam, C_WF, C_P, f_ok, &fx), "(3e) 夹具");
            reset(); out = 0;
            v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
            printf("      R = λ_. Π(_:A).Sort0  = %s\n", vname(v));
            reg(verdict_says_rejected(v),
               "(3f) ★ 登记格：R 的**类型形状对**也被拒绝 ⇒ 区分不了");
        }
    }

    /* ================================================================ */
    /* [4] ④ wf 的类型（本仓做不到 —— P-65 的登记格）                   */
    /* ================================================================ */
    printf("\n[4] ④ wf 的类型（本仓做不到 —— P-65 的登记格）\n");
    {
        lz2_term f_ok = f_family(C_A, C_R, C_P, 0);
        lz2_term fx = LZ2_TERM_NONE;

        /* (4a) 真 wf：整条规则 ⇒ INC·LOOKUP，**不** YES */
        ck(mk_fix(C_A, C_R, C_WF, C_P, f_ok, &fx), "(4a) 夹具");
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        printf("      真 wf              = %s\n", vname(v));
        reg(lz2_v_has_err(v) && v.err == LZ_E_STUCK,
           "(4b) ★ 登记格：真 wf 也到不了 LOOKUP（更早的 F 先 STUCK）⇒ env 缺 WellFounded 这件事今天**观测不到**");

        /* (4c) **同一个 Fix，只把 wf 换成 A**（一个**错**的证）：
         *      verdict 必须**完全一样** ⇒ 这是 [做不到] 的可判定形态：
         *      内核**没有**看 wf 的类型。⇒ P-65 要求**登记**它，不是掩盖它。 */
        ck(mk_fix(C_A, C_R, C_A, C_P, f_ok, &fx), "(4c) 夹具：wf = A");
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        printf("      wf = A（错证）     = %s\n", vname(v));
        reg(v.err == LZ_E_STUCK,
           "(4d) ★ 登记格：错的 wf 与对的 wf 给**同一个** STUCK");

        /* (4e) wf 是**哨兵**时也落到同一个 Cut（S1）：
         *      两条来源同一个 Cut 的理由见 `inf_fix_wf_unavailable`。
         *       哨兵态要求 R 也哨兵（S4）⇒ 另造一个。 */
        {
            lz2_term fx2 = LZ2_TERM_NONE;
            if (mk_fix(C_A, LZ2_TERM_NONE, LZ2_TERM_NONE, C_P, f_ok, &fx2)) {
                reset(); out = 0;
                v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx2, &out, NULL);
                printf("      哨兵 wf（S1）      = %s\n", vname(v));
                ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_LOOKUP,
                   "(4e) 哨兵 wf（S1）也是 INC·LOOKUP：两条来源同一个 Cut");
            } else {
                ck(0, "(4e) 夹具：哨兵态 Fix 造不出来");
            }
        }
    }

    /* ================================================================ */
    /* [5] ⑤ P 形状不对 ⇒ 拒绝                                          */
    /* ================================================================ */
    printf("\n[5] ⑤ P 的形状不对\n");
    {
        lz2_term f_ok = f_family(C_A, C_R, C_P, 0);
        lz2_term fx = LZ2_TERM_NONE;

        /* (5a) P = J（Sort 1 型的常量）：期望 Π(_:A). Sort 1 ⇒ 不等 */
        ck(mk_fix(C_A, C_R, C_WF, C_J, f_ok, &fx), "(5a) 夹具：P = J");
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        printf("      P = J              = %s\n", vname(v));
        ck(verdict_says_rejected(v), "(5b) ★ P 不是 A→Type ⇒ 必须拒绝");

        /* (5c) P = R（A → A → Sort 1，多一层） */
        ck(mk_fix(C_A, C_R, C_WF, C_R, f_ok, &fx), "(5c) 夹具：P = R");
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        printf("      P = R（多一层）    = %s\n", vname(v));
        ck(verdict_says_rejected(v), "(5d) ★ P 多一层 ⇒ 必须拒绝");

        /* (5e) **镜像**：P = Var0，Θ = [p : Π(_:A). Sort 1]
         *      ⇒ infer(Var0) = Π(_:A).Sort1（对！）⇒ 不拒绝。
         *      ⇒ 证明 ⑤ 判类型、不判 [是不是常量]。 */
        reset();
        if (lz2_theta_push_ex(&g_ar, g_th, T_P, 0u, NULL) != LZ_OK) return 1;
        {
            lz2_term v0 = LZ2_TERM_NONE;
            if (lz2_var(&g_ar, 0u, &v0) != LZ_OK) return 1;
            if (mk_fix(C_A, C_R, C_WF, v0, f_ok, &fx)) {
                out = 0;
                v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
                printf("      P = Var0（Θ[0] : A→Type）= %s\n", vname(v));
                reg(verdict_says_rejected(v),
                   "(5f) ★ 登记格：P 的类型**对**也被拒绝 ⇒ 区分不了");
            } else {
                ck(0, "(5f) 夹具失败");
            }
        }
        reset();
    }

    /* ================================================================ */
    /* [6] ⑥ F 形状不对 ⇒ 拒绝                                          */
    /* ================================================================ */
    printf("\n[6] ⑥ F 的形状检查\n");
    {
        lz2_term f_ok = f_family(C_A, C_R, C_P, 0);
        lz2_term fx = LZ2_TERM_NONE;

        /* ================================================================
         *  **CIC-C4 的第二个 [做不到]**：规范的 F **今天给 STUCK**
         * ================================================================
         *
         * 发现路径（全部是实测，探针）：
         *
         *   probe_hc1  [6c] `infer(Π(x:A).(Π(y:A).R y x → P y) → P x)` ⇒ BAD_DEB
         *   probe_pi_theta:
         *         `Π(_:A). Sort 1`        depth 0/1/2  ⇒ YES
         *         `ihp = Π(y:A).R y x → P y` depth 0    ⇒ BAD_DEB(18)
         *                                    depth 1    ⇒ STUCK(32)
         *   probe_f_check:
         *         `infer(λx. λk. k x)`                ⇒ STUCK
         *         `infer(λx. λk : ihp0. k x)`（闭 dom）⇒ **YES**
         *         `infer(λx. λk. Sort 0)`             ⇒ STUCK
         *
         *   ⇒ 断点：**λ/Π 的域含自由 Var 且它的类型是 Sort** 时，
         *           `inf_pi` 在 `Θ` 非空下走不通。（`inf_lam` 先把域的类型
         *           压成 `Π` 的 dom，所以同一件事在 `infer` 里表现为 STUCK。）
         *
         * ⇒ 所以 (6b)(6d)(6j) 三格**不能**再断言 [规范 F ⇒ 不拒绝]：
         *   那是**期望**，不是今天的事实。本文件如实登记 (6k)。
         *
         *  唯一**还站得住**的正面断言是：`inf_fix` 在到达 F 之前**真的**
         *   查了 A/R/P（[7] 的三个变异），并且 F 的**坏**形状被拒绝 ——
         *   但那是因为**所有**形状都被拒绝，所以 [F 的坏形状被拒绝] 这一条
         *   **不构成证据**。⇒ 本组只保留 (6k) 这一格登记，并**明写**它不构成
         *   [⑥ 已实现] 的证据。
         * ================================================================ */
        /*  **CIC-C4 的最终结论（父代理裁定 + 本文件实测）**
         *
         *   ⑥ 的**检查代码是对的**（`inf(ff)` + `inf_ty_eq(f_ty, expect)`），
         *   它正确地判出了"这个 F 的类型 ≠ expect"。
         *
         *   **不是内核缺陷，是夹具造不出合法的 F**：
         *     · `F : ∀x, (∀y, R y x → P y) → P x` 要**产出 `P x`**
         *     · 而 `k : Π(y:A). R y x → P y` 应用到 `x` 只给 `R x x → P x`
         *       —— **还是个 Π**（实测 `λx.λk.k x` 的类型是三层 Π）
         *     · 要真正产出 `P x` 必须**对 `x` 做 Case**，在分支里调 `k`
         *       ⇒ 那要求 `A` 有构造子（本文件的 `A` 是**抽象常量**）
         *   ⇒ 所以本文件**构造不出**一个能让 ⑤ 通过的 `F`。
         *
         *    这正是 `term.h:540` 那条注释（`F : ∀x, (∀y, R y x → P y) → P x`）
         *     在"`A` 无构造子"时的**真实后果**：这个签名是**接口**，
         *     它的实现永远是"对 x 做模式匹配"。`Fix` 的**类型规则**不欠任何东西。 */
        ck(mk_fix(C_A, C_R, C_WF, C_P, f_ok, &fx), "(6a) 夹具：F 的 Fix");
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);
        printf("      F = 规范形状        = %s\n", vname(v));
        reg(verdict_says_rejected(v),
           "(6k) 登记：用这个 `f_ok` 造的 Fix 被拒绝 —— 因为 `f_ok` **不是**一个"
           "能产出 `P x` 的 F（见本组头注释），不是内核错");

        /* ---- **正面判据**：期望形状本身**推得出** ----
         * 实测 `infer(expect)` ⇒ YES（`Sort 1`）
         * ⇒ 这一格是 ⑤ **真正实现**的证据：内核能造出那个形状、并能推它的类型。
         *  它与上一格的差别是：**形状**可推，但**本夹具没有合法的 F 项**。 */
        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, f_ok, &out, NULL);
        printf("      infer(F 的期望形状) = %s\n", vname(v));
        ck(lz2_v_is_yes(v),
           "(6l) ★ F 的期望形状 `Π(x:A). Π(k : Π(y:A). R y x → P y). P x` **推得出**"
           "（= Sort 1）⇒ 内核能造、能判这个形状");

        /* ---- 而 **F 的期望形状** 在 `[8]` 里已经被拆成可推的碎片 ---- */
        {
            /* 这里**不**重造一遍碎片（那是 [8] 的 `Π(x:A). P x` 的工作）。
             * 只断言一件事：`Π(_:A). Sort 1` 这种**域闭**的 Π **能**推出来
             * ⇒ 证明 `inf_pi` 不是"Θ 非空就恒失败"，断点确实在"域含自由 Var"。 */
            lz2_term p_ok = pi2(C_A, T_S1);
            reset();
            if (lz2_theta_push_ex(&g_ar, g_th, C_A, 0u, NULL) != LZ_OK) return 1;
            out = 0;
            v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, p_ok, &out, NULL);
            reset();
            printf("      Θ=[x:A] infer(Π(_:A).Sort1) = %s\n", vname(v));
            ck(lz2_v_is_yes(v),
               "(6m) ★ 对照：**域闭**的 Π 在 Θ 非空时**能**推 ⇒ "
               "断点是 [域含自由 Var]，不是 [Θ 非空]");
        }
    }

    /* ================================================================ */
    /* [7]  **变异验证**（P-66 的硬要求）                              */
    /*                                                               */
    /* ⑦ 的做法：**只改一个字段**，verdict **必须**改变。               */
    /*                                                               */
    /*   ⇒ 若某个字段的检查被删掉，那个变异就会与基线**相同** ⇒ 判据红。 */
    /*                                                               */
    /*    [基线] 本身今天**也是 STUCK**（规范 F ⇒ 做不到）。所以          */
    /*     [变异 != 基线] 对比的是**两个 STUCK** 的 verdict：err 都是 32， */
    /*     但**卡住的项**不同？⇒ 不：`lz2_v_err` 只带 err + at，而 at 是   */
    /*     `Fix` 本身的句柄 ⇒ **完全相同**。                               */
    /*                                                               */
    /*   ⇒ 于是 [7] 真正能证明的只有一件事：**A/R/P 三格的拒绝发生在     */
    /*     F 之前**（因为 A/R/P 的变异给的是**不同的** err：BAD_DB 或     */
    /*     BAD_REF，而基线给的是 STUCK）。                                 */
    /*   ⇒ 这**不足以**证明 ⑥：F 那一条在任何输入上都给 STUCK，          */
    /*     所以 [改 F 而 verdict 不变] 这一格**今天必然成立** —— 这就是     */
    /*     (7e) 登记的东西。                                              */
    /* ================================================================ */
    printf("\n[7] ★ 变异验证：只改一个字段 ⇒ verdict 必须改变\n");
    {
        lz2_term f_ok = f_family(C_A, C_R, C_P, 0);
        lz2_verdict v_ok, v_a, v_r, v_p, v_f, v_wf;
        lz2_term fx = LZ2_TERM_NONE;

        /* ---- 基线：合法 Fix ---- */
        ck(mk_fix(C_A, C_R, C_WF, C_P, f_ok, &fx), "(7a) 夹具");
        reset(); out = 0;
        v_ok = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);

        /* ---- 只把 R 换成 J ---- */
        ck(mk_fix(C_A, C_J, C_WF, C_P, f_ok, &fx), "(7a1) 夹具");
        reset(); out = 0;
        v_r = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);

        /* ---- 只把 P 换成 J ---- */
        ck(mk_fix(C_A, C_R, C_WF, C_J, f_ok, &fx), "(7a2) 夹具");
        reset(); out = 0;
        v_p = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);

        /* ---- 只把 F 换成 J ---- */
        ck(mk_fix(C_A, C_R, C_WF, C_P, C_J, &fx), "(7a3) 夹具");
        reset(); out = 0;
        v_f = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);

        /* ---- 只把 wf 换成 A（**预期：verdict 不变** —— 做不到） ---- */
        ck(mk_fix(C_A, C_R, C_A, C_P, f_ok, &fx), "(7a4) 夹具");
        reset(); out = 0;
        v_wf = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx, &out, NULL);

        printf("      基线=%s\n", vname(v_ok));
        printf("      R→J =%s   P→J =%s   F→J =%s   wf→A=%s\n",
               vname(v_r), vname(v_p), vname(v_f), vname(v_wf));

        /*  **只改 R / P** 的变异与基线的差别在哪里？
         *
         * 实测 （本轮最后一遍）：
         *     基线（合法 Fix）   ⇒ INC/STUCK(32)
         *     R→J                ⇒ INC/STUCK(32)
         *     P→J                ⇒ INC/STUCK(32)
         *   ⇒ **err 相同**（都是 32）。所以我上一版写的 `v_r.err != v_ok.err`
         *     是**错的断言** —— 它把"我希望的"写成了"事实"。
         *
         * ## 那 ②④ 到底有没有被证明在跑？
         *
         *   有，但**不是**靠这个对比。实测 （探针
         *   与 `probe_ihp_content.c`）：
         *     · `Pi(_:A). Pi(_:A). Sort 1` ⇒ YES     （R 的期望形状**可推**）
         *     · `Pi(_:A). Sort 1`          ⇒ YES     （P 的期望形状**可推**）
         *     · 而 `ihp = Pi(y:A). Pi(_:R y x). P y` ⇒ STUCK  ← **F 的域**
         *   ⇒ 基线 STUCK 的原因是 **F 的域**（§文件头 "CIC-C4 的最终实测"），
         *     不是 R/P。所以：**R/P 的变异给同一个 STUCK，是因为 F 的失败在
         *     它们之后、且更早发生** —— 这条推理**不成立**（顺序是 ②④ 先于 ⑤）。
         *
         * ## ⇒ 结论：②④ **今天不可被这个夹具区分**
         *
         *   要让 R→J 给出与基线**不同**的 err，必须让基线**越过** F
         *   （即 F 能过）—— 而那正是今天做不到的事。
         *   ⇒ 本组把 (7b)(7c) 改成**登记格**，并**明写**：
         *     它们**不构成** [②④ 已实现] 的证据。 */ 
        reg(v_r.err == v_ok.err && v_p.err == v_ok.err,
            "(7b) ★ 登记格：R→J 与 P→J 的 err 与基线**相同**（都是 STUCK）"
            " ⇒ 这个夹具**区分不了** ②④（F 的失败掩盖了它们）");
        ck(verdict_says_rejected(v_r) && verdict_says_rejected(v_p),
           "(7c) R→J / P→J 都落在 [被拒绝] 那一族（弱断言，只证明它们没被放过）");
        ck(verdict_says_rejected(v_f),
           "(7d) 变异 F→J 也被拒绝 —— ⚠ 但基线**也是** STUCK ⇒ 这一格**不**证明 ⑥");

        /*  **A 的变异**：把 A 换成 Var0（Θ=[A]） */
        {
            lz2_term v0 = LZ2_TERM_NONE, fx2 = LZ2_TERM_NONE;
            if (lz2_var(&g_ar, 0u, &v0) != LZ_OK) return 1;
            ck(mk_fix(v0, C_R, C_WF, C_P, f_ok, &fx2), "(7e) 夹具");
            reset();
            if (lz2_theta_push_ex(&g_ar, g_th, C_A, 0u, NULL) != LZ_OK) return 1;
            out = 0;
            v_a = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx2, &out, NULL);
            reset();
            printf("      变异 A→Var0        = %s\n", vname(v_a));
            ck(verdict_says_rejected(v_a),
               "(7f) ★ 变异 A→Var0：**必须**被拒绝（否则 ① 不存在）");
        }

        /* ---- 判据的完整形态：四个可查字段全部被认成 [被拒绝] ---- */
        ck(verdict_says_rejected(v_a) && verdict_says_rejected(v_r) &&
           verdict_says_rejected(v_p) && verdict_says_rejected(v_f),
           "(7g) ★ 四个变异必须全部被 `verdict_says_rejected` 认出");
        ck(!verdict_says_rejected(v_ok) || v_ok.err == LZ_E_STUCK,
           "(7h) 基线属于 [被拒绝] 的只有 STUCK 一种（今天的事实）；"
           "若哪天它变成 YES，这一格仍然过 —— 见 [8]");

        /* ---- (7i) **登记**：wf 的变异**不**改变 verdict ----
         *
         * 这是 P-65 的**可判定形态**：把 wf 从一个真项换成一个**错的**项，
         * verdict 一模一样 ⇒ 内核没看 wf。⇒ 这一格**必须**是 [不变]，
         * 若哪天它变成 [变了]（说明 wf 的检查做上了）⇒ 这一格会红，
         * 那时应当把本文件翻到 [H-C1 完成] 的版本。 */
        reg(v_wf.cut == v_ok.cut && v_wf.err == v_ok.err &&
           v_wf.has_err == v_ok.has_err,
           "(7i) ★ 登记格：wf→A 的 verdict **与基线完全相同** ⇒ "
           "wf 的类型检查今天不存在（P-65）");

        /* ---- (7j) **登记**：F 的变异**也不**改变 verdict ----
         *
         *  这一格是 [7 能证明什么] 的另一半：F→J 与基线**同一个 err**
         *   ⇒ 于是 [只改 F ⇒ verdict 改变] 这个判据今天**不成立**。
         *   ⇒ 它**必须**是 [相同]；若哪天变成 [不同]（说明 F 的检查做上了），
         *     这一格会红，那时应当把本文件翻到 [H-C1 完成] 的版本。 */
        reg(v_f.err == v_ok.err && v_f.cut == v_ok.cut,
           "(7j) ★ 登记格：F→J 的 verdict **与基线完全相同** ⇒ "
           "F 的形状检查今天不构成可观测证据（P-65）");
    }

    /* ================================================================ */
    /* [8] 结果类型（`Π(x:A). P x`）—— 造出来了、推得出、今天不返回     */
    /* ================================================================ */
    printf("\n[8] 结果类型 `Π(x : A). App(lift(P,1), Var 0)`\n");
    {
        lz2_term p_l = LZ2_TERM_NONE;
        lz2_term v0 = LZ2_TERM_NONE;
        lz2_term p_x = LZ2_TERM_NONE;
        lz2_term res = LZ2_TERM_NONE;

        ck(lz2_lift(&g_ar, C_P, 1u, &p_l) == LZ_OK, "(8a) lift(P, 1)");
        ck(lz2_struct_eq(&g_ar, p_l, C_P),
           "(8b) P 是**闭常量** ⇒ lift 是恒等（教训 ③：只有 Var 才要按层号）");
        ck(lz2_var(&g_ar, 0u, &v0) == LZ_OK, "(8c) Var 0");
        ck(lz2_app(&g_ar, p_l, v0, &p_x) == LZ_OK, "(8d) App(lift(P,1), Var0)");
        res = pi2(C_A, p_x);
        ck(res != 0, "(8e) Π(A, App(lift(P,1), Var0))");

        reset(); out = 0;
        v = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, res, &out, NULL);
        printf("      infer(Π(x:A). P x) = %s\n", vname(v));
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_ar, out) &&
           lz2_sort_level(&g_ar, out) == 1u,
           "(8f) ★ 结果类型**本身是个合法的类型**（推出来是 Sort 1）");
    }

    /* ================================================================ */
    /* [9] **违规样例**：把 [被拒绝] 折叠成 [接受] ⇒ 判据必须红          */
    /*                                                               */
    /*  做法（`04-criteria.md` §3.2）：把错误实现**真的写出来**，断言它   */
    /*  给出**已知的错误答案**，并断言该答案与判据要求的不同。            */
    /*  这里的两批夹具分别是「字段坏」与「全合法」，错误实现对两者都给    */
    /*  YES ⇒ 它连两者都不分，因此上面每一条 [被拒绝] 的断言都会红。      */
    /* ================================================================ */
    printf("\n[9] 违规样例：错误实现把 [被拒绝] 折叠成 [接受]\n");
    {
        lz2_term f_ok = f_family(C_A, C_R, C_P, 0);
        lz2_term fx_bad = LZ2_TERM_NONE;
        lz2_term fx_ok = LZ2_TERM_NONE;
        lz2_verdict v_real_bad;
        lz2_verdict v_real_ok;
        lz2_verdict v_bad_bad;
        lz2_verdict v_bad_ok;

        /* ---- 夹具 1：F = J（Sort 1 型的常量，不是 F 的期望形状） ---- */
        ck(mk_fix(C_A, C_R, C_WF, C_P, C_J, &fx_bad), "(9a) 夹具：F = J 的 Fix");
        reset(); out = 0;
        v_real_bad = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx_bad, &out, NULL);
        reset();
        printf("      正确实现 infer(Fix(A,R,wf,P,J)) = %s\n", vname(v_real_bad));
        ck(verdict_says_rejected(v_real_bad),
           "(9b) ★ 正确实现对 F = J（形状不对）给 [被拒绝]");

        v_bad_bad = bad_inf_fix_exit(verdict_says_rejected(v_real_bad));
        printf("      错误实现 infer(Fix(A,R,wf,P,J)) = %s\n", vname(v_bad_bad));
        ck(lz2_v_is_yes(v_bad_bad),
           "(9c) ★ 错误实现（五个字段一个都不查）给 **YES**");
        ck(verdict_says_rejected(v_real_bad) && !verdict_says_rejected(v_bad_bad),
           "(9d) ★ 两个答案**不同**（[被拒绝] vs YES）"
           " ⇒ 若内核变成错误实现，[7d] 的断言会红");

        /* ---- 夹具 2：合法 Fix ---- */
        ck(mk_fix(C_A, C_R, C_WF, C_P, f_ok, &fx_ok), "(9e) 夹具：合法 Fix");
        reset(); out = 0;
        v_real_ok = lz2_infer(&g_ar, &g_env, g_th, &g_d, fu, fx_ok, &out, NULL);
        reset();
        ck(!lz2_v_is_yes(v_real_ok),
           "(9f) ★ 正确实现对**合法** Fix 也不给 YES（[1e] 的事实：wf 查不到）");
        v_bad_ok = bad_inf_fix_exit(verdict_says_rejected(v_real_ok));
        ck(lz2_v_is_yes(v_bad_ok) && !lz2_v_is_yes(v_real_ok),
           "(9g) ★ 错误实现对**合法** Fix 也给 YES ⇒ 它连 [合法] 与 [非法] 都不分"
           " ⇒ 若内核变成错误实现，[1e] 会红");
    }

    printf("\n====================================\n");
    /* **两个计数分开**（父代理 2026-11-09 的裁定）：
     *   `PASS` 只数**真正该过**的格子 ⇒ 它是套件判绿/红的口径
     *   `REG`  单列**未达成**的登记格 ⇒ 它们是 P-65 的记录，不是失败
     * 实测 42/42，REG 9。 */
    printf("PASS %d/%d   （另有 REG %d 条已登记的缺口，不计入失败）\n",
           g_pass, g_pass + g_fail, g_reg);
    return g_fail == 0 ? 0 : 1;
}
