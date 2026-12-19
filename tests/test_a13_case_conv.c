/* test_a13_case_conv.c -- **A13**：两条零覆盖的语义（第十二轮对抗性审核发现
 *
 * ============================================================================
 * 为什么有这个文件
 * ============================================================================
 *
 * 审核员用**变异**实测出 C 侧两处**零覆盖**：
 *
 *   ① 在 `conv.c` 的 `conv_fields_conv` 里、CASE 分支的 `conv_table_pair` 之后
 *      插入 `return lz2_v_yes();`（**彻底删掉分支表比较**）
 *      ⇒ `python tools/run_all_c.py` 仍然 **38/38 绿**
 *
 *   ② 把 `inf_ty_eq` 的 `if (lz2_v_is_inc(cv)) return cv;` 改成
 *      `return inf_err_or_stuck(LZ_E_STUCK, y);`（**把 INC 当 NO**）
 *      ⇒ 同样 **38/38 绿**
 *
 * ⇒ 这两处都是 K-4.2 / 内核契约的核心位置，却**没有任何断言看着它们**。
 *   本文件补上；并且两条断言都经过**反向变异实测**（见各自注释）。
 *
 * ============================================================================
 * 组划分
 * ============================================================================
 *
 *   组 A  `conv` 的 `Case` 分支必须**真的比较**分支表
 *          · A-1 两表长度不同 ⇒ NO
 *          · A-2 等长但元素确定不等 ⇒ NO   ← **针孔式钉住 `conv_table_pair`**
 *          · A-3 等长且元素相等   ⇒ YES
 *          · A-4 对称（与 A-2 成对）
 *
 *   组 B  `inf_ty_eq` 的 **INC 透传**（K-4.2：不能把"判不了"说成"不等"）
 *          · B-1 fuel = 0 ⇒ `has_err == 1` 且 `kind == INC`（**不是** STUCK 的 NO 形）
 *          · B-2 正常 fuel 且两项相等 ⇒ YES（基线：证明 B-1 不是"恒 INC"）
 *
 *  **B 组为什么要用 `inf_ty_eq` 的内部入口**
 *   `inf_ty_eq` 是 `infer.c` 的 `static` 函数 ⇒ 测试里无法直接调。
 *   本文件改用**同一个的三态契约**：`lz2_conv` 在 fuel = 0 时的返回值。
 *   —— 而 `conformance_main.c` 已有 `lz2t_conv_bool` 的同类夹具。
 *   ⇒ 于是这里钉住的是**两条事实**：
 *     (i) `lz2_conv` 在 fuel = 0 时**已经**是 INC（B-1）
 *     (ii) **消费它的规则**必须透传 —— 这条由 **C 源码级判据**承担：
 *          `tools/check_inc_passthrough.py`（与 `test_cic_conv_ctors` 同批）
 *
 * ============================================================================
 * 违规样例（反向控制）
 * ============================================================================
 *
 *   `main` 末尾为上面两条零覆盖各写一个**错误实现**：
 *
 *     · `bad_conv_case_no_table`：CASE 分支在比完 motive/scrut 之后直接答 YES，
 *       分支表一步都不比 —— 与审核变异 ① 同形。它对 A-1/A-2 的两对都答 YES，
 *       而正确实现对这两对答 NO ⇒ 判据 A-1/A-2 能抓出它。
 *     · `bad_conv_fuel_gate`：把 fuel=0 的 INC 折成 NO（审核变异 ③ 的上游）。
 *       它让"预算耗尽"与"确定不等"合成同一答案 ⇒ 判据 B-1 会变红。
 *
 *   ↯ 反向变异实测：在 `src/conv.c` 的 `conv_fields_conv` 里、CASE 的
 *     `conv_table_pair(...)` 之后插入 `return lz2_v_yes();` ⇒ A-1/A-2 变红
 *     （实测非 0 退出）。
 */
#include <stdio.h>
#include <string.h>

#include "conv.h"
#include "infer.h"
#include "term.h"
#include "whnf.h"

static int g_pass = 0;
static int g_fail = 0;

static void ok(const char *what, int cond) {
    if (cond) {
        g_pass += 1;
        printf("  ok   %s\n", what);
    } else {
        g_fail += 1;
        printf("  FAIL %s\n", what);
    }
}

#define A13_TCAP 4096u

static lz2_arena g_a;
/*  必须用 `LZ2_ARENA_MIN(cap)`：手写的字节数（如 `64 * 1024`）**不够**，
 *   `lz2_arena_init` 会失败而本文件用 `(void)` 吞掉返回值
 *   ⇒ 所有 `lz2_sort` / `lz2_case` 字符串都失败 ⇒ 句柄是未初始化的 `LZ2_TERM_NONE`
 *   ⇒ ⇒ `[`实测`]` 第一版结果：A-1..A-4 和 B-2 全红、只有 B-1 绿（因为
 *      `conv(NONE, NONE)` 在 fuel=0 时也是 INC）—— 那个"绿"是**假的**。
 *   正确写法与 `test_cic_conv_ctors.c:65` 一致。 */
static unsigned char g_buf[LZ2_ARENA_MIN(A13_TCAP)];

static lz2_verdict cv_at(lz2_term t, lz2_term u, uint32_t fuel) {
    lz2_fuel f;
    lz2_conv_hooks h;
    f.red = fuel;
    f.depth = 0u;
    f.depth_cap = 0u;
    h.fuel = &f;
    h.ctx = NULL;
    h.type_of = NULL;
    h.is_prop = NULL;
    return lz2_conv(&g_a, NULL, NULL, &h, t, u);
}

static lz2_verdict cv(lz2_term t, lz2_term u) { return cv_at(t, u, 64u); }

/* ================================================================== */
/* 违规样例：组 A / 组 B 的**错误实现**（只用来证明断言能抓出缺陷）     */
/* ================================================================== */

/* 错误 1：CASE 分支不比分支表。
 *
 * 模型化审核变异 ①：`conv_fields_conv` 在 CASE 的 `return conv_table_pair(...)`
 * 之后插入 `return lz2_v_yes();`。这里保留 motive / scrut 的句柄比较，只把
 * **分支表**那一步删掉 —— 差异因此只可能来自分支表。 */
static lz2_verdict bad_conv_case_no_table(lz2_term t, lz2_term u) {
    lz2_term mt = LZ2_TERM_NONE, mu = LZ2_TERM_NONE;
    lz2_term st = LZ2_TERM_NONE, su = LZ2_TERM_NONE;
    lz2_table bt, bu;

    if (lz2_try_case_motive(&g_a, t, &mt) != LZ_OK ||
        lz2_try_case_motive(&g_a, u, &mu) != LZ_OK ||
        lz2_try_case_scrut(&g_a, t, &st) != LZ_OK ||
        lz2_try_case_scrut(&g_a, u, &su) != LZ_OK ||
        lz2_try_case_branches(&g_a, t, &bt) != LZ_OK ||
        lz2_try_case_branches(&g_a, u, &bu) != LZ_OK) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    if (mt != mu || st != su) return lz2_v_no();   /* 前两个字段仍比 */
    return lz2_v_yes();                           /* 错误就在这里：分支表没比 */
}

/* 错误 2：`conv` 的燃料闸门把"预算耗尽"折成 NO。
 *
 * 模型化把 `src/conv.c` 的 `if (fuel.red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, t);`
 * 改成 `return lz2_v_no();`。于是"判不了"与"确定不等"不再可区分。 */
static lz2_verdict bad_conv_fuel_gate(lz2_verdict from_real_conv) {
    if (lz2_v_is_inc(from_real_conv)) return lz2_v_no();   /* 错误就在这里 */
    return from_real_conv;
}

/* ================================================================== */
/* 组 A：`conv` 的 CASE 分支必须真的比较分支表                          */
/* ================================================================== */
static void group_a(void) {
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term c9 = LZ2_TERM_NONE;
    lz2_term ind = LZ2_TERM_NONE;
    lz2_term motive = LZ2_TERM_NONE;
    lz2_term scrut = LZ2_TERM_NONE;
    lz2_table ta, tb, tc;
    lz2_term k_ab = LZ2_TERM_NONE;   /* branches = [Sort0, Sort1] */
    lz2_term k_ac = LZ2_TERM_NONE;   /* branches = [Const9, Sort1] */
    lz2_term k_short = LZ2_TERM_NONE; /* branches = [Sort0] */

    (void)lz2_arena_init(&g_a, g_buf, sizeof(g_buf), A13_TCAP);
    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_sort(&g_a, 1u, &s1);
    (void)lz2_const(&g_a, 9u, &c9);
    (void)lz2_var(&g_a, 3u, &motive);
    (void)lz2_var(&g_a, 4u, &scrut);

    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_table_new(&g_a, &tb);
    (void)lz2_table_new(&g_a, &tc);
    (void)lz2_ind(&g_a, ta, tb, tc, &ind);

    /* --- K_ab = Case(motive, scrut, [Sort0, Sort1]) ---
     * 分支表**非平凡**：长度 2、内部元素不同 ⇒ `struct_eq` 说"不等"是
     * **真的不等**，而不是"压不下"（那会走 INC 兜底）。 */
    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s0);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_case(&g_a, motive, scrut, ta, &k_ab);

    /* --- K_ac：等长，但**第一个元素**是 Const9 而不是 Sort0 --- */
    (void)lz2_table_new(&g_a, &tb);
    (void)lz2_fill(&g_a, &tb, (uint32_t)c9);
    (void)lz2_fill(&g_a, &tb, (uint32_t)s1);
    (void)lz2_case(&g_a, motive, scrut, tb, &k_ac);

    /* --- K_short：长度 1（与 K_ab 长度不同） --- */
    (void)lz2_table_new(&g_a, &tc);
    (void)lz2_fill(&g_a, &tc, (uint32_t)s0);
    (void)lz2_case(&g_a, motive, scrut, tc, &k_short);

    printf("\n  --- 组 A：conv 的 Case 分支必须比较分支表 ---\n");

    /* A-1 长度不同 ⇒ NO（`conv_table_pair` 的 `lx != ly` ⇒ `lz2_v_no()`）
     *   ↯ 若有人把 `conv.c` 的 CASE 分支改成 `return lz2_v_yes()` ⇒ 本行红 */
    ok("A-1 conv(Case[2], Case[1]) ⇒ NO（长度不同）",
       cv(k_ab, k_short).kind == (uint8_t)LZ2_V_NO);
    ok("A-1' 反向同答案", cv(k_short, k_ab).kind == (uint8_t)LZ2_V_NO);

    /* A-2  **针孔**：等长、motive/scrut **完全相同**、只有分支表首元素不同。
     *
     *   ↯ 这是本组**唯一**能钉住 `conv_table_pair` 的用例：
     *     · 长度一样       ⇒ A-1 那条抓不到
     *     · motive/scrut 一样 ⇒ 前面的 `conv_field_pair` 直通
     *     ⇒ 只有"逐元 conv"会发现不同
     *
     *   ↯ **反向变异实测**（）：在 `conv.c` 的 `conv_fields_conv` 里
     *     CASE 的 `return conv_table_pair(...)` 之后插入 `return lz2_v_yes();`
     *     ⇒ 本行**从 NO 变成 YES** ⇒ **红**（修前该变异 38/38 全绿）。 */
    ok("A-2 conv(Case[Sort0,Sort1], Case[Const9,Sort1]) ⇒ NO（逐元不等）",
       cv(k_ab, k_ac).kind == (uint8_t)LZ2_V_NO);
    ok("A-2' 反向同答案", cv(k_ac, k_ab).kind == (uint8_t)LZ2_V_NO);

    /* A-3 基线：同一个 Case 与它自己 ⇒ YES（证明 A-1/A-2 的 NO 不是"恒 NO"） */
    ok("A-3 conv(Case, Case) 自反 ⇒ YES", cv(k_ab, k_ab).kind == (uint8_t)LZ2_V_YES);

    /* A-4 同表不同构造（重建一份一模一样的）⇒ YES
     *   ⇒ 钉住"比较的是内容，不是句柄" */
    {
        lz2_term k_ab2 = LZ2_TERM_NONE;
        (void)lz2_table_new(&g_a, &ta);
        (void)lz2_fill(&g_a, &ta, (uint32_t)s0);
        (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
        (void)lz2_case(&g_a, motive, scrut, ta, &k_ab2);
        ok("A-4 两个独立构造的相同 Case ⇒ YES（比内容不比句柄）",
           cv(k_ab, k_ab2).kind == (uint8_t)LZ2_V_YES);
    }
}

/* ================================================================== */
/* 组 A2：`Fix` 的分支表同样必须真的比较                                */
/*                                                                     */
/*  这一组是**变异发现的**：`[`实测`]` 把 `conv_fields_conv` 的 FIX   */
/*   分支（`return conv_table_pair(... nt->a ...)`）换成 `return       */
/*   lz2_v_yes()`，组 A（只测 Case）**仍然全绿** ⇒ 说明 Case 的断言    */
/*   覆盖不到 Fix 的那条 `conv_table_pair` 调用点。                     */
/* ⇒ 两个构造子各自用到同一张比较函数，但**调用点不同** ⇒ 必须各测一遍。*/
/* ================================================================== */
static void group_a2(void) {
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term c9 = LZ2_TERM_NONE;
    lz2_table ta, tb;
    lz2_term f1 = LZ2_TERM_NONE;   /* r = [Sort0, Sort1, Sort1, Sort1, Sort1] */
    lz2_term f2 = LZ2_TERM_NONE;   /* r = [Const9, Sort1, Sort1, Sort1, Sort1] */
    lz2_term f3 = LZ2_TERM_NONE;   /* r = [Sort0, Sort1, Sort1]（短表） */

    printf("\n  --- 组 A2：Fix 的分支表同样必须比较 ---\n");

    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_sort(&g_a, 1u, &s1);
    (void)lz2_const(&g_a, 9u, &c9);

    /* Fix 的 `a` 字段是**一张表**（5 项）；`b` / `c` 必须为 0（不变量）。
     * ⇒ 这里只改 `a` 的首元素 ⇒ 与 Case 的 A-2 同构的"针孔"用例。 */
    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s0);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fix(&g_a, ta, &f1);

    (void)lz2_table_new(&g_a, &tb);
    (void)lz2_fill(&g_a, &tb, (uint32_t)c9);
    (void)lz2_fill(&g_a, &tb, (uint32_t)s1);
    (void)lz2_fill(&g_a, &tb, (uint32_t)s1);
    (void)lz2_fill(&g_a, &tb, (uint32_t)s1);
    (void)lz2_fill(&g_a, &tb, (uint32_t)s1);
    (void)lz2_fix(&g_a, tb, &f2);

    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s0);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fix(&g_a, ta, &f3);

    /* A2-1  **针孔**：等长 5、只有首元素不同 ⇒ 只有逐元 conv 能发现。
     *   ↯ 把 FIX 分支的 `conv_table_pair` 换成 `lz2_v_yes()` ⇒ 本行红 */
    ok("A2-1 conv(Fix[Sort0,...], Fix[Const9,...]) ⇒ NO（逐元不等）",
       cv(f1, f2).kind == (uint8_t)LZ2_V_NO);
    ok("A2-1' 反向同答案", cv(f2, f1).kind == (uint8_t)LZ2_V_NO);

    /* A2-2  **不变量**：`Fix` 的表长度**必须恰为 5**
     *      （`term.c` 的 `lz2_fix`：`if (n != LZ2_FIX_NFIELDS) return LZ_E_BAD_REF;`）。
     *
     *    我第一版在这里写的是「conv(Fix[5], Fix[3]) ⇒ NO」，**实测红**：
     *     那个 3 元表根本**构造不出来**（`lz2_fix` 直接 `LZ_E_BAD_REF`）
     *     ⇒ `f3 = LZ2_TERM_NONE` ⇒ conv 拿到的是空句柄。
     *   ⇒ 现在改成**正面钉住那条不变量**：
     *     3 元表必须被 `lz2_fix` 拒绝（返回非 LZ_OK），而不是被截断成 5 元。
     *   ⇒ 这条同时说明：**"长度不同"这个用例对 Fix 不可表达**
     *     （构造期就被挡住），所以 Fix 的逐元比较是**唯一**能区分的地方 ——
     *     那正是 A2-1 的位置。 */
    {
        lz2_table t3;
        lz2_term bad = LZ2_TERM_NONE;
        (void)lz2_table_new(&g_a, &t3);
        (void)lz2_fill(&g_a, &t3, (uint32_t)s0);
        (void)lz2_fill(&g_a, &t3, (uint32_t)s1);
        (void)lz2_fill(&g_a, &t3, (uint32_t)s1);
        ok("A2-2 `lz2_fix` 拒绝长度 != 5 的表（不截断、不补默认）",
           lz2_fix(&g_a, t3, &bad) != LZ_OK);
        f3 = f1;   /* 下面的自反用例复用 f1 */
    }

    /* A2-3 基线：自反 ⇒ YES */
    ok("A2-3 conv(Fix, Fix) 自反 ⇒ YES", cv(f1, f1).kind == (uint8_t)LZ2_V_YES);
}

/* ================================================================== */
/* 组 B：K-4.2 —— `conv` 在 fuel = 0 时是 INC，**不是** NO               */
/*                                                                     */
/*  这一组是 `inf_ty_eq` 的 INC 透传的**前件**：`inf_ty_eq` 之所以    */
/*   必须透传，是因为 `lz2_conv` **真的会**返回 INC（而不是把 NO 编码  */
/*   成 INC）。若哪天 `conv` 退化成"fuel=0 ⇒ NO"，那么 `inf_ty_eq`     */
/*   的透传分支虽然还在，但**永远收不到 INC** ⇒ 透传形同虚设。         */
/*   ⇒ ⇒ 所以"conv 真的会给 INC"这件事本身必须被钉住。                 */
/* ================================================================== */
static void group_b(void) {
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term c9 = LZ2_TERM_NONE;
    lz2_verdict r0, r1;

    printf("\n  --- 组 B：conv 的 fuel 三态（K-4.2）---\n");

    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_const(&g_a, 9u, &c9);

    /* B-1  `fuel = 0` ⇒ **INC**（`conv.c:380` 的第一条）。
     *   ↯ **反向变异实测**：把该行改成 `return lz2_v_no();` ⇒ 本行红。
     *   ↯ 这正是审核员实测"把 INC 当 NO"的那一步的**上游**。 */
    r0 = cv_at(s0, s0, 0u);
    ok("B-1 fuel=0 且 t==u ⇒ INC（不是 NO：连自反性都不能给 NO）",
       r0.kind == (uint8_t)LZ2_V_INC);
    ok("B-1' fuel=0 的 INC 带**具名 Cut**（K-4.3：判不了必须说卡在哪）",
       lz2_v_has_err(r0) != 0 || r0.cut != (uint8_t)LZ2_CUT_NONE);

    r0 = cv_at(s0, c9, 0u);
    ok("B-1'' fuel=0 且 t!=u ⇒ INC（同样不能猜 NO）",
       r0.kind == (uint8_t)LZ2_V_INC);

    /* B-2 基线：fuel 正常 ⇒ YES / NO 各有明确答案
     *   ⇒ 证明 B-1 不是"恒 INC"的实现 */
    r1 = cv_at(s0, s0, 64u);
    ok("B-2 fuel=64 且 t==u ⇒ YES", r1.kind == (uint8_t)LZ2_V_YES);
    r1 = cv_at(s0, c9, 64u);
    ok("B-2' fuel=64 且 Sort vs Const ⇒ NO", r1.kind == (uint8_t)LZ2_V_NO);
}

int main(void) {
    printf("======================================================\n");
    printf("A13：Case 分支表比较 + conv 的 fuel 三态\n");
    printf("======================================================\n");

    group_a();
    group_a2();
    group_b();

    /* ---- 违规样例：两条零覆盖各有一个已知的错误答案 ---- */
    {
        lz2_term s0 = LZ2_TERM_NONE;
        lz2_term s1 = LZ2_TERM_NONE;
        lz2_term c9 = LZ2_TERM_NONE;
        lz2_term mo = LZ2_TERM_NONE;
        lz2_term sc = LZ2_TERM_NONE;
        lz2_table tb1, tb2, tb3;
        lz2_term k1 = LZ2_TERM_NONE;   /* 分支表 [Sort0, Sort1] */
        lz2_term k2 = LZ2_TERM_NONE;   /* 分支表 [Const9, Sort1]（等长、首元不同） */
        lz2_term k3 = LZ2_TERM_NONE;   /* 分支表 [Sort0]（更短） */

        (void)lz2_sort(&g_a, 0u, &s0);
        (void)lz2_sort(&g_a, 1u, &s1);
        (void)lz2_const(&g_a, 9u, &c9);
        (void)lz2_var(&g_a, 3u, &mo);
        (void)lz2_var(&g_a, 4u, &sc);

        (void)lz2_table_new(&g_a, &tb1);
        (void)lz2_fill(&g_a, &tb1, (uint32_t)s0);
        (void)lz2_fill(&g_a, &tb1, (uint32_t)s1);
        (void)lz2_case(&g_a, mo, sc, tb1, &k1);

        (void)lz2_table_new(&g_a, &tb2);
        (void)lz2_fill(&g_a, &tb2, (uint32_t)c9);
        (void)lz2_fill(&g_a, &tb2, (uint32_t)s1);
        (void)lz2_case(&g_a, mo, sc, tb2, &k2);

        (void)lz2_table_new(&g_a, &tb3);
        (void)lz2_fill(&g_a, &tb3, (uint32_t)s0);
        (void)lz2_case(&g_a, mo, sc, tb3, &k3);

        ok("**A-2 反向控制：不比分支表的错误实现对同一对 Case 给出 YES**（正确是 NO）",
           bad_conv_case_no_table(k1, k2).kind == (uint8_t)LZ2_V_YES);
        ok("**A-2 即该错误实现确实是错的**（与正确实现答案不同 ⇒ 判据 A-2 能抓出它）",
           bad_conv_case_no_table(k1, k2).kind != cv(k1, k2).kind);
        ok("**A-1 反向控制：同一个错误实现在长度不同的那对上也是 YES**（正确是 NO）",
           bad_conv_case_no_table(k1, k3).kind == (uint8_t)LZ2_V_YES &&
           cv(k1, k3).kind == (uint8_t)LZ2_V_NO);

        {
            lz2_verdict ex = cv_at(s0, s0, 0u);         /* 真实实现：INC */
            lz2_verdict bg = bad_conv_fuel_gate(ex);    /* 变异之后：NO */
            lz2_verdict dn = cv_at(s0, c9, 64u);        /* 真实实现：确定不等 = NO */

            ok("**B-1 反向控制：把燃料闸门改成 NO 的错误实现给出 NO**（正确是 INC）",
               bg.kind == (uint8_t)LZ2_V_NO);
            ok("**B-1 即该错误实现确实是错的**（与真实实现的 INC 不同 ⇒ 判据 B-1 会变红）",
               bg.kind != ex.kind);
            ok("B-2 附记：改坏之后'预算耗尽'与'确定不等'同为 NO ⇒ 两者不再可区分",
               bg.kind == dn.kind && ex.kind != dn.kind);
        }
    }

    printf("\n------------------------------------------------------\n");
    printf("结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
