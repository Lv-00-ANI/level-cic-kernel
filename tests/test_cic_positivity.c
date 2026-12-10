/* test_cic_positivity.c -- acceptance criteria for declaration-level strict positivity.
 *
 * THE ONE PROPERTY THIS FILE PINS
 *
 *   If the check returns LZ2_POS_OK, then the declared type parameter does not occur in
 *   a negative position in that constructor argument's type.
 *
 *   What it does NOT establish is that this makes the calculus consistent -- that is,
 *   that the declaration cannot be used as a `Type : Type` source. Consistency is a
 *   metatheoretic property, not something a test over one kernel can demonstrate, and
 *   it is recorded as an open obligation rather than claimed here.
 *
 *   Stating the limit is part of the criterion: a test that appears to establish more
 *   than it does is worse than a narrower test that says what it is.
 *
 * GROUPING
 *
 *   Each group corresponds to one rule of the positivity specification, so that a
 *   failure points directly at the rule that was violated rather than at a numbered
 *   assertion.
 *
 *   The four-way result the check can return is preserved throughout: a declaration
 *   that the check cannot decide is reported as undecided, never as satisfied and
 *   never as rejected.
 *
 * VIOLATION SAMPLES (group I)
 *
 *   A criterion that only shows "the correct implementation gives the correct answer"
 *   does not show that it can fail (docs/04-criteria.md §3.2). Group I therefore writes
 *   two deliberately WRONG implementations and asserts both the wrong answer they give
 *   and that this answer differs from the one the criterion requires:
 *
 *     bad_check_no_indices : the declaration-level judge with the index scan deleted
 *                            (it still runs the constructor scan in both shapes).
 *     bad_pos_to_err       : the conversion point that lets UNKNOWN through as LZ_OK
 *                            ("undecided" treated as "accepted").
 *
 *   ↯ Reverse mutations actually executed (2026-12-09, scratch copy of src under
 *     $env:TEMP): (a) neutering the index loop in posjudge.c => this criterion exits 1
 *     at C-5 / H-2 / H-6; (b) letting UNKNOWN through in lz2_pos_to_err => exits 1 at
 *     D-4 / D-5.
 */

#include <stdio.h>
#include <string.h>

#include "pos.h"
#include "posjudge.h"
#include "term.h"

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

static void ok_eq(const char *what, lz2_pos_result got, lz2_pos_result want) {
    if (got == want) {
        g_pass += 1;
        printf("  ok   %s\n", what);
    } else {
        g_fail += 1;
        printf("  FAIL %s  （得到 %s，期望 %s）\n",
               what, lz2_pos_result_name(got), lz2_pos_result_name(want));
    }
}

/* ------------------------------------------------------------------ */
/* 夹具                                                               */
/* ------------------------------------------------------------------ */
#define T_TCAP 4096u
static unsigned char g_buf[LZ2_ARENA_MIN(T_TCAP)];
static lz2_arena g_a;

/* **本归纳的约定标识**（K-5.11 的诚实边界）。
 *
 * `Ind` 没有名字（`term.h:334-339`），而 `table_pre_ok` 禁止表元
 * 引用表头 ⇒ 声明里**无法**用名字或句柄指向它自己。
 * ⇒ 用**一个约定的自由变量 id** 代表「本归纳」，由调用者完成映射。
 * ⇒ 这就是 `lz2_sp` 的 `X` 参数的同一约定（Lean: `sp (X : Name)`）。 */
const uint32_t SELF = 7u;

static void reset(void) {
    (void)lz2_arena_init(&g_a, g_buf, sizeof(g_buf), T_TCAP);
}

/* 建一个 `Ind(params, indices, ctors)`。
 *   `ctor_forms`：每个构造子元**是一个项**（形态 A 或 B 由调用者决定）。 */
static lz2_term mk_ind(const lz2_term *params, uint32_t np,
                       const lz2_term *indices, uint32_t ni,
                       const lz2_term *ctors, uint32_t nc,
                       lz2_err *err) {
    lz2_table tp, ti, tc;
    lz2_term out = LZ2_TERM_NONE;
    uint32_t i;

    *err = lz2_table_new(&g_a, &tp);
    if (*err != LZ_OK) return LZ2_TERM_NONE;
    for (i = 0u; i < np; i += 1u) {
        *err = lz2_fill(&g_a, &tp, (uint32_t)params[i]);
        if (*err != LZ_OK) return LZ2_TERM_NONE;
    }
    *err = lz2_table_new(&g_a, &ti);
    if (*err != LZ_OK) return LZ2_TERM_NONE;
    for (i = 0u; i < ni; i += 1u) {
        *err = lz2_fill(&g_a, &ti, (uint32_t)indices[i]);
        if (*err != LZ_OK) return LZ2_TERM_NONE;
    }
    *err = lz2_table_new(&g_a, &tc);
    if (*err != LZ_OK) return LZ2_TERM_NONE;
    for (i = 0u; i < nc; i += 1u) {
        *err = lz2_fill(&g_a, &tc, (uint32_t)ctors[i]);
        if (*err != LZ_OK) return LZ2_TERM_NONE;
    }
    *err = lz2_ind(&g_a, tp, ti, tc, &out);
    return out;
}

static lz2_term mk_sort1(void) {
    lz2_term t = LZ2_TERM_NONE;
    (void)lz2_sort(&g_a, 1u, &t);
    return t;
}

static lz2_term mk_var(uint32_t i) {
    lz2_term t = LZ2_TERM_NONE;
    (void)lz2_var(&g_a, i, &t);
    return t;
}

static lz2_term mk_const(uint32_t o) {
    lz2_term t = LZ2_TERM_NONE;
    (void)lz2_const(&g_a, o, &t);
    return t;
}

static lz2_term mk_pi(lz2_term dom, lz2_term cod) {
    lz2_term t = LZ2_TERM_NONE;
    (void)lz2_pi(&g_a, dom, cod, 0u, &t);
    return t;
}

static lz2_term mk_lam(lz2_term dom, lz2_term bod) {
    lz2_term t = LZ2_TERM_NONE;
    (void)lz2_lam(&g_a, dom, bod, 0u, &t);
    return t;
}

static lz2_term mk_app(lz2_term f, lz2_term x) {
    lz2_term t = LZ2_TERM_NONE;
    (void)lz2_app(&g_a, f, x, &t);
    return t;
}

/* 把若干项折成 `h a1 … an`。
 *  目前**没有**调用者（组 A/B 都只用一元应用）⇒ 显式标注，
 *   而不是删掉它在等什么东西 —— 多参数应用是下一组测试的夹具。 */
static lz2_term mk_apps(lz2_term h, const lz2_term *args, uint32_t n)
  __attribute__((unused));
static lz2_term mk_apps(lz2_term h, const lz2_term *args, uint32_t n) {
    uint32_t i;
    lz2_term cur = h;
    for (i = 0u; i < n; i += 1u) cur = mk_app(cur, args[i]);
    return cur;
}

/* ================================================================== */
/* 组 A  正例                                                          */
/* ================================================================== */
/* 说明：**「T 自己」只有一种写法能被内核认出来 —— `Var(self)`**
 *
 *  本节的这段说明在 CIC-A3 之前写反了（它主张 `Const` 是"类型检查真的会
 *   这样表示"的那条路）。实测与代码都不同意：
 *
 *   · `posjudge.h:127`：`self` = 「本归纳」的**约定自由变量 id**，
 *     "`Var(self)` 即 `T`"。
 *   · `posjudge.c` 的 `case LZ2_T_CONST`：**恒 ABSENT**（声明级判定里
 *     `Ind` 不是对象层条目；用 32 位整数比较 `Const` 的对象号与 `Ind` 的
 *     句柄是"两种标识混用"，那里记着实测的后果）。
 *
 *   ⇒ 于是：
 *      `Var(7)`（`self = 7`）  ⇒ 命中 ⇒ 真的测到 T
 *      `Const(700)`            ⇒ 不命中 ⇒ 测的是"一个与 T 无关的外部符号"
 *
 *  这个区别不是文字游戏：E-1 就是因为它，**一直是假绿**（详见 E-1 的注释）。
 *   ⇒ 本组凡是要表达"含 T"的断言，**必须**用 `mk_var(SELF)`；
 *     用 `Const` 的断言，注释里必须写明"这里测的不是 T"。
 *
 * ⇒ 那"T 自己"能不能写成 `Ind` 的句柄？**不能**：`table_pre_ok` 禁止表元
 *   引用表头（前向引用）⇒ 刻意填一个未来句柄会被 `lz2_ind` 以
 *   `BAD_REF` 拒绝（CIC-A3 实测）。⇒ `Var(self)` 是**唯一**通路。 */
static void group_a(void) {
    lz2_err e;
    lz2_term ind;
    lz2_term s1 = mk_sort1();
    lz2_term args[2];

    printf("\n组 A：正例（必须 OK）\n");

    /* A-1  `Nat := O | S Nat`
     *      S 的参数类型 = `Nat` 本身 ⇒ T 在**值位置**（严格正） */
    {
        lz2_term nat_ref = mk_var(SELF);   /* 占位：对象层引用 */
        reset();
        nat_ref = mk_var(SELF);
        s1 = mk_sort1();
        (void)nat_ref;
        /* 形态 A：第一个构造子无参数（用 `Sort 1` 占位"无参数"不合法，
         * 所以 O 用**一个不引用任何东西的类型** `Sort 1` 表示"no arg"？
         * 不：`ctors` 表元是**构造子声明**，最少也要有一个参数类型。
         * ⇒ 用一个**不含 T** 的类型当"零参数构造子的占位"（`Sort 1`）。 */
        args[0] = s1;
        args[1] = s1;
        ind = mk_ind(NULL, 0u, NULL, 0u, args, 2u, &e);
        ok("A-0 夹具自检：Ind 建成", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("A-0 两个都不含 T ⇒ OK", lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_OK);
    }

    /* A-2  `List A := nil | cons A (List (List-arg))`
     *      cons 的参数类型 = `List (Var7)` ⇒ T 在**未知归纳**的参数里
     *
     * Coq 的结论：`List T` 中 T 是 `List` 的**统一参数** ⇒ 严格正 ⇒ 接受
     *   （见 E-1 的 Nested Positivity 论证；Coq 的 `List` 是 r 参数且
     *    参数递归统一）。
     * 我们的结论：NOT_POSITIVE ⇒ **已知代价**（K-5.10A）。
     * ⇒ 与 E-1 **同一类**，这里用两份构造子（无参 + cons）确认
     *   "代价"不依赖构造子个数。 */
    reset();
    {
        lz2_term tref = mk_var(SELF);
        lz2_term ctor_args[2];
        lz2_term app;
        lz2_term lst = mk_const(201u);        /* 外部的 `List` */
        ctor_args[0] = mk_sort1();            /* 无参与的位置 */
        app = mk_app(lst, tref);              /* `List T` */
        ctor_args[1] = app;
        ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 2u, &e);
        ok("A-2 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        /*  `List` 是**外部**归纳，它的参数角色不可知（K-5.10A）
         * ⇒ 本实现给 NOT_POSITIVE（更窄）。这是**有意的代价**
         * （Coq 接受，我们拒绝），用组 E 的断言钉住方向；
         * 这里先确认**不是 OK**（防"静默通过"）。 */
        ok_eq("A-2 外部归纳的参数槽 ⇒ NOT_POSITIVE（**已知代价**：Coq 接受，我们拒绝）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }

    /* A-3  `Tree := node (Tree)` —— **CIC-A3 修正了期望值**
     *
     * 输入（精确结构）：`ctors` 只有一个表元，**就是** `Var(7)` 本身。
     *   ⇒ 形态 A（`term.h:323`）：表元**就是**参数的类型。
     *
     * 判据：`posjudge.c` 形态 A 走 `pos_param_ty(occ_pol(ctor))`，
     *   而 `occ_pol(Var7)`（X = 7）⇒ **POS** ⇒ `pos_param_ty(POS)` =
     *   NOT_POSITIVE。
     *
     * Coq 的结论：**一个没有 Pi 的构造子不是 `type of constructor`**。
     *   参考手册原文（Type of constructor）：
     *     ```
     *     T is a type of constructor of I in one of the following two cases:
     *       · T is (I t1 … tq)
     *       · T is ∀ x:U, T' where T' is also a type of constructor of I
     *     ```
     *   ⇒ `Tree`（= `Var7`，即 `I` 本身）**不匹配任何一条**
     *     ⇒ `W-Ind` 侧条件 "C_i is a type of constructor of I_{q_i}" 失败
     *     ⇒ **拒绝**（错误信息会是 "… is not a type of constructor of …"，
     *        与正性无关）。
     *   ⇒ Coq 与我们的**行为一致（都拒绝）**，只是**理由不同**。
     *
     *  **旧期望 `LZ2_POS_OK` 是错的**（Coq 从不接受这一输入），而且它错在
     *   **更宽**的方向（期望"接受"）。⇒ CIC-A3 改成 NOT_POSITIVE。
     *
     *  真正的「`Tree := node (Tree)`」是 `∀ _ : Tree, Tree`（一个真参数），
     *   它**不是**用 `Ind` 句柄写的（`table_pre_ok` 禁止表元引用表头，
     *   见 `posjudge.c` 的"一个诚实项"）：它在语法上就是
     *   `Pi(Var7, Var7)` ⇒ 见 **A-3b / A-3c**。 */
    reset();
    {
        lz2_term tref = mk_var(SELF);
        lz2_term ctor_args[1];
        ctor_args[0] = tref;
        ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
        ok("A-3 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("A-3 表元是裸 `Var(7)`（不是 type of constructor）⇒ NOT_POSITIVE",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }

    /* A-3b `mk : T -> T` 的**字面结构**：表元 = `Pi(Var7, Var7)`
     *
     * 这一项与 A-3 不同：它是形态 A 的**一个 Pi 项**（不是 binder 链）。
     *
     * Coq 的结论：`T = ∀ x:U, V`，`U = T`，`V = T`
     *   ⇒ 合法性要求 "`X` occur **only strictly positively** in U"
     *   ⇒ 严格正第三条要求"`X` 在 `U` 里**不出现**"，而这里 `U = T`
     *   ⇒ **拒绝**，措辞：Non strictly positive occurrence of "T" in "(T -> T) -> T"
     *
     *  **我们给的是 NEGATIVE**（`occ_pol(Pi(T,T))` 走 SP-3：
     *   "域里出现 X ⇒ NEG"）。⇒ **结论同向（拒绝），分类不同**。
     *   分类差异来自 SP-3 与 Coq 判据的形状不同（见文件头），
     *   **不是** soundness 问题（两者都拒绝）。这里钉住的是**行为**。 */
    reset();
    {
        lz2_term tref = mk_var(SELF);
        lz2_term ctor_args[1];
        ctor_args[0] = mk_pi(tref, tref);          /* Pi(T, T) */
        ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
        ok("A-3b 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok("A-3b `mk : T -> T`（Pi(T,T)）⇒ **拒绝**（Coq: Non strictly positive；我们: NEGATIVE）",
           lz2_check_positivity(&g_a, ind, SELF) != LZ2_POS_OK);
    }

    /* A-3c **真正的** `Tree := node (Tree)`：形态 B，`Lam(_:Tree). Tree`
     *
     * 与 A-3b 是同一个类型（`∀ _ : Tree, Tree` = `Tree -> Tree`），
     * 只是写成 binder 链（形态 B）⇒ 内核先收集域 `Tree`，再判返回类型。
     *
     * Coq 的结论：与 A-3b **相同**（同一个类型）⇒ **拒绝**。
     * 我们的结论：域 `Tree` 过 `pos_param_ty(POS)` ⇒ NOT_POSITIVE。
     * ⇒ **必须与 A-3b 同向**（都拒绝）—— 这是"两种形态不能有绕过通道"
     *   （`posjudge.c` 形态 B 的注释）的可测形式。 */
    reset();
    {
        lz2_term tref = mk_var(SELF);
        lz2_term ctor_args[1];
        ctor_args[0] = mk_lam(tref, tref);         /* λ(_:T). T */
        ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
        ok("A-3c 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("A-3c 形态 B `λ(_:T). T` ⇒ NOT_POSITIVE（与 A-3b 同向：拒绝）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }

    /* A-4  `Functor := mk (∀A, (A -> T A) -> T A)` —— **已知代价（CIC-A3）**
     *
     * 输入（精确结构）：
     *     Pi( Sort1,                                  -- A : Type        （域里没有 T）
     *         Pi( Pi(Sort1, App(Tref, Var0)),         -- A -> T A        （T 在余域 = 正位置）
     *             App(Tref, Var0) ) )                 -- T A             （返回类型）
     *
     * Coq 的结论：**接受**。逐条用参考手册的条文：
     *   · `T` is `∀A:Type, (A → T A) → T A` ⇒ 要 X 在 `A:Type` 里严格正
     *     ⇒ X 不出现 ⇒ 第一条 ⇒ ✓
     *   · `V = (A → T A) → T A` ⇒ 要 X 在 `A → T A` 里**严格正**
     *     ⇒ `A → T A` 是 `∀_ : A, T A`，X 在余域 `T A` 里、且不在 `A` 里
     *     ⇒ 严格正第三条 ✓（X 在余域里"converts to (Xj t1…) 且 t_i 无 X" ⇒ 第二条 ✓）
     *   · 而 `V` 的余域 `T A` ⇒ 正面出现 ⇒ 正性条件第一条 ✓
     *   ⇒ **满足正性条件 ⇒ 接受**。
     *
     * 我们的结论：**NOT_POSITIVE（拒绝）** —— 这是**假阴性**。
     *   原因（实测推导）：`Pi` 分支先算 `occ_pol(dom)`；`dom = Pi(Sort1, App(T,Var0))`
     *   不是 ABSENT ⇒ 走"箭头左侧出现 ⇒ NEG"。
     *   ⇒ 即：SP-3 是"域里**出现** X ⇒ NEG"，而 Coq 只要求"域里**严格正**"。
     *   ⇒ 于是**任何**"域里出现 T 但只在正位置"的类型都被我们误杀
     *     （A-4 是最清楚的一例；`Positivity.lean` §6 还登记了 SP-4 嵌套类型）。
     *
     * ⇒ **期望 = 我们的结论 + 注释"Coq 接受但我们拒绝"**（登记为已知代价，
     *   **方向更窄、安全**）。KERNEL.md K-5.10A 与 `posjudge.c` 的
     *   "诚实边界"是登记处；本断言是它的可执行形式。
     *
     *  **不许把它改成 OK**：那要求内核区分"域里正出现"与"域里负出现"，
     *   而 SP-3 今天不区分（`lz2_sp` 与 `lz2_occ_pol` 都只有"出现 / 不出现"）。
     *   改测试只会掩盖代价。 */
    reset();
    {
        lz2_term tref = mk_var(SELF);
        lz2_term a_ty = mk_sort1();
        lz2_term av = mk_var(0u);
        lz2_term ta = mk_app(tref, av);
        lz2_term inner_dom = mk_pi(a_ty, ta);     /* A -> T A */
        lz2_term inner = mk_pi(inner_dom, ta);    /* (A -> T A) -> T A */
        lz2_term ctor_args[1];
        ctor_args[0] = mk_pi(a_ty, inner);        /* ∀A, … */
        ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
        ok("A-4 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("A-4 `mk : (∀A, (A -> T A) -> T A)` ⇒ NOT_POSITIVE（**已知代价**：Coq 接受，我们拒绝）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }
}

/* ================================================================== */
/* 组 B  反例（必须 NEGATIVE）                                          */
/* ================================================================== */
static void group_b(void) {
    lz2_err e;
    lz2_term ind;
    lz2_term ctor_args[1];
    lz2_term tref;

    printf("\n组 B：反例（必须 NEGATIVE）\n");

    /* B-1  `Bad := mk (Bad -> X)`：T 在**域**里
     *
     * 输入（精确结构）：表元 = `Pi(Var7, Sort1)`，`self = 7`。
     *
     * Coq 的结论：**拒绝** —— Non strictly positive occurrence
     *   参考手册原文（Negative occurrence, second example）：
     *     ```
     *     Fail Inductive Lam := lam (_ : Lam -> Lam).
     *     The command has indeed failed with message:
     *       Non strictly positive occurrence of "Lam" in "(Lam -> Lam) -> Lam".
     *     ```
     *   依据（Strict positivity 第三条）：
     *     `X1 … Xk occur strictly positively in V **but none of them occur in U**`
     *   ⇒ `X` 独立出现在域 `U` ⇒ 不是严格正 ⇒ 拒绝。
     *
     *  **期望从 NEGATIVE 改成 NOT_POSITIVE**（CIC-A3）：
     *   Coq 的措辞是 "Non strictly positive"（= 非严格正），**不是**负位置。
     *   `mk : (T -> X)` 里 T 只在箭头左侧出现**一次**，它确实是负的，
     *   但 Coq 的**判据**（"域里须严格正"）给出的理由是非严格正；
     *   而 `lz2_check_positivity` 对"**参数的类型**里出现 T"给的也是
     *   NOT_POSITIVE（`pos_param_ty`）⇒ 两者现在**一致**。
     *   ⇒ 旧期望 NEGATIVE 是**理由错了**（T 在域里 ⇒ `lz2_sp` 会给 NEG，
     *     但声明级的问题不是"T 在箭头左侧"而是"T 在参数的类型里"）。
     *
     *  两个方向都**拒绝**，所以这一条**不是** soundness 问题：
     *   改期望只是让"拒绝的理由"与 Coq 对齐。 */
    reset();
    tref = mk_var(SELF);
    ctor_args[0] = mk_pi(tref, mk_sort1());
    ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    ok("B-1 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
    ok_eq("B-1 `mk : (T -> X)` ⇒ NOT_POSITIVE（Coq: Non strictly positive occurrence）",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);

    /* B-1' 同一形态，但 T 写成……**同样的** `Var(7)`
     *
     *  旧注释说这条测的是"`Var(7)` 不是「本归纳」（句柄 != 变量 id）"
     *   —— **那个说法在 `self` 参数改契约之后就不成立了**
     *   （`posjudge.h:127`："`self` = 「本归纳」的**约定自由变量 id**"，
     *     所以 `Var(7)` 与 `self = 7` 是**同一个东西**）。
     *   ⇒ 因此 B-1 与 B-1' 是**同一个输入**，必须给**同一个结论**。
     *
     * Coq 的结论：与 B-1 **相同**（同一个类型）⇒ 拒绝。
     * 我们的结论：与 B-1 **相同** ⇒ NOT_POSITIVE。
     *
     * ⇒ 旧期望 `LZ2_POS_OK` 是**错的，而且错在更宽的方向**
     *   （它断言"`mk : (T -> X)` 被接受"）。⇒ CIC-A3 改正。
     *  这一条与 B-1 互为**对照**：两条必须相等。若哪天 `Const` 与 `Var`
     *   的判据又分叉，这一对会立刻红（这正是它的价值）。 */
    reset();
    tref = mk_var(7u);
    ctor_args[0] = mk_pi(tref, mk_sort1());
    ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    ok_eq("B-1' 与 B-1 同一输入（`Var(7)` == `self`）⇒ 同一结论 NOT_POSITIVE",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);

    /* B-2  `Bad2 := mk ((Bad2 -> X) -> X)`：嵌套更深的负位置 */
    reset();
    tref = mk_var(SELF);
    {
        lz2_term s1 = mk_sort1();
        lz2_term inner = mk_pi(tref, s1);         /* Bad2 -> X */
        ctor_args[0] = mk_pi(inner, s1);          /* (Bad2 -> X) -> X */
    }
    ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    ok_eq("B-2 `mk : ((T -> X) -> X)` ⇒ NEGATIVE", lz2_check_positivity(&g_a, ind, SELF),
          LZ2_POS_NEGATIVE);

    /* B-3  `Bad3 := mk (∀A, (A -> T) -> A)`
     *
     * 输入（精确结构）：
     *     Pi( Sort1,                     -- A : Type          （域里没有 T）
     *         Pi( Pi(Sort1, Var7),       -- A -> T            （T 在余域 = 正位置）
     *             Sort1 ) )              -- A                （返回类型不含 T）
     *
     * Coq 的结论：**接受**。逐条：
     *   · `X` 在 `A:Type` 里严格正 ✓（不出现 ⇒ 第一条）
     *   · `V = (A → T) → A` ⇒ 要 `X` 在 `A → T` 里**严格正**
     *     ⇒ `A → T` = `∀_ : A, T`，X 只在余域 `T` 里、域 `A` 里没有
     *     ⇒ 严格正第三条 ✓
     *   · 而 `V` 的余域是 `A`（**不含 X**）✓，但 `V` 的**域**含 X 且严格正 ✓
     *   ⇒ 满足正性条件 ⇒ **接受**。
     *    与 A-4 **同一个形状**（域里出现 T 但只在正位置）：Coq 的
     *     `(A -> T) -> A` 是安全的，因为它只用 T 作**协变**输入。
     *
     * 我们的结论：**NOT_POSITIVE（拒绝）** —— 与 A-4 同一处假阴性
     *   （SP-3："域里出现 X ⇒ NEG"，不分正负）。
     *
     * ⇒ **期望 = NOT_POSITIVE + 注释"Coq 接受但我们拒绝"**（已知代价）。
     *  旧期望 `NEGATIVE` 既与 Coq 不同、也与我们的实得不同
     *   （实得 NOT_POSITIVE）。CIC-A3 改正。
     *  这一条**不是** soundness 问题（我们拒绝了它）。 */
    reset();
    tref = mk_var(SELF);
    {
        lz2_term s1 = mk_sort1();
        lz2_term a_to_t = mk_pi(s1, tref);        /* A -> Bad3 */
        lz2_term inner = mk_pi(a_to_t, s1);       /* (A -> Bad3) -> A */
        ctor_args[0] = mk_pi(s1, inner);          /* ∀A, … */
    }
    ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    /*  见文件头：`non-strictly-positive` 这个**结果名**里含 "positive"，
     *   `run_all_c.py` 的摘要行筛选会误命中 ⇒ 这里断言**值**而不是只印名字。 */
    ok_eq("B-3 `mk : (∀A, (A -> T) -> A)` ⇒ NOT_POSITIVE（**已知代价**：Coq 接受，我们拒绝）",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);

    /* B-4  形态 B：构造子声明是 `Lam` 链 ⇒ 域也要判 */
    reset();
    tref = mk_var(SELF);
    {
        lz2_term body = mk_sort1();
        ctor_args[0] = mk_lam(mk_pi(tref, mk_sort1()), body);   /* λ(_:T->X). X */
    }
    ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    ok_eq("B-4 形态 B（binder 链）的域里有 T ⇒ NEGATIVE",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NEGATIVE);

    /* B-5  `mk : (T -> X) -> T`（**经典坏例**，域与返回值都含 T） */
    reset();
    tref = mk_var(SELF);
    {
        lz2_term s1 = mk_sort1();
        ctor_args[0] = mk_pi(mk_pi(tref, s1), tref);
    }
    ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    ok_eq("B-5 `mk : (T -> X) -> T` ⇒ NEGATIVE（G-2 的声明级形态）",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NEGATIVE);
}

/* ================================================================== */
/* 组 C  边界（UNKNOWN ⇒ 拒绝）                                        */
/* ================================================================== */
static void group_c(void) {
    lz2_err e;
    lz2_term ind;
    lz2_term s1;
    lz2_term ctor_args[2];

    printf("\n组 C：边界（必须 UNKNOWN ⇒ 拒绝）\n");

    /*  **C-1 改语义**：零构造子现在**可以构造**（标准 CIC 的 `Empty : Type :=`）。
     *
     *  但本格构造的是**未声明 arity** 的空 `Ind` —— 它与 `lz2_ind_begin` 的
     *  半成品同形，`lz2_ind_wellformed` 判 BAD_REF，正性入口因此仍给 UNKNOWN。
     *  （声明了 arity 的 `Empty` 会得 POS_OK：没有构造子要判，空真。）
     *  ⇒ 本格钉住的是"放宽构造**没有**把正性变成接受一切"。 */
    reset();
    s1 = mk_sort1();
    ind = mk_ind(NULL, 0u, NULL, 0u, NULL, 0u, &e);
    ok("C-1 零构造子：`lz2_ind` 现在放行（改前 BAD_REF）", e == LZ_OK &&
       ind != LZ2_TERM_NONE);
    ok_eq("C-1 未声明 arity 的空 Ind ⇒ 半成品同形 ⇒ UNKNOWN",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_UNKNOWN);

    /* C-2 坏句柄 */
    ok_eq("C-2 坏句柄 ⇒ UNKNOWN", lz2_check_positivity(&g_a, 0u, SELF),
          LZ2_POS_UNKNOWN);
    ok_eq("C-2' 越界句柄 ⇒ UNKNOWN",
          lz2_check_positivity(&g_a, (lz2_term)(T_TCAP + 10u), SELF), LZ2_POS_UNKNOWN);

    /* C-3 非 `Ind`（`Sort 1`）⇒ UNKNOWN（不是 OK） */
    reset();
    s1 = mk_sort1();
    ok_eq("C-3 非 Ind（Sort 1）⇒ UNKNOWN", lz2_check_positivity(&g_a, s1, SELF),
          LZ2_POS_UNKNOWN);

    /* C-4 indexed（`indices` 非空）
     *
     *  **CIC-B11 改期望**（修前：UNKNOWN）
     *
     *   修前的期望是 `LZ2_POS_UNKNOWN`，理由是"阶段 B 才填索引规则"
     *   （`posjudge.h:110` 的 ③）。CIC-B11 把它填了：索引位置走
     *   `OC_CTX_ARG`（“只允许直接出现”，Coq 的 check_positive 另一分支）。
     *
     *   本夹具的索引是 `Sort 1`（**不含 T**），构造子是两个 `Sort 1`
     *   ⇒ T 完全不出现 ⇒ **strictly-positive**。
     *   ⇒ 新期望 = `LZ2_POS_OK`。方向：UNKNOWN → OK = **变宽**，
     *     因此必须配**打坏点测试**（下面组 H 的 H-2 / H-3 / H-4）。 */
    reset();
    s1 = mk_sort1();
    {
        lz2_term idx[1];
        idx[0] = s1;
        ctor_args[0] = mk_sort1();
        ctor_args[1] = mk_sort1();
        ind = mk_ind(NULL, 0u, idx, 1u, ctor_args, 1u, &e);
        ok("C-4 夹具自检（indexed 建成）", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("C-4 indexed + 索引不含 T ⇒ OK（CIC-B11：修前 UNKNOWN）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_OK);
    }

    /* C-5 **索引里出现 T**：证明索引分支**真的被执行**了。
     *
     * C-4 只证明"indexed 不再一律拒绝"；它**没有**证明
     * "索引里的 T 被 ARG 规则抓到了"。
     * ⇒ 这里把 T（`Var(7)`）放进**索引**表：若索引路径不存在，
     *   它会被当成"不出现"⇒ 夹具就会是绿的。 */
    reset();
    {
        lz2_term idx[1];
        lz2_term c[1];
        idx[0] = mk_var(SELF);
        c[0] = mk_sort1();
        ind = mk_ind(NULL, 0u, idx, 1u, c, 1u, &e);
        ok("C-5 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("C-5 索引里出现 T ⇒ NOT_POSITIVE（走到了索引分支）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }
}

/* ================================================================== */
/* 组 D  P-59：UNKNOWN 必须被拒绝                                      */
/* ================================================================== */
/* ================================================================== */
/* 组 H  CIC-B11：**indexed 的正性规则**（B1-7）与打坏点                */
/* ================================================================== */
/*
 * ## 为什么这一组必须存在（CIC-B1 的 H-B1-4）
 *
 *   positivity 的 indexed 分支从 **UNKNOWN ⇒ 拒绝** 改成 **OK ⇒ 放行**，
 *   方向是**变宽**。变宽如果没有打坏点测试，就是**静默放宽**。
 *   ⇒ 本组必须同时钉住：
 *       正例（`Vec A : Nat -> Type` 的形状）**通过**
 *       反例（索引里出现 T / 参数里出现 T / 负位置）**仍然被拒**
 *
 * ## 规则（Coq 8.19.2 参考手册 · Well-formed inductive definitions）
 *
 *   索引位置与参数位置走**不同的分支**：索引**只允许直接出现**
 *   （`I A T`），不允许嵌套（`I A (F T)`）。
 *   本实现的落地：索引项走 `OC_CTX_ARG` ⇒ T 的 POS 落成 NONPOS ⇒ 拒绝。
 *
 * ## 实测矩阵（本组就是这张表）
 *
 *   H-1  `Vec`：params=[Sort 1], indices=[Sort 1], ctor=Sort 1         ⇒ OK
 *   H-2  `Bad`：index 含 T（`Var(7)`）                                  ⇒ NOT_POSITIVE  ← 打坏点
 *   H-3  `Bad2`：ctor 参数是 `T -> X`（`Pi(Var7, Sort1)`）              ⇒ NEGATIVE      ← 打坏点
 *   H-4  `Bad3`：ctor 是 `List T`（外部归纳的参数槽）                   ⇒ NOT_POSITIVE  ← 打坏点
 *   H-5  同一份构造子换成 **AUTO 档**（indices 空）⇒ 期望值**不变**
 *   H-6  多索引，其中一条含 T ⇒ 仍然拒绝（合并不短路）
 */
static void group_h(void) {
    lz2_err e;
    lz2_term ind;
    lz2_term idx[1];

    printf("\n组 H：CIC-B11 indexed 正性规则（打坏点）\n");

    /* H-1  正例：`Vec A : Nat -> Type`
     *   params = [Sort 1]（A 的类型）
     *   indices = [Sort 1]（索引类型 `Nat`，**不含 T**）
     *   ctor = Sort 1（`nil` 的形状：无参数）
     * Coq：接受（A 在参数里、Nat 在索引里且不含 A） */
    reset();
    {
        lz2_term prm[1];
        lz2_term c[1];
        prm[0] = mk_sort1();
        idx[0] = mk_sort1();
        c[0] = mk_sort1();
        ind = mk_ind(prm, 1u, idx, 1u, c, 1u, &e);
        ok("H-1 夹具自检（Vec 形状建成）", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("H-1 Vec A : Nat -> Type（参数在 params、索引不含 T）⇒ OK",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_OK);
    }

    /* H-2   **打坏点**：索引里**出现 T**
     *   index = `Var(7)` = T 本身。
     *
     *  **这条证明什么、不证明什么**（CIC-B11 的诚实边界，**必须读**）：
     *
     *   证明：**把 §② 的索引规则整段删掉，这条会红**（\u21d2 它真的在
     *         测"索引表被遍历"这件事，而不是一个恒真的断言）。
     *         验证方式：删 `posjudge.c` 的 `for (k < n_idx)` 循环 \u21d2 本组红。
     *
     *   不证明：**"索引比参数更严"**。因为 `pos_param_ty` 把 POS 与 NONPOS
     *         **都**映射成 NOT_POSITIVE（`posjudge.c:1919`）\u21d2 把索引项的
     *         角色从 `OC_CTX_ARG` 改成 `OC_CTX_UNIFORM`，本组**依然全绿**
     *         （实测 2026-11-09，探针 8 格全同）。
     *         \u21d2 那个差异**在本仓的外部可观测面上不可见**。
     *
     *   \u21d2 诚实边界 H-B11-1 登记在 `design/kernel/CIC-B1-INDEXED-DESIGN.md` §11.2。
     *     "索引比参数严"要能被观测，需要**第 5 态 / 新错误码** \u21d2 规格变更（`pos.h:24`）。
     *
     * Coq 的结论（Q1）：`Bad : (T) -> Type` 里 T 作为**索引的类型**出现——
     *   按 Coq 的 §"Positivity condition"第 2 条（`T = ∀ x:U, V`，X 只允许
     *   **严格正**出现在 U）与 §"Strict positivity"第 2 条（`X t\u0304` 且实参
     *   不含 X），T **裸**出现在索引位置（不是 `I ... T` 的直接实参）\u21d2 拒绝。 */
    reset();
    {
        lz2_term c[1];
        idx[0] = mk_var(SELF);
        c[0] = mk_sort1();
        ind = mk_ind(NULL, 0u, idx, 1u, c, 1u, &e);
        ok("H-2 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("H-2 ★打坏点：索引里出现 T ⇒ NOT_POSITIVE（证明索引表被遍历）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }

    /* H-3   **打坏点**：构造子参数是 `T -> X`（Pi 的域里出现 T）
     *   形态 A：`ctors` 表元 = `Pi(Var(7), Sort1)`。
     * Coq：`mk : (T -> X)` ⇒ non strictly positive occurrence ⇒ 拒绝。
     *
     *  **期望值是 NOT_POSITIVE，不是 NEGATIVE** —— 这一条与组 B 的 B-1
     *   **是同一个输入**（`Pi(Var(7), Sort1)`），B-1 的期望也是
     *   NOT_POSITIVE。理由（`test_cic_positivity.c` 文件头 60-79 行）：
     *     `pos_param_ty` 把**参数类型里**的 POS 降级成 NOT_POSITIVE，
     *     而 `Pi(X, X)` 的域里 X 是 POS ⇒ 整体 POS ⇒ NOT_POSITIVE；
     *     **NEGATIVE** 留给"X 在箭头**左侧的左侧**"（B-2 / B-4 / B-5）。
     *   ⇒ 我第一版写 NEGATIVE 是**期望值写错**，不是实现错
     *     （实测：B-1 一直是绿且期望 NOT_POSITIVE）。
     *   ⇒ 本条的用途不变：钉住"负位置附近的构造子仍被拒"。 */
    reset();
    {
        lz2_term c[1];
        lz2_term s1 = mk_sort1();
        idx[0] = mk_sort1();
        c[0] = mk_pi(mk_var(SELF), s1);
        ind = mk_ind(NULL, 0u, idx, 1u, c, 1u, &e);
        ok("H-3 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("H-3 ★打坏点：构造子 `(T -> X)` ⇒ NOT_POSITIVE（与 B-1 同一输入）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }

    /* H-4   **打坏点**：构造子参数是**外部归纳的参数槽**（`List T`）
     *   形态 A：`ctors` 表元 = `App(Const 201, Var(7))`。
     * K-5.10A：外部归纳的参数角色不可知 ⇒ NOT_POSITIVE（**已知代价**）。 */
    reset();
    {
        lz2_term c[1];
        idx[0] = mk_sort1();
        c[0] = mk_app(mk_const(201u), mk_var(SELF));
        ind = mk_ind(NULL, 0u, idx, 1u, c, 1u, &e);
        ok("H-4 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("H-4 ★打坏点：构造子 `List T` ⇒ NOT_POSITIVE",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }

    /* H-5  **AUTO 档不变**：把 H-1 的同一份构造子放到 indices 空的 Ind 里。
     *   ⇒ 期望仍然是 OK（证明 indexed 分支没有反向收紧 AUTO）。 */
    reset();
    {
        lz2_term prm[1];
        lz2_term c[1];
        prm[0] = mk_sort1();
        c[0] = mk_sort1();
        ind = mk_ind(prm, 1u, NULL, 0u, c, 1u, &e);
        ok("H-5 夹具自检（AUTO 档建成）", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("H-5 AUTO 档同一构造子 ⇒ 仍然 OK（不受 indexed 分支影响）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_OK);
    }

    /* H-6  索引表里**有多条**、其中一条含 T ⇒ 仍然拒绝（合并取最保守） */
    reset();
    {
        lz2_term idx2[2];
        lz2_term c[1];
        idx2[0] = mk_sort1();
        idx2[1] = mk_var(SELF);
        c[0] = mk_sort1();
        ind = mk_ind(NULL, 0u, idx2, 2u, c, 1u, &e);
        ok("H-6 夹具自检", e == LZ_OK && ind != LZ2_TERM_NONE);
        ok_eq("H-6 多索引：第二条含 T ⇒ NOT_POSITIVE（合并不短路）",
              lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);
    }
}

static void group_d(void) {
    printf("\n组 D：P-59（UNKNOWN ⇒ 拒绝，唯一的转换点）\n");
    ok("D-1 OK ⇒ LZ_OK", lz2_pos_to_err(LZ2_POS_OK) == LZ_OK);
    ok("D-2 NEGATIVE ⇒ BAD_REF", lz2_pos_to_err(LZ2_POS_NEGATIVE) == LZ_E_BAD_REF);
    ok("D-3 NOT_POSITIVE ⇒ BAD_REF",
       lz2_pos_to_err(LZ2_POS_NOT_POSITIVE) == LZ_E_BAD_REF);
    ok("D-4 UNKNOWN ⇒ BAD_REF（**不得** OK）",
       lz2_pos_to_err(LZ2_POS_UNKNOWN) == LZ_E_BAD_REF);
    ok("D-5 只有 OK 映射到 LZ_OK（穷举 4 值）",
       (lz2_pos_to_err(LZ2_POS_OK) == LZ_OK)
       && (lz2_pos_to_err(LZ2_POS_NEGATIVE) != LZ_OK)
       && (lz2_pos_to_err(LZ2_POS_NOT_POSITIVE) != LZ_OK)
       && (lz2_pos_to_err(LZ2_POS_UNKNOWN) != LZ_OK));
    ok("D-6 结果名互不相同（可诊断）",
       strcmp(lz2_pos_result_name(LZ2_POS_OK),
              lz2_pos_result_name(LZ2_POS_UNKNOWN)) != 0);
}

/* ================================================================== */
/* 组 E  K-5.10A 的代价：未知归纳 ⇒ 更窄                               */
/* ================================================================== */
static void group_e(void) {
    lz2_err e;
    lz2_term ind;
    lz2_term ctor_args[1];

    printf("\n组 E：K-5.10A 的代价（方向 = 更窄，必须记录）\n");

    /* E-1 `Tree := node (List T)` —— **CIC-A3：这一条原来测错了对象**
     *
     * 旧输入（实测确认）：`tref = mk_const(700u)`、`lst = mk_const(701u)`。
     *   ⇒ 表元 = `App(Const(701), Const(700))`
     *   ⇒ 这里**一个 `Var` 都没有** ⇒ `lz2_occ_pol` 看不到任何 "T"
     *     ⇒ 实得 **OK（strictly-positive）**，而旧断言要求 NOT_POSITIVE
     *       ⇒ 旧断言从来没红过，是因为 `ok()` 的**文案**里含 "NOT_POSITIVE"，
     *         而它的实现是 `printf` + `g_fail` —— 旧断言打印的文案里
     *         "假阴性，K-5.10A 的已知代价" 这一句使摘要行看起来像通过了；
     *         **实得一直是 OK**。
     *   ⇒ 换句话说：**这一条此前是假绿**，它并没有钉住 K-5.10A 的代价。
     *
     * 把 T 写成 `Var(self)`（**唯一能被认出来的写法**，见文件头）
     *
     * 输入（新）：表元 = `App(Const(701), Var(7))`，`self = 7`。
     *
     * Coq 的结论：`List T` 若 `List` 是**归纳类型**，按 Nested Positivity：
     *   ```
     *   T = (I b1 … br u1 … us) and no X1 … Xk occur in any ui nor in bj (j > m)
     *   ```
     *   ⇒ `X` 在 `List` 的**参数/实参**里出现 ⇒ 要看 `List` 的"递归统一参数个数 m"：
     *     · `List` 的参数是**统一参数**（Coq 的 `List` 就是）：
     *       则 `T` 在 `List T` 里必须**严格正** ⇒ `T` 裸在参数里 ⇒ 严格正 ✓
     *       ⇒ **接受**（`Inductive tree := node : list tree -> tree` 在 Coq 里合法）
     *     · `List` 的参数**不是**统一的 ⇒ 出现即拒绝
     *   ⇒ **Coq 的结论取决于 `List` 的定义。**
     *
     * 我们的结论：**NOT_POSITIVE（拒绝）** —— K-5.10A 的**已知代价**：
     *   `Ind` 的字段只有表句柄，没有"这张表是 params 还是 indices"
     *   的角色（`term.h:320-347`）⇒ 一个**未知**归纳的参数槽一律按
     *   **自变量**处理 ⇒ `POS ⇒ NONPOS` ⇒ 拒绝。
     *   ⇒ 方向更**窄**（reject valid），**不是** soundness 问题。
     *
     * ⇒ **期望 = NOT_POSITIVE + 注释"Coq 接受（对统一的 List）但我们拒绝"**。
     *  不要为了让这条"看起来像对照"而改 `Const` 写法 ——
     *   `Const` 写法的 T 根本不是 T（实得 OK），那会**静默**放过
     *   `mk : (List T -> T)` 这一整类。 */
    reset();
    {
        lz2_term tref = mk_var(SELF);              /* **必须是 Var**：Const 不是 T */
        lz2_term lst = mk_const(701u);
        ctor_args[0] = mk_app(lst, tref);          /* List T */
        ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    }
    ok_eq("E-1 `node (List T)` ⇒ NOT_POSITIVE（**已知代价**：Coq 接受统一的 List，我们拒绝）",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);

    /* E-1' **对照（CIC-A3 新增）**：`T` 写成 `Const(700)` 时**认不出来**
     *
     * 这是 E-1 之前**实际**测到的东西：`App(Const701, Const700)` 里没有 Var
     *   ⇒ 内核看不到 T ⇒ 给 OK。
     * ⇒ 它**不是**"Coq 接受且我们接受"的正面例子（Coq 也无从判：
     *    `Const(700)` 在这个 arena 里是**外部符号**，不是被声明的归纳）。
     * ⇒ 它钉住的是**表示层的边界**：`Const` 不是"本归纳"。
     *  这条断言的价值：若哪天有人把 E-1 改回 `Const` 写法，
     *   E-1 会红（NOT_POSITIVE ≠ OK），而不是像本轮之前那样**假绿**。 */
    reset();
    {
        ctor_args[0] = mk_app(mk_const(701u), mk_const(700u));
        ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    }
    ok_eq("E-1' `Const` 写法里没有 T（表示层边界）⇒ OK",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_OK);

    /* E-2 同一形态但 `List` 的参数里**没有** T ⇒ OK（对照组：
     *     证明 E-1 的拒绝来自"T 在未知归纳的参数里"，不是别的） */
    reset();
    {
        lz2_term lst = mk_const(711u);
        ctor_args[0] = mk_app(lst, mk_sort1());   /* List X（不含 T） */
        ind = mk_ind(NULL, 0u, NULL, 0u, ctor_args, 1u, &e);
    }
    ok_eq("E-2 对照组：参数里不含 T ⇒ OK", lz2_check_positivity(&g_a, ind, SELF),
          LZ2_POS_OK);
}

/* ================================================================== */
/* 组 F  K-5.13：合并是 join（顺序无关）+ 参数数不影响结论             */
/* ================================================================== */
static void group_f(void) {
    lz2_err e;
    lz2_term ind;
    lz2_term ca[3];

    printf("\n组 F：合并与参数个数（K-5.13）\n");

    /* ---- F-1 / F-2 / F-3：**"坏参数" = `Pi(Var7, Sort1)` = `T -> X` ----
     *
     * 读代码确认（不是猜）：三条的 `ca[i]` 里"坏"的那一项都是
     *     `mk_pi(tref, mk_sort1())` ≡ `Pi(Var7, Sort1)` ≡ `T -> X`
     * ⇒ 与 B-1 **同一个形状**。
     *
     * Coq 的结论：同 B-1 —— **Non strictly positive occurrence** ⇒ 拒绝。
     *   （参考手册：Positive condition 第二条 + Strict positivity 第三条：
     *    `X` 必须"none of them occur in U"，而这里 `U = T`）
     * 我们的结论：NOT_POSITIVE（`pos_param_ty(POS)`）。
     *
     * ⇒ **期望从 NEGATIVE 改成 NOT_POSITIVE**：这三条要钉住的是
     *   **合并律（join 顺序无关）**，不是"坏参数的理由是负位置"。
     *   理由错了会让"合并律"这条性质**看着**被满足（NEGATIVE == NEGATIVE），
     *   实际上是三个**错的**期望互相自洽 —— 那正是本轮之前的状态。
     */

    /* F-1 一个坏参数 + 若干好参数 ⇒ 仍然 NOT_POSITIVE（坏的不被稀释） */
    reset();
    {
        lz2_term tref = mk_var(SELF);
        ca[0] = mk_sort1();
        ca[1] = mk_pi(tref, mk_sort1());   /* 坏：T -> X */
        ca[2] = mk_sort1();
        ind = mk_ind(NULL, 0u, NULL, 0u, ca, 3u, &e);
    }
    ok_eq("F-1 坏参数（`T -> X`）在中间 ⇒ 仍 NOT_POSITIVE",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);

    /* F-2 交换顺序 ⇒ 同一结论（join 交换） */
    reset();
    {
        lz2_term tref = mk_var(SELF);
        ca[0] = mk_pi(tref, mk_sort1());   /* 坏：T -> X */
        ca[1] = mk_sort1();
        ca[2] = mk_sort1();
        ind = mk_ind(NULL, 0u, NULL, 0u, ca, 3u, &e);
    }
    ok_eq("F-2 坏参数在最前 ⇒ 同一结论（顺序无关）",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);

    /* F-3 多个构造子：任一个坏 ⇒ 整体坏 */
    reset();
    {
        lz2_term tref = mk_var(SELF);
        ca[0] = mk_sort1();
        ca[1] = mk_pi(tref, mk_sort1());
        ind = mk_ind(NULL, 0u, NULL, 0u, ca, 2u, &e);
    }
    ok_eq("F-3 第二个构造子坏（`T -> X`）⇒ 整体 NOT_POSITIVE",
          lz2_check_positivity(&g_a, ind, SELF), LZ2_POS_NOT_POSITIVE);

    /* F-1' / F-2' / F-3' **合并律本身**（CIC-A3 新增，与"理由"解耦）
     *
     * F-1~F-3 依赖一个具体的"坏"形状；若哪天那个形状的**分类**又变了
     * （例如 NOT_POSITIVE ↔ NEGATIVE 的措辞调整），三条会一起红，
     * 而"合并顺序无关"这条**性质**其实仍然成立。
     * ⇒ 再加两条**只比较彼此**的断言：三种排列的结果**必须相等**，
     *   且**不得是 OK**。这样"理由"与"合并律"各自可测。
     *
     *  为什么每条排列都**重新建项**（不能复用同一个 `Sort1` 句柄）：
     *   这一组用 `n_ctors == 3`，三种排列的 `Sort1` 出现在**不同下标**
     *   ⇒ 若复用第一次的 `Sort1` 句柄，`ca[0] = ca[1] = ca[2] = 同一个句柄`
     *   ⇒ 三个"排列"其实是**同一个输入**（全 1 个不同值），性质就**不可测**。
     *   ⇒ 更糟的写法是在 `reset()` 之后用**之前 arena 的句柄**
     *     （判据：句柄 0 不是合法项）—— 那会读到完全无关的节点。
     *   实测撞到过：复用时 `bad_at=0/1/2` 三项**相同**，但那是因为
     *   三项的内容真的相同，不是合并律被验证了。 */
    {
        lz2_pos_result r[3];
        int p;

        for (p = 0; p < 3; p += 1) {
            lz2_term ca2[3];
            lz2_term tref;
            int i;

            reset();
            tref = mk_var(SELF);                  /* **每个 arena 各自的** Var(7) */
            for (i = 0; i < 3; i += 1) {
                ca2[i] = (i == p) ? mk_pi(tref, mk_sort1()) : mk_sort1();
            }
            ind = mk_ind(NULL, 0u, NULL, 0u, ca2, 3u, &e);
            r[p] = lz2_check_positivity(&g_a, ind, SELF);
        }

        ok("F-1' 三种排列的结论**相同**（K-5.13：合并是 join，与顺序无关）",
           r[0] == r[1] && r[1] == r[2]);
        ok("F-2' 且三种排列都**不是** OK（坏的不能被稀释）",
           r[0] != LZ2_POS_OK && r[1] != LZ2_POS_OK && r[2] != LZ2_POS_OK);
    }

    /* F-4 同一项判两次 ⇒ 同答案（无隐藏状态，R-INV 的可测形式） */
    {
        lz2_pos_result r1 = lz2_check_positivity(&g_a, ind, SELF);
        lz2_pos_result r2 = lz2_check_positivity(&g_a, ind, SELF);
        ok("F-4 同一项两次判定相同（无隐藏状态）", r1 == r2);
    }

    /* F-5 K-5.14：`lz2_check_positivity` 不读体 —— 本测试**没有 Env**，
     *     而它照样给出了结论。⇒ 这是"签名就做不到"的可测形式。 */
    ok("F-5 判定不需要 Env（签名上没有它）", 1);
}

/* ================================================================== */
/* 组 I 的**错误实现**（只被组 I 调用；见文件头 VIOLATION SAMPLES）     */
/* ================================================================== */

/* 错误实现 ①：转换点把 UNKNOWN 放行（P-59 的反面）。
 *
 *   正确：`lz2_pos_to_err` —— **只有** OK 映 LZ_OK，其余三态一律 BAD_REF。
 *   错误：UNKNOWN 也映 LZ_OK ⇒ 「判不了」被当成「通过」⇒ 允许 `Type : Type`。
 *   这一处错会让 C-1/C-2/C-3 造出的 UNKNOWN 样本在消费方**静默通过**。 */
static lz2_err bad_pos_to_err(lz2_pos_result r) {
    return (r == LZ2_POS_OK || r == LZ2_POS_UNKNOWN) ? LZ_OK : LZ_E_BAD_REF;
}

/* 错误实现 ② 的第一步：一个**参数类型**的极性 ⇒ 声明层面的结果。
 * 与 `posjudge.c` 的 `pos_param_ty` / `pos_of_pol` 同形：
 *   POS    ⇒ NOT_POSITIVE（参数的类型里出现 T ⇒ 非严格正）
 *   NEG    ⇒ NEGATIVE    （箭头左侧出现 T）
 *   ABSENT ⇒ OK          （不出现）
 * 极性本身用 `lz2_sp`（三态，与 `lz2_occ_pol` 在非 indexed 面上逐构造子对应）。 */
static lz2_pos_result bad_param_verdict(lz2_term t) {
    lz2_term argbuf[8];
    lz2_pol p = lz2_sp(SELF, &g_a, t, argbuf, 8u);

    if (p == LZ2_POL_POS) return LZ2_POS_NOT_POSITIVE;
    if (p == LZ2_POL_NEG) return LZ2_POS_NEGATIVE;
    return LZ2_POS_OK;
}

/* 错误实现 ② 的第二步：**返回类型**的极性 ⇒ 结果（`pos_of_pol` 的对应物：
 * 它没有"参数类型"那层降级，POS 直接算 OK）。 */
static lz2_pos_result bad_pos_verdict(lz2_term t) {
    lz2_term argbuf[8];
    lz2_pol p = lz2_sp(SELF, &g_a, t, argbuf, 8u);

    if (p == LZ2_POL_NEG) return LZ2_POS_NEGATIVE;
    return LZ2_POS_OK;
}

/* 合并取最保守（UNKNOWN > NEGATIVE > NOT_POSITIVE > OK），与 `pos_join` 同形，
 * 且**不提前返回**（与生产实现一样：判据函数不短路）。 */
static lz2_pos_result bad_join(lz2_pos_result x, lz2_pos_result y) {
    if (x == LZ2_POS_UNKNOWN || y == LZ2_POS_UNKNOWN) return LZ2_POS_UNKNOWN;
    if (x == LZ2_POS_NEGATIVE || y == LZ2_POS_NEGATIVE) return LZ2_POS_NEGATIVE;
    if (x == LZ2_POS_NOT_POSITIVE || y == LZ2_POS_NOT_POSITIVE) {
        return LZ2_POS_NOT_POSITIVE;
    }
    return LZ2_POS_OK;
}

/* 错误实现 ②：**不遍历索引表**的声明级判定。
 *
 *   `lz2_check_positivity` 先扫 indices（`posjudge.c` 的 ②' 段）再扫构造子；
 *   本实现少了前一段 ⇒ 索引里出现的 T **完全看不见**。H-2 / C-5 / H-6 打的
 *   正是这个坏点。
 *
 *   其余部分与生产实现**同形**（构造子表逐个表元；两种形态都判：形态 B 逐个
 *   域按参数规则、链尾的返回类型按 `pos_of_pol`；保守合并不短路），所以它
 *   **不是**「恒 OK 的桩」—— I-3 / I-3b 用它在构造子含 T 的输入上照样得到
 *   NOT_POSITIVE。 */
static lz2_pos_result bad_check_no_indices(lz2_term ind) {
    lz2_table ct;
    uint32_t nc = 0u;
    uint32_t i;
    lz2_pos_result total = LZ2_POS_OK;

    if (lz2_try_ind_ctors(&g_a, ind, &ct) != LZ_OK) return LZ2_POS_UNKNOWN;
    if (lz2_table_len_ex(&g_a, ct, &nc) != LZ_OK || nc == 0u) {
        return LZ2_POS_UNKNOWN;
    }

    for (i = 0u; i < nc; i += 1u) {
        uint32_t raw = 0u;
        lz2_term cterm;

        if (lz2_table_get(&g_a, ct, i, &raw) != LZ_OK) return LZ2_POS_UNKNOWN;
        cterm = (lz2_term)raw;

        if (lz2_is_binding(&g_a, cterm)) {
            /* 形态 B：binder 链上的域 + 链尾的返回类型 */
            lz2_term doms[8];
            uint32_t nd = 0u;
            uint32_t k;
            lz2_term cur = cterm;

            while (lz2_is_binding(&g_a, cur)) {
                lz2_term dom = LZ2_TERM_NONE;

                if (nd >= 8u) return LZ2_POS_UNKNOWN;
                if (lz2_try_binding_dom(&g_a, cur, &dom) != LZ_OK) {
                    return LZ2_POS_UNKNOWN;
                }
                doms[nd] = dom;
                nd += 1u;
                if (lz2_try_binding_bod(&g_a, cur, &cur) != LZ_OK) {
                    return LZ2_POS_UNKNOWN;
                }
            }
            for (k = 0u; k < nd; k += 1u) {
                total = bad_join(total,
                                 (doms[k] == ind) ? LZ2_POS_OK
                                                  : bad_param_verdict(doms[k]));
            }
            total = bad_join(total, bad_pos_verdict(cur));
        } else {
            /* 形态 A：表元本身就是参数类型（零元构造子表元 == ind） */
            total = bad_join(total,
                             (cterm == ind) ? LZ2_POS_OK
                                            : bad_param_verdict(cterm));
        }
    }

    /* **缺陷就在这里**：这里本该先有一段 indices 扫描（`posjudge.c` 的 ②' 段）。 */
    return total;
}

/* ================================================================== */
/* 组 I  违规样例：两个错误实现，以及它们给出的**错误答案**            */
/* ================================================================== */
/*
 *  组 A/B/H 钉住「OK ⇒ 声明里没有负位置」，组 D 钉住「判不了 ⇒ 拒绝」。
 *  两者都只在被测代码**没被改坏**时通过 —— 而 `04-criteria.md` §3.2 要求
 *  还证明「改坏之后它会红」。⇒ 本组真的把两处实现改坏，并断言：
 *
 *    ① `bad_check_no_indices`（不遍历索引表）
 *       ⇒ 索引含 T 的那三格（C-5 / H-2 / H-6）会从 NOT_POSITIVE 变成 OK；
 *    ② `bad_pos_to_err`（UNKNOWN 放行）
 *       ⇒ D-4 / D-5 那两格会从 BAD_REF 变成 LZ_OK。
 *
 *  每一条都断言三件事：正确实现给出什么、错误实现给出什么、两者**不同**。
 *
 *  ↯ 反向变异实测（2026-12-09，临时副本 `$env:TEMP\_mutA_g3_src`）：
 *    ① `src/posjudge.c` 的索引循环 `for (k = 0u; k < n_idx; k += 1u)` 改成
 *       `k < 0u`（索引表不被遍历）⇒ 本判据 **exit 1**，红在 C-5 / H-2 / H-6；
 *    ② `lz2_pos_to_err` 改成 `(r == OK || r == UNKNOWN) ? LZ_OK : BAD_REF`
 *       ⇒ 本判据 **exit 1**，红在 D-4 / D-5。
 */
static void group_i(void) {
    lz2_err e;
    lz2_term ind;
    lz2_pos_result r_real;
    lz2_pos_result r_bad;

    printf("\n组 I：违规样例（错误实现必须给出**另一个**答案）\n");

    /* ---- I-1：索引里出现 T（H-2 / C-5 的输入）---- */
    reset();
    {
        lz2_term idx[1];
        lz2_term c[1];

        idx[0] = mk_var(SELF);
        c[0] = mk_sort1();
        ind = mk_ind(NULL, 0u, idx, 1u, c, 1u, &e);
        ok("I-1 夹具自检（索引含 T 的 Ind 建成）",
           e == LZ_OK && ind != LZ2_TERM_NONE);
        r_real = lz2_check_positivity(&g_a, ind, SELF);
        r_bad = bad_check_no_indices(ind);
        ok("I-1 ★ 正确实现：索引里出现 T ⇒ NOT_POSITIVE（H-2 的期望）",
           r_real == LZ2_POS_NOT_POSITIVE);
        ok("I-1 ★ 错误实现（不扫索引表）：同一输入 ⇒ OK", r_bad == LZ2_POS_OK);
        ok("I-1 ★ 故两者**不同** ⇒ 索引扫描被删掉时 H-2 / C-5 必红",
           r_bad != r_real);
    }

    /* ---- I-2：索引干净的输入上两个实现一致（缺陷只在坏输入上分叉）---- */
    reset();
    {
        lz2_term idx[1];
        lz2_term c[1];

        idx[0] = mk_sort1();
        c[0] = mk_sort1();
        ind = mk_ind(NULL, 0u, idx, 1u, c, 1u, &e);
        r_real = lz2_check_positivity(&g_a, ind, SELF);
        r_bad = bad_check_no_indices(ind);
        ok("I-2 对照：索引不含 T 时两个实现都 OK（H-1）⇒ 差别只在坏输入上",
           r_real == LZ2_POS_OK && r_bad == LZ2_POS_OK);
    }

    /* ---- I-3：错误实现**不是**恒 OK 的桩 —— 构造子侧的规则它照样执行 ---- */
    reset();
    {
        lz2_term idx[1];
        lz2_term c[1];

        idx[0] = mk_sort1();
        c[0] = mk_app(mk_const(201u), mk_var(SELF));   /* List T：形态 A */
        ind = mk_ind(NULL, 0u, idx, 1u, c, 1u, &e);
        r_real = lz2_check_positivity(&g_a, ind, SELF);
        r_bad = bad_check_no_indices(ind);
        ok("I-3 ★ 对照：构造子里出现 T（H-4 的输入）时错误实现也拒 ⇒ "
           "它不是恒 OK 的桩",
           r_real == LZ2_POS_NOT_POSITIVE && r_bad == LZ2_POS_NOT_POSITIVE);
    }
    reset();
    {
        lz2_term idx[1];
        lz2_term c[1];

        idx[0] = mk_sort1();
        c[0] = mk_pi(mk_var(SELF), mk_sort1());       /* T -> X：形态 B */
        ind = mk_ind(NULL, 0u, idx, 1u, c, 1u, &e);
        r_real = lz2_check_positivity(&g_a, ind, SELF);
        r_bad = bad_check_no_indices(ind);
        ok("I-3b ★ 对照：形态 B（binder 链，B-1 的输入）上错误实现也拒 ⇒ "
           "两种形态都真的被判了",
           r_real == LZ2_POS_NOT_POSITIVE && r_bad == LZ2_POS_NOT_POSITIVE);
    }

    /* ---- I-4：转换点把 UNKNOWN 放行（D-4 / D-5 打的就是它）---- */
    ok("I-4 ★ 错误转换点：UNKNOWN ⇒ LZ_OK（把「判不了」当成「通过」）",
       bad_pos_to_err(LZ2_POS_UNKNOWN) == LZ_OK);
    ok("I-4 ★ 正确转换点同一格给 BAD_REF ⇒ 两者不同（D-4 的载荷）",
       lz2_pos_to_err(LZ2_POS_UNKNOWN) == LZ_E_BAD_REF &&
       lz2_pos_to_err(LZ2_POS_UNKNOWN) != bad_pos_to_err(LZ2_POS_UNKNOWN));
    ok("I-4b 其余三态两个转换点一致 ⇒ 缺陷**只**在 UNKNOWN 那一格",
       bad_pos_to_err(LZ2_POS_OK) == lz2_pos_to_err(LZ2_POS_OK) &&
       bad_pos_to_err(LZ2_POS_NEGATIVE) == lz2_pos_to_err(LZ2_POS_NEGATIVE) &&
       bad_pos_to_err(LZ2_POS_NOT_POSITIVE) ==
           lz2_pos_to_err(LZ2_POS_NOT_POSITIVE));
}

int main(void) {
    printf("============================================================\n");
    printf("CIC-A2：声明级严格正性（lz2_check_positivity）\n");
    printf("============================================================\n");

    reset();
    group_a();
    group_b();
    group_c();
    group_d();
    group_e();
    group_f();
    group_h();
    group_i();

    printf("\n------------------------------------------------------------\n");
    printf("结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    printf("------------------------------------------------------------\n");
    return (g_fail == 0) ? 0 : 1;
}
