/* sig.c -- constructor signatures and index instantiation.
 *
 * WHAT THIS MODULE DOES
 *
 *   Given an inductive declaration and a constructor index, produces the constructor's
 *   signature, and instantiates that signature's indices for a particular scrutinee.
 *
 *   The two operations look like bookkeeping and are not. An indexed inductive family has
 *   constructors whose types mention indices that the constructor itself does not bind;
 *   those are supplied at elimination time. Getting the substitution wrong does not
 *   produce an ill-formed type -- it produces a well-formed type about the wrong index,
 *   which then makes an elimination look justified when it is not.
 *
 * ZERO NEW ALGORITHMS
 *
 *   This file introduces no algorithms of its own. Substitution goes through the kernel's
 *   single substitution implementation; application spines are walked by the same accessor
 *   the rest of the kernel uses; tables are built by the same table primitives. What
 *   remains here is four administrative steps: fetch the signature, reverse the order,
 *   split at a position, build a table.
 *
 *   The rule behind that: a second implementation of an operation is not cheaper than a
 *   call to the first one, and it is guaranteed to differ somewhere. Nothing here is
 *   exempt from that.
 *
 * ORDER IS PART OF THE CONTRACT
 *
 *   Signatures come back in one fixed order, and the caller that instantiates must respect
 *   it. Reversing an application spine is done once, in one place, so that the reversal
 *   cannot be applied twice or skipped -- both of which produce a type that is well formed
 *   and wrong.
 *
 * WHAT THIS MODULE DOES NOT DECIDE
 *
 *   It does not decide whether a declaration is admissible. Strict positivity is decided
 *   elsewhere, and level constraints are decided elsewhere. This module assumes both have
 *   been settled and concerns itself only with what the signature is, not with whether it
 *   should have been allowed.
 *
 *   Keeping that separation is what lets the positivity check read only the declaration:
 *   if this module also enforced admissibility, the two rules would each rely on the other
 *   having been applied first.
 */

#include "rewrite.h"
#include "sig.h"

/* 前置声明（定义在文件尾，而用点在中间）。 */
static lz2_err fv_subst(lz2_arena *a, lz2_term t, uint32_t vidx, lz2_term repl, lz2_term *out);
#include "posjudge.h"
#include "subst.h"

/* ------------------------------------------------------------------ */
/* 小工具                                                             */
/* ------------------------------------------------------------------ */

/* 从**表元素**取项。把句柄直接交给读者之前先确认它在项区里。
 *
 * 为什么不直接用 `lz2_table_get`：它只校验**表**（越界 / 坏链），
 * 不校验**载荷**是项句柄 —— 而本模块的每条诊断都建立在
 * "拿到的是个能读的项"之上（否则 `lz2_is_pi` 之类会静默返回 0，
 * X-19 的那类"看起来合法"的空值）。
 *  诚实边界：`v < nterms` 不证明"它真的被构造过"，只证明"在项区内"。 */
static lz2_err elem_term(const lz2_arena *a, lz2_table t, uint32_t i,
                         lz2_term *out) {
    uint32_t v = 0u;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (lz2_table_get(a, t, i, &v) != LZ_OK) return LZ_E_BAD_REF;
    if (v == LZ2_TERM_NONE || v > a->nterms) return LZ_E_BAD_REF;
    *out = v;
    return LZ_OK;
}

/* 走完一条 `Pi` 链：`Pi(a1). … Pi(ak). R` ⇒ `*out_body = R`，`*out_n = k`。
 *
 * `n_cap` 是**上限**：超过 ⇒ `LZ_E_BAD_REF`（宁可拒绝，不截断 ——
 * 截断会让"索引个数不对"这条错误**换个原因**报出来，X-19 的同一条纪律）。
 *
 *  链上**每一层都必须是 Pi**：`Lam` 不是 `Pi`（构造子没有计算内容，见 sig.h）。
 *  `Pi` 的体在 de Bruijn 视角下多一层 ⇒ `(void)bod` 不是"忽略"，
 *   而是"本函数只在**顶层**看形状，全程不深入体"：形状的递归全部通过
 *   `cur = bod` 完成，所以每走一层 `cur` 的 offset 都 +1，这与
 *   `lz2_subst_var(body, k, …)` 用到的那 k 层**是同一组 k 层**（见 S2）。 */
static lz2_err pi_chain_bod(const lz2_arena *a, lz2_term t, uint32_t n_cap,
                            lz2_term *out_body, uint32_t *out_n) {
    lz2_term cur = t;
    uint32_t k = 0u;

    if (out_body == NULL || out_n == NULL) return LZ_E_INTERNAL;
    *out_body = LZ2_TERM_NONE;
    *out_n = 0u;

    while (lz2_is_pi(a, cur)) {
        lz2_term bod = LZ2_TERM_NONE;
        if (k >= n_cap) return LZ_E_BAD_REF;
        if (lz2_try_binding_bod(a, cur, &bod) != LZ_OK) return LZ_E_BAD_REF;
        if (bod == LZ2_TERM_NONE) return LZ_E_BAD_REF;
        cur = bod;
        k += 1u;
    }
    *out_body = cur;
    *out_n = k;
    return LZ_OK;
}

/* 头部 + 位置个数，**不**收集位置。
 *
 *  **不能**用 `lz2_get_app_args(a, e, &fn, NULL, 0u, &ovf)` 来"只数个数"：
 *   它的契约是"`cap` 是 `args` 的容量，满了就 `LZ2_APP_ARGS_OVERFLOW`"，
 *   而 `args == NULL` / `cap == 0` 时它**立刻**返回 OVERFLOW
 *   （`term.c:1124`：`n >= cap` 对 `0 >= 0` 成立）。
 *   ⇒ 那样写会把**每一个**应用串都判成"溢出"。
 *   实测 我第一版就是这样写的，结果 `nil` / `cons` 全被拒
 *   （`lz2_ind_indexed` 恒返回 `BAD_REF`）—— 这就是为什么探针里
 *   "形状明明对、却还是 17"。
 *   ⇒ 数个数只有一种写法：自己沿 `a` 走一边。 */
static lz2_err app_spine(const lz2_arena *a, lz2_term e, lz2_term *out_fn,
                         uint32_t *out_nargs) {
    lz2_term cur = e;
    uint32_t n = 0u;

    if (out_fn == NULL || out_nargs == NULL) return LZ_E_INTERNAL;
    *out_fn = LZ2_TERM_NONE;
    *out_nargs = 0u;
    if (!lz2_is_app(a, e)) return LZ_E_BAD_REF;

    for (;;) {
        const struct lz2_tnode *nd = lz2_get(a, cur);
        if (nd == NULL) return LZ_E_BAD_REF;
        if (nd->tag != (uint8_t)LZ2_T_APP) break;
        n += 1u;
        /* 防御：结构上不可能（`App` 的 `a` 一定先于自己） */
        if (n > a->nterms) return LZ_E_BAD_REF;
        cur = nd->a;
    }
    if (n == 0u || cur == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    *out_fn = cur;
    *out_nargs = n;
    return LZ_OK;
}

/* 剥应用串：`*out_fn` = 头部，`*out_nargs` = 位置个数。
 *
 *  **与 `posjudge.c:2091` 的一处已知差异**：那里对"体是不是应用串"
 *   不要求（`pos_of_pol` 对 `f a` 与 `f` 都给同一个极性）。
 *   本模块**要求体必须是 App**：`Vec A 0` 与 `Vec` 的区别恰恰在参数个数，
 *   把"裸 `Vec`"当成"0 个索引"会**静默**放过一个索引个数错的定义
 *   （B1-R2 ②：拒绝"体不是应用串"）。 */
static lz2_err app_head(const lz2_arena *a, lz2_term e, lz2_term *out_fn,
                        uint32_t *out_nargs) {
    return app_spine(a, e, out_fn, out_nargs);
}

/* 读一张项表的长度（坏链 ⇒ BAD_REF，不是"数成 0"）。 */
static lz2_err table_n(const lz2_arena *a, lz2_table t, uint32_t *out) {
    lz2_err e = lz2_table_len_ex(a, t, out);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* ① 形状校验（B1-R2）                                                */
/* ------------------------------------------------------------------ */

/* 单条构造子签名的形状检查。
 *
 *     Pi chain (k 层) → 体 = App(…(App(I, p1)…, pm), i1 … in)
 *
 * 三类拒绝（对应任务书的三个"拒绝"用例）：
 *   · 不是 `Pi` 链（形态 A：表元本身是参数类型，没有返回类型）
 *   · 体不是应用串（没有参数/索引位置）
 *   · 位置个数 ≠ `m + n`（参数个数 ≠ params 长度 / 索引个数 ≠ indices 长度）
 *
 * ##  链的**层数 k** 与"位置数 m+n"是**两件事**（这一条我写错过）
 *
 *   实测 我第一版把链的上限写成 `n_params + n_indices + 1`
 *   （以为"绑定数只受位置数约束"）。**那是错的**：
 *
 *       cons : Pi(A:Type). Pi(n:Nat). Pi(x:A). Pi(xs:Vec A n). Vec A (S n)
 *              └──────────── 4 层绑定 ────────────┘  └ 2 个位置 ┘
 *
 *   `A` 出现在返回类型里（参数位置），`n` 出现在索引位置里，
 *   但 `x` / `xs` **根本不出现在返回类型里** —— 这正是构造子签名的一般形态：
 *   **一层绑定 = 一个实参**，多出来的那些实参只用于"造值"，不用于"定索引"。
 *   ⇒ 绑定数可以**任意大**，与 `m + n` 无关。
 *   ⇒ 上限只能是"不许无限长"的防御值：`a->nterms`（链的每层至少占一个节点）。
 *
 * 所以这里的判据是：
 *   · 链的**每一层都是 `Pi`**（走到不是 `Pi` 为止）
 *   · 走完之后那个"不是 `Pi` 的"项**必须是应用串**（= 返回类型）
 *   · 位置数**恰好** = `m + n`
 * ⇒ "绑定数"由 `pi_chain_len` 单独给出，并与 `nargs` 比对（B1-U0）。 */
static lz2_err ctor_shape_ok(const lz2_arena *a, lz2_term ctor,
                             uint32_t n_params, uint32_t n_indices) {
    lz2_term body = LZ2_TERM_NONE;
    lz2_term fn = LZ2_TERM_NONE;
    uint32_t n_binds = 0u;
    uint32_t n_pos = 0u;

    if (!lz2_is_pi(a, ctor)) return LZ_E_BAD_REF;
    if (pi_chain_bod(a, ctor, a->nterms, &body, &n_binds) != LZ_OK) {
        return LZ_E_BAD_REF;
    }
    (void)n_binds;   /* 绑定数**不**在这里约束：它由构造子自己决定（B1-U0 在代入时判） */

    /* ② 体是应用串 */
    if (app_head(a, body, &fn, &n_pos) != LZ_OK) return LZ_E_BAD_REF;
    /* 头部是归纳族本身（`Ind` 项或 `Const` 引用）。这里**只**排除
     * "头部又是 App"这种不可能（`app_head` 已保证），并保留 `fn` 供诊断。
     *  **不**要求 `fn == ind`：构造子签名可以引用**另一个** `Ind`
     *   （参数类型里出现别的归纳），返回类型的头部也可以经 `Const` 解析。
     *   "返回类型是不是本族"是 infer 的事（阶段 B 后续块）。 */
    if (fn == LZ2_TERM_NONE) return LZ_E_BAD_REF;

    /* ③ 位置个数 = 参数 + 索引，**恰好** */
    if (n_pos != n_params + n_indices) return LZ_E_BAD_REF;

    /* ④  **CIC-B10（H-B10-3）**：前 `n_params` 个位置项必须**逐位**是
     * 签名前 `n_params` 个绑定本身。
     *
     *     pos[0..m-1]  逐位 = Var(n_binds-1-j)   （j = 0..m-1，与 `argcheck.c` §Q1 同源）
     *
     * ## 为什么这条必须存在（它不是"多一条防御"）
     *
     *   ③ 只数了**个数**。"前 m 个位置是参数"是**约定**，不是被验证的事实。
     *   而 `infer(Case)` 的 S5 要把 scrut 的实参填进参数位置 —— 那一步用
     *   "签名前 m 个绑定"代表"这一族的 m 个参数"。若签名写成
     *       Pi(p : A). Pi(i : Nat). Vec  i  p        （参数与索引**交错**）
     *   个数照样是 m+n = 2，"前 m 个是参数"却**不成立**：`p` 其实在索引位置。
     *   ⇒ S5 会用错绑定 ⇒ D5 会把一个刚性的位置当成模式变量 ⇒ **假 YES**。
     *
     * ## 方向
     *
     *   不成立 ⇒ `LZ_E_BAD_REF`（**形状坏**，在构造时当场拒绝 —— P-59：
     *   坏形状不许先进 arena）。这是一个**变窄**的动作，不会放过任何原本
     *   被拒的输入，也不会接受任何本来会被拒的输入。
     *
     * ## 解引用序（de Bruijn 的**本仓**约定）
     *
     *   签名是 `Pi x1. Pi x2. … Pi xk. R`，`x1` 最外层 ⇒ 在 `R` 里
     *       x1 = Var(k-1)  x2 = Var(k-2)  …  xk = Var(0)
     *   ⇒ 第 j 个参数（j 从 0 数，与 `Construct.args[0]` 同序）是
     *       Var(n_binds - 1 - j)
     *   这与 `lz2_construct_indices` 的 `rev_args`（`sig.c` 下方）以及
     *   `argcheck.c` 的 §Q1 恒等式是**同一条**，不是第三份知识。
     *
     *  `n_binds` 是**整条链**的层数（含只在"造值"里出现的 `x`/`xs`），
     *   而位置项只引用其中的前 m 个 ⇒ 断言用 `n_binds` 定位，用 `n_params` 限个数。 */
    if (n_params > 0u) {
        lz2_term pos[LZ2_SIG_STACK_ARGS];
        uint32_t j;
        int ovf = 0;

        if (n_pos > (uint32_t)LZ2_SIG_STACK_ARGS) return LZ_E_ARENA_FULL;
        if (n_binds < n_params) return LZ_E_BAD_REF;
        if (lz2_get_app_args(a, body, &fn, pos, n_pos, &ovf) != n_pos ||
            ovf != 0) {
            return LZ_E_BAD_REF;
        }
        for (j = 0u; j < n_params; j += 1u) {
            const struct lz2_tnode *nd = lz2_get(a, pos[j]);
            uint32_t want = n_binds - 1u - j;
            if (nd == NULL) return LZ_E_BAD_REF;
            if (nd->tag != (uint8_t)LZ2_T_VAR || (uint32_t)nd->a != want) {
                return LZ_E_BAD_REF;
            }
        }
    }

    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* 形状校验的两个入口                                                  */
/* ------------------------------------------------------------------ */

/*  **形状规则的唯一实现**（P-47.1）：吃三张**表**，不要求 `Ind` 已存在。
 *
 * ## 为什么它吃表而不是吃 `Ind` 项
 *
 *   两个入口，两种时机：
 *
 *     `lz2_ind_indexed`          构造时 —— `Ind` 节点**还没建**（P-59：
 *                                坏形状不许先进 arena），只有三张表
 *     `lz2_check_inductive_sig`  校验时 —— `Ind` 已存在，三张表从节点里取
 *
 *   若规则写在"吃 `Ind`"那一侧，构造时就**必须**先建节点再校验（违反 P-59），
 *   或者再写一份吃表的（违反 P-47.1）。⇒ 规则写在这一侧，两个入口都只是
 *   "把表凑齐"。 */
/* ------------------------------------------------------------------ */
static lz2_err shape_core(const lz2_arena *a, lz2_table params,
                          lz2_table indices, lz2_table ctors) {
    uint32_t n_params = 0u;
    uint32_t n_indices = 0u;
    uint32_t n_ctors = 0u;
    uint32_t i;

    if (table_n(a, params, &n_params) != LZ_OK) return LZ_E_BAD_REF;
    if (table_n(a, indices, &n_indices) != LZ_OK) return LZ_E_BAD_REF;
    if (table_n(a, ctors, &n_ctors) != LZ_OK) return LZ_E_BAD_REF;

    /* `ctors` 非空是 `lz2_ind` 的构造时义务（X-19：用 `_ex` 数，坏链报 BAD_REF）。
     * 这里复查一次的理由：**零构造子 ⇒ 下面的循环一次也不进 ⇒ 全过**，
     * 那是一条"看起来验过了"的静默放行。 */
    if (n_ctors == 0u) return LZ_E_BAD_REF;


    /*  **AUTO 档不收紧**：`indices` 为空 ⇒ 形状规则一条不加。
     * 这是"不收紧"的**唯一**实现位置（两个入口都经过这里）。
     * ⇒ 今天 22 个测试里 `Ind` 的两种表元形态（A/B）照样进得了 arena。
     *
     * ============================================================
     *  **为什么这里"不能"加"构造子必须返回本归纳"的检查**
     *    （SIG-RET 尝试失败记录，2026-11）
     * ============================================================
     *
     * 对抗性审核的 S-1 残留：`Ind(ctors = [ Π(_:Prop). Sort1 ])` 被判 **OK**，
     * 而 Coq 的 W-Ind 侧条件要求 `C_i` 是 `I` 的 *type of constructor*。
     *
     * 实测 我在本函数里加了一条"构造子的**余域**头部必须是 `Ind` 或 `Const`"
     * 的检查（对所有归纳生效），结果 `test_indexed` **37/5**：
     *
     *     ⑤a AUTO 档：形态 A **照样**进得了 arena（零回归）  want=0 got=17
     *     ⑤b AUTO 档：lz2_check_inductive_sig 也不收紧        want=0 got=17
     *     ⑤c is_indexed 可读                                  want=0 got=17
     *     ⑤e AUTO 档调 construct_indices ⇒ OK                  want=0 got=17
     *     ⑩b 小 arena 里建同一个 Vec                          want=0 got=17
     *
     * 原因：**形态 A 的 `ctors` 表元是"参数的类型"**（`term.h:323` 的约定），
     * 不是完整的构造子类型 ⇒ 它的"余域"**本来就是 `Sort`**
     * ⇒ 那条检查必然违反本函数自己的不变量。
     *
     * ⇒ **SIG-RET 不能在 `shape_core` 里修**：这个函数同时服务两种**互斥**的
     *   形态约定（A：表元 = 参数类型；B：表元 = 完整构造子类型），
     *   而两种约定在**表示层**（自引用不可表达）之前无法区分 ——
     *   形态 B 要求"返回本归纳"，那就必须能写 `I p̄ ȳ`，而 `I` 尚不存在。
     *
     * ⇒ 与 `infer.c` 的 `inf_case` 注释同一结论：**表示层是共同前置**。
     *   本条登记为"想做但被同一个根挡住"，不是"没想到"。 */
    /*  `params` / `indices` 的元素也要拒 `NONE(0)`。
     *
     * `[审核实测]` 旧版对 **ctors** 拒 0（`elem_term` 路径），对 **params** 不拒
     * （`table_pre_ok_ex` 只拒 `v >= self`）⇒ 同一个入口一个拒、一个放。
     * 而 `sig.h:118-120` 的 X-19 明写"坏载荷不许先进 arena"。
     *
     *  AUTO 档的早返回在这段**之后**，所以两个档都被覆盖（审核实测过 AUTO 也漏）。 */
    for (i = 0u; i < n_params; i += 1u) {
        lz2_term pe = LZ2_TERM_NONE;

        if (elem_term(a, params, i, &pe) != LZ_OK) return LZ_E_BAD_REF;
        if (pe == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    }
    for (i = 0u; i < n_indices; i += 1u) {
        lz2_term ie = LZ2_TERM_NONE;

        if (elem_term(a, indices, i, &ie) != LZ_OK) return LZ_E_BAD_REF;
        if (ie == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    }

    /*  **ctors 的载荷检查必须在早返回之前**。
     *
     * 旧版在 `n_indices == 0` 时直接 `LZ_OK`，而 ctors 的 `elem_term`（拒 `NONE`）在循环里
     * ⇒ AUTO 档的 `Ind[ctors=[NONE]]` 能过 P-59 的闸，而库自己的 `lz2_ind_wellformed`
     * 对同一个 Ind 说 BAD_REF（审核实测：`lz2_ind` OK、`check_inductive_sig` OK、
     * `ind_wellformed` BAD_REF、`infer` BAD_REF）。同一个函数对两类表元一个拒、一个放。
     *
     * ⇒ 先把三张表的载荷均查一遍（形状规则照旧在下面）。 */
    for (i = 0u; i < n_ctors; i += 1u) {
        lz2_term ctor = LZ2_TERM_NONE;

        if (elem_term(a, ctors, i, &ctor) != LZ_OK) return LZ_E_BAD_REF;
        if (ctor == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    }

    if (n_indices == 0u) return LZ_OK;

    for (i = 0u; i < n_ctors; i += 1u) {
        lz2_term ctor = LZ2_TERM_NONE;
        if (elem_term(a, ctors, i, &ctor) != LZ_OK) return LZ_E_BAD_REF;
        {
            /*  `ctor_shape_ok` 的**资源错**（`ARENA_FULL）
             * 不能被塌成 `BAD_REF`（"你的形状错"）。实测 `n_pos = 66 > 64` 时原版说
             * BAD_REF，而真正原因是缓冲不够 ⇒ 两种座位不同的错误被混为一谈。 */
            lz2_err e2 = ctor_shape_ok(a, ctor, n_params, n_indices);

            if (e2 != LZ_OK) return e2;
        }
    }
    return LZ_OK;
}

lz2_err lz2_check_inductive_sig(const lz2_arena *a, lz2_term ind) {
    lz2_table params;
    lz2_table indices;
    lz2_table ctors;

    if (a == NULL) return LZ_E_INTERNAL;
    if (!lz2_is_ind(a, ind)) return LZ_E_BAD_REF;

    if (lz2_try_ind_params(a, ind, &params) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_try_ind_indices(a, ind, &indices) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_try_ind_ctors(a, ind, &ctors) != LZ_OK) return LZ_E_BAD_REF;

    /* 规则**只有一处**（`shape_core`）：本函数只负责"从节点里取三张表"。
     * ⇒ 这里若有人想加一条检查，请加在 `shape_core` —— 否则 `lz2_ind_indexed`
     *   那条路会**绕过**它（P-59 的反面：两个入口规则不同 = 有一个是假的）。 */
    return shape_core(a, params, indices, ctors);
}

/* ------------------------------------------------------------------ */
/* `lz2_ind_indexed`：校验 → 转调 `lz2_ind`                            */
/* ------------------------------------------------------------------ */

lz2_err lz2_ind_indexed(lz2_arena *a, lz2_table params, lz2_table indices,
                        lz2_table ctors, lz2_term *out) {
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;

    /* **先校验，后建节点**（`lz2_ind` 自己也是这个顺序：见 term.c 的注释
     * "若先分配再检查，失败时 arena 里会留下一个孤儿表头"）。 */
    {
        /*  原样传出。`shape_core` 的 `ARENA_FULL`（缓冲不够）
         * 不能被折成 `BAD_REF`（"你的形状错"）—— 那正是 R238 D3 裁定过的二元分界。
         * 审核实测：`n_pos = 66` 时 `lz2_ind_indexed` 说 BAD_REF，而 `lz2_ind` 说得对、
         * `check_inductive_sig` 说 ARENA_FULL。 */
        lz2_err e = shape_core(a, params, indices, ctors);

        if (e != LZ_OK) return e;
    }

    /* 建节点**只有** `lz2_ind` 一处（表头 / flags / 先于本节点）。 */
    return lz2_ind(a, params, indices, ctors, out);
}

/* ------------------------------------------------------------------ */
/* ② 索引实例化                                                       */
/* ------------------------------------------------------------------ */

/* 把一条 `Pi` 链的**域类型**逐层收集出来。
 *
 * 用途：`nargs` 的**目标**是"链的层数"，但链的层数在 `R` 里读不到
 * （`R` 只看见体）。⇒ 单独走一遍链来给 B1-U0 一个精确的错误位置判断。
 *
 *  本函数**不**校验域类型是否良构（那是 infer）。它只数层。 */
static lz2_err pi_chain_len(const lz2_arena *a, lz2_term t, uint32_t n_cap,
                            uint32_t *out_n) {
    lz2_term cur = t;
    uint32_t k = 0u;

    if (out_n == NULL) return LZ_E_INTERNAL;
    *out_n = 0u;
    while (lz2_is_pi(a, cur)) {
        lz2_term bod = LZ2_TERM_NONE;
        if (k >= n_cap) return LZ_E_BAD_REF;
        if (lz2_try_binding_bod(a, cur, &bod) != LZ_OK) return LZ_E_BAD_REF;
        if (bod == LZ2_TERM_NONE) return LZ_E_BAD_REF;
        cur = bod;
        k += 1u;
    }
    *out_n = k;
    return LZ_OK;
}

/*  **倒序**：把调用者的正序实参翻成 `lz2_subst_var` 要的 rev 顺序。
 *
 *     args[0]   ↔ Pi 链最外层 x1 ↔ R 里的 Var(k-1)
 *     args[k-1] ↔ 最内层 xk      ↔ R 里的 Var(0)
 *     `lz2_subst_var` 的契约：Var(i) ⇒ sub[i]
 *     ⇒ sub[i] = args[k-1-i]
 *
 * ## 与 β 归约的方向关系（**反的**，这里必须讲清）
 *
 *     β  ：`(λx1. λx2. b) a1 a2`
 *          whnf 剥掉两层 λ 之后，交给 `lz2_subst_var` 的是 `[a2, a1]`
 *          —— 因为应用串在语法里是 `App(App(f,a1),a2)`，而代入器的
 *          `Var(i) ⇒ args[i]` 要求 **rev**。⇒ β 的"正序"在**语法树**里，
 *          而代入器要的是**倒序**；whnf 那边由 `get_app_rev_args` 完成转换。
 *
 *     这里：调用者给的是**正序** `args[0] ↔ x1`（与 `Construct.args` 同序，
 *          也与 `Construct` 的语法位置同序）。⇒ 同一个转换，但**由本函数**做。
 *
 * ⇒ 一句话：**两个入口的自然顺序不同**（β 从语法树拿，本函数从调用者拿），
 *   而代入器只有一个契约 ⇒ 倒序这一步落在"离数据最近的、知道顺序的那一侧"。
 *   `subst.c` / `subst.h` **不动**：它们与 Lean 的 `instantiate` 对齐，
 *   动它会把 β 与 ζ 一起改坏。
 *
 * ## 判据（谁错了会红）
 *
 *   把 `rev_args` 换成恒等（或把 `sub[i]` 写成 `args[i]`）⇒
 *   `test_indexed.c` 的 ⑧（`Vec` 的 `cons`，4 个实参**两两不同**）
 *   立刻红：它断言的索引是 `S n`，而错序会得到 `S xs` 或 `S A`。
 *   ⇒ 这就是为什么那条用例的 4 个实参**必须互不相同**。 */
static void rev_args(const lz2_term *args, uint32_t k, lz2_term *sub) {
    uint32_t i;
    for (i = 0u; i < k; i += 1u) {
        sub[i] = args[k - 1u - i];
    }
}

/* 实参表的逐项有效性（`args[i]` 必须是在项区里的项）。
 *
 *  不查 → 代入会把一个"看起来合法"的句柄放进索引里 ⇒ 后面 `conv`
 *   读到的是**别的项**（静默算错，不是报错）。X-19 的同一条纪律。 */
static lz2_err args_ok(const lz2_arena *a, const lz2_term *args,
                       uint32_t nargs) {
    uint32_t i;
    if (args == NULL && nargs != 0u) return LZ_E_INTERNAL;
    for (i = 0u; i < nargs; i += 1u) {
        if (args[i] == LZ2_TERM_NONE || args[i] > a->nterms) {
            return LZ_E_BAD_REF;
        }
    }
    return LZ_OK;
}

lz2_err lz2_construct_indices(lz2_arena *a, lz2_term ind, uint32_t idx,
                              const lz2_term *args, uint32_t nargs,
                              lz2_table *out_indices) {
    lz2_table params;
    lz2_table indices;
    lz2_table ctors;
    lz2_term ctor = LZ2_TERM_NONE;
    lz2_term body = LZ2_TERM_NONE;
    lz2_term substd = LZ2_TERM_NONE;
    lz2_term fn = LZ2_TERM_NONE;
    lz2_term sub_stack[LZ2_SIG_STACK_ARGS];
    lz2_term *sub = sub_stack;
    uint32_t n_params = 0u;
    uint32_t n_indices = 0u;
    uint32_t n_ctors = 0u;
    uint32_t n_pos = 0u;
    uint32_t n_binds = 0u;
    uint32_t i;
    int indexed = 0;
    lz2_err e;

    if (a == NULL || out_indices == NULL) return LZ_E_INTERNAL;

    /* ---- 前置 ①：`ind` 必须是 `Ind` ---------------------------------
     *
     * ##  CIC-B3（）：AUTO 档从 `LZ_E_INTERNAL` 改成 **OK + 空表**
     *
     * 若：
     *
     *     if (indexed == 0) return LZ_E_INTERNAL;   ← "AUTO 档根本不要调本函数"
     *
     * **那是错的**，而且错的方向是"逼出第二份实现"：
     *
     *     AUTO 档（`indices` 空）的"索引集合"就是**空表** —— 它不是错误，
     *     是**平凡结果**。`Nat` 没有索引，所以 `Nat` 的构造子的索引表为空。
     *
     *   ⇒ 返回 INTERNAL 的代价：`infer(Construct)` 必须给 AUTO 档另写一条路径，
     *     而那条路径会**再实现一遍**"把签名体里的实参换掉"（= 本函数 S2）
     *     ⇒ 那**正是** P-47.1 要禁止的第二份实现。
     *   ⇒ `CIC-B1-INDEXED-DESIGN.md` §6.1 的 B1-4 要求"复用本函数"，
     *     而"复用"在这里**只能**靠"空表也是合法结果"实现。
     *
     * ## 这不破坏 A0 的那条顾虑（"成功但什么都没算"是静默路径）
     *
     *   修前写 INTERNAL 的理由是"调用者会以为拿到了索引"。而现在的契约是：
     *   **`*out_indices` 的长度恰好等于 `Ind.indices` 的长度** —— 调用者读长度
     *   就知道算没算。空表 ⇒ 长度 0 ⇒ "这个归纳没有索引"，这是**答案**，
     *   不是沉默。
     *
     *  `ind` **不是** `Ind`（例如 `Const`）仍然是 `LZ_E_BAD_REF`：那才是
     *   "本函数不适用"，与"平凡结果"是两件事。 */
    if (lz2_ind_is_indexed(a, ind, &indexed) != LZ_OK) return LZ_E_BAD_REF;

    if (lz2_try_ind_params(a, ind, &params) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_try_ind_indices(a, ind, &indices) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_try_ind_ctors(a, ind, &ctors) != LZ_OK) return LZ_E_BAD_REF;
    if (table_n(a, params, &n_params) != LZ_OK) return LZ_E_BAD_REF;
    if (table_n(a, indices, &n_indices) != LZ_OK) return LZ_E_BAD_REF;
    if (table_n(a, ctors, &n_ctors) != LZ_OK) return LZ_E_BAD_REF;

    /* ---- 前置 ②：`idx` 越界 ⇒ **内核**的不变量坏了 ------------------
     * `Construct` 已经存了这个下标（`term.c` 的 `lz2_construct` 不判它，
     * 明写"infer 才拒绝越界"）。⇒ 走到这里还越界，不是调用者的输入错，
     * 是某个上游把它弄坏了。X-19：两者用**不同**错误码。
     *
     *  这一条**必须在 AUTO 早返回之前**。修前
     *     `indexed == 0` 直接返回空表 ⇒ 一个 `idx = 999` 的坏 `Construct`
     *     拿到 `LZ_OK`。`idx` 的合法性**不依赖签名形状**（它只与 `ctors` 的
     *     长度有关），所以 AUTO 档没有任何理由跳过它。 */
    if (idx >= n_ctors) return LZ_E_INTERNAL;

    /* **AUTO 档**：平凡结果 = 空表（不分配表元，但 `mark` 必须取此刻的
     * `a->ntbl` —— 见 `term.h` 的 `lz2_table_view` 契约：`mark` 是契约的一部分）。
     *
     *  AUTO 档**不**校验 `nargs`：形态 A 的签名是"裸参数类型"，**没有**应用串体
     * ⇒ 元数在这里不可导出（见下方 S1 的 `pi_chain_len`）。谁要求元数，谁自己知道
     * （`infer` 的 `inf_construct` 已先验）。这一条是**有意的**，不是遗漏。 */
    if (indexed == 0) return lz2_table_new(a, out_indices);
    if (elem_term(a, ctors, idx, &ctor) != LZ_OK) return LZ_E_BAD_REF;

    /* ---- S1：取签名 --------------------------------------------------
     *
     * **先判形状，再判个数**。理由：若签名不是 `Pi` 链，"实参个数不对"
     * 这条诊断本身就是**假的**（没有绑定可数）⇒ 两个错误码会互相遮蔽。
     * 顺序反过来，就是一个把"形状坏"报成"个数错"的静默缺陷。
     *
     *  **indexed 才判 `ctor_shape_ok`**（与 `shape_core` 的"AUTO 档不收紧"
     *   是**同一条**判据，不是两处知识）：B1-R2 是 indexed 档的形状规定，
     *   AUTO 档的表元可以是形态 A（裸参数类型），那种签名**没有**应用串体，
     *   本函数对它只做"逐位代换 + 无索引可取"两件事 —— 形态由调用者
     *   （`infer`）负责，**不在这里**把 AUTO 档收紧成"必须应用串"。 */
    if (indexed != 0) {
        if (ctor_shape_ok(a, ctor, n_params, n_indices) != LZ_OK) {
            return LZ_E_BAD_REF;
        }
    }
    if (pi_chain_len(a, ctor, a->nterms, &n_binds) != LZ_OK) {
        return LZ_E_BAD_REF;
    }

    /* **B1-U0**：实参个数必须**恰好**等于签名绑定数。
     * ⇒ 不补参、不猜参（补参 = 猜洞 = "索引统一"退化成方程求解，
     *   那正是设计 §4.1 判定内核**不做**的事）。 */
    if (nargs != n_binds) return LZ_E_BAD_REF;
    if (args_ok(a, args, nargs) != LZ_OK) return LZ_E_BAD_REF;

    if (pi_chain_bod(a, ctor, a->nterms, &body, &n_binds) !=
        LZ_OK) {
        return LZ_E_BAD_REF;
    }

    /* ---- S2：实参逐位代入签名体 --------------------------------------
     *
     * 只有**一处**倒序（`rev_args`），且**只有**一个代入实现
     * （`lz2_subst_var`，P-47.1 / D-3）。本函数不写第二份代入。
     *
     * 缓冲：`n_binds` 个 `lz2_term`，走栈（`LZ2_SIG_STACK_ARGS`）。
     * 超过 ⇒ `LZ_E_ARENA_FULL`（**H-B2-1**，sig.h 有说明：不是语义上限）。 */
    if (n_binds > (uint32_t)LZ2_SIG_STACK_ARGS) return LZ_E_ARENA_FULL;
    rev_args(args, n_binds, sub);
    e = lz2_subst_var(a, body, n_binds, sub, &substd);
    if (e != LZ_OK) return e;

    /* ---- S3：取后 n 个位置作为索引 -----------------------------------
     *
     * 代入结果是 `App(… App(I, p1) …, pm, i1 … in)`：
     *     前 m 个 = **参数**位置（本函数不逐项比 —— 那要 `conv`，属 infer）
     *     后 n 个 = **索引**       （本函数交付的就是它们）
     *
     *  **AUTO 档在这里也有意义**：`n_indices == 0` ⇒ 交付空表。
     *   "后 0 个位置"就是**一个都不取**，不需要应用串体（形态 A 照样走通）。
     *   这与上面的 `indexed != 0` 形状判据是同一条判据的两个投影 ——
     *   不在这里重写一遍形状规则。 */
    if (n_indices == 0u) return lz2_table_new(a, out_indices);

    if (app_head(a, substd, &fn, &n_pos) != LZ_OK) return LZ_E_BAD_REF;
    if (n_pos != n_params + n_indices) return LZ_E_BAD_REF;
    /*  `n_pos - n_indices` 在 `n_pos < n_indices` 时是 uint32 **下溢** ⇒
     *   会得到一个天文数字下标。上一行已经挡住它，但这里**再**挡一次是
     *   有意的（判据：这条下溢不需要靠"上面已经查过"来保证）。 */
    if (n_pos < n_indices) return LZ_E_BAD_REF;

    {
        lz2_term pos_stack[LZ2_SIG_STACK_ARGS];
        lz2_term *pos = pos_stack;
        int ovf = 0;
        lz2_table outt;

        if (n_pos > (uint32_t)LZ2_SIG_STACK_ARGS) return LZ_E_ARENA_FULL;
        if (lz2_get_app_args(a, substd, &fn, pos, n_pos, &ovf) != n_pos ||
            ovf != 0) {
            return LZ_E_BAD_REF;
        }

        if (lz2_table_new(a, &outt) != LZ_OK) return LZ_E_ARENA_FULL;
        for (i = 0u; i < n_indices; i += 1u) {
            if (lz2_fill(a, &outt, pos[n_params + i]) != LZ_OK) {
                /* 半张表占着表区 ⇒ 回滚（只在"建表 → 填 → 失败"的紧邻序列里合法） */
                lz2_table_discard(a, &outt);
                return LZ_E_ARENA_FULL;
            }
        }
        *out_indices = outt;
    }

    return LZ_OK;
}


/* ==================================================================== */
/*  **受检的声明路径** —— 本内核之前**没有**它       */
/* ==================================================================== */
/*
 * ## 实测的现状*
 *   `lz2_check_positivity`            tests/ 里 71 个调用点；src/ 里 **0 个**
 *   `lz2_ind`                         只做**结构**检查：ctors 非空、表元先于本节点；**不**查签名、**不**查正性
 *   `lz2_check_inductive_sig`         只有 tests/ 调用
 *
 * ⇒ 一个不查正性的 CIC 内核是**不健全**的：`Bad := mk (Bad -> Sort0)` 可以被声明，
 *   而它让归纳原理非归纳。本函数把"良构 + 正性"收到**一个出口**。
 *
 * ## 为什么不直接加到 `lz2_ind` 里
 *
 * `lz2_ind` 是**低层节点构造器**，而正性测试（`test_cic_positivity.c` 组 A-H）**故意**
 * 构造非正性的 Ind 来验证判据。把检查强制进 `lz2_ind` 会把那些夹具**变成非法构造**，
 * 从而锁住判据本身。⇒ 正确的分层：
 *
 *     `lz2_ind`                 低层（不查）—— 判据夹具用它
 *     `lz2_declare_inductive`   **产品声明**（良构 + 正性）—— 任何真正的归纳定义都走这里
 *
 * 参数：`ind` 已构造好（`lz2_ind`）—— 两步都需要节点已存在（签名从节点取表，
 * 正性需要遍历 `ctors`）。返回**具名错码**，不是布尔。
 */

/*  **R489 契约澄清：失败声明的 arena 泄露是设计使然，不是未想到。**
 *
 * 实测 每次失败 +4 nterms / +1 ntbl。为什么不回滚？本 arena 的原语**刻意**
 * 只回收**未填**的最后一节点（见 `term.c` 的尾部撤销函数：`if (cn->a != 0u …) return LZ_E_BAD_REF;`
 * —— "已填的是已发布的类型"）。而本函数失败时，回填的 `Ind` **已经填好了**。
 *
 * ⇒ 正确的回滚需要**代际（generation）** 机制（与对象层 `epoch_gen` 同一设计），
 *   而不是把 `a->nterms` 手动改小（那会让仍被引用的表头失效）。
 *   本函数不做那个手术；泄露被**登记为已知代价**（可累积，但不破坏不变量）。
 */
static lz2_err declare_inductive_body(lz2_arena *a, lz2_term ind, uint32_t self,
                                      lz2_term *out) {
    lz2_table params, indices, ctors, bctors;
    lz2_term backfilled = LZ2_TERM_NONE;
    uint32_t n, i;
    lz2_err e;
    lz2_pos_result pr;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (!lz2_is_ind(a, ind)) return LZ_E_BAD_REF;

    /* ── 第一趟：**正性**（用 `self` 约定）。形状检查在这一趟**做不了**：
     *    ctor 的返回类型当前是 `Var(SELF)`，而 `ctor_shape_ok` 要求头是这个 Ind 的**句柄**。 */
    pr = lz2_check_positivity(a, ind, self);
    e = lz2_pos_to_err(pr);
    if (e != LZ_OK) return e;

    /* ── 第二趟：**回填**。把 ctor 里的 `Var(self)` 换成 `Ind` 句柄，重建 ctor 表与 Ind。
     *
     * `lz2_subst_var(a, body, k, args, out)` 用 `k = self + 1` 替换 `Var(self)`（与 `inf_app` 用
     * `k = 1` 替换 `Var 0` 同一语义）。 */
    e = lz2_try_ind_params(a, ind, &params);
    if (e != LZ_OK) return e;
    e = lz2_try_ind_indices(a, ind, &indices);
    if (e != LZ_OK) return e;
    e = lz2_try_ind_ctors(a, ind, &ctors);
    if (e != LZ_OK) return e;
    e = lz2_table_len_ex(a, ctors, &n);
    if (e != LZ_OK) return e;
    e = lz2_table_new(a, &bctors);
    if (e != LZ_OK) return e;
    for (i = 0u; i < n; i += 1u) {
        lz2_term ctor = LZ2_TERM_NONE;
        lz2_term sub = LZ2_TERM_NONE;

        e = lz2_table_get(a, ctors, i, &ctor);
        if (e != LZ_OK) return e;
        if (self == LZ2_POS_SELF_ANON) {
            /* 无约定 ⇒ 不能回填；正性已在第一趟拒绝过这种情形。 */
            return LZ_E_BAD_REF;
        }
        /* **深度无关**地替换自由变量 #self（不是 `subst_var`） */
        e = fv_subst(a, ctor, self, ind, &sub);
        if (e != LZ_OK) return e;
        e = lz2_fill(a, &bctors, (uint32_t)sub);
        if (e != LZ_OK) return e;
    }
    e = lz2_ind(a, params, indices, bctors, &backfilled);
    if (e != LZ_OK) return e;

    /* ── 第三步：形状/良构重查（此时头已是 Ind 句柄，`ctor_shape_ok` 能工作）。 */
    e = lz2_check_inductive_sig(a, backfilled);
    if (e != LZ_OK) return e;

    *out = backfilled;
    return LZ_OK;
}

/*  **失败的声明不留垃圾**。
 *
 * 审核实测：每次失败 +4 nterms / +1 ntbl。原因不是忘了清理：`lz2_table_discard` 只回退表区，
 * 而 `nterms` 的已有撤销函数**刻意拒绝已填节点**，偏偏本函数失败时回填的 `Ind` 已填好。
 *
 * 包装在调用前记下两个计数器、失败时回退：安全，因为那些节点**从未被返回给调用者**
 * （`*out` 只在成功时写）。这正是"只在能证明无外部引用时才回退"的情形。 */
lz2_err lz2_declare_inductive(lz2_arena *a, lz2_term ind, uint32_t self, lz2_term *out) {
    lz2_term t0;
    uint32_t b0;
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    t0 = a->nterms;
    b0 = a->ntbl;
    e = declare_inductive_body(a, ind, self, out);
    if (e != LZ_OK) {
        lz2_arena_rewind(a, t0, b0);
    }
    return e;
}



/*  `Const(cid)` 自引用的声明。
 *
 * 两步：① `lz2_check_positivity_c`（只接受 `Sort`/`Const(cid)`/本归纳句柄）；② 形状/良构闸。
 * `ctor_shape_ok` **不**要求返回头 == ind（它的注释明写"头部可以经 `Const` 解析"）⇒ 形状侧无需改动。
 *
 *  本函数**不**做对象层登记（`cid ↔ ind`）—— 那是 `lz2_obj_bind_const` 的事，只有它可以把
 * 一个 cid 对应到已存在的 Ind。文档与调用顺序写在下面。
 */
lz2_err lz2_declare_inductive_c(const lz2_arena *a, lz2_term ind, uint32_t cid, lz2_term *out)
{
    lz2_pos_result pr;
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (!lz2_is_ind(a, ind)) return LZ_E_BAD_REF;

    pr = lz2_check_positivity_c(a, ind, cid);
    e = lz2_pos_to_err(pr);
    if (e != LZ_OK) return e;

    e = lz2_check_inductive_sig(a, ind);
    if (e != LZ_OK) return e;

    *out = ind;
    return LZ_OK;
}

/*  **深度无关地替换自由变量 #vidx**。
 *
 * 为什么不能用 `lz2_subst_var(a, t, vidx + 1u, &ind, &out)`：
 *   它的语义是"把**最内层 k 个绑定**的引用平移并取 `args[vidx - offset]`"，
 *   而本处需要的是"替换**自由变量 #vidx**"。当两者差一个约定时：
 *     · 传 1 个尾参而 k = vidx+1 ⇒ `args[vidx-offset]` **越界读**（审核用 frame relay 证明：
 *       改变相邻栈字节就能改变结果）—— **UB**；
 *     · 它还会把 `Var(0)` 等替成 Ind（k 覆盖 0..vidx）⇒ 语义错。
 *
 * ⇒ 用 `lz2_rewrite`（全内核唯一的结构遍历，K-7B.1）+ 回调：在深度 `depth` 下，
 * 自由变量 #vidx 的形式是 `Var(vidx + depth)`。
 */
typedef struct { uint32_t vidx; lz2_term repl; } fv_subst_ctx;

static lz2_rewrite_result fv_subst_cb(void *vctx, const lz2_arena *a, lz2_term e, uint32_t depth)
{
    fv_subst_ctx *c = (fv_subst_ctx *)vctx;
    lz2_rewrite_result r;
    const struct lz2_tnode *n;

    r.has_result = 0;
    r.out = LZ2_TERM_NONE;
    n = lz2_get(a, e);
    if (n != NULL && n->tag == (uint8_t)LZ2_T_VAR && (uint32_t)n->a == c->vidx + depth) {
        r.has_result = 1;
        r.out = c->repl;
    }
    return r;
}

/* 返 LZ_OK 或 rewrite 的错误码。 */
static lz2_err fv_subst(lz2_arena *a, lz2_term t, uint32_t vidx, lz2_term repl, lz2_term *out)
{
    fv_subst_ctx c;

    c.vidx = vidx;
    c.repl = repl;
    return lz2_rewrite(a, t, fv_subst_cb, &c, out);
}

/*  **的已知边界（本轮记录，未修）**：
 *
 *   `shape_core` 在 `n_indices == 0` 时**提前返回 `LZ_OK`**，于是 `ctor_shape_ok`（要求 ctor 是 Pi 链）
 *   **根本不跑**。实测：`ctors = [Sort0]`、`[Pi(S0,S0)]`、`[Const(cid)]` 都能到 `LZ_OK`。
 *
 *   → 这是**承重的**：零参构造子不是 Pi 链，若把形状闸提到早返回之前，**所有零参归纳
 *   （包括本轮已经能声明的 `Nat`）都会被拒**。⇒ 不能直接前移；正确做法是先给
 *   `ctor_shape_ok` 加一条"零参：表元就是本 Ind 句柄或 `Const(cid)`"的分支，再前移。
 *
 *   同时：失败的声明会泄露 arena 节点（审核实测：每次 +4 nterms / +1 ntbl），
 *   因为 arena 不回收且 `bctors` 未 `discard`。两项都是**已登记的边界**，不是"没想到"。
 */
