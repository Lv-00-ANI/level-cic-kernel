/* sig.c -- constructor signatures and index instantiation.
 *
 * WHAT THIS MODULE DOES
 *
 *   Given an `Ind` and a constructor index, reads that constructor's signature out of the
 *   inductive's table, checks its shape, and instantiates the family's indices for the
 *   arguments of a particular constructor application. It also provides the checked
 *   declaration path, which runs the positivity judgement and the shape rules together.
 *
 *   The first two operations look like bookkeeping and are not. An indexed inductive
 *   family has constructors whose types mention indices that the constructor itself does
 *   not bind; those are supplied at elimination time. Getting the substitution wrong does
 *   not produce an ill-formed type -- it produces a well-formed type about the wrong
 *   index, which then makes an elimination look justified when it is not.
 *
 * ZERO NEW ALGORITHMS
 *
 *   This file introduces no algorithms of its own. Substitution goes through the kernel's
 *   single substitution implementation; application spines are walked by the same accessor
 *   the rest of the kernel uses; tables are built by the same table primitives. What
 *   remains here is administrative: fetch the signature, reverse the parameter order,
 *   split the positions into parameters and indices, build a table.
 *
 *   The rule behind that: a second implementation of an operation is not cheaper than a
 *   call to the first one, and it is guaranteed to differ somewhere. Nothing here is
 *   exempt from that.
 *
 * ORDER IS PART OF THE CONTRACT
 *
 *   Signatures come back in one fixed order, and the caller that instantiates must respect
 *   it. The reversal of a signature's parameter list happens in one place here
 *   (`rev_args`), so that it cannot be applied twice or skipped -- both of which produce a
 *   type that is well formed and wrong. The reducer performs its own reversal when it
 *   strips lambdas, because it collects the spine from the outside in; the two reversals
 *   are not interchangeable, and neither may be dropped.
 *
 * WHAT THIS MODULE DOES NOT DECIDE
 *
 *   It does not implement the strict-positivity judgement and it does not elaborate a
 *   declaration's type. Positivity is decided in `posjudge.c`; here it is only invoked.
 *   The shape rules are this file's own, and they check that a stored constructor type has
 *   the form the instantiation expects, not that the declaration should have been allowed.
 *
 *   Keeping that separation is what lets the positivity check read only the declaration:
 *   if the shape rules also enforced admissibility, the two would each rely on the other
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

/* 从表元素取项：把句柄交给读者之前先确认它在项区内。
 *
 * 不能直接用 `lz2_table_get`：它只校验表（越界、坏链），不校验载荷是项句柄。而本模块
 * 的每条诊断都建立在"拿到的是个能读的项"之上 —— 读不懂的句柄会让 `lz2_is_pi` 之类的
 * 谓词静默返回 0，得到一个"看起来合法"的错误答案。
 *
 * 诚实边界：`v <= nterms` 只证明"它在项区内"，不证明"它被构造过"。 */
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
 * `n_cap` 是上限：超过即 `LZ_E_BAD_REF`（宁可拒绝，不截断 —— 截断会让"索引个数不对"
 * 这条错误换个原因报出来）。
 *
 * 链上每一层都必须是 `Pi`：`Lam` 不算（构造子没有计算内容）。本函数只在顶层看
 * 形状，从不读域；体的递归全部通过 `cur = bod` 完成，因此每走一层，`cur` 就多处在
 * 一条 binder 之下 —— 与 `lz2_subst_var(body, k, …)` 处理的那 k 层是同一组 k 层。 */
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

/* 数应用串的头部与位置个数，不收集位置。
 *
 * 不能用 `lz2_get_app_args(a, e, &fn, NULL, 0u, &ovf)` "只数个数"：它的契约是"`cap`
 * 是 `args` 的容量，满了即 OVERFLOW"，而 `args == NULL` 或 `cap == 0` 时它立刻返回
 * OVERFLOW ⇒ 那样写会把每一个应用串都判成溢出。
 *
 * ⇒ 数个数只有一种写法：自己沿 `a` 走一遍。 */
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
 * 本模块要求体必须是应用串：`Vec A 0` 与裸 `Vec` 的区别恰恰在参数个数，把裸 `Vec`
 * 当成"0 个索引"会静默放过一个索引个数错的定义。 */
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
/* ① 形状校验                                                     */
/* ------------------------------------------------------------------ */

/* 项的自由变量是否都落在 `n_binds` 个构造子绑定器之内（允许项内部自己的
 * binder 加深）。返回 1 = 全部在作用域内；0 = 有越界自由变量或形状无法确认。
 *
 * 标准 CIC 的索引实参是任意项，但只能是 params/fields 的函数；一个游离的
 * `Var 5` 会让结果类型指到声明之外。这里只做作用域检查，不做类型检查。 */
static int term_scope_ok(const lz2_arena *a, lz2_term t, uint32_t n_binds,
                         uint32_t depth, uint32_t budget) {
    const struct lz2_tnode *n;
    uint32_t i, len;

    if (budget == 0u) return 0;
    if (t == LZ2_TERM_NONE) return 0;
    n = lz2_get(a, t);
    if (n == NULL) return 0;
    switch ((lz2_tag)n->tag) {
    case LZ2_T_SORT:
    case LZ2_T_CONST:
    case LZ2_T_IND:
        return 1;
    case LZ2_T_VAR:
        return ((uint64_t)n->a < (uint64_t)n_binds + (uint64_t)depth) ? 1 : 0;
    case LZ2_T_APP:
        return term_scope_ok(a, (lz2_term)n->a, n_binds, depth, budget - 1u) &&
               term_scope_ok(a, (lz2_term)n->b, n_binds, depth, budget - 1u);
    case LZ2_T_PI:
    case LZ2_T_LAM:
        return term_scope_ok(a, (lz2_term)n->a, n_binds, depth, budget - 1u) &&
               term_scope_ok(a, (lz2_term)n->b, n_binds, depth + 1u,
                             budget - 1u);
    case LZ2_T_LETIN:
        return term_scope_ok(a, (lz2_term)n->a, n_binds, depth, budget - 1u) &&
               term_scope_ok(a, (lz2_term)n->b, n_binds, depth, budget - 1u) &&
               term_scope_ok(a, (lz2_term)n->c, n_binds, depth + 1u,
                             budget - 1u);
    case LZ2_T_CONSTRUCT: {
        lz2_table args;
        if (lz2_try_construct_args(a, t, &args) != LZ_OK) return 0;
        if (lz2_table_len_ex(a, args, &len) != LZ_OK) return 0;
        for (i = 0u; i < len; i += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, args, i, &v) != LZ_OK) return 0;
            if (!term_scope_ok(a, (lz2_term)v, n_binds, depth, budget - 1u)) {
                return 0;
            }
        }
        return 1;
    }
    case LZ2_T_CASE: {
        lz2_term m = LZ2_TERM_NONE, s = LZ2_TERM_NONE;
        lz2_table brs;
        if (lz2_try_case_motive(a, t, &m) != LZ_OK) return 0;
        if (lz2_try_case_scrut(a, t, &s) != LZ_OK) return 0;
        if (lz2_try_case_branches(a, t, &brs) != LZ_OK) return 0;
        if (!term_scope_ok(a, m, n_binds, depth, budget - 1u)) return 0;
        if (!term_scope_ok(a, s, n_binds, depth, budget - 1u)) return 0;
        if (lz2_table_len_ex(a, brs, &len) != LZ_OK) return 0;
        for (i = 0u; i < len; i += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, brs, i, &v) != LZ_OK) return 0;
            if (!term_scope_ok(a, (lz2_term)v, n_binds, depth, budget - 1u)) {
                return 0;
            }
        }
        return 1;
    }
    case LZ2_T_FIX: {
        lz2_table refs;
        if (lz2_try_fix_refs(a, t, &refs) != LZ_OK) return 0;
        if (lz2_table_len_ex(a, refs, &len) != LZ_OK) return 0;
        for (i = 0u; i < len; i += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, refs, i, &v) != LZ_OK) return 0;
            if (!term_scope_ok(a, (lz2_term)v, n_binds, depth, budget - 1u)) {
                return 0;
            }
        }
        return 1;
    }
    case LZ2_TAG_COUNT:
        return 0;
    }
    return 0;
}

/* 单条构造子签名的形状检查。
 *
 *     Pi 链（k 层）→ 体 = App(…(App(I, p1)…, pm), i1 … in)
 *
 * 三类拒绝：
 *   · 不是 `Pi` 链（表元本身是参数类型，没有返回类型）
 *   · 体不是应用串（没有参数或索引位置）
 *   · 位置个数 ≠ m + n（参数个数与索引个数对不上）
 *
 *  链的层数 k 与位置数 m+n 是两件事：
 *
 *       cons : Pi(A:Type). Pi(n:Nat). Pi(x:A). Pi(xs:Vec A n). Vec A (S n)
 *              └──────────── 4 层绑定 ────────────┘  └ 2 个位置 ┘
 *
 *   A 出现在返回类型里（参数位置），n 出现在索引位置里，而 x / xs 根本不出现 —— 这
 *   正是构造子签名的一般形态：一层绑定就是一个实参，多出来的实参只用于造值，不用于
 *   定索引。⇒ 绑定数可以任意大，与 m+n 无关；上限只能是"不许无限长"的防御值，此处用
 *   `a->nterms`（链的每层至少占一个节点）。
 *
 * 判据：
 *   · 链的每一层都是 `Pi`（走到不是 `Pi` 为止）
 *   · 走完之后那个"不是 `Pi` 的"项必须是应用串，即返回类型
 *   · 位置数恰好等于 m+n
 * ⇒ 绑定数由 `pi_chain_len` 单独给出，并与实参个数比对。 */
static lz2_err ctor_shape_ok(const lz2_arena *a, lz2_term ctor,
                             uint32_t n_params, uint32_t n_indices) {
    lz2_term body = LZ2_TERM_NONE;
    lz2_term fn = LZ2_TERM_NONE;
    uint32_t n_binds = 0u;
    uint32_t n_pos = 0u;

    /* 标准 CIC：绑定器只要求覆盖 params；零参数族允许零绑定器的构造子
     * （此时 ctor 直接是返回类型应用串）。 */
    if (pi_chain_bod(a, ctor, a->nterms, &body, &n_binds) != LZ_OK) {
        return LZ_E_BAD_REF;
    }
    if (n_binds < n_params) return LZ_E_BAD_REF;
    (void)n_binds;   /* 绑定数不在这里约束：字段绑定器任意多 */

    /* ② 体是应用串 */
    if (app_head(a, body, &fn, &n_pos) != LZ_OK) return LZ_E_BAD_REF;
    /* 头部是归纳族本身的引用（`Ind` 项或 `Const`）。不要求 `fn == ind`：构造子签名
     * 可以引用另一个 `Ind`（参数类型里出现别的归纳），返回类型的头部也可以经 `Const`
     * 解析。"返回类型是不是本族"属于推断层。 */
    if (fn == LZ2_TERM_NONE) return LZ_E_BAD_REF;

    /* ③ 位置个数 = 参数 + 索引，恰好 */
    if (n_pos != n_params + n_indices) return LZ_E_BAD_REF;

    /* ④ 前 `n_params` 个位置项必须逐位是签名前 `n_params` 个绑定本身。
     *
     *     pos[j] = Var(n_binds - 1 - j)          （j = 0 … n_params-1）
     *
     * 为什么需要：③ 只数了个数。"前 m 个位置是参数"是约定，不是被验证的事实。而
     * `infer(Case)` 要把 scrut 的实参填进参数位置，那一步用"签名前 m 个绑定"代表这一
     * 族的 m 个参数。若签名写成
     *     Pi(p : A). Pi(i : Nat). Vec  i  p          （参数与索引交错）
     * 个数照样是 m+n = 2，"前 m 个是参数"却不成立：p 其实在索引位置 ⇒ 消除时会用错绑定，
     * 把刚性的位置当成模式变量 ⇒ 假 YES。
     *
     * 方向：不成立即 `LZ_E_BAD_REF`，在构造时当场拒绝 —— 坏形状不许先进 arena。这是
     * 变窄的动作，不会放过原本被拒的输入，也不会接受本应被拒的输入。
     *
     * 解引用序（本仓的 de Bruijn 约定）：签名是 `Pi x1. Pi x2. … Pi xk. R`，x1 最外层
     * ⇒ 在 R 里 x1 = Var(k-1)、x2 = Var(k-2)、…、xk = Var(0)。因此第 j 个参数（j 从 0
     * 数，与 `Construct.args[0]` 同序）是 Var(n_binds - 1 - j)。这与 `rev_args` 以及
     * `argcheck.c` 的实参顺序是同一条约定，不是第三份知识。
     *
     * `n_binds` 是整条链的层数（含只在造值里出现的 x / xs），而位置项只引用其中的前 m
     * 个 ⇒ 用 `n_binds` 定位，用 `n_params` 限个数。 */
    {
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
        /* 索引实参可以是任意计算项，但自由变量必须落在构造子绑定器之内。 */
        for (j = n_params; j < n_pos; j += 1u) {
            if (!term_scope_ok(a, pos[j], n_binds, 0u, 256u)) {
                return LZ_E_BAD_REF;
            }
        }
    }

    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* 形状校验的两个入口                                                  */
/* ------------------------------------------------------------------ */

/*  形状规则的唯一实现：吃三张表，不要求 `Ind` 已存在。
 *
 * 两个入口，两种时机：
 *
 *     `lz2_ind_indexed`          构造时 —— `Ind` 节点还没建，只有三张表
 *     `lz2_check_inductive_sig`  校验时 —— `Ind` 已存在，三张表从节点里取
 *
 * 若规则写在"吃 `Ind`"那一侧，构造时就必须先建节点再校验（坏形状会先进 arena），或者
 * 再写一份吃表的（第二份实现）。⇒ 规则写在这一侧，两个入口都只负责把表凑齐。 */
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

    /*  **`ctors` 可以为空**：标准 CIC 的 `Inductive Empty : Type :=` 是合法声明。
     *
     *  曾经在这里拒绝零构造子，理由是"下面的循环一次也不进 ⇒ 看起来验过了"。
     *  零构造子合法之后那条理由不再成立 —— 没有构造子，就没有形状需要校：这是
     *  **空真**，不是静默放行。它是否是一份**完整**声明由 arity 决定
     *  （`lz2_ind_wellformed`：空 ctors + 未声明 arity = 半成品），不归本函数管。
     *
     *  ⇒ 三个构造入口（`lz2_ind`、`lz2_ind_decl`、`lz2_ind_set_tables`）与两个
     *  形状入口（`lz2_ind_indexed`、`lz2_check_inductive_sig`，都走本函数）
     *  现在对空构造子表给同一个答案：形状层放行。 */

    /*  索引表为空时不加形状规则（`ctor_shape_ok` 不跑）。这是"不收紧"的唯一实现位置，
     * 两个入口都经过这里。
     *
     * 两种表元形态在表示层无法区分：
     *   · 形态 A：表元是构造子的参数类型，没有返回类型；
     *   · 形态 B：表元是完整的构造子类型，末尾是返回类型。
     *
     * 一条"构造子的余域必须是本归纳"的检查不能放在这里：形态 A 的表元余域本来就是
     * `Sort`；形态 B 在构造时的头部是 `self` 哨兵（`Var(self)`），也不是 `Ind` 句柄。
     * 两种形态都必然违反它。⇒ 该规则属于节点已存在之后的环节（`infer` 与受检声明
     * 路径），不属于形状校验。
     *
     * ⇒ 这个早返回是承重的，不是遗漏：零参构造子（其表元就是本归纳或一个
     * `Const`）不是 `Pi` 链，把形状闸提到它之前会拒绝所有零参归纳（包括 `Nat`）。
     * 正确做法是先给 `ctor_shape_ok` 加一条"零参：表元就是本 `Ind` 句柄或
     * `Const(cid)`"的分支，再前移。 */
    /*  三张表的载荷都要拒 `NONE(0)`，且这件检查必须在下面那个早返回之前完成。
     *
     * `0` 不是"空表元"，而是一个不存在的项；`table_pre_ok` 只比较次序，因此 0 能过
     * 构造闸，直到下游才被别的函数拒 —— 同一个项在一个入口被拒、在另一个入口被放行。 */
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

    /*  `ctors` 的载荷检查同样在早返回之前：否则"索引表为空"这一档会跳过它，同一个
     * `Ind` 在构造闸与 `lz2_ind_wellformed` 之间得到相反的答案。 */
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
            /*  `ctor_shape_ok` 的资源错（`ARENA_FULL`）不能被塌成 `BAD_REF`：缓冲不够
             * 与"形状错"是两种不同的失败，混用会让调用者去改对的代码。 */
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

    /* 规则只有一处（`shape_core`）：本函数只负责从节点里取三张表。
     * 若要加一条检查，请加在 `shape_core` —— 否则构造路径会绕过它，两个入口规则不同
     * 即其中一个是假的。 */
    return shape_core(a, params, indices, ctors);
}

/* ------------------------------------------------------------------ */
/* `lz2_ind_indexed`：校验 → 转调 `lz2_ind`                            */
/* ------------------------------------------------------------------ */

lz2_err lz2_ind_indexed(lz2_arena *a, lz2_table params, lz2_table indices,
                        lz2_table ctors, lz2_term *out) {
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;

    /* 先校验，后建节点（`lz2_ind` 自己也是这个顺序：见 term.c 的注释
     * "若先分配再检查，失败时 arena 里会留下一个孤儿表头"）。 */
    {
        /*  原样传出。`shape_core` 的 `ARENA_FULL`（缓冲不够）不能被折成 `BAD_REF`
         * （"你的形状错"）。 */
        lz2_err e = shape_core(a, params, indices, ctors);

        if (e != LZ_OK) return e;
    }

    /* 建节点只有 `lz2_ind` 一处（表头 / flags / 先于本节点）。 */
    return lz2_ind(a, params, indices, ctors, out);
}

/* ------------------------------------------------------------------ */
/* ② 索引实例化                                                       */
/* ------------------------------------------------------------------ */

/* 数一条 `Pi` 链的层数。
 *
 * 用途：实参个数的目标是"链的层数"，而链的层数在体里读不到（体只看见自己）。
 * ⇒ 单独走一遍链，使"个数不对"能报在正确的位置上。
 *
 * 本函数不校验域类型是否良构（那是推断层的事）。它只数层。 */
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

/*  倒序：把调用者的正序实参翻成 `lz2_subst_var` 要的顺序。
 *
 *     args[0]   ↔ Pi 链最外层 x1 ↔ 体里的 Var(k-1)
 *     args[k-1] ↔ 最内层 xk      ↔ 体里的 Var(0)
 *     `lz2_subst_var` 的契约：Var(i) ⇒ sub[i]   ⇒   sub[i] = args[k-1-i]
 *
 * 与 β 归约的方向关系是反的：β 在语法树里拿到的实参是 `App(App(f,a1),a2)` 的顺序，
 * 而代入器要倒序，于是归约器在剥离 λ 层时就地翻转；本函数的调用者给的是正序
 * （`args[0] ↔ x1`，与 `Construct.args` 同序），同一个转换由本函数做。两个入口的自然
 * 顺序不同，而代入器只有一个契约 ⇒ 翻转落在"离数据最近、知道顺序的那一侧"。
 * `subst.c` / `subst.h` 不动：它们与 Lean 的 `instantiate` 对齐，动它会把 β 与 ζ 一起
 * 改坏。
 *
 * 判据：把 `rev_args` 换成恒等，`test_indexed.c` 里那条 4 个实参两两不同的实例会立刻
 * 变红 —— 它断言的索引是 `S n`，错序会得到 `S xs` 或 `S A`。这正是那些实参必须互不
 * 相同的原因。 */
static void rev_args(const lz2_term *args, uint32_t k, lz2_term *sub) {
    uint32_t i;
    for (i = 0u; i < k; i += 1u) {
        sub[i] = args[k - 1u - i];
    }
}

/* 实参表的逐项有效性：`args[i]` 必须是在项区里的项。
 *
 * 不查的后果：代入会把一个"看起来合法"的句柄放进索引里，后面读到的是别的项 —— 静默
 * 算错，不是报错。 */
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
     * 索引表为空（AUTO 档）不是错误，而是平凡结果：这一档的索引集合就是空表。`Nat`
     * 没有索引，所以它的构造子的索引表为空。
     *
     * 返回错误码的代价是逼出第二份实现：`infer(Construct)` 就得给这一档另写一条"把
     * 签名体里的实参换掉"的路径，而那正是本模块要禁止的第二份实现。
     *
     * 这也不等于"成功但什么都没算"：本函数的契约是"`*out_indices` 的长度恰好等于
     * `Ind.indices` 的长度"，调用者读长度就知道算没算。空表 ⇒ 长度 0 ⇒"这个归纳没有
     * 索引"，这是答案，不是沉默。
     *
     * `ind` 不是 `Ind`（例如 `Const`）仍然是 `LZ_E_BAD_REF`：那是"本函数不适用"，与
     * "平凡结果"是两件事。 */
    if (lz2_ind_is_indexed(a, ind, &indexed) != LZ_OK) return LZ_E_BAD_REF;

    if (lz2_try_ind_params(a, ind, &params) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_try_ind_indices(a, ind, &indices) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_try_ind_ctors(a, ind, &ctors) != LZ_OK) return LZ_E_BAD_REF;
    if (table_n(a, params, &n_params) != LZ_OK) return LZ_E_BAD_REF;
    if (table_n(a, indices, &n_indices) != LZ_OK) return LZ_E_BAD_REF;
    if (table_n(a, ctors, &n_ctors) != LZ_OK) return LZ_E_BAD_REF;

    /* ---- 前置 ②：`idx` 越界 ⇒ 内核的不变量坏了 ---------------------
     * `Construct` 已经存下了这个下标，而 `lz2_construct` 不判它（明写"越界由 infer
     * 拒绝"）。⇒ 走到这里还越界，不是调用者的输入错，是某个上游把它弄坏了。
     *
     *  这一条必须在 AUTO 早返回之前：`idx` 的合法性只与 `ctors` 的长度有关，不依赖签名
     *  形状，所以 AUTO 档没有理由跳过它。 */
    if (idx >= n_ctors) return LZ_E_INTERNAL;

    /* AUTO 档：平凡结果 = 空表（不填任何表元，但 `mark` 必须取此刻的 `a->ntbl` ——
     * `mark` 是 `lz2_table_view` 契约的一部分）。
     *
     * AUTO 档不校验 `nargs`：形态 A 的签名是"裸参数类型"，没有应用串体 ⇒ 元数在这里
     * 不可导出。谁需要元数，谁自己知道（`infer` 的 `inf_construct` 已先验）。这一条是
     * 有意的，不是遗漏。 */
    if (indexed == 0) return lz2_table_new(a, out_indices);
    if (elem_term(a, ctors, idx, &ctor) != LZ_OK) return LZ_E_BAD_REF;

    /* ---- S1：取签名 --------------------------------------------------
     *
     * 先判形状，再判个数：若签名不是 `Pi` 链，"实参个数不对"这条诊断本身就是假的
     * （没有绑定可数）⇒ 两个错误码会互相遮蔽，把"形状坏"报成"个数错"。
     *
     * 只有 indexed 档判 `ctor_shape_ok`，这与 `shape_core` 的"索引表为空不收紧"是同一
     * 条判据，不是两处知识：AUTO 档的表元可以是形态 A，那种签名没有应用串体，本函数
     * 对它只做"逐位代换 + 无索引可取"两件事；形态由调用者负责。 */
    if (indexed != 0) {
        if (ctor_shape_ok(a, ctor, n_params, n_indices) != LZ_OK) {
            return LZ_E_BAD_REF;
        }
    }
    if (pi_chain_len(a, ctor, a->nterms, &n_binds) != LZ_OK) {
        return LZ_E_BAD_REF;
    }

    /* 实参个数必须恰好等于签名绑定数：不补参、不猜参。
     * 补参等于猜洞，会把索引统一退化成方程求解，而判定内核不解方程。 */
    if (nargs != n_binds) return LZ_E_BAD_REF;
    if (args_ok(a, args, nargs) != LZ_OK) return LZ_E_BAD_REF;

    if (pi_chain_bod(a, ctor, a->nterms, &body, &n_binds) !=
        LZ_OK) {
        return LZ_E_BAD_REF;
    }

    /* ---- S2：实参逐位代入签名体 --------------------------------------
     *
     * 只有一处倒序（`rev_args`），且只有一个代入实现（`lz2_subst_var`）。本函数不写
     * 第二份代入。
     *
     * 缓冲：`n_binds` 个 `lz2_term`，走栈（`LZ2_SIG_STACK_ARGS`）；超过即
     * `LZ_E_ARENA_FULL` —— 那是缓冲上限，不是语义上限。 */
    if (n_binds > (uint32_t)LZ2_SIG_STACK_ARGS) return LZ_E_ARENA_FULL;
    rev_args(args, n_binds, sub);
    e = lz2_subst_var(a, body, n_binds, sub, &substd);
    if (e != LZ_OK) return e;

    /* ---- S3：取后 n 个位置作为索引 -----------------------------------
     *
     * 代入结果是 `App(… App(I, p1) …, pm, i1 … in)`：
     *     前 m 个 = 参数位置（本函数不逐项比 —— 那需要定义相等，属 infer）
     *     后 n 个 = 索引     （本函数交付的就是它们）
     *
     * AUTO 档在这里也有意义：`n_indices == 0` ⇒ 交付空表。"后 0 个位置"就是一个都不
     * 取，不需要应用串体，形态 A 照样走通。 */
    if (n_indices == 0u) return lz2_table_new(a, out_indices);

    if (app_head(a, substd, &fn, &n_pos) != LZ_OK) return LZ_E_BAD_REF;
    if (n_pos != n_params + n_indices) return LZ_E_BAD_REF;
    /*  `n_pos - n_indices` 在 `n_pos < n_indices` 时是无符号下溢 ⇒ 会得到一个天文数字
     * 下标。上一行已经挡住，这里再挡一次是有意的：这条下溢不依赖"上面已经查过"。 */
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
/*  受检的声明路径                                                  */
/* ==================================================================== */
/*
 * `lz2_ind` 只做结构检查：表元先于本节点（`ctors` 可以为空 —— 零构造子合法）。
 * 它不查签名形状，也不查正性。
 * 一个不查正性的内核是不健全的：`Bad := mk (Bad -> Sort0)` 可以被声明，而它让归纳原理
 * 非归纳。本函数把"良构 + 正性"收到一个出口。
 *
 * 为什么不直接加到 `lz2_ind` 里：`lz2_ind` 是低层的节点构造器，而判据故意构造非正性的
 * `Ind` 来验证正性检查；把检查强制进 `lz2_ind` 会把那些夹具变成非法构造，从而锁住判据
 * 本身。⇒ 分层：
 *
 *     `lz2_ind`                 低层（不查）—— 判据夹具用它
 *     `lz2_declare_inductive`   产品声明（良构 + 正性）—— 真正的归纳定义走这里
 *
 * 参数：`ind` 已构造好 —— 两步都需要节点已存在（签名从节点取表，正性要遍历 ctors）。
 * 返回具名错误码，不是布尔。
 */

/*  本函数失败时不自行回滚：arena 不回收已填节点，而失败时回填的 `Ind` 已经填好。
 *
 * 回滚由包装函数 `lz2_declare_inductive` 完成（调用前后记下两个计数器，失败时回退），
 * 安全性来自"那些节点从未被返回给调用者" —— `*out` 只在成功时写。 */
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

    /* 第一趟：正性（用 `self` 约定）。形状检查在这一趟做不了：ctor 的返回类型此时是
     * `Var(self)` 哨兵或参数类型，都不是这个 `Ind` 的句柄。 */
    pr = lz2_check_positivity(a, ind, self);
    e = lz2_pos_to_err(pr);
    if (e != LZ_OK) return e;

    /* 第二趟：回填。把 ctor 里的 `Var(self)` 换成 `Ind` 句柄，重建 ctor 表与 `Ind`。
     *
     * 替换必须深度无关（`fv_subst`）：自由变量 #self 在深度 d 处的形式是
     * `Var(self + d)`，而 `lz2_subst_var` 替换的是最内层的连续块，两者不是一回事。 */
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
        /* 深度无关地替换自由变量 #self（不是 `subst_var`） */
        e = fv_subst(a, ctor, self, ind, &sub);
        if (e != LZ_OK) return e;
        e = lz2_fill(a, &bctors, (uint32_t)sub);
        if (e != LZ_OK) return e;
    }
    e = lz2_ind(a, params, indices, bctors, &backfilled);
    if (e != LZ_OK) return e;

    /* 第三步：形状与良构重查。此时头部已是 `Ind` 句柄，`ctor_shape_ok` 可以工作。 */
    e = lz2_check_inductive_sig(a, backfilled);
    if (e != LZ_OK) return e;

    *out = backfilled;
    return LZ_OK;
}

/*  失败的声明不留垃圾。
 *
 * `lz2_table_discard` 只回退表区，而 `nterms` 的撤销函数刻意拒绝已填节点 —— 偏偏本函数
 * 失败时回填的 `Ind` 已经填好。包装因此在调用前记下两个计数器、失败时回退：安全性来自
 * "那些节点从未被返回给调用者"（`*out` 只在成功时写）。 */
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
 * 两步：① `lz2_check_positivity_c`（只接受 `Sort` / `Const(cid)` / 本归纳句柄）；
 * ② 形状与良构闸。`ctor_shape_ok` 不要求返回头等于 `ind`（头部可以经 `Const` 解析）
 * ⇒ 形状侧无需改动。
 *
 * 本函数不做对象层登记（`cid ↔ ind`）—— 那是 `lz2_obj_bind_const` 的事，只有它可以把
 * 一个 cid 对应到一个已存在的 `Ind`。 */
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

/*  深度无关地替换自由变量 #vidx。
 *
 * 为什么不能用 `lz2_subst_var(a, t, vidx + 1u, &ind, &out)`：它替换的是"最内层 k 个
 * 绑定的引用"，并按 `args[vidx - offset]` 取替换项；而本处要的是"替换自由变量 #vidx"。
 * 两者差一个约定，后果是：
 *   · 只传一个尾参而 `k = vidx + 1` ⇒ 越界读；
 *   · 它还会把 `Var 0` 等一并替换成 `Ind`（k 覆盖 0..vidx）⇒ 语义错。
 *
 * ⇒ 用 `lz2_rewrite`（全内核唯一的结构遍历）加回调：在深度 `depth` 下，自由变量
 * #vidx 的形式是 `Var(vidx + depth)`。 */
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


