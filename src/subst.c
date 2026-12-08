/* subst.c -- capture-avoiding substitution and de Bruijn shifting.
 *
 * WHAT THIS MODULE DOES
 *
 *   Replaces the innermost k free variables of a term by k terms, and shifts every free
 *   variable above that block down by k. It also provides the two shifts that move a term
 *   under a binder (`lift`) or out from under one (`lower`), the budgeted closedness test
 *   that lets a shift skip a copy it could not affect, and a conservative occurrence test
 *   for one index.
 *
 * WHY THE REPLACED BLOCK AND THE REST CANNOT BE HANDLED SEPARATELY
 *
 *   The replaced block occupies the k innermost levels, so removing it removes k levels:
 *   an index above the block must be decremented by k even though its term was not
 *   touched. A substitution that rewrites only the block produces terms that are
 *   individually well formed and jointly wrong; the error appears later, as a variable
 *   that refers to a binder which no longer exists, or to one which did not exist before.
 *
 *   This is why replacement and shifting are one traversal: the decision is per index, and
 *   a caller that performs only one of the two has performed neither.
 *
 * ONE IMPLEMENTATION OF SUBSTITUTION
 *
 *   There is exactly one, and it is here. No other file computes an index shift: beta,
 *   zeta, signature instantiation and every local-context move call into this file.
 *   Substitution is the operation whose corner cases -- shadowing, capture, shifting
 *   across a binder -- are the ones hardest to test and easiest to write twice; a second
 *   copy would eventually differ, and the difference would surface far from its cause.
 *
 * CLOSED TERMS ARE RETURNED UNCHANGED
 *
 *   Shifting a term with no free variables is the identity, so it returns the same handle
 *   without allocating. This is not only an optimisation: a term proven closed is shifted
 *   without a traversal, so the operation cannot fail on it for depth reasons.
 *
 *   The test is budgeted and depth-bounded. When closedness cannot be established within
 *   the budget, or the term nests deeper than the structural depth bound, the term is
 *   treated as open and shifted normally: the worst outcome is the work that would have
 *   been done anyway, never a wrong answer.
 *
 * FAILURES ARE REPORTED, NOT SWALLOWED
 *
 *   A substitution callback can fail (arena exhausted, depth exceeded). That failure is
 *   propagated to the caller rather than being absorbed into a partially substituted term.
 *   A half-substituted term is well formed enough to be used, which is precisely why it
 *   must not be returned.
 */

#include "subst.h"

#ifndef LZ2_FREE_NONE
#define LZ2_FREE_NONE ((uint16_t)0xFFFFu)
#endif
#include "rewrite.h"

/* lift 的上下文：位移量与第一个失败。
 *
 * `lz2_rewrite_fn` 的返回类型是 `lz2_rewrite_result { has_result, out }`，没有错误
 * 通道。回调里的分配失败于是只能表现为"这个节点不改"，未位移的 Var 被留下，产出一个
 * 错误但自洽的项。因此失败记进上下文，由入口函数检查并返回。
 *
 * 这不改 `lz2_rewrite_fn` 的签名（那会触动所有调用点），代价是入口函数必须记得检查
 * `err`。 */
typedef struct { uint32_t d; lz2_err err; } lift_ctx;

static lz2_rewrite_result lift_cb(void *c, const lz2_arena *a, lz2_term e,
                                  uint32_t depth) {
    lift_ctx *lc = (lift_ctx *)c;
    lz2_rewrite_result r;
    r.has_result = 0;
    r.out = e;
    {
        /* 守卫与取值合并：`lz2_try_bvar_idx` 一次回答"是不是 Var"与"下标是多少"。 */
        uint32_t i = 0u;
        if (lz2_try_bvar_idx(a, e, &i) == LZ_OK && i >= depth) {
            /* 只提升自由变量 */
            lz2_term nv = LZ2_TERM_NONE;
            lz2_err e2 = lz2_var((lz2_arena *)a, i + lc->d, &nv);
            if (e2 == LZ_OK) {
                r.has_result = 1;
                r.out = nv;
            } else if (lc->err == LZ_OK) {
                /* 不能静默：记下首个失败，由入口函数返回。 */
                lc->err = e2;
            }
        }
    }
    return r;
}

typedef struct {
    const lz2_term *args;
    uint32_t        n;
    lz2_err         err;   /* 回调里的第一个失败（见 lift_ctx：引擎没有错误通道） */
} sub_ctx;

static lz2_rewrite_result sub_cb(void *c, const lz2_arena *a, lz2_term e,
                                 uint32_t offset) {
    sub_ctx *sc = (sub_ctx *)c;
    lz2_rewrite_result r;

    r.has_result = 0;
    r.out = e;

    {
        /* 守卫与取值合并，同 `lift_cb`。 */
        uint32_t vidx = 0u;
        if (lz2_try_bvar_idx(a, e, &vidx) != LZ_OK) return r;
        uint32_t s1 = offset;      /* 块从"相对当前深度的第 0 层"开始，绝对下标是 offset */

        if (vidx < s1) return r;   /* 更内层的绑定，不动 */

        if (vidx < s1 + sc->n) {
            /* 命中：args[vidx - s1]，再 lift(offset) */
            lz2_term lifted = LZ2_TERM_NONE;
            lift_ctx lc;
            lz2_err e2;

            /* `offset == 0` 时插入项无需位移：返回原句柄，不重建。
             *
             * 无条件走 `lz2_rewrite` 会重建整个插入项（`Fix` 的五个字段与它的表都会
             * 重新分配）⇒ 每次展开都把递归位置上的 `Fix` 换成新句柄，同一项在两次
             * 相同归约之后不再共享。
             *
             * 这与 `lz2_lift` 的 `d == 0` 早退是同一条语义；此处直接调用引擎，绕过了
             * 那个早退，所以必须自己判一次。 */
            if (offset == 0u) {
                r.has_result = 1;
                r.out = sc->args[vidx - s1];
                return r;
            }
            lc.d = offset;
            lc.err = LZ_OK;          /* 必须先初始化：入口把 0 当作没有失败 */
            e2 = lz2_rewrite((lz2_arena *)a, sc->args[vidx - s1],
                             lift_cb, &lc, &lifted);
            if (e2 == LZ_OK) e2 = lc.err;
            if (e2 == LZ_OK) {
                r.has_result = 1;
                r.out = lifted;
            } else if (sc->err == LZ_OK) {
                /* 静默放弃 = 产出未替换的 Var = 错误项。
                 * 记下首个失败，由 `lz2_subst_var` 返回。 */
                sc->err = e2;
            }
        } else {
            /* 不命中：降 n */
            lz2_term nv = LZ2_TERM_NONE;
            lz2_err e2 = lz2_var((lz2_arena *)a, vidx - sc->n, &nv);
            if (e2 == LZ_OK) {
                r.has_result = 1;
                r.out = nv;
            } else if (sc->err == LZ_OK) {
                sc->err = e2;
            }
        }
    }
    return r;
}

lz2_err lz2_subst_var(lz2_arena *a, lz2_term body, uint32_t k,
                      const lz2_term *args, lz2_term *out) {
    sub_ctx sc;
    lz2_err e;
    if (a == NULL || args == NULL || out == NULL) return LZ_E_INTERNAL;
    if (k == 0u) { *out = body; return LZ_OK; }
    sc.args = args;
    sc.n = k;
    sc.err = LZ_OK;
    e = lz2_rewrite(a, body, sub_cb, &sc, out);
    /* 引擎成功但回调失败仍是失败：`ARENA_FULL` 之类被回调记在 `sc.err` 里，引擎
     * 看不到它。此处返回 `LZ_OK` 会交出一个含未替换 Var 的项。 */
    if (e != LZ_OK) return e;
    return sc.err;
}

/* ------------------------------------------------------------------ */
/* lift（公开入口）                                                */
/* ------------------------------------------------------------------ */

/* 语义与 `lift_cb` 相同（复用同一个回调，不另写一份）：
 *
 *   Var i, i >= depth（自由）                      ⇒  Var (i + d)
 *   其余（含 Sort、Const、受当前 binder 绑住的 Var） ⇒  原样
 *
 * `depth` 由 `lz2_rewrite` 维护：进入 `Pi` / `Lam` / `LetIn` 的体时加一，域不动。
 * 这正是 Lean 的 `lower_loose_bvars` / `has_loose_bvar` 所用的 offset 语义。
 *
 * 用途：把类型项放进"新的一层绑定之下"时，它里面的自由 Var 必须整体加一，否则会
 * 指向相邻的绑定：
 *
 *     放入前 sp = k：Var 0 … Var (k-1) 指第 1 … k 层
 *     放入后 sp = k+1：同一个绑定现在是 Var 1 … Var k
 *
 * 不 lift 就是静默错位：不报错、类型照常返回，只是指错了对象。
 *
 * 边界：`d == 0` 是恒等（返回原句柄，不遍历）；资源不足（arena 满、深度超限）必须
 * 原样传出。 */

/*  闭项的 lift 是恒等，不应复制。
 *
 * `lift` 只改自由 `Var i`（`i >= depth`）。一个没有自由 Var 的项，其位移结果与原项
 * 逐节点相同 ⇒ 可以直接返回同一句柄。
 *
 * 这不是微优化：`theta.c` 每进一层 binder 都把域项存入上下文，若每层都复制整棵剩余
 * 树，嵌套 Π 的代价是 Θ(n²)；闭项短路把它变成 Θ(n)。
 *
 * 扫描本身是 O(n) 时间、零分配，且不改任何项。它单独成函数，因为调用者也需要单独
 * 问这个问题（`theta.c` 在调用 lift 之前就问一次，省掉的是整次调用）。 */
int lz2_term_is_closed(const lz2_arena *a, lz2_term t, uint32_t depth, uint32_t *budget)
{
    const struct lz2_tnode *n;
    uint32_t idx;

    if (t == LZ2_TERM_NONE) return 1;
    if (budget == NULL || *budget == 0u) return 0;   /* exhausted => not proven closed */
    if (depth > LZ2_MAX_STRUCT_DEPTH) return 0;      /* the audit's stack overflow, gated */
    *budget -= 1u;
    n = lz2_get(a, t);
    if (n == NULL) return 0;

    switch ((lz2_tag)n->tag) {
    case LZ2_T_SORT:
        return 1;
    case LZ2_T_CONST:
        return 1;
    case LZ2_T_VAR:
        /* `a` is the de Bruijn INDEX, never a child */
        return ((uint32_t)n->a < depth) ? 1 : 0;

    case LZ2_T_PI:
    case LZ2_T_LAM:
        /* a = domain @ the SAME depth; b = body @ depth+1; c = binder NAME (a scalar) */
        return lz2_term_is_closed(a, (lz2_term)n->a, depth, budget) &&
               lz2_term_is_closed(a, (lz2_term)n->b, depth + 1u, budget);

    case LZ2_T_APP:
        /*  应用的闭性由两个子项决定。
         *
         * 缺这一条会让所有含应用的闭项都判"未证明"：`List A` / `Vec A n` 这类现实
         * 类型全是应用串，于是每层 binder 都复制一次，短路等于失效。方向是安全的
         * （只是没有捷径），但代价正是这条捷径要消除的。 */
        return lz2_term_is_closed(a, (lz2_term)n->a, depth, budget) &&
               lz2_term_is_closed(a, (lz2_term)n->b, depth, budget);

    case LZ2_T_LETIN:
        /* a = type @ depth; b = value @ depth; c = body @ depth+1 */
        return lz2_term_is_closed(a, (lz2_term)n->a, depth, budget) &&
               lz2_term_is_closed(a, (lz2_term)n->b, depth, budget) &&
               lz2_term_is_closed(a, (lz2_term)n->c, depth + 1u, budget);

    case LZ2_T_IND:
    case LZ2_T_CONSTRUCT:
    case LZ2_T_CASE:
    case LZ2_T_FIX:
        /* these carry TABLE heads, and the table area is a different numbering from the term
         * area -- reading `a`/`c` as a term handle is exactly error class 3. Inspecting the
         * payloads is possible but not worth it here: answering "not proven closed" only costs
         * the shortcut, never correctness. */
        (void)idx;
        return 0;

    case LZ2_TAG_COUNT:
        return 0;
    }
    /* `uint8_t` 的 switch 不被编译器视为穷尽；`case LZ2_TAG_COUNT` 让新增枚举值触发
     * `-Wswitch`，末尾的 return 只是满足"有返回值"。 */
    return 0;
}

lz2_err lz2_lift(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out) {
    lift_ctx lc;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (d == 0u) { *out = t; return LZ_OK; }

    /*  叶子项的快路径。
     *
     * `lz2_rewrite` 的通路有固定开销：建状态、压栈帧、装回调、压结果。而 `lz2_lift`
     * 的绝大多数调用作用在类型项上，其中 `Sort` / `Const` / `Var` 占很大比例。
     *
     * 这三个 tag 不需要遍历：
     *   · `Sort`、`Const` —— 没有子项、没有 Var ⇒ 恒等；
     *   · `Var i` —— 根节点 depth 恒为 0（引擎从 offset 0 开始），`i >= 0` 恒成立
     *     ⇒ 必须改成 `Var (i + d)`，一次 `lz2_var` 即可。
     *
     * 快路径与慢路径对 `Var` 调用的是同一个 `lz2_var`，不是"碰巧结果相同"：`i + d`
     * 在 `i` 接近 `UINT32_MAX` 时会回绕，两条路径因此回绕成同一个索引。`lz2_var`
     * 不检查索引范围（只做分配），所以回绕后的巨大索引是表示层允许的，两条路径都
     * 接受它。 */
    {
        const struct lz2_tnode *n = lz2_get(a, t);
        if (n != NULL) {
            if (n->tag == (uint8_t)LZ2_T_SORT || n->tag == (uint8_t)LZ2_T_CONST) {
                *out = t;
                return LZ_OK;
            }
            if (n->tag == (uint8_t)LZ2_T_VAR) {
                return lz2_var(a, n->a + d, out);
            }
        }
    }
    /*  闭项短路：闭项的 lift 是恒等，整棵复制不改变任何东西。
     *
     * 判不出来就照旧走 `lz2_rewrite`：最多多做一次复制，不会给出错误结果。
     * 预算耗尽与深度超出都归入"判不出来"。 */
    {
        uint32_t close_budget = 4096u;

        if (lz2_term_is_closed(a, t, 0u, &close_budget)) {
            *out = t;                  /* 恒等：一个节点都不分配 */
            return LZ_OK;
        }
    }

    lc.d = d;
    lc.err = LZ_OK;
    {
        lz2_err e = lz2_rewrite(a, t, lift_cb, &lc, out);
        if (e != LZ_OK) return e;
        return lc.err;          /* 引擎成功但回调失败仍是失败 */
    }
}

/* ------------------------------------------------------------------ */
/* lower（公开入口）                                              */
/* ------------------------------------------------------------------ */

/* lower 与 lift 共用同一个上下文类型（`lift_ctx`）。
 *
 * 字段完全相同，所以类型只写一次。类型合并不等于函数可以合并：
 *
 *     lift_cb   条件：`i >= depth`            动作：`Var (i + d)`
 *     lower_cb  条件：`i >= depth && i >= d`  动作：`Var (i - d)`
 *
 * 多出来的 `i >= d` 不是冗余保险：`i - d` 在 `i < d` 时是无符号下溢，得到一个天文
 * 数字句柄 ⇒ 要么 arena 越界，要么指向一个完全无关的项（静默算错，不是报错）。
 *
 * 若把两者合成一个带方向参数的回调，函数体内必然出现
 * `if (mode == LOWER && i < lc->d) 跳过;` —— 那是把两个东西塞进一个函数，不是合并。
 * 因此：类型一份，回调两份。
 *
 * `lower` 的前提见 `subst.h`：`t` 里的自由 Var 索引都不小于 `d`。 */

static lz2_rewrite_result lower_cb(void *c, const lz2_arena *a, lz2_term e,
                                   uint32_t depth) {
    lift_ctx *lc = (lift_ctx *)c;
    lz2_rewrite_result r;
    r.has_result = 0;
    r.out = e;
    {
        /* 守卫与取值合并，同 `lift_cb`。 */
        uint32_t i = 0u;
        if (lz2_try_bvar_idx(a, e, &i) == LZ_OK && i >= depth && i >= lc->d) {
            /* 只下降自由且够大的 */
            lz2_term nv = LZ2_TERM_NONE;
            lz2_err e2 = lz2_var((lz2_arena *)a, i - lc->d, &nv);
            if (e2 == LZ_OK) {
                r.has_result = 1;
                r.out = nv;
            } else if (lc->err == LZ_OK) {
                lc->err = e2;    /* 记下首个失败：见 lift_ctx 的说明 */
            }
        }
    }
    return r;
}

lz2_err lz2_lower(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out) {
    lift_ctx lc;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (d == 0u) { *out = t; return LZ_OK; }
    /*  与 `lz2_lift` 的叶子快路径对称。
     *
     * 语义（见 `lower_cb`）：
     *     · `Sort` / `Const` —— 没有 Var ⇒ 恒等
     *     · `Var i` —— `i >= d` ⇒ `Var (i - d)`；`i < d` ⇒ 原样返回 `t`
     *
     * 与 `lift` 的唯一差别就在这里：`Var i < d` 时 `lower` 必须原样返回，而 `lift`
     * 恒改。这正是 `lower_cb` 比 `lift_cb` 多一个条件的原因。
     *
     * `Var` 分支与慢路径调的是同一个 `lz2_var` ⇒ 错误码一致；这里额外判一次
     * `i < d`，不引入新的报错路径。 */
    {
        const struct lz2_tnode *n = lz2_get(a, t);
        if (n != NULL) {
            if (n->tag == (uint8_t)LZ2_T_SORT || n->tag == (uint8_t)LZ2_T_CONST) {
                *out = t;
                return LZ_OK;
            }
            if (n->tag == (uint8_t)LZ2_T_VAR) {
                if (n->a < d) { *out = t; return LZ_OK; }
                return lz2_var(a, n->a - d, out);
            }
        }
    }
    lc.d = d;
    lc.err = LZ_OK;
    {
        lz2_err e = lz2_rewrite(a, t, lower_cb, &lc, out);
        if (e != LZ_OK) return e;
        return lc.err;          /* 引擎成功但回调失败仍是失败 */
    }
}

/*  是否提到 `Var k`，按绑定深度调整。
 *
 * 为什么需要：`inf_app` 对宽脊柱是 O(n²)，因为每层都把剩余整条 codomain 代入一遍。
 * 若 codomain 不提到被绑变量，那次代入是恒等 ⇒ 可以整段跳过。
 *
 * `rewrite.c` 的 `mentions` 按句柄比较，不识 de Bruijn 下标 ⇒ 不能用。
 *
 * 保守设计：带表的形状（`Ind` / `Construct` / `Case` / `Fix` / `LetIn`）一律返 1
 * （"可能提到"）。这里的方向不对称：多报一次只少一个优化；漏报一次会跳过一次必须
 * 做的代入，得到错误的类型。
 * ⇒ 对纯脊柱（Var / Const / Sort / Pi / Lam / App）精确，对其余保守。 */
int lz2_mentions_var(const lz2_arena *a, lz2_term t, uint32_t k) {
    const struct lz2_tnode *n;

    if (a == NULL || t == LZ2_TERM_NONE) return 0;
    n = lz2_get(a, t);
    if (n == NULL) return 1;                    /* 不可读 ⇒ 保守地说"提到" */
    /*  O(1) 快路径：`free_min` 非 0 表示子树里最小自由索引已知；若它大于 `k`，则
     * `Var k` 不可能出现 ⇒ 直接答 0，不必遍历。
     *
     * `free_min == 0` 是"未知"（构造时用它表示保守或不可表示），此时照旧遍历 ⇒
     * 只会少优化，不会错。
     *
     * 比较的两侧处在同一视角：下降进 binder 的体时目标索引加一，而 `free_min` 在
     * `Pi` / `Lam` 节点构造时已经减一（`fm_under_binder`），两者对得上。 */
    if (k < (uint32_t)LZ2_FREE_NONE && n->free_min != 0u &&
        (uint32_t)n->free_min > k) {
        return 0;
    }
    switch ((lz2_tag)n->tag) {
        case LZ2_T_VAR:
            return ((uint32_t)n->a == k) ? 1 : 0;
        case LZ2_T_SORT:
        case LZ2_T_CONST:
            return 0;
        case LZ2_T_LAM:
        case LZ2_T_PI:
            /* 域在同一深度；体在 k+1 深度（多一层 binder）。 */
            if (lz2_mentions_var(a, (lz2_term)n->a, k)) return 1;
            if (k == 0xFFFFFFFFu) return 1;
            return lz2_mentions_var(a, (lz2_term)n->b, k + 1u);
        case LZ2_T_APP:
            return lz2_mentions_var(a, (lz2_term)n->a, k) ||
                   lz2_mentions_var(a, (lz2_term)n->b, k);
        /*  带表与未展开的形状显式列出，不用 `default` 兜底。
         *
         * 兜底会同时表达两件事：① 这个 tag 保守地算"提到"；② 将来新增的 tag 也按
         * 保守处理。前者是对的决定，后者不该由默认分支决定 —— 它应该是一个被写下来
         * 的决定。`case LZ2_TAG_COUNT` 让新增枚举值触发 `-Wswitch`，于是那个决定必须
         * 重新做一次。 */
        case LZ2_T_IND:
        case LZ2_T_CONSTRUCT:
        case LZ2_T_CASE:
        case LZ2_T_FIX:
        case LZ2_T_LETIN:
            return 1;                   /* 带表或形状未枚举 ⇒ 保守 */
        case LZ2_TAG_COUNT:
            return 1;                   /* 编译期哨兵；值与上一条相同（保守） */
    }
    return 1;                           /* 未枚举或字节损坏 ⇒ 保守（`uint8_t` 的域不可证穷尽） */
}
