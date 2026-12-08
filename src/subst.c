/* subst.c -- capture-avoiding substitution and de Bruijn shifting.
 *
 * WHAT THIS MODULE DOES
 *
 *   Replaces a contiguous block of de Bruijn indices with a block of terms, and shifts
 *   the remaining indices by the difference in block size. Everything that has to move a
 *   term under a binder -- beta reduction, zeta, pushing a type onto the local context --
 *   goes through here.
 *
 * WHY THE INDICES MUST BE ADJUSTED, NOT JUST THE REPLACED ONES
 *
 *   Removing k binders and inserting n terms changes the depth by (n - k). Every free
 *   index outside the replaced block is therefore off by that amount, and must be shifted
 *   even though its term was not replaced. A substitution that only rewrites the block
 *   produces terms that are individually well formed and jointly wrong -- the error
 *   appears later, as a variable referring to a binder that no longer exists.
 *
 *   This is why the operation is a shift-plus-replace, not a replace: the two are one
 *   operation and cannot be separated without introducing the bug above.
 *
 * ONE IMPLEMENTATION OF SUBSTITUTION
 *
 *   There is exactly one. The kernel contains no hand-written substitution anywhere else,
 *   including in the reducer. Substitution is the operation whose corner cases --
 *   shadowing, capture, shifting across a binder -- are the ones hardest to test and
 *   easiest to write twice; a second copy would eventually differ, and the difference
 *   would surface far from its cause.
 *
 * CLOSED TERMS ARE RETURNED UNCHANGED
 *
 *   Shifting a term with no free variables is the identity, so it returns the same handle
 *   without allocating. This is not only an optimisation: it also removes the depth bound
 *   from the operation, because the identity needs no traversal. A caller may therefore
 *   shift a closed term of any depth, where a traversal-based implementation would hit the
 *   depth limit and report a spurious error.
 *
 *   The test is budgeted. When closedness cannot be established within the budget, the
 *   term is treated as open and shifted normally: the worst outcome is the work that
 *   would have been done anyway, never a wrong answer.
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

/* lift：把项里所有自由 Var 的索引加 d
 *
 *  **SUBST-ERR（修）：回调必须能把失败带出去**
 *
 *   `lz2_rewrite_fn` 的返回类型是 `lz2_rewrite_result { has_result, out }` ——
 *   **没有错误通道**。于是回调里任何分配失败（`LZ_E_ARENA_FULL` 等）
 *   只能被"静默放弃"：`has_result` 留 0 ⇒ 引擎理解成"这个节点不用改"
 *   ⇒ **保留未替换的 Var** ⇒ 产出一个**错误但自洽**的项。
 *
 *   实测 arena 缩小到 250 个节点时：
 *       conv((λx.x)⁶⁰ Sort0, (λx.x)⁶⁰ Sort1) => **YES**
 *   两侧代入都静默失败、都坏成同一个残骸 ⇒ `struct_eq` 判相等
 *   ⇒ **Sort 0 ≡ Sort 1**（K-3.8「超预算不得乐观返回 YES」被违反）。
 *
 *   ⇒ 修法：上下文里带 `err`，回调把失败记下来，**入口函数检查它并返回**。
 *     这比"改 `lz2_rewrite_fn` 的签名"小得多，且不触动任何调用点。 */
typedef struct { uint32_t d; lz2_err err; } lift_ctx;

static lz2_rewrite_result lift_cb(void *c, const lz2_arena *a, lz2_term e,
                                  uint32_t depth) {
    lift_ctx *lc = (lift_ctx *)c;
    lz2_rewrite_result r;
    r.has_result = 0;
    r.out = e;
    {
        /* **X-19 第二步**：守卫与取值合并（原来是 `if (is_var) { i = bvar_idx }`）。 */
        uint32_t i = 0u;
        if (lz2_try_bvar_idx(a, e, &i) == LZ_OK && i >= depth) {
            /* 只提升自由变量 */
            lz2_term nv = LZ2_TERM_NONE;
            lz2_err e2 = lz2_var((lz2_arena *)a, i + lc->d, &nv);
            if (e2 == LZ_OK) {
                r.has_result = 1;
                r.out = nv;
            } else if (lc->err == LZ_OK) {
                /* **SUBST-ERR**：不能静默 —— 记下首个失败，由入口函数返回。 */
                lc->err = e2;
            }
        }
    }
    return r;
}

typedef struct {
    const lz2_term *args;
    uint32_t        n;
    lz2_err         err;   /* **SUBST-ERR**：回调里第一个失败（见文件头） */
} sub_ctx;

static lz2_rewrite_result sub_cb(void *c, const lz2_arena *a, lz2_term e,
                                 uint32_t offset) {
    sub_ctx *sc = (sub_ctx *)c;
    lz2_rewrite_result r;

    r.has_result = 0;
    r.out = e;

    {
        /* **X-19 第二步**：守卫与取值合并（原来守卫在这一段**外面 3 行**）。 */
        uint32_t vidx = 0u;
        if (lz2_try_bvar_idx(a, e, &vidx) != LZ_OK) return r;
        uint32_t s1 = offset;      /* start = 0 */

        if (vidx < s1) return r;   /* 更内层的绑定，不动 */

        if (vidx < s1 + sc->n) {
            /* 命中：args[vidx - s1]，再 lift(offset) */
            lz2_term lifted = LZ2_TERM_NONE;
            lift_ctx lc;
            lz2_err e2;

            /*  **`offset == 0` 是恒等（返同一句柄，不重建）**。
             *
             * 若无条件调 `lz2_rewrite(…)`，而 `lz2_rewrite` **会重建整个子树**（含 `Fix` 的
             * `refs` 五字段与新表）⇒ `fix F = F (fix F)` 每次展开都把递归那个 `Fix` **重建成新句柄**（实测 +6/+86 nterms）。
             * `lz2_lift(t, 0)` 自己有 `d == 0` 早退；本路径直接调 `lz2_rewrite` 而**绕过了它**，
             * 而 `whnf.c` 正是基于"那个早退会生效"写了注释。
             * ⇒ 本短路同时：**恢复共享**、且 **那条注释变成真的**。
             *
             *  上一次落地它时 `test_soundness` 掉到 39/42 —— 因为那个小-arena 夹具
             * **靠复制来耗尽 arena**。R557 已把夹具改为 `x x`（每步必分配），与共享策略无关。
             * ⇒ 本次落地应不再影响它。 */
            if (offset == 0u) {
                r.has_result = 1;
                r.out = sc->args[vidx - s1];
                return r;
            }
            lc.d = offset;
            lc.err = LZ_OK;          /* **SUBST-ERR**：必须先初始化 */
            e2 = lz2_rewrite((lz2_arena *)a, sc->args[vidx - s1],
                             lift_cb, &lc, &lifted);
            if (e2 == LZ_OK) e2 = lc.err;
            if (e2 == LZ_OK) {
                r.has_result = 1;
                r.out = lifted;
            } else if (sc->err == LZ_OK) {
                /* **SUBST-ERR**：静默放弃 = 产出未替换的 Var = 错误项。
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
    /* **SUBST-ERR**：引擎成功但**回调**失败 ⇒ 仍是失败。
     * 修前这里直接 `return lz2_rewrite(...)`，于是 `ARENA_FULL` 被吞掉，
     * 产出含未替换 Var 的项却报 `LZ_OK`。 */
    if (e != LZ_OK) return e;
    return sc.err;
}

/* ------------------------------------------------------------------ */
/* lift（公开入口 —— P0-8）                                            */
/* ------------------------------------------------------------------ */

/* 语义与 `lift_cb` 相同（复用同一个回调，不另写一份）：
 *
 *   Var i, i >= depth（自由）  ⇒  Var (i + d)
 *   其余（含 Sort / Const / 受绑定的 Var） ⇒ 原样
 *
 * **`depth` 由 `lz2_rewrite` 维护**：进入 Pi/Lam 的**体**时 +1，域不动。
 * 这正是 Lean 的 `lower_loose_bvars` / `has_loose_bvar` 的 offset 语义。
 *
 * ## 这个函数解决的问题（P0-8）
 *
 * `lz2_theta` 存的是**类型项**。把类型项放进「新的一层绑定之下」时，
 * 它里面的自由 Var 必须整体 +1，否则会指向下面那一层：
 *
 *     推入前 sp = k：Var 0 … Var (k-1) 指第 1 … k 层
 *     推入后 sp = k+1：**同一个绑定**现在是 Var 1 … Var k
 *     ⇒ 类型项里写着的 `Var j` 若不 +1，就落到下面那一层去了
 *
 * ⇒ **不 lift 就是静默错位**（不报错、类型照样返回，只是指错了对象）。
 *
 * ## 边界
 *
 * `d == 0` 是恒等（直接返回原句柄，不遍历）。
 * 资源不足（arena 满 / 深度超限）**必须**把错误传出去 ——
 * 静默返回未 lift 的项正是 P0-8 的形态，不允许在这里复发。 */

/*  **闭项的 lift 是恒等**，不应该复制。
 *
 * `lift` 只改**自由** `Var i`（`i >= depth`）。一个没有自由 Var 的项 ⇒ 结果与原项**逐节点相同**，
 * 所以可以直接返回同一个句柄。
 *
 * 为什么这不是微优化：`infer` 每进一层 binder 都把域项 lift 一份存进 Θ（theta.c）。
 * `` 嵌套 Π 深度 n=891 吃光 400000 节点 —— 每层都复制整棵剩余树 ⇒ Θ(n²)。
 * 闭项短路把它变成 Θ(n)。
 *
 * 扫描的代价是 O(n) 时间、**零分配**；它只在 lift 之前跑一次，且不改任何项。 */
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
        /*  缺这一条 ⇒ **所有含应用的闭项**都被判“未证明”
         * （实测 500 个随机项里 19 个假开）⇒ theta 对 `List A` / `Vec A n` 这类现实类型
         * **每层都复制**，捷径完全失效。方向安全，但性能上等于没有捷径。 */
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
    /* 分派对象是 `uint8_t` ⇒ 编译器不认为穷尽；哨兵保证新 tag 编译失败，本兵底保证字节不落出。 */
    return 0;
}

lz2_err lz2_lift(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out) {
    lift_ctx lc;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (d == 0u) { *out = t; return LZ_OK; }
    /* 若在这里说「闭项短路**不在这里**，因为改写方法靠**句柄**区分改没改」——
     * 那条理由是**错的**，已在下面的 R748 块里逐条更正（`rewrite.c:617` 明写必须用结构相等）。
     * 保留本行只为让 grep 能找到"这里曾经有过一条旧约束"。 */
    /*  **LIFT-FAST（实测）**：叶子项的快路径。
     *
     * ## 为什么需要
     * 走 `lz2_rewrite` 的通路即使在去掉 `memset` 之后仍有 **~50 ns** 固定开销
     * （栈帧 + 回调 + 结果栈 的建立）。而 `lz2_lift` 的**绝大多数调用**是
     * 对**类型项**做的，其中 `Sort` / `Const` 占很大比例。
     *
     * 实测 （探针，`-O2`，lift 1）：
     *   · `Sort 1`       改前 1600 ns → **现为 50 ns**
     *   · `Const 7`      ——
     *   · `Pi(s0,s0)`    1250 ns → 50 ns
     * ⇒ 本快路径再省掉那 50 ns。
     *
     * ## 为什么这几个 tag 可以**直接返回原句柄**
     *
     *   `lift` 的语义（见上）：**自由**的 `Var i`（`i >= depth`）改成 `Var (i + d)`，
     *   其余原样。而根节点是：
     *     · `Sort`    —— 没有子项、没有 Var ⇒ **恒等**
     *     · `Const`   —— 没有子项、没有 Var ⇒ **恒等**
     *     · `Var i`   —— 根 depth 恒为 0（`lz2_rewrite` 从 offset 0 开始），
     *                    ⇒ `i >= 0` 恒真 ⇒ **必然要改**，交给 `lz2_var` 一次完成，
     *                    不必建整个 rewrite 栈
     *   ⇒ 三者都**不需要遍历**，快路径与慢路径**结果逐字节相同**。
     *
     *  **`Var i` 的 `i + d` 溢出**：快路径与慢路径调的是**同一个**
     *   `lz2_var(a, i + d, out)` —— 不是"等价"，是同一段代码
     *   ⇒ 回绕行为自然一致。
     *
     *   实测 （对抗性审核 2026-11-14，跨二进制等价）：
     *       i=0xFFFFFFFF d=1  ⇒ fast err=0 idx=0 | slow err=0 idx=0
     *       i=0x80000000 d=0x80000000 ⇒ fast err=0 idx=0 | slow err=0 idx=0
     *       i=0xFFFFFFF0 d=0x20      ⇒ fast err=0 idx=16| slow err=0 idx=16
     *
     *    **`lz2_var` 并不检查 `idx` 的范围**（`term.c:407` 只调 `alloc_node`）
     *     —— 所以"回绕后的巨大索引"是**表示层允许**的行为，两条路径都接受它。
     *      本注释第一版写成「`lz2_var` 内部会做合法性检查并返回错误码」，
     *      那是**错的**（审核实测：它只在 arena 满时失败）。已改正。 */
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
    /*  **闭项短路**。
     * `lift` 对一个**闭项**是恒等（没有自由 `Var` ⇒ 没有东西可提），若仍整棵复制进 arena。
     * 实测 闭 Π 链 815×（17 节点）→ 9 449×（257 节点）。
     *
     * ## 这里原来有一条**过时注释**，已删除并更正
     *
     * 若："闭项短路**不在这里**，`test_rewrite_ind_fix` 钉住了'lift 的结果是一个新节点'，
     * 因为改写方法靠**句柄**区分'没改'与'改了'"。**那条理由是错的**：
     *   · `rewrite.c:617-635` 逐字写着「判'改没改'必须用**结构相等**，不是句柄相等（实测 ）」，
     *     并记了实测失效：用 `nv != v` 会让**恒等回调**被误判成"ctor 被改了" ⇒ `INTERNAL`。
     *   · `test_rewrite_ind_fix` 里唯一关于句柄的断言是「③c `lift 0` 是恒等（句柄相同）」，
     *     而 `d == 0` 在上一行就返回了 —— 与闭项无关。
     *
     * ⇒ 放进来是**同一语义的唯一实现**（P-47.1），不是新增行为：
     *   以前每个调用者要自己记得先问 `is_closed`（`theta.c:212-224` 就这么做的）。
     *
     *  `lz2_term_is_closed` 带 **budget**（超出即返 0 = "不知道"）⇒ 只在**能证明**闭时短路；
     *   判不出来就照旧走 rewrite。方向安全：最多多做一次复制，不会给错结果。 */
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
        return lc.err;          /* **SUBST-ERR**：回调失败不得被吞掉 */
    }
}

/* ------------------------------------------------------------------ */
/* lower（公开入口 —— P0-11）                                          */
/* ------------------------------------------------------------------ */

/* **位移的上下文类型：lift 与 lower 共用一份**（MERGE-STACK 第 3 条）。
 *
 * 两者字段完全相同（`{ uint32_t d; }`），所以类型**只写一次**。
 *
 * ============================================================================
 *  **类型合并，不代表函数可以合并**（这个区分很重要）
 * ============================================================================
 *
 * 看着像"同一个函数 + 一个方向参数"，但**不是**：
 *
 *     lift_cb   条件：`i >= depth`          动作：`Var (i + d)`
 *     lower_cb  条件：`i >= depth && i >= d` 动作：`Var (i - d)`
 *                                      ^^^^^^ 多这一条
 *
 * 那一条不是冗余保险：`i - d` 在 `i < d` 时是 **uint32 下溢**，
 * 得到一个天文数字句柄 ⇒ 要么 arena 越界、要么指向一个**完全无关的项**
 * （静默算错，不是报错）。
 *
 * ⇒ 若合成 `mode` 参数，函数体内必然出现
 *     `if (mode == LOWER && i < lc->d) 跳过;`
 *   —— 这正是 DUP-AUDIT 的**终审一（体内分支检验）**判禁的形态：
 *   两个东西塞进一个函数，不是合并。
 *
 * ⇒ 所以：**类型一份，回调两份**。下一个人不要看到"类型合并了"就顺手把回调也合并。
 *
 *  lower 的前提见 subst.h：`t` 里的自由 Var 索引都 >= d。 */

static lz2_rewrite_result lower_cb(void *c, const lz2_arena *a, lz2_term e,
                                   uint32_t depth) {
    lift_ctx *lc = (lift_ctx *)c;
    lz2_rewrite_result r;
    r.has_result = 0;
    r.out = e;
    {
        /* **X-19 第二步**：守卫与取值合并。 */
        uint32_t i = 0u;
        if (lz2_try_bvar_idx(a, e, &i) == LZ_OK && i >= depth && i >= lc->d) {
            /* 只下降自由且够大的 */
            lz2_term nv = LZ2_TERM_NONE;
            lz2_err e2 = lz2_var((lz2_arena *)a, i - lc->d, &nv);
            if (e2 == LZ_OK) {
                r.has_result = 1;
                r.out = nv;
            } else if (lc->err == LZ_OK) {
                lc->err = e2;    /* **SUBST-ERR**：见文件头 */
            }
        }
    }
    return r;
}

lz2_err lz2_lower(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out) {
    lift_ctx lc;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (d == 0u) { *out = t; return LZ_OK; }
    /*  **LOWER-FAST（）**：与 `lz2_lift` 的 LIFT-FAST 对称的叶子快路径。
     *
     * 实测 （探针，`-O2`，最小输入）：
     *   · `lz2_lift(Sort1, 1)`  = **0 ns**（已有 LIFT-FAST）
     *   · `lz2_lower(Sort1, 1)` = **45 ns**（**没有**对应快路径）
     * ⇒ **不对称是遗漏，不是设计**。
     *
     * ## 语义（见上方 `lower_cb` 的注释）
     *   `Var i`，且 `i >= depth && i >= d` ⇒ `Var (i - d)`；其余原样。
     *   根节点 depth 恒为 0，所以：
     *     · `Sort` / `Const` —— 无 Var ⇒ **恒等**
     *     · `Var i` —— `i >= d` ⇒ `Var(i - d)`；`i < d` ⇒ **原样返回 `t`**
     *   ⇒ 注意与 `lift` 的**唯一差别**：`Var i < d` 时 `lower` 必须原样返回
     *     （`lift` 则恒改）。这正是 `lower_cb` 比 `lift_cb` 多一个条件的原因，
     *     也是"类型合并、回调不能合并"的那条结论（见 L133-156）。
     *
     * ## 报错行为
     *   `lz2_var` 与慢路径 `lower_cb` 里调的是**同一个函数** ⇒ 错误码一致。
     *   这里额外做一次 `i < d` 的判定，**不引入新的报错路径**。 */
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
        return lc.err;          /* **SUBST-ERR**：回调失败不得被吞掉 */
    }
}

/*  **binder-aware 的"是否提到 Var k"**。
 *
 * 为什么需要它：`inf_app` 对宽脊柱是 O(n²)，因为每层都把**剩余整条 codomain**
 * 代入一遍。若 codomain **不**提到被绑变量，代入是恒等式 ⇒ 可以直接跳过。
 *
 * 现有的 `mentions`（`rewrite.c:457`）是**按句柄**的，不识 de Bruijn ⇒ 不能用。
 *
 *  **保守设计**：带表的形状（`Ind`/`Construct`/`Case`/`Fix`）一律返 **1**（"可能提到"）。
 * 它们的表元处在特定深度（本弧线为此花了 R366/R367/R393 三轮），而**过扰与跳不跳**在这里是
 * 不对称的：多报一次 ⇒ 只是少一个优化；漏报一次 ⇒ **跳过一次必须做的代入**（错误的类型）。
 * ⇒ 它对纯脊柱（Var/Const/Sort/Pi/Lam/App）**精确**，对其余**保守**。
 */
int lz2_mentions_var(const lz2_arena *a, lz2_term t, uint32_t k) {
    const struct lz2_tnode *n;

    if (a == NULL || t == LZ2_TERM_NONE) return 0;
    n = lz2_get(a, t);
    if (n == NULL) return 1;                    /* 不可读 ⇒ 保守地说"提到" */
    /*  **O(1) 快路径**。`free_min` 非 0 表示子树里自由变量的最小索引已知；
     * 若它 > k，则 **Var k 不可能出现** ⇒ 直接答 0，不用遍历。
     * `free_min == 0`（未知）时下面照旧遍历 ⇒ **只会少优化，不会错**。 */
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
        /*  把保守兜底写成**显式分支**，并用哨兵把"新 tag"交给编译器。
         *
         * 旧版 `default: return 1;` 同时表达：① 这五个 tag 带表/未枚举 ⇒ **保守地说"提到"**；
         * ② 任何新 tag 也算"提到"。第 ② 条是对的方向（保守），但它**不应该是默认的**：
         * 它应该是一个被写下来的决定。哨兵保证下一个新 tag 强制重新做这个决定。 */
        case LZ2_T_IND:
        case LZ2_T_CONSTRUCT:
        case LZ2_T_CASE:
        case LZ2_T_FIX:
        case LZ2_T_LETIN:
            return 1;                   /* 带表或形状未枚举 ⇒ 保守 */
        case LZ2_TAG_COUNT:
            return 1;                   /* 编译期哨兵；值与上一条相同（保守） */
    }
    return 1;                           /* 字节侵坏 ⇒ 保守（`uint8_t` 域不可证穷尽） */
}
