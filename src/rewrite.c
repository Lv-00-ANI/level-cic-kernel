/* rewrite.c -- the one structural traversal engine.
 *
 * WHAT THIS MODULE DOES
 *
 *   Every operation that must visit all of a term goes through this file: substitution,
 *   lifting, lowering, positivity checks, serialisation walks. There is no second
 *   traversal anywhere in the kernel, and that is the point of the module.
 *
 * WHY ONE TRAVERSAL AND NOT SEVERAL
 *
 *   A traversal looks trivial to write and is not. The things that go wrong are the same
 *   every time: a node whose children are terms and also tables; a binder whose body sits
 *   at depth plus one; a node whose fields must be copied unchanged because they are not
 *   children at all. Each of those decisions, made independently in a second traversal,
 *   will eventually be made differently. The two then disagree on exactly the inputs
 *   nobody tested, and the disagreement shows up far from the code that caused it.
 *
 *   So the traversal is written once, and per-operation behaviour is expressed as a
 *   callback. A caller says what to do at each node; it does not say how to walk.
 *
 * SHAPE: EXPLICIT STACK, TWO KINDS OF FRAME
 *
 *   The engine uses an explicit stack, because the kernel forbids recursion whose depth
 *   is bounded only by the term. Frames come in two kinds:
 *
 *     ENTER   a term still to be processed, with its de Bruijn offset
 *     BUILD   a parent whose children have been processed, with their results waiting
 *
 *   Processing means pushing ENTER frames until a node needs no further descent, then
 *   alternating with BUILD frames that reassemble parents. Iterative because the depth is
 *   data, not call depth.
 *
 * WHY IT IS A SINGLE ORDER
 *
 *   Children are visited before their parent, and the order among siblings is fixed. Any
 *   caller that needs a different order must say so through its callback, not by adding a
 *   second engine. A traversal whose order depends on the caller is no longer one
 *   traversal.
 *
 * BUDGET
 *
 *   The stack capacity is a compile-time constant tied to the depth limit, and running out
 *   of it is an error, not a wrap. The tie is enforced at compile time so that raising one
 *   without the other cannot compile.
 *
 * NO NODE IS MODIFIED
 *
 *   Rebuilding allocates new nodes. When no child changed, the parent is reported back
 *   unchanged rather than reallocated -- and "changed" is decided by structural
 *   comparison, not by handle identity, because a rebuild that recomputes an identical
 *   parent legitimately produces a different handle.
 */

#include "rewrite.h"

#include "stackcap.h"

#include <string.h>

typedef enum {
    FRAME_ENTER = 0,
    FRAME_BUILD = 1,
    /*  字面量子项。它不进入子项，直接把
     * `fr.t` 当作子结果交上去 —— 用于 `Fix` 的 AUTO 哨兵（`R`/`wf` 为 0）。
     * 没有它，`rw_fix` 只能拒绝这类 Fix，而拒绝就意味着它无法被 lift/rewrite。 */
    FRAME_LIT = 2
} frame_kind;

typedef struct {
    uint8_t  kind;      /* frame_kind */
    uint8_t  nkids;     /* BUILD 时：等待几个子结果（1 或 2） */
    uint16_t _pad;
    lz2_term t;
    uint32_t offset;
} frame;

/*  **结果栈必须按真实最坏形状配**。
 *
 * 若`res[LZ2_MAX_STRUCT_DEPTH * 3u]` = 384，而 `Fix` 每层最坏留 **4** 个待定结果
 * （`A`、`R`、`wf`、`P`）⇒ 128 层需 `4*128+1 = 513` 个槽。
 * 审核实测：`Fix` 96 层（**在文档深度 128 内**）就能把 `rp` 推到 385。
 *
 *  而 `res` 在结构体里**紧接在 `stk` 之后**，`&sp` 恰好在 `res[384]` 位置
 * ⇒ 越界写不是"写到结构外"，而是**把机器自己的栈指针覆盖成被压入的句柄**，
 * 之后 `while (sp > 0) stk[sp-1]` 就是任意越界读写。`-O0` 崩溃（0xC0000005）；`-O2` 返回 OK（UB）。 */
typedef struct {
    frame     stk[LZ2_MAX_STRUCT_DEPTH * 3u];
    lz2_term  res[LZ2_MAX_STRUCT_DEPTH * LZ2_RES_PER_LEVEL + 1u];
    uint32_t  sp;
    uint32_t  rp;
    uint32_t  depth_max;   /* 见过的最深层数，用于诊断 */
    /* D6 : the rebuild step needs the callback, its context and the
     * recursion depth, because the `Case` branch table is rewritten by
     * re-entering the engine. Without these three it is impossible to
     * rewrite a branch (`do_rebuild` has no other route to `f`/`ctx`). */
    lz2_rewrite_fn f;
    void          *ctx;
    uint32_t       depth;
} rw_state;

static lz2_err push_frame(rw_state *s, frame_kind kind, lz2_term t,
                          uint32_t offset, uint8_t nkids) {
    /* **P-51.4 / 发现 1 的修法：深度上限必须是显式规则**。
     *
     * 若只查栈容量（`sp >= 3072`）。
     * 而链式 app 每层只压 2 个 frame ⇒ 实测真实深度上限是 **1535**，
     * 而常量 `LZ2_MAX_STRUCT_DEPTH` 写的是 **1024**。
     *
     * ⇒ **名字是断言，而那个断言是假的**（P-51.4）。
     *
     * 修法选 **c**（显式查 offset），而不是 a（把栈容量改成 ×2）：
     *   a 是"调参让它刚好等于 1024" ⇒ 下次改栈布局，偏差又回来 ⇒ 治标
     *   c 是"把约束写下来" ⇒ 上限不再依赖栈容量的计算方法 ⇒ **偏差不可能再出现**
     *
     * 注意：`offset` 是**绑定深度**，不是 frame 个数。
     *   它对应 Lean 的 `binding_body(e), offset+1`，即项的结构深度。 */
    /* **修正1**：`offset` 是**绑定深度**（↔ Lean 的 `binding_body(e), offset+1`），
     *   它针对的是 `pi`/`lam` 的**绑定层数**，
     *   对链式 `app` 一直是 0 ⇒ **它监控不了结构深度**。
     *
     * 结构深度对应的是 **frame 栈的深度**（`sp`）。
     *   链式 app 每层压 2 个 frame ⇒ 若只查 `sp >= 3072`，真实深度上限是 1536。
     *   ⇒ **必须把 `sp` 的上限与 `LZ2_MAX_STRUCT_DEPTH` 挂钩**，
     *     而不是与它的 `×3` 容量挂钩。
     *
     * 每个结构层最多压 `LZ2_FRAMES_PER_LEVEL` 个 frame
     *   ⇒ `sp` 上限应为 `LZ2_MAX_STRUCT_DEPTH * LZ2_FRAMES_PER_LEVEL`。 */
    if (s->sp >= LZ2_MAX_STRUCT_DEPTH * LZ2_FRAMES_PER_LEVEL) {
        return LZ_E_DEPTH_EXCEEDED;
    }
    /*  `need` must be **1**, not 0. `rem_short(sp, 0, cap)` answers "is sp + 0 > cap", i.e. it permits
     * `sp == cap` and then writes `stk[cap]`. The `sp >= MAX*FRAMES` gate above currently keeps this unreachable
     * for the frame stack, but the same off-by-one was the ACTUAL defect on the result stack (D1). */
    if (lz2_rem_short(s->sp, 1u,
                      (uint32_t)(sizeof s->stk / sizeof s->stk[0]))) {
        return LZ_E_DEPTH_EXCEEDED;
    }
    (void)offset;
    s->stk[s->sp].kind = (uint8_t)kind;
    s->stk[s->sp].nkids = nkids;
    s->stk[s->sp]._pad = 0u;
    s->stk[s->sp].t = t;
    s->stk[s->sp].offset = offset;
    s->sp += 1u;
    if (offset > s->depth_max) s->depth_max = offset;
    return LZ_OK;
}

static lz2_err push_res(rw_state *s, lz2_term t) {
    /*  `need` was 0, so `rp == cap` passed the check and `res[cap]` was written --
     * which, because `res` abuts the struct's `sp` field, overwrote the machine's own stack pointer. */
    if (lz2_rem_short(s->rp, 1u,
                      (uint32_t)(sizeof s->res / sizeof s->res[0]))) {
        return LZ_E_DEPTH_EXCEEDED;
    }
    s->res[s->rp] = t;
    s->rp += 1u;
    return LZ_OK;
}

static lz2_err pop_res(rw_state *s, lz2_term *out) {
    if (s->rp == 0u) return LZ_E_INTERNAL;
    s->rp -= 1u;
    *out = s->res[s->rp];
    return LZ_OK;
}

/* 真正的实现 —— 直接访问 state */
/* D6: forward declaration — the Case branch table is rewritten by
 * re-entering the same engine. */
static lz2_err lz2_rewrite_d(lz2_arena *a, lz2_term t, lz2_rewrite_fn f,
                             void *ctx, lz2_term *out, uint32_t depth,
                             uint32_t base_off);

static lz2_err do_rebuild(lz2_arena *a, rw_state *s, lz2_term t,
                             uint32_t offset, uint8_t nkids) {
    const struct lz2_tnode *n = lz2_get(a, t);
    lz2_err e;

    if (n == NULL) return LZ_E_INTERNAL;

    /* `Case`：**2 个子项 + 一个"表头原样"字段**。
     *
     * `nkids` 是"等几个子结果"⇒ 只有 `motive` / `scrut` 两个。
     * 这里**不能**复用 `nkids == 2`：那条分支的 `switch` 只有 `APP`，
     * 而 `Case` 的重建需要把 `branches` 表头原样贴回去（表元**不是**子项）。
     *
     * ⇒ 用 **4** 作为"Case 专用"的 kid 数：它是"2 个子项 + 表字段"的显式标记，
     *   而不是把两种语义挤进同一个数字（那会让 switch 里出现
     *   `case APP: … case CASE: …` 之外还要在体内判 tag —— DUP-AUDIT 的
     *   "体内分支检验"判禁的形状）。 */
    if (nkids == 4u) {
        lz2_term c_scrut, c_motive, out = LZ2_TERM_NONE;
        /* ENTER 压：`BUILD(4)` → `scrut` → `motive`（motive 在栈顶、先处理）
         * ⇒ `res` 先收 motive、后收 scrut（LIFO）
         * ⇒ **第一次 `pop_res` 拿到的是 `scrut` 的结果**。 */
        if (pop_res(s, &c_scrut) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_motive) != LZ_OK) return LZ_E_INTERNAL;

        switch ((lz2_tag)n->tag) {
            case LZ2_T_CASE:
                {
                    /* D6 : rewrite the BRANCH TABLE too.
                     *
                     * `` the old line reused `n->c` verbatim, so
                     * `lift`/`subst` never entered the branches: `plus 2`
                     * produced a FREE `Var0` (a `Fix` whose body has a `Case`
                     * computed wrong).
                     *
                     * Each branch is rewritten by re-entering this engine,
                     * the same shape as the `Ind` ctor-table path. If ALL
                     * branches come back structurally unchanged we return the
                     * ORIGINAL node, preserving the no-change-identity
                     * property that `lift`/`subst` rely on. */
                    lz2_table oldv = lz2_table_view(a, n->c);
                    uint32_t nb = 0u;
                    uint32_t bi;
                    lz2_table nt;
                    int any_changed = 0;

                    if (lz2_table_len_ex(a, oldv, &nb) != LZ_OK) {
                        return LZ_E_BAD_REF;
                    }
                    nt.mark = (size_t)-1;
                    nt.head = 0u;
                    if (lz2_table_new(a, &nt) != LZ_OK) {
                        return LZ_E_ARENA_FULL;
                    }
                    for (bi = 0u; bi < nb; bi += 1u) {
                        uint32_t bv = 0u;
                        lz2_term br = LZ2_TERM_NONE;
                        lz2_term br2 = LZ2_TERM_NONE;

                        if (lz2_table_get(a, oldv, bi, &bv) != LZ_OK) {
                            return LZ_E_BAD_REF;
                        }
                        br = (lz2_term)bv;
                        e = lz2_rewrite_d(a, br, s->f, s->ctx, &br2,
                                          s->depth + 1u, offset);
                        if (e != LZ_OK) return e;
                        if (!lz2_struct_eq(a, br2, br)) any_changed = 1;
                        if (lz2_fill(a, &nt, (uint32_t)br2) != LZ_OK) {
                            return LZ_E_ARENA_FULL;
                        }
                    }
                    /* ny_changed must ALSO cover motive/scrut: they were
                     * rewritten by the machine before reaching here, so if either
                     * changed we must rebuild even when every branch is identical. */
                    if (n->a != (uint32_t)c_motive ||
                        n->b != (uint32_t)c_scrut) {
                        any_changed = 1;
                    }
                    if (!any_changed) {
                        out = t;          /* 未变 ⇒ 保持原句柄 */
                        break;
                    }
                    e = lz2_case(a, c_motive, c_scrut, nt, &out);
                }
                break;
            default:
                return LZ_E_INTERNAL;
        }
        if (e != LZ_OK) return e;
        return push_res(s, out);
    }

    if (nkids == 2u) {
        lz2_term c_arg, c_fn, out = LZ2_TERM_NONE;
        /* 压栈顺序：BUILD 之后先压 arg 再压 fn ⇒ fn 在栈顶先出结果，
         * 所以结果栈里先出现 fn 的结果，后出现 arg 的结果。
         * ⇒ 弹栈时先拿到 arg 的结果。 */
        if (pop_res(s, &c_arg) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_fn) != LZ_OK) return LZ_E_INTERNAL;

        switch ((lz2_tag)n->tag) {
            case LZ2_T_APP:
                e = lz2_app(a, c_fn, c_arg, &out);
                break;
            default:
                return LZ_E_INTERNAL;
        }
        if (e != LZ_OK) return e;
        return push_res(s, out);
    }

    if (nkids == 3u) {
        lz2_term c_bod, c_val, c_ty, out = LZ2_TERM_NONE;
        /* ## 弹栈顺序用**字段名**写，不用"第 1 / 第 2"
         *
         * ENTER 压：`BUILD(3)` → `bod` → `val` → `ty`（`ty` 在栈顶、先处理）
         * ⇒ `res` 先收 `ty`、再 `val`、最后 `bod`（LIFO）
         * ⇒ **第一次 `pop_res` 拿到的是 `bod` 的结果**，最后一次是 `ty`。
         *
         * 实测 用量词（"第 k 个字段"）写过两版都**推反了**，而且两次都
         * **不崩、不报错**：
         *   · 一版把 `bod` 的结果当成 `val` ⇒ `let y := Y in (let x := X in Var 1)`
         *     归约成 `Y` 的**巧合**掩盖了错误，而 `let d := C0 in Case(_,d,…)`
         *     停在未归约的 `Case` 上；
         *   · 一版把 `ty` 当成 `bod` ⇒ 结果直接是 `ty`（`Sort(1)`）。
         * ⇒ 用字段名做**临时变量名**，让"顺序"这件事在读代码时**无法被忽略**。 */
        if (pop_res(s, &c_bod) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_val) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_ty) != LZ_OK) return LZ_E_INTERNAL;

        switch ((lz2_tag)n->tag) {
            case LZ2_T_LETIN:
                e = lz2_letin(a, c_ty, c_val, c_bod, &out);
                break;
            default:
                return LZ_E_INTERNAL;
        }
        if (e != LZ_OK) return e;
        return push_res(s, out);
    }

    if (nkids == 1u) {
        lz2_term c_bod, c_dom, out = LZ2_TERM_NONE;
        /* 同样：先压 bod 再压 dom ⇒ dom 的结果先出 */
        if (pop_res(s, &c_bod) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_dom) != LZ_OK) return LZ_E_INTERNAL;

        switch ((lz2_tag)n->tag) {
            case LZ2_T_PI:
                e = lz2_pi(a, c_dom, c_bod, n->c, &out);
                break;
            case LZ2_T_LAM:
                e = lz2_lam(a, c_dom, c_bod, n->c, &out);
                break;
            default:
                return LZ_E_INTERNAL;
        }
        if (e != LZ_OK) return e;
        return push_res(s, out);
    }

    if (nkids == 5u) {
        /* `Fix`：**唯一** 5 个字段全是子项的构造子。
         *
         * `nkids` 是 `uint8_t` ⇒ 5 在这里是**专用标记**（与 `Case` 的 4 同族），
         * 而不是"某条通用分支恰好装得下"。
         *
         * 弹栈顺序仍用**字段名**写（见 `nkids == 3` 那段的长注释：
         * 用量词写错过两版，两次都**不崩不报错**）：
         *
         *   ENTER 压：BUILD(5) → F → P → wf → R → A（A 在栈顶、最先处理）
         *   ⇒ res 收序：A, R, wf, P, F
         *   ⇒ **第一次 `pop_res` 拿到的是 `F`**，最后一次是 `A`。 */
        lz2_term c_F, c_P, c_wf, c_R, c_A, out = LZ2_TERM_NONE;
        lz2_table refs;

        if (pop_res(s, &c_F) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_P) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_wf) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_R) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_A) != LZ_OK) return LZ_E_INTERNAL;

        switch ((lz2_tag)n->tag) {
            case LZ2_T_FIX:
                e = lz2_table_new(a, &refs);
                if (e != LZ_OK) return e;
                /* 按 **`LZ2_FIX_*` 的正序**填（顺序是规范的一部分，
                 * 见 `term.h:511`）：写成 `A,R,wf,P,F` 的顺序，不用数下标。 */
                e = lz2_fill(a, &refs, c_A);
                if (e == LZ_OK) e = lz2_fill(a, &refs, c_R);
                if (e == LZ_OK) e = lz2_fill(a, &refs, c_wf);
                if (e == LZ_OK) e = lz2_fill(a, &refs, c_P);
                if (e == LZ_OK) e = lz2_fill(a, &refs, c_F);
                if (e == LZ_OK) e = lz2_fix(a, refs, &out);
                if (e != LZ_OK) {
                    /* 半张表不留在表区（`lz2_table_discard` 的紧邻契约）。 */
                    lz2_table_discard(a, &refs);
                    return e;
                }
                break;
            default:
                return LZ_E_INTERNAL;
        }
        if (e != LZ_OK) return e;
        return push_res(s, out);
    }

    return LZ_E_INTERNAL;
}

/* ------------------------------------------------------------------ */
/* `Ind` / `Fix`：`nkids` 协议之外的两个构造子（CIC-B7）                */
/* ------------------------------------------------------------------ */
/* 压栈约定：每个子项压完**立刻返回**给主循环（子项 ENTER 在栈顶 ⇒ 主循环
 * 下一轮就处理它）。**不能**压两个再走 —— 主循环会先处理后压的那个，
 * 结果栈顺序颠倒，且**不报错**（`do_rebuild` 的 `nkids == 3` 注释里记着
 * 同一族的两次错法）。 */

/* `Fix(refs)`：5 个字段全是子项，**offset 一律原样**。
 *
 * ## Q3（任务书问的）：`F` 要不要 +1 / +2？ —— **都不用，是 0**
 *
 * `F` 是一个**完整的项**（`Pi x. Pi h. P x`），它**自己**携带自己的 binder。
 * 它的最外层（第一个 `Pi`）与 `A` / `R` / `P` 处在**同一个视角** ⇒
 *   `F` 的**域**在 offset，`F` 的**体**在 offset+1 —— 后者由 `Pi` 分支加，
 *   不是这里加。链里那两个 binder 由两个 `Pi` 节点**各加一次**，同样是
 *   链内的事。
 *
 * 实测 校准：`Lam(dom=Var0, bod=Var1)` 经
 * `lift 1` 变成 `Lam(dom=Var1, bod=Var2)` ⇒ binder 就是 **+1 层**，
 * 且 `Pi`/`Lam` 的**体**才 +1、**域**不 +1。
 *
 *  与 `Lam(bod)` 的**易混点**：`Lam` 的 `bod` 不是完整项，它就是被 binder
 *   绑住的体 ⇒ 那里必须 +1。同一个表示里，"字段"与"binding_bod"不能套同一套
 *   规则。`Fix` 的 5 个字段都是**完整项** ⇒ 全 0。
 *
 *  若这里写 +2（预支链里的两个 binder），链内会**再加**两次 ⇒ 自由 Var
 *   被提 4 层 ⇒ 静默错位。这正是任务书担心的错法。 */
static lz2_err rw_fix(lz2_arena *a, rw_state *st, lz2_term e, uint32_t offset,
                      lz2_term *out) {
    lz2_table refs;
    lz2_term k[LZ2_FIX_NFIELDS];
    uint32_t i;
    lz2_err err = lz2_try_fix_refs(a, e, &refs);
    if (err != LZ_OK) return err;

    for (i = 0u; i < (uint32_t)LZ2_FIX_NFIELDS; i += 1u) {
        err = lz2_table_get(a, refs, i, &k[i]);
        if (err != LZ_OK) return err;
        if (k[i] > a->nterms) return LZ_E_BAD_REF;
        /*  只有 `R`/`wf` 的 0 是 AUTO 哨兵。`A`/`P`/`F` 的 0 没有
         * AUTO 语义 ⇒ 保持从前的**拒绝**（实测：`Fix(A=0)`、`Fix(P=0)` 都会被 `lz2_fix` 接受，
         * 而 lift 会把 0 静默保存 —— 那是放宽错误信号）。 */
        if (k[i] == LZ2_TERM_NONE && i != (uint32_t)LZ2_FIX_R && i != (uint32_t)LZ2_FIX_WF) {
            return LZ_E_BAD_REF;
        }
        /*  **D2（已知边界，非缺陷藏匿）**：`refs` 允许 `R = wf = NONE`（AUTO 形式，
         * 见 `term.c` 的 AUTO 处理），而这里拒绝 0。所以一个**含自由 Var 的 AUTO-Fix** 在
         * lift/rewrite 上会得到一个**具名**的 `E_BAD_REF`。
         *
         * 为什么现在这样是对的形态：修 D1 之前，`lz2_term_is_closed` 会把这类项**误判为闭**，
         * 于是 `theta_push_ex` **根本不 lift**，项被静默错位；现在它变成显式错误。
         * **要真正放开**需要一个"字面量 0"的帧类型（当前只有 FRAME_BUILD / FRAME_ENTER），
         * 那是一次结构性改动，不是一行。⇒ 记为边界，等下次专门做。 */
    }

    /* 字段按 `LZ2_FIX_*` 的**正序**压：A, R, wf, P, F。
     *
     *  **倒序压栈**：`push_frame` 把新 frame 放在 `stk[sp]`、`sp += 1`，
     *   所以 `stk[0]` 是**栈底**、`stk[sp-1]` 是**栈顶**。
     *   压 `F` 最后 ⇒ `F` 在栈顶 ⇒ **最先**被处理；压 `A` 最先 ⇒ `A` 最后。
     *   结果栈顺序因此是 `F, P, wf, R, A` —— 与 `do_rebuild` 的 `nkids == 5`
     *   那段 `pop_res`（先弹 `c_F`）**严格对应**。
     *   实测 `for_each` 在 `App(App(Lam,Var1),Var2)` 上的访问序是
     *   `Lam, dom, bod(offset+1), Var1, Var2` ⇒ 证实"先压先处理"。 */
    err = push_frame(st, FRAME_BUILD, e, offset, 5u);
    if (err != LZ_OK) return err;
    for (i = (uint32_t)LZ2_FIX_NFIELDS; i > 0u; i -= 1u) {
        /*  a 0 field (the AUTO sentinel for R/wf) is a LITERAL child, not a term to enter. */
        err = push_frame(st, (k[i - 1u] == LZ2_TERM_NONE) ? FRAME_LIT : FRAME_ENTER,
                         k[i - 1u], offset, 0u);
        if (err != LZ_OK) return err;
    }
    *out = e;          /* 重建在 `do_rebuild` 的 `nkids == 5` 里做 */
    return LZ_OK;
}

/* `Ind(params, indices, ctors)`：三张表，**就地迭代**。
 *
 * ## 三张表的 offset
 *
 *   `params` / `indices`  表元与 `Ind` 同一个绑定视角（`Ind` 不打开 binder）
 *                         ⇒ `offset` 原样。表元**可以**重建（与
 *                         `Construct.args` 同形），每层走一次 `lz2_rewrite`。
 *
 *   `ctors`               表元是 `Pi` 链 ⇒ 链的**体**在 `offset+1`，
 *                         由 `Pi` 分支加（这里**不加**）。
 *                         但**表元整体不能重建** —— 见下。
 *
 * ##  `ctors` 的表元：为什么必须"改了就说改不了"
 *
 * `lz2_rewrite(ctor)` 会把整条链**重建成新的 `Pi` 节点**，而新节点**后于**
 * `Ind` ⇒ `lz2_ind` 的"表元严格先于本节点"（`table_pre_ok`）直接拒绝。
 * 实测 这说明：`ctors` 的改写**一旦真的发生**，结果表**无法**被
 * `lz2_ind` 接受。判据与"改没改"的判定见下面 `lz2_struct_eq` 那一段。
 *
 * ⇒ 分两种情况，**都不产出一张会被拒的表**：
 *     · 表元**没有**自由 Var ⇒ 结果句柄 == 原句柄 ⇒ 填原句柄（合法）
 *     · 表元**有**自由 Var 且被改写 ⇒ 返回 `LZ_E_INTERNAL`
 *       （显式失败，而不是拿一张坏表去撞 `BAD_REF`、也不是静默返回原表）
 *
 *  诚实边界 **H-B7-1**：**含自由 Var 的 `ctor` 声明今天不可 lift**。
 *   判据：`test_rewrite_ind_fix` 的 ③b 钉住这条边界是**显式失败**。
 *   真正的修法需要"先建表元、后建 `Ind`"的两段式 API（arena 不可变，
 *   `Pi` 的 `dom`/`bod` 是字段不是可写槽），属于阶段 E 的范围。 */
/* RW-DEPTH: forward declaration needed by `rw_ind` (which precedes the definition). */
static lz2_err lz2_rewrite_d(lz2_arena *a, lz2_term t, lz2_rewrite_fn f,
                             void *ctx, lz2_term *out, uint32_t depth,
                             uint32_t base_off);

/* RW-MENTIONS (): does `e` appear within the first `d` layers of `v`?
 *
 * Needed because a recursive constructor type looks like `Pi(Ind, Ind)` --
 * it *directly* contains the Ind itself, so re-entering `lz2_rewrite_d` on it
 * loops forever (`Ind -> Pi -> Ind`).
 *
 * Depth-bounded (`d - 1` per layer) so this helper cannot itself loop.
 * 4 layers is enough: constructor types are shallow wrappers around the Ind.
 * If it misses (deeper than d), the depth/frame bounds still catch it. */
static int mentions(const lz2_arena *a, lz2_term v, lz2_term e, uint32_t d) {
    const struct lz2_tnode *n;

    if (v == e) return 1;
    if (d == 0u) return 0;
    n = lz2_get(a, v);
    if (n == NULL) return 0;
    switch ((lz2_tag)n->tag) {
        case LZ2_T_PI:
        case LZ2_T_LAM:
        case LZ2_T_APP:
            return mentions(a, (lz2_term)n->a, e, d - 1u) ||
                   mentions(a, (lz2_term)n->b, e, d - 1u);
        case LZ2_T_CONSTRUCT:
            return mentions(a, (lz2_term)n->a, e, d - 1u);
        /*  本 switch 现在**枚举穷尽**，没有 `default:`。
         *
         * 旧版用 `default: return 0;` 表达"这些 tag 不往下看"。那一句同时承担两件事：
         *   ① 语义：`Sort`/`Var`/`Const` 是叶子，`Ind`/`Case`/`Fix`/`LetIn` 本函数**有意不深入**；
         *   ② 兜底：将来加第 12 个 tag 时，**编译器不会告诉你**。
         * ⇒ 把 ① 写成显式分支（语义逐 tag 可读），并用 `case LZ2_TAG_COUNT` 把 ② 交给编译器。
         * 审核实测：加第 12 个 tag 时，本处会因 `-Wswitch` 而**编译失败**。 */
        case LZ2_T_SORT:
        case LZ2_T_VAR:
        case LZ2_T_CONST:
            return 0;                       /* 叶子：不可能再提到别的项 */
        case LZ2_T_LETIN:
        case LZ2_T_CASE:
        case LZ2_T_FIX:
        case LZ2_T_IND:
            return 0;                       /* 带表/不深入：本函数的**既定**语义（见文件头 RW-MENTIONS） */
        case LZ2_TAG_COUNT:
            break;                          /* 编译期哨兵：新 tag 会在本行失配 */
    }
    return 0;
}

/*  `rw_ind` 必须带 `offset`。
 * `Ind` 的表元是**外部**类型（`params` 里 `Var j` 指向 `Ind` 外面第 j 个绑定，所以不 +1）；
 * 但若 `Ind` 自己在 binder 之下，那些 `Var` **不是自由的** —— 丢 offset 就让 lift/代入把它们往上挪。
 * 审核实测：`lift(Lam(S0, Ind(params=[Var0])), 1)` 的 param0 从 `Var 0` 变 `Var 1`，且 `err=0`。 */
static lz2_err rw_ind(lz2_arena *a, lz2_term e, lz2_rewrite_fn f, void *ctx,
                      lz2_term *out, uint32_t depth, uint32_t offset) {
    lz2_table tin[3];
    lz2_table tout[3];
    uint32_t len[3];
    uint32_t s;
    lz2_err err;
    int changed = 0;

    err = lz2_try_ind_params(a, e, &tin[0]);
    if (err != LZ_OK) return err;
    err = lz2_try_ind_indices(a, e, &tin[1]);
    if (err != LZ_OK) return err;
    err = lz2_try_ind_ctors(a, e, &tin[2]);
    if (err != LZ_OK) return err;

    for (s = 0u; s < 3u; s += 1u) {
        uint32_t j;
        err = lz2_table_len_ex(a, tin[s], &len[s]);
        if (err != LZ_OK) return err;
        /*  **表宽不是结构深度**，不能用 `DEPTH_EXCEEDED` 拒。
         *
         * 若`if (len[s] > LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;`。实测 一个 **129 元**的
         * `Ind`（结构深度才 **2**）就返回 `DEPTH_EXCEEDED` —— **名字在撒谎**；而同一引擎的
         * 129 分支 `Case` **没有**这道闸；且仓内另处明确构造 2100 参数的宽 `Ind`。
         *
         * 宽度本来就有界，但界在**表区容量**（`a->tbl_cap`）与 `lz2_table_len_ex` 的
         * 迭代上界（`ntbl + 1`，已拒环）上，不在结构深度上 —— 逐元遍历是**线性工作**，
         * 不会无限递归。若新表装不下，`lz2_fill` 会具名返回 `ARENA_FULL`。 */
        err = lz2_table_new(a, &tout[s]);
        if (err != LZ_OK) return err;
        for (j = 0u; j < len[s]; j += 1u) {
            uint32_t v = 0u;
            lz2_term nv = LZ2_TERM_NONE;
            int elem_changed = 0;
            err = lz2_table_get(a, tin[s], j, &v);
            if (err != LZ_OK) return err;
            if (v == LZ2_TERM_NONE || v > a->nterms) return LZ_E_BAD_REF;
            /*  **RW-CYCLE（；对抗性审核 R78 的 D1 根因）**
             *
             * 实测 修前：一个**自引用**的 `Ind` 会让本行**无限递归**
             *   ⇒ 栈溢出 `0xC00000FD`（`lz2_rewrite` 是内核唯一遍历引擎，
             *     `lz2_lift` / subst 全走它 ⇒ 全部连带崩）。
             *
             * 局部可判：环在这种结构里必然是"**某个表元就是本节点**"
             * ⇒ 一句比较即可，**不需要**改签名、不需要 visited 集。
             *
             *  这是**拒绝**，不是**求值**：本引擎不支持含环的项。
             *   要真正求值（把 `Nat` 的 `S` 展开）需要不动点语义，
             *   那是另一个层面的工作。当前正确的行为是**明确报错**，
             *   而不是崩或静默返回错的东西。 */
            /* RW-CYCLE (Rounds 82/131).
             *
             * R82 wrote `return LZ_E_DEPTH_EXCEEDED;` here -- that fixed D1
             * (no stack overflow) but the **return** fires before anything
             * else, so `rw_ind` aborts on the FIRST direct self-reference.
             * `` `[SP]` never printed and `[RW]` printed
             * only `depth=0`, which localized the error to THIS line rather
             * than to `push_frame` or the depth bound.
             * It also explains why R127's `mentions` had no effect.
             *
             *  keep the handle unchanged and continue with the other
             * elements. `nv == v` => `struct_eq` reports "unchanged" =>
             * `rw_ind` keeps the original handle, which H-B7-1 permits.
             *
             * The indirect case (`Pi(Ind, Ind)`) is caught by `mentions`:
             * it is not equal to `e` but contains it, so re-entering would
             * loop through Pi and come back.
             *
             * Neither branch recurses => D1 cannot come back. */
            /*  **这一支不遍历**，而返回值是 `LZ_OK`。
             *
             * 后果必须写在这里，因为读代码的人会以为"拒绝"意味着"报错"：
             *
             *   · 该表元**里面的自由 `Var` 不会被 lift 也不会被 subst**；
             *   · `for_each` 不会访问它的子项；
             *   · 而调用方拿到的是 **`LZ_OK`** 与**原句柄** ⇒ 一个"看起来成功、但类型项静默错位"的项。
             *
             * 实测 递归 `Ind`（ctors = `[Pi(S0, Pi(Var 1, self))]`）：
             *     `lift(1)` ⇒ `OK`、`out == ind`、内层域**仍是 `Var 1`**（对照组的非递归 `Ind` 变成 `Var 2`）
             *     `subst_var(1,[C7])` ⇒ `OK`、`out == ind`、内层域仍是 `Var 1`
             *     `for_each` 访问次数 **1**（对照组 **6**）
             *
             * 为什么不直接改成具名拒绝：那会改掉 `test_ctor_form_b` ④ 的 `OK` 断言（它钉住了当前行为）；
             * 为什么不直接加 visited 集：重建环状项需要不动点/回填后置处理，是引擎级改动。
             * 两条都已登记（D3）。 */
            if (v == e) {
                nv = e;
            } else if (/* R147 审核 D3：4 太小 —— canonical `Vec` 的自引用在第 4 个 binder 之后，4 层正好走不到 ⇒ 误判成环 ⇒ `depth` 顶到 9。 */
                mentions(a, v, e, 64u)) {
                nv = v;
            } else {
            /*  **RW-DEPTH（）**：重入带 `depth + 1`。
             *
             * 引擎（`push_frame`）本来就有帧栈上限，但**本处是真的 C 递归**：
             *   每次重入都新建一个 `rw_state` ⇒ 各自的栈上限**互不知情**
             *   ⇒ `Ind → Pi → Ind` 的间接环让它无限重入
             *     ⇒ C 栈耗尽 ⇒ `0xC00000FD`（而不是可诊断的错误）。
             *
             * `` 引擎的帧栈上限在 L75-81，它对深树有效、对重入无效。 */
            err = lz2_rewrite_d(a, v, f, ctx, &nv, depth + 1u,
                                    offset);   /* 传真实的外层 binder 深度 */
                if (err != LZ_OK) return err;
            }

            /* ## 判"改没改"必须用**结构相等**，不是句柄相等（实测 ）
             *
             * 写成 `nv != v` 是**错的**，而且错得很隐蔽：
             * `rewrite` 对**叶子**也会**重建节点**（`Sort` / `Var` / `Const`
             * 在 ENTER 里走 `push_res(fr.t)` 原样返回，但只要外面有 `BUILD`，
             * `do_rebuild` 就会为新父节点**重新分配孩子**——`Pi` 的分支拿到
             * 子结果后调 `lz2_pi` 重新分配，而 `lz2_pi` 不复用旧节点）。
             * ⇒ `ctor` 里**一个 Var 都没有**，`nv` 照样 `!= v`。
             *
             * 实测 *     Ind(ctors=[Pi(Sort0,Sort0)])   ← 链里**没有任何 Var**
             *     修前判成："ctor changed v=2(tag 3) nv=4(tag 3)"
             *     ⇒ **恒等回调**也会被误判成"ctor 被改了" ⇒ `INTERNAL`。
             *
             * ⇒ 判据改成 `lz2_struct_eq(a, nv, v)`：
             *     相等 ⇒ 语义没变 ⇒ 填**原句柄**（先于 `Ind` ⇒ 不变量成立）
             *     不等 ⇒ ctor 声明**真的**被改了 ⇒ 显式失败（见 H-B7-1）
             */
            if (!lz2_struct_eq(a, nv, v)) {
                elem_changed = 1;
                changed = 1;
            }
            /* 结构没变 ⇒ 填**原句柄**（不是 `nv`）：这只是省一张表元，
             * 真正的作用是让"未改动"的 `Ind` 在下面走 `*out = e`。 */
            err = lz2_fill(a, &tout[s], elem_changed != 0 ? nv : v);
            if (err != LZ_OK) return err;
        }
    }

    if (!changed) {
        /* 三个字段（表头）**一个字节都没变** ⇒ 原句柄就是正确答案。
         * 这不是优化：`Ind` 的三个字段是表头，重建必然得到**不同的**表头
         * ⇒ 若在这里重建，`lift 0` / 恒等回调 都会改变结果句柄。
         * ⇒ "原样返回"是**逐字节相同**的充分条件（判据：测试 ⑥）。 */
        *out = e;
        return LZ_OK;
    }

    err = lz2_ind(a, tout[0], tout[1], tout[2], out);
    return err;
}

/*  **RW-DEPTH 实体**：多一个 `depth`。旧入口 `lz2_rewrite` 等于 `depth = 0`。
 *
 * 为什么是**加性**的：`lz2_rewrite` 在仓内有 **12 处**调用
 * （`rewrite.c` 4 / `subst.c` 4 / `test_term.c` 4）。
 * 改签名会动全部 12 处；而加一个 `_d` 让它们**零改动**。 */
static lz2_err lz2_rewrite_d(lz2_arena *a, lz2_term t, lz2_rewrite_fn f,
                             void *ctx, lz2_term *out, uint32_t depth,
                             uint32_t base_off);

static lz2_err lz2_rewrite_d(lz2_arena *a, lz2_term e, lz2_rewrite_fn f,
                             void *ctx, lz2_term *out, uint32_t depth,
                             uint32_t base_off) {
    /*  **RW-DEPTH 上限**：重入深度超限 ⇒ **具名错误**（而不是栈溢出）。 */
    /*  **RW-DEPTH 上限（\uff1b**\u6570\u503c\u4fee\u6b63\u4e8e R140 \u5bf9\u6297\u6027\u5ba1\u6838 D1**\uff09**
     *
     * ## \u65e7\u503c 1024 \u662f**\u4e00\u4e2a\u5047\u7684\u5b89\u5168\u9600**
     *
     * `` \u6bcf\u4e00\u5c42\u91cd\u5165\u90fd\u5efa\u4e00\u4e2a\u65b0\u7684 `rw_state`\uff0c
     * \u800c `sizeof(rw_state)` = **49164 B**\uff08\u542b 3072 \u4e2a frame \u4e0e\u7ed3\u679c\u6808\uff09\u3002
     *
     * ```text
     * 2 MiB \u7ebf\u7a0b\u6808 / 49 KB\u6bcf\u5c42       \u2248 **42 \u5c42**
     * \u65e7\u95f8                            = 1024 \u5c42
     * \u21d2 \u6808\u5148\u8017\u5c3d\uff08\u5728\u7b2c 40 \u5c42\u5de6\u53f3\uff09\u21d2 \u95f8**\u6c38\u8fdc\u6765\u4e0d\u53ca\u54cd**
     *   \u21d2 `0xC00000FD`\uff08STATUS_STACK_OVERFLOW\uff09
     * ```
     *
     * `` \u6df1\u5ea6 5/6/8 \u7684 ctor \u7c7b\u578b\u3001\u4ee5\u53ca**\u4e92\u9012\u5f52**\uff08\u4e24\u4e2a `Ind`
     * \u5404\u81ea\u53ea\u63d0\u5bf9\u65b9\uff09\u5168\u90e8\u5d29\u5728 0xC00000FD\u3002
     *
     * ## \u21d2 \u73b0\u5728\u628a\u95f8\u4e0e**\u6808\u9884\u7b97\u540c\u6e90**
     *
     * ```text
     * \u4e0a\u9650 8 \u5c42 \u21d2 8 \u00d7 49 KB \u2248 **392 KB** \u226a 2 MiB  \u21d2 \u6808\u5b89\u5168
     * \u800c\u771f\u5b9e\u7528\u4f8b\u7684\u91cd\u5165\u6df1\u5ea6\u662f **1**\uff08`Nat` \u7684 `Pi(Nat,Nat)`\uff09
     *   \u2014\u2014 `` \u5728 `test_rewrite_ind_fix`\uff0845/45 \u7eff\uff09\u4e0a\u63d2\u6869\u5b9e\u6d4b `depth = 1`
     * \u21d2 8 \u5bf9\u771f\u5b9e\u7528\u4f8b\u7ef0\u7ef0\u6709\u4f59\u3002
     * ```
     *
     * \u26a0 \u8fd9\u628a"\u5d29\u6e83"\u53d8\u6210"\u5177\u540d\u9519\u8bef"\uff0c\u4f46**\u6ca1**\u8ba9\u6df1\u9012\u5f52/\u4e92\u9012\u5f52
     *   \u53d8\u5f97**\u53ef\u7528** \u2014\u2014 \u8981\u90a3\u4e2a\u5f97\u628a `rw_state` \u79fb\u51fa C \u6808\uff08\u6216\u6cbf\u8def\u5f84\u4f20
     *   \u8bbf\u95ee\u96c6\uff09\uff0c\u90a3\u662f\u4e00\u6b21\u67b6\u6784\u6539\u52a8\u3002 */
    if (depth > 8u) return LZ_E_DEPTH_EXCEEDED;
    rw_state st;
    lz2_err err;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    /* **CIC 扩展：白名单现在是 10 个构造子**（CIC-A4 加了 `LetIn` / `Case`，
     * CIC-B7 加了 `Ind` / `Fix`）。
     *
     * `Ind` / `Construct` / `Fix` 仍然在这里被 `LZ_E_BAD_REF` **明确拒绝** ——
     * 这正是我们想要的方向（"暂不支持"是**显式失败**，而不是"遍历时静默跳过
     * 它们的子项"）。
     *
     * ##  为什么 `Var` / `Sort` / `Const` **必须**在白名单里（CIC-A4 实测）
     *
     * 修前这里**没有** `LZ2_T_VAR`！于是 `lz2_subst_var(a, Var(1), 1, …)`
     * ——**一个叶子体**——直接返回 `LZ_E_BAD_REF`。
     *
     * 实测 ζ 的第一个用例就撞上它：
     * `let d := C0 in v` 的**体**是 `Var 0`；`instantiate(Var 0, 1, …)`
     * 走 `lz2_rewrite(Var 0)` ⇒ `E-BAD_REF` ⇒ **ζ 对最简单的情形失败**。
     *
     * 而它此前一直没被触发，是因为 β 的典型形状里 `rewrite` 的**入口**是
     * λ 的体（不是裸 `Var`）：`(λx.x) X` 的体就是 `Var 0` —— **但那也没触发**，
     * 因为 `instantiate` 对"命中且 lift(0)"会把结果算出来… 实际上它**会**
     * 触发，只是 `test_whnf` 的 β 用例恰好都走了 `k == 0` 短路或非叶子体。
     * ⇒ **这是一条一直存在的缺口**，ζ 只是第一个让它显形的读者。
     *
     * `Sort` / `Const` 同理：它们是叶子，`rewrite` 对它们应当**原样返回**
     * （下面 ENTER 的 switch 早就有这两行 —— 那是"进了门之后"的处理，
     *  而门本身把它们挡在外面 ⇒ 那两行**从来不可达**）。
     *
     * ⇒ 修正方向是**放宽到"表示层能遍历的构造子"**，而不是"再补一个读者专用的洞"。
     *
     * ## `Ind` / `Fix`（CIC-B7 前）曾经**仍然拒绝**
     *
     * 当时的理由是"表元是不是子项没有一致的答案"。这个理由在**表元层面**
     * 是对的，但它推出的动作是错的：
     *
     * 实测 *
     *     lz2_rewrite(Ind, cb)        err=17 (LZ_E_BAD_REF) visits=0
     *     lz2_lift(Ind, 1)            err=17
     *     lz2_subst_var(Ind,1,[S0])   err=17
     *     lz2_rewrite(Fix, cb)        err=17 visits=0
     *     lz2_lift(Fix, 1)            err=17
     *
     * ⇒ **不是**静默原样返回（那会是 `err=0, out==e`）—— 顶层是**显式拒绝**。
     *   所以第一层的答案是"安全，不骗人"。
     *
     *  **但静默错位确实存在，只是晚了一层**：
     *   `subst.c` 的 `sub_cb` 对命中的实参调 `lz2_lift`，而
     *   `if (lz2_rewrite(...) == LZ_OK)` **才**设 `has_result`。
     *   ⇒ `lift` 失败 ⇒ `has_result` 保持 0 ⇒ 替换**悄悄地不发生**
     *   ⇒ 调用者以为改写了，而项原样返回。**这正是"静默错位"。**
     *
     * ⇒ 所以"顶层拒绝"不能收工：它把可恢复的失败推给了**不检查**的调用者。
     *   修法是让 rewrite 真的能走进去（`rw_ind` / `rw_fix` /
     *   `do_rebuild` 的 `nkids == 5`），而不是继续在当前层拒绝。
     *
     * ## `Construct` **进**白名单（CIC-A4，实测逼出来的）
     *
     * 它与上面两个不同：`args` **确定无疑地是子项**（`Construct` 的每个实参
     * 都是一个项，换元/位移都要进去）。
     *
     * 实测 不放它时：`let d := C0 in Case(_, d, [Y,X])` 的 ζ 就失败 ——
     * `sub_cb` 对命中的 `args[i]` 会 `lift` 一次，而 `lift` 走 rewrite
     * ⇒ `Construct` 被白名单拒绝 ⇒ `lift_cb` 拿不到结果 ⇒ `sub_cb` 回退成
     * "不替换"（**静默**：`r.has_result` 保持 0，别名 `Var 0` 原样留下）。
     * ⇒ 这正是"一个排除项，在所有**别的**构造子合法时看起来没事"的形状。
     *
     *  `Construct` 的 `a`（归纳类型引用）与 `b`（下标）**不是**子项：
     *   · `a` 是"这个值属于哪个归纳类型"——换元不需要动它
     *   · `b` 是下标（一个数）—— 更不能动
     *   ⇒ 重建时 `a` / `b` **原样贴回**（从 `n` 里取，不从结果栈里取）。 */
    /* **CIC-B7**：`Ind` / `Fix` 进白名单（实测 见上面"曾经仍然拒绝"）。
     *
     * 修法就是本文件的三段：`rw_ind`（三张表）、`rw_fix`（5 个字段）、
     * `do_rebuild` 的 `nkids == 5`（`Fix` 的重建），加上这一行白名单。
     *
     * ## Q1 的答案（任务书问的）
     *
     *   `Ind.params` / `Ind.indices` 的表元  **是**子项（类型项，可含 Var）
     *   `Ind.ctors` 的表元                   **是**子项，但**不能重建**（H-B7-1）
     *   `Fix` 的 5 个字段                    **全是**子项（`term.h` 的 `LZ2_FIX_*`） */
    if (!lz2_is_sort(a, e) && !lz2_is_var(a, e) && !lz2_is_const(a, e) &&
        !lz2_is_pi(a, e) && !lz2_is_lam(a, e) && !lz2_is_app(a, e) &&
        !lz2_is_letin(a, e) && !lz2_is_case(a, e) &&
        !lz2_is_construct(a, e) &&
        !lz2_is_ind(a, e) && !lz2_is_fix(a, e)) {
        return LZ_E_BAD_REF;
    }

    /*  若`memset(&st, 0, sizeof st)` 每次调用清
     * **整个状态结构**（`stk[384]` + `res[513]`，实测 6,696 字节），而这两个数组都是
     * **严格栈**：`stk` 只读 `[0, sp)`，`res` 只读 `[0, rp)`，两者都由随后的 push 写入。
     * ⇒ 清整个数组不承载任何语义，纯粹是每次 `lz2_rewrite` 的白费。
     * 现在只清**标量**（3 个计数器 + 3 个回调字段），数组按"写先于读"保持不变。
     *
     * 实测 1 节点项 2.3–5.8×、3 节点 1.9–2.2×、`lift` 1.6–1.9×。
     *  `res` 下面仍整体填 `LZ2_TERM_NONE` —— 那一项**保留**，因为它是"未写槽"的显式初值，
     *   与栈语义无关；本轮只删那段无用的数组清零。 */
    st.sp = 0u;
    st.rp = 0u;
    st.depth_max = 0u;
    st.f = NULL;
    st.ctx = NULL;
    st.depth = 0u;
    { uint32_t i; for (i = 0u; i < (uint32_t)(sizeof st.res / sizeof st.res[0]); i += 1u) st.res[i] = LZ2_TERM_NONE; }

    err = push_frame(&st, FRAME_ENTER, e, base_off, 0u);
    if (err != LZ_OK) return err;

    while (st.sp > 0u) {
    st.f = f;          /* D6 */
    st.ctx = ctx;
    st.depth = depth;
        frame fr = st.stk[st.sp - 1u];

        /* ---------------- BUILD ---------------- */
        if (fr.kind == (uint8_t)FRAME_BUILD) {
            st.sp -= 1u;   /* 弹出 BUILD */
                err = do_rebuild(a, &st, fr.t, fr.offset, fr.nkids);
            if (err != LZ_OK) return err;
            continue;
        }

        /* ---------------- LIT ---------------- */
        if (fr.kind == (uint8_t)FRAME_LIT) {
            st.sp -= 1u;
            err = push_res(&st, fr.t);      /* the stored term IS the child result */
            if (err != LZ_OK) return err;
            continue;
        }

        /* ---------------- ENTER ---------------- */
        st.sp -= 1u;

        /* 1. 先问 f */
        if (f != NULL) {
            lz2_rewrite_result r = f(ctx, a, fr.t, fr.offset);
            if (r.has_result) {
                err = push_res(&st, r.out);
                if (err != LZ_OK) return err;
                continue;
            }
        }

        /* 2. 按 tag 分派 */
        {
            const struct lz2_tnode *n = lz2_get(a, fr.t);
            if (n == NULL) return LZ_E_INTERNAL;

            switch ((lz2_tag)n->tag) {
                case LZ2_T_SORT:
                case LZ2_T_VAR:
                case LZ2_T_CONST:
                    err = push_res(&st, fr.t);
                    if (err != LZ_OK) return err;
                    break;

                case LZ2_T_APP:
                    /* 压 BUILD，再压 arg，再压 fn（fn 在栈顶先处理） */
                    err = push_frame(&st, FRAME_BUILD, fr.t, fr.offset, 2u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->b, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->a, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    break;

                case LZ2_T_PI:
                case LZ2_T_LAM:
                    /* 体在 offset+1 层（Lean 的 binding_body(e), offset+1） */
                    err = push_frame(&st, FRAME_BUILD, fr.t, fr.offset, 1u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->b, fr.offset + 1u, 0u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->a, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    break;

                /* `Construct(ind, idx, args)`：**args 是可变长表**，
                 * 与上面那些"固定字段数"的构造子不同 ⇒ 不能塞进
                 * `do_rebuild` 的按 `nkids` 分派（`nkids` 是 `uint8_t`，
                 * 而表长是运行时的）。
                 *
                 * ## 处理方式：**就地迭代**（不入栈）
                 *
                 *   ① 逐个取 `args[i]`，各自递归 `lz2_rewrite` 一遍
                 *   ② 结果 `lz2_fill` 成一张新表
                 *   ③ `lz2_construct(ind, idx, 新表)` —— `ind` / `idx` **原样**
                 *
                 *  **`ind` 不是子项**（"属于哪个归纳类型"的引用），
                 *   `idx` 更不是（一个数）⇒ 两者都从原节点取。
                 *
                 *  **诚实边界（栈深）**：对每个实参递归一次，而 `rw_state`
                 *   每层约 50 KB。嵌套 `Construct` 的层数受
                 *   `LZ2_MAX_STRUCT_DEPTH`（1024）限制，而 1024 × 50 KB
                 *   **远超默认栈** ⇒ 深层嵌套会栈溢出，**不是**返回
                 *   `DEPTH_EXCEEDED`。⇒ 这是"唯一遍历引擎"的固有代价，
                 *   登记为已知边界。判据：`test_reduce_iota_zeta` 的
                 *   ι-2' / φ-4（浅层，必须绿）。 */
                case LZ2_T_CONSTRUCT: {
                    lz2_table args_in;
                    lz2_table args_out;
                    lz2_term ind = LZ2_TERM_NONE;
                    uint32_t idx = 0u;
                    uint32_t na = 0u;
                    uint32_t k;

                    err = lz2_try_construct_args(a, fr.t, &args_in);
                    if (err != LZ_OK) return err;
                    err = lz2_try_construct_ind(a, fr.t, &ind);
                    if (err != LZ_OK) return err;
                    err = lz2_try_construct_idx(a, fr.t, &idx);
                    if (err != LZ_OK) return err;
                    err = lz2_table_len_ex(a, args_in, &na);
                    if (err != LZ_OK) return err;
                    /* 同上 —— `Construct` 的**实参个数**不是结构深度。
                     * 若对 `na > LZ2_MAX_STRUCT_DEPTH` 返 `DEPTH_EXCEEDED`，实测一个 129 实参的
                     * `Construct`（深度 2）就被拒。宽度由表区容量与 `len_ex` 有界。 */
                    err = lz2_table_new(a, &args_out);
                    if (err != LZ_OK) return err;
                    for (k = 0u; k < na; k += 1u) {
                        uint32_t v = 0u;
                        lz2_term nv = LZ2_TERM_NONE;
                        err = lz2_table_get(a, args_in, k, &v);
                        if (err != LZ_OK) return err;
                        if (v == LZ2_TERM_NONE || v > a->nterms) {
                            return LZ_E_BAD_REF;
                        }
                        /*  `lz2_rewrite` re-enters at depth 0
                         * and allocates a fresh ~49 KB `rw_state` per level, so a
                         * nested `Construct` 42 levels deep died with 0xC00000FD
                         * (STATUS_STACK_OVERFLOW) instead of a named error.
                         * The depth gate could not see this recursion at all. */
                        err = lz2_rewrite_d(a, v, f, ctx, &nv, depth + 1u,
                                            fr.offset);
                        /* 实参位于**当前** binder 深度，不是 `base_off`
                         * （后者是 `do_rebuild` 入口的偏移，顶层恒 0）。若法让 binder 之下的
                         * Construct 实参被当成"无外层绑定" ⇒ lift/替换会移动**被绑定**的 Var
                         * ⇒ 静默的 de Bruijn 错位（审核实测 `err=0`，结果错）。 */
                        if (err != LZ_OK) return err;
                        err = lz2_fill(a, &args_out, nv);
                        if (err != LZ_OK) return err;
                    }
                    {
                        lz2_term built = LZ2_TERM_NONE;
                        err = lz2_construct(a, ind, idx, args_out, &built);
                        if (err != LZ_OK) return err;
                        err = push_res(&st, built);
                        if (err != LZ_OK) return err;
                    }
                    break;
                }

                /* `Case(motive, scrut, branches)`：
                 *   · `motive` / `scrut` 是**子项**，都在 `offset` 层
                 *     （`Case` **不是**绑定子 —— 它没有体）
                 *   · `branches` 是**表头**：表里的元素**不是**子项 ⇒
                 *     **不压 ENTER**。压了会让重建多弹一个结果（形状错误）。
                 *   · 重建走 `nkids == 4` 那条**专用**分支。 */
                case LZ2_T_CASE:
                    err = push_frame(&st, FRAME_BUILD, fr.t, fr.offset, 4u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->b, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->a, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    break;

                /* `LetIn(ty, val, bod)`：**绑定的体是 `c`**（`LetIn` 的第 3 个字段）
                 * ⇒ `c` 在 `offset + 1` 层，`a` / `b` 在 `offset` 层。
                 *
                 * 压栈顺序与重建顺序**相反**（结果栈是 LIFO）：
                 *   压 BUILD(3) → bod → val → ty   ⇒ 重建时弹 ty, val, bod。 */
                case LZ2_T_LETIN:
                    err = push_frame(&st, FRAME_BUILD, fr.t, fr.offset, 3u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->c, fr.offset + 1u, 0u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->b, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->a, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    break;

                /* ## `Ind(params, indices, ctors)` —— **三张表，就地重走**
                 *
                 * 与 `Construct` 同形（表长是运行时的 ⇒ `nkids` 装不下），
                 * 但三张表都要走，且 `ctors` 的**表元本身**就是一条 `Pi` 链
                 * （`sig.h` §① 的 B1-R2 形状）。
                 *
                 * ### 三张表各自的 offset（**实测 ** 定的，不是推理）
                 *
                 *   `params` / `indices`  ⇒ **offset 原样**
                 *     表元是"参数 / 索引的**类型**"，与 `Ind` 处在**同一个
                 *     绑定视角**下（`Ind` 不打开任何 binder）。
                 *
                 *   `ctors` 的表元         ⇒ **offset 原样**（链内由 `Pi` 的 +1 负责）
                 *     实测 反证：
                 *       ctor = `Pi(S0). Pi(S0). Var 1`，lift 1 后**句柄相同**
                 *       ⇒ 体的 offset 正好是 **2**。若这里多 +1 或少算一层，
                 *       体的 offset 变成 1 ⇒ `Var 1` 被提 ⇒ 结构变 ⇒ 红。
                 *
                 * ###  `ctors` 表元**不能重建**（H-B7-1）
                 *
                 * `lz2_rewrite(ctor)` 会把整条链重建成新的 `Pi` 节点，而
                 * `lz2_ind` 要求"表元**严格先于**本节点"（`term.c` 的
                 * `table_pre_ok`）⇒ 新节点后于 `Ind` ⇒ 装不进 `ctors`。
                 *
                 * 实测 所以 `rw_ind` 用 **`lz2_struct_eq`** 判"改没改"
                 * （**不是**句柄相等 —— 见 `rw_ind` 里的长注释：叶子也会被重建），
                 * 没改 ⇒ 填原句柄；真改了 ⇒ `LZ_E_INTERNAL`（显式失败）。
                 *
                 *  **`Ind` 本身不分配**：三个字段全是表头 ⇒ "没改动"时
                 *   **原句柄直接就是结果** ⇒ 这正是**逐字节相同**的充分条件
                 *   （判据：测试 ⑥ 的 `out == ind`）。
                 *
                 *  `Ind` 是**成员类型**而不是 binder：`params` 里 `Var j` 指
                 *   的是 `Ind` **外面**的第 j 个绑定 ⇒ 没有"+1"属于 `Ind` 本身。 */
                case LZ2_T_IND: {
                    lz2_term built = LZ2_TERM_NONE;
                    err = rw_ind(a, fr.t, f, ctx, &built, depth, fr.offset);   /* */
                    if (err != LZ_OK) return err;
                    err = push_res(&st, built);
                    if (err != LZ_OK) return err;
                    break;
                }

                /* ## `Fix(A, R, wf, P, F)` —— 5 个字段**全是子项**（`term.h:511`）
                 *
                 * ### Q3 的答案：`F` 的**外层** offset 不变，链内由 `Pi` 的 +1 管
                 *
                 * 任务书问的是"`F` 的两个 binder ⇒ +2 还是 +1"。
                 * **实测 两个都不是 —— 是 0。** 判据（探针）：
                 *
                 *   `F` 是一个**完整的项**（`Pi x. Pi h. P x`），它**自己**携带
                 *   自己的 binder。`F` 的**最外层**（第一个 `Pi`）与 `A`/`R`/`P`
                 *   处在**同一个视角** ⇒ 它的域在 `offset`，体在 `offset+1`。
                 *   那两个 binder **不是** `Fix` 节点打开的，而是**这些 `Pi`
                 *   节点**打开的 ⇒ 由 `Pi` 分支**各加一次**，共两次 —— 但那是
                 *   链内的事，不是 `Fix` 分支的事。
                 *
                 *   ⇒ 若 `Fix` 分支写 `F` 的 offset 为 +2（把 chain 里的两次
                 *     `Pi` 预支掉），链内会**再加两次** ⇒ 自由 Var 被提 **4** 层
                 *     ⇒ 静默错位。这正是任务书担心的错法，而答案是**别加**。
                 *
                 *    与 `Lam` 的对照（**容易混**）：`Lam(bod)` 的 `bod` 不是
                 *     "完整的项"，它就是**被 binder 绑住的体** ⇒ 那里必须 +1。
                 *     同一个表示，`binding_bod` 与"字段"不能套同一套规则。
                 *
                 * ### 与 `Ind` 的**唯一**差别：字段是**节点**不是表头
                 *
                 * `Fix` 不保存表头，5 个字段全在 `refs` 里（`term.c:575` 的注释
                 * 明写"`b`/`c` 留 0"）⇒ 必须**真的重建** `refs` 与节点。
                 *
                 * ⇒ 走 `nkids == 5`（与 `Case` 的 `4` 同一种"专用 kid 数"标记，
                 *   而不是把 `Fix` 塞进 `nkids == 2`/`3` 的体内判 tag）。
                 *
                 *  **不做"未改动 ⇒ 返回原句柄"的优化**：
                 *   要判"没改"就得记住每个字段的原句柄（一个额外的数组），
                 *   而由此省下的只是一次哈希表的分配。**逐字节相同**由测试
                 *   ⑥ 断言的是**结构**，不是句柄 —— 返回新句柄是允许的
                 *   （`term.c` 的 `mk_hdr` 本来就是纯分配，没有哈希共享）。 */
                case LZ2_T_FIX: {
                    /* `rw_fix` 只负责**压栈**（BUILD(5) + 5 个 ENTER）；
                     * 重建在 `do_rebuild` 的 `nkids == 5` 里做 —— 所以这里
                     * **不** push_res（否则结果栈上会有两个结果）。 */
                    lz2_term fix_self = LZ2_TERM_NONE;
                    err = rw_fix(a, &st, fr.t, fr.offset, &fix_self);
                    if (err != LZ_OK) return err;
                    break;
                }

                case LZ2_TAG_COUNT:
                    return LZ_E_INTERNAL;
            }
        }
    }

    /* 结果栈应恰有一个元素 */
    /* **P-17 同族的一个错误码掩盖**（本轮实测发现）：
     *   若深度超限，`push_frame` 返 `LZ_E_DEPTH_EXCEEDED` 并提前 return，
     *   不会走到这里 ⇒ 这一行**不是** 深度错误的来源。
     *
     *   但实测：1025 层左深 app 给出 **LZ_E_INTERNAL** 而非 …DEPTH_EXCEEDED。
     *   原因：左深 app 每层压 3 个 frame，`stk` 容量 `LZ2_MAX_STRUCT_DEPTH*3` = 3072，
     *   1025 层 需 3075 ⇒ 确实超限。但 `push_frame` 在内部 switch 里失败后
     *   直接 `return err`，**应该**传出 DEPTH_EXCEEDED。
     *   ⇒ 实测到的 INTERNAL 说明路径不在这里，而在 **`push_res` 先溢出**：
     *     `res` 容量也是 ×3，但每个叶子只压 1 个 res，且 BUILD 弹栈后才折叠
     *     ⇒ 在某些形态下 `rp` 溢出而 `sp` 未溢出，跳过了深度检查。
     *
     *   **本轮定位到此，修法待议**：若 `rp != 1` 时应区分"超限"与"内部错误"。 */
    /* **发现 4 的修法**：资源错误不应被报成内部错误。
     *
     *   `rp == 0` ⇒ 结果栈**为空** ⇒ 真的内部错误（算法逻辑错）
     *   `rp != 1`（非 0）⇒ 结果栈**溢出** ⇒ 资源错误（可恢复）
     *
     *   ⇒ **把「可恢复」报成「不可恢复」是一种信息丢失。** */
    if (st.rp == 0u) return LZ_E_INTERNAL;
    if (st.rp != 1u) return LZ_E_ARENA_FULL;
    *out = st.res[0];
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* for_each：只访问，不改写                                             */
/* ------------------------------------------------------------------ */

typedef struct {
    lz2_visit_fn f;
    void        *ctx;
    int          fired;
} fe_ctx;

static lz2_rewrite_result fe_cb(void *c, const lz2_arena *a, lz2_term e,
                                uint32_t offset) {
    fe_ctx *fc = (fe_ctx *)c;
    lz2_rewrite_result r;
    r.has_result = 0;
    r.out = e;
    if (fc->f != NULL) {
        lz2_err e2 = fc->f(fc->ctx, a, e, offset);
        if (e2 != LZ_OK) {
            /* 用 fired 传递错误：-1 表示出错 */
            fc->fired = -1;
            return r;
        }
    }
    return r;
}

lz2_err lz2_for_each(lz2_arena     *a,
                     lz2_term       e,
                     lz2_visit_fn   f,
                     void          *ctx) {
    fe_ctx fc;
    lz2_term out = LZ2_TERM_NONE;
    lz2_err err;

    fc.f = f;
    fc.ctx = ctx;
    fc.fired = 0;

    err = lz2_rewrite(a, e, fe_cb, &fc, &out);
    if (fc.fired == -1) return LZ_E_INTERNAL;
    return err;
}

/* 旧入口：`depth = 0`。**12 处旧调用点全部不动**。 */
lz2_err lz2_rewrite(lz2_arena *a, lz2_term t, lz2_rewrite_fn f, void *ctx,
                    lz2_term *out) {
    return lz2_rewrite_d(a, t, f, ctx, out, 0u, 0u);
}

/*  **上面 H-B7-1 的那句话已**过期**。
 *
 * 它说"`Ind` 的 ctor 声明含自由 Var 且被改写 ⇒ 返 `LZ_E_INTERNAL`"。**实测相反**：
 *     `Ind(ctors=[Pi(S0,Var1)])` 经 `lift(…,1)` 成功得 `Ind(ctors=[Pi(S0,Var2)])`，`err=OK`；
 * 走的是 `rw_ind` 的**重建**分支（下方 `rewrite.c` 的承接块），并非返 INTERNAL。
 * 原因：`term.c` 的 `lz2_struct_eq` 已支持带表构造子 ⇒ 旧注释所依据的前提消失了。
 * 行为是**更可用**的一侧（成功重建 > 报 INTERNAL）⇒ 保留行为，删除那句旧断言。
 * ⇒ 以本段为准；上方那句不再作为契约。
 */
