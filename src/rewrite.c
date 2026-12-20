/* rewrite.c -- the one rewriting traversal engine.
 *
 * WHAT THIS MODULE DOES
 *
 *   Rewrites a term by walking every node once and asking a callback what to do at that
 *   node. Substitution, lifting and lowering are callbacks on this engine, and so is the
 *   visitor behind `lz2_for_each`. Other files do traverse terms -- comparison, reduction,
 *   inference and the positivity judgement each have their own walk -- but this is the only
 *   general rewriting traversal: a new rewriting operation is expressed by writing a
 *   callback, not by writing a walk.
 *
 * WHY ONE ENGINE AND NOT ONE PER OPERATION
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
 *   The engine uses an explicit stack, because recursion whose depth is bounded only by
 *   the term is not admissible here. Frames come in two kinds:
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
 *   Both stacks are sized from `LZ2_MAX_STRUCT_DEPTH` by multiplication, so raising the
 *   depth limit raises them as well. The frame array has room for three frames per level,
 *   while the gate that stops the walk admits `LZ2_FRAMES_PER_LEVEL` frames per level; the
 *   gate is the binding one, and the array is a ceiling that the walk cannot reach through
 *   it. Running out of either stack is a named error, never a wrap.
 *
 * NO NODE IS MODIFIED
 *
 *   Rebuilding allocates new nodes; the input term is never touched, so two callers may
 *   hold the same term without coordinating. A parent is reported back unchanged only for
 *   the two forms that can decide it -- `Case` and `Ind`, whose tables are compared element
 *   by element -- and "unchanged" is decided by structural comparison, not by handle
 *   identity, because a rebuild that recomputes an identical parent legitimately produces a
 *   different handle. `App`, `Pi`, `Lam`, `LetIn` and `Fix` are always rebuilt.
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

/*  结果栈必须按真实最坏形状配。
 *
 * `Fix` 每层最坏留 4 个待定结果（`A`、`R`、`wf`、`P`），`LZ2_RES_PER_LEVEL` 就是这个 4；
 * `res` 的大小因此是 `LZ2_MAX_STRUCT_DEPTH * LZ2_RES_PER_LEVEL + 1`。
 *
 * 配小了的后果不是"模型算不准"，而是越界写：`res` 在结构体里紧接在 `stk` 之后、`sp`
 * 之前，越过 `res` 末尾的写入落在计数器上 —— 之后 `while (sp > 0)` 与 `pop_res` 用的
 * 就是被改写过的值，等于任意越界读写。这种缺陷不改变编译结果，也不稳定崩溃，取决于
 * 布局。 */
typedef struct {
    frame     stk[LZ2_MAX_STRUCT_DEPTH * 3u];
    lz2_term  res[LZ2_MAX_STRUCT_DEPTH * LZ2_RES_PER_LEVEL + 1u];
    uint32_t  sp;
    uint32_t  rp;
    uint32_t  depth_max;   /* 见过的最深层数，用于诊断 */
    /* 重建步骤需要回调、上下文与重入深度：`Case` 的分支表由重新进入引擎改写，
     * 而 `do_rebuild` 没有别的途径拿到 `f` / `ctx`。 */
    lz2_rewrite_fn f;
    void          *ctx;
    uint32_t       depth;
} rw_state;

static lz2_err push_frame(rw_state *s, frame_kind kind, lz2_term t,
                          uint32_t offset, uint8_t nkids) {
    /* 深度上限必须是显式规则：查 `sp` 的上限，而不是数组容量。
     *
     * 若只查数组容量（`sp >= MAX * 3`），稳态每层只压 2 个 frame ⇒ 真实深度上限是名义
     * 值的 1.5 倍，而常量名写的是名义值：名字与语义不符，偏差还会随栈布局变化。
     *
     * ⇒ 上限写成 `LZ2_MAX_STRUCT_DEPTH * LZ2_FRAMES_PER_LEVEL`：它只依赖两个常量，不依赖
     * 数组怎么配，于是改布局不会悄悄改变可达深度。
     *
     * 注意 `offset` 是绑定深度（对应 Lean 的 `binding_body(e), offset+1`），即
     * `Pi`/`Lam` 的绑定层数；链式 `App` 的 `offset` 恒为 0，因此它监控不了结构深度 ——
     * 结构深度由 `sp` 监控，两件事分开管。 */
    if (s->sp >= LZ2_MAX_STRUCT_DEPTH * LZ2_FRAMES_PER_LEVEL) {
        return LZ_E_DEPTH_EXCEEDED;
    }
    /*  `need` 必须是 1，不能是 0：`lz2_rem_short(sp, 0, cap)` 问的是"`sp + 0 > cap`
     * 吗"，于是 `sp == cap` 通过检查，随后写 `stk[cap]`。深度闸在上方，当前使这一行
     * 不可达；但同一处差一位在结果栈上会直接写坏计数器（见 `push_res`）。 */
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
    /*  `need` 同样是 1。若写成 0，`rp == cap` 会通过检查并写 `res[cap]`；`res` 紧邻
     * 计数器的布局使这次写入落在 `sp` 上，改写机器自己的栈深度。 */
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
/* 前置声明：`Case` 的分支表由重新进入同一个引擎改写，`do_rebuild` 需要它。 */
static lz2_err lz2_rewrite_d(lz2_arena *a, lz2_term t, lz2_rewrite_fn f,
                             void *ctx, lz2_term *out, uint32_t depth,
                             uint32_t base_off);

static lz2_err do_rebuild(lz2_arena *a, rw_state *s, lz2_term t,
                             uint32_t offset, uint8_t nkids) {
    const struct lz2_tnode *n = lz2_get(a, t);
    lz2_err e;

    if (n == NULL) return LZ_E_INTERNAL;

    /* `Case`：2 个子项（motive、scrut）加一个"表头原样贴回"的字段。
     *
     * `nkids` 是"等几个子结果"，所以这里不能是 2：`nkids == 2` 那条分支只处理 `App`，
     * 而 `Case` 的重建还需要把 `branches` 表头原样贴回去（表元不是子项）。
     *
     * ⇒ 用 4 作为"`Case` 专用"的 kid 数：它是"2 个子项 + 表字段"的显式标记。把两种语义
     * 挤进同一个数字，会让 `switch` 里出现"按 tag 再判一次"的体内分支，那正是重复审计
     * 禁止的形状。 */
    if (nkids == 4u) {
        lz2_term c_scrut, c_motive, out = LZ2_TERM_NONE;
        /* ENTER 压栈顺序：`BUILD(4)` → `scrut` → `motive`（motive 在栈顶、先处理）
         * ⇒ `res` 先收 motive、后收 scrut（LIFO）⇒ 第一次 `pop_res` 拿到 scrut 的结果。 */
        if (pop_res(s, &c_scrut) != LZ_OK) return LZ_E_INTERNAL;
        if (pop_res(s, &c_motive) != LZ_OK) return LZ_E_INTERNAL;

        switch ((lz2_tag)n->tag) {
            case LZ2_T_CASE:
                {
                    /* 分支表也要改写。
                     *
                     * 只贴回 `n->c` 会让 lift / subst 进不去分支：`plus 2` 会产出一个
                     * 自由 `Var 0`（问题出在体里那个 `Case` 的计算）。
                     *
                     * 每个分支由重新进入本引擎改写，与 `Ind` 的 ctor 表路径同形。若所有
                     * 分支回来都结构相同、且 motive 与 scrut 也没变，则返回原节点，保持
                     * "未改动即同句柄"这一性质 —— lift / subst 依赖它。 */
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
                    /* any_changed 还必须覆盖 motive / scrut：它们在进入这里之前已被机器
                     * 改写，因此即使每个分支都相同，只要二者之一变了就要重建。 */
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
        /* 压栈顺序：`BUILD` 之后先压 arg 再压 fn ⇒ fn 在栈顶、先出结果，于是结果栈里
         * 先出现 fn 的结果 ⇒ 弹栈时先拿到 arg 的结果。 */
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
        /* 弹栈顺序用字段名写，不用"第 1 / 第 2"：
         *
         * ENTER 压：`BUILD(3)` → `bod` → `val` → `ty`（`ty` 在栈顶、先处理）
         * ⇒ `res` 先收 `ty`、再 `val`、最后 `bod`（LIFO）
         * ⇒ 第一次 `pop_res` 拿到的是 `bod` 的结果，最后一次是 `ty`。
         *
         * 用量词（"第 k 个字段"）写这一段的两个版本都把顺序弄反了，而且两版都不崩、
         * 不报错：一版把体当成值 ⇒ `let y := Y in (let x := X in Var 1)` 归约成 `Y`
         * 这个巧合掩盖了错误；另一版把类型当成体 ⇒ 结果直接是类型。
         * ⇒ 用字段名做临时变量名，让"顺序"在读代码时无法被忽略。 */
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
        /* `Fix`：唯一 5 个字段全是子项的构造子。
         *
         * `nkids` 是 `uint8_t` ⇒ 5 在这里是专用标记（与 `Case` 的 4 同族），而不是"某条
         * 通用分支恰好装得下"。
         *
         * 弹栈顺序仍用字段名写（理由同 `nkids == 3` 那段）：
         *
         *   ENTER 压：BUILD(5) → F → P → wf → R → A（A 在栈顶、最先处理）
         *   ⇒ res 收序：A, R, wf, P, F
         *   ⇒ 第一次 `pop_res` 拿到的是 F，最后一次是 A。 */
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
                /* 按 `LZ2_FIX_*` 的正序填（顺序是规范的一部分）：写成 A,R,wf,P,F，
                 * 不用数下标。 */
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
/* `Ind` / `Fix`：`nkids` 协议之外的两个构造子                        */
/* ------------------------------------------------------------------ */
/* 压栈约定：每个子项压完立刻返回给主循环（子项 ENTER 在栈顶 ⇒ 主循环下一轮就处理它）。
 * 不能压两个再走：主循环会先处理后压的那个，结果栈顺序颠倒，而且不报错。 */

/* `Fix(refs)`：5 个字段全是子项，offset 一律原样。
 *
 * `F` 是一个完整的项（`Pi x. Pi h. P x`），自己携带自己的 binder。它的最外层（第一个
 * `Pi`）与 `A` / `R` / `P` 处在同一个视角 ⇒ `F` 的域在 `offset`、体在 `offset+1`，后者
 * 由 `Pi` 分支加，不是这里加。链里那两个 binder 由两个 `Pi` 节点各加一次，同样是链内
 * 的事。
 *
 * 对照：`Lam` 的 `bod` 不是完整项，它就是被 binder 绑住的体 ⇒ 那里必须加一。同一个
 * 表示里，"字段"与"被绑的体"不能套同一套规则。
 *
 * 若这里写 +2（把链里的两个 binder 预支掉），链内会再加两次 ⇒ 自由 Var 被提 4 层 ⇒
 * 静默错位。 */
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
        /*  只有 `R` / `wf` 的 0 是 AUTO 哨兵。`A` / `P` / `F` 的 0 没有 AUTO 语义 ⇒
         * 保持拒绝（`lz2_fix` 本身会接受这些 0，而 lift 会把 0 静默保存 —— 那是放宽错误
         * 信号）。 */
        if (k[i] == LZ2_TERM_NONE && i != (uint32_t)LZ2_FIX_R && i != (uint32_t)LZ2_FIX_WF) {
            return LZ_E_BAD_REF;
        }
        /*  已知边界：`refs` 允许 `R = wf = NONE`（AUTO 形式），而这里拒绝 0。因此一个
         * 含自由 Var 的 AUTO-Fix 在 lift / rewrite 上会得到一个具名的 `E_BAD_REF`，而不是
         * 一个错位的项。
         *
         * 为什么这样是对的形态：若闭性判定把这类项误判为闭，`theta_push_ex` 就不会 lift，
         * 项被静默错位；现在它是显式错误。真正放开需要给 `A` / `P` / `F` 定义 AUTO 语义
         * （`R` / `wf` 已有，由 `FRAME_LIT` 承载），那是规范问题。 */
    }

    /* 字段按 `LZ2_FIX_*` 的正序压：A, R, wf, P, F。
     *
     * 倒序压栈：`push_frame` 把新 frame 放在 `stk[sp]` 再 `sp += 1`，所以 `stk[0]` 是
     * 栈底、`stk[sp-1]` 是栈顶。压 `F` 最后 ⇒ `F` 在栈顶 ⇒ 最先处理；压 `A` 最先 ⇒
     * `A` 最后。结果栈顺序因此是 `F, P, wf, R, A`，与 `do_rebuild` 的 `nkids == 5`
     * 那段 `pop_res`（先弹 `c_F`）严格对应。 */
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

/* `Ind(params, indices, ctors)`：三张表，就地迭代。
 *
 * 三张表的 offset：
 *   `params` / `indices`  表元与 `Ind` 处在同一个绑定视角（`Ind` 不打开 binder）⇒
 *                         `offset` 原样。表元可以重建，每层走一次 `lz2_rewrite`。
 *   `ctors`               表元是 `Pi` 链 ⇒ 链的体在 `offset+1`，由 `Pi` 分支加，这里
 *                         不加。
 *
 * `ctors` 的表元同样可以重建：重建后的整条链是新的 `Pi` 节点，按新句柄填进新表，而新
 * `Ind` 在填表之后才分配 ⇒ 表元仍先于本节点，`lz2_ind` 的次序要求因此成立。
 *
 * 直接自引用的表元（`v == e`）必须原样保留：重新进入引擎会让 `Ind -> table -> Ind`
 * 无限递归。间接自引用（表元里含本节点，如递归构造子的 `Pi(Ind, Ind)`）由 `mentions`
 * 在有限层内识别，同样原样保留 —— 这类表元里的自由 Var 因此不会被 lift / 代换。
 *
 * "改没改"用 `lz2_struct_eq` 判，不用句柄相等：理由见本函数内那段说明。 */
/* 前置声明：`rw_ind` 定义在 `lz2_rewrite_d` 之前。 */
static lz2_err lz2_rewrite_d(lz2_arena *a, lz2_term t, lz2_rewrite_fn f,
                             void *ctx, lz2_term *out, uint32_t depth,
                             uint32_t base_off);

/*  `e` 是否出现在 `v` 的前 `d` 层里？
 *
 * 需要它是因为递归构造子的类型形如 `Pi(Ind, Ind)` —— 它直接含有本 `Ind`，直接重入
 * `lz2_rewrite_d` 会 `Ind -> Pi -> Ind` 无限递归。
 *
 * 深度有界（每层 `d - 1`），因此本函数自身不会循环。当前调用方给的层数是 64：构造子
 * 类型是浅包装，但自引用可以落在第四个 binder 之后，给 4 会把可判的表元误判成环。
 * 判据：`test_rewrite_ind_fix` 的 ③b。
 *
 * 漏判（比 `d` 更深）时表元仍会被重入改写，此时剩下的防线是引擎的重入深度闸。
 *
 * 仅有深度界还不够：递归归纳 `Nat` 的表元里又有 `Nat`，找另一个归纳
 * `Point` 于 `Nat` 函数域的表元时会反复重走 `Nat` 的三张表，路径深度受限
 * 但路径数是分支指数。因此本搜索对 Ind 节点做 (句柄, 剩余深度) memo：
 * 同一节点以不更深的预算再次到达时直接返回；到达更浅的剩余深度时更新
 * 预算再走。固定容量的 memo 满时退回无记忆的深度受限遍历（仍是旧语义，
 * 深度每层递减故有限），不会为了快而答一个假的“命中/不命中”。
 * 回归判据：`test_recursor_infer`（Point.rec 的类型必须 infer 成 YES）。 */
typedef struct {
    const lz2_arena *a;
    lz2_term e;
    lz2_term seen[LZ2_MAX_STRUCT_DEPTH];
    uint32_t seen_d[LZ2_MAX_STRUCT_DEPTH];
    uint32_t nseen;
} mentions_ctx;

static int mentions_rec(mentions_ctx *mc, lz2_term v, uint32_t d) {
    const lz2_arena *a = mc->a;
    const struct lz2_tnode *n;

    if (v == mc->e) return 1;
    if (d == 0u) return 0;
    n = lz2_get(a, v);
    if (n == NULL) return 0;
    switch ((lz2_tag)n->tag) {
        case LZ2_T_PI:
        case LZ2_T_LAM:
        case LZ2_T_APP:
            return mentions_rec(mc, (lz2_term)n->a, d - 1u) ||
                   mentions_rec(mc, (lz2_term)n->b, d - 1u);
        case LZ2_T_CONSTRUCT: {
            /*  除了 `a`（`ind`），还要看 `c`（实参表）。
             *
             *  漏读 `c` 的后果：一个递归构造子的实参里含本 `Ind` 时（例如
             *  `Construct(c, i, [Ind(...)])`），`mentions` 说"不含" ⇒ 该表元
             *  被重新进入改写 ⇒ `Ind -> Construct -> Ind` 的环只能靠重入深度闸兜住，
             *  于是报 `DEPTH_EXCEEDED` 而不是按"间接自引用、原样保留"处理。
             *
             *  审计实测 12/13：补上 `c` 之后该情形按原样保留。 */
            lz2_table tb;
            uint32_t tl = 0u, ti;

            if (mentions_rec(mc, (lz2_term)n->a, d - 1u)) return 1;
            tb.mark = (size_t)-1;
            tb.head = (uint32_t)n->c;
            tb.owner = a;
            if (tb.head == 0u) return 0;
            if (lz2_table_len_ex(a, tb, &tl) != LZ_OK) return 0;
            for (ti = 0u; ti < tl; ti += 1u) {
                uint32_t v2 = 0u;

                if (lz2_table_get(a, tb, ti, &v2) != LZ_OK) return 0;
                if (mentions_rec(mc, (lz2_term)v2, d - 1u)) return 1;
            }
            return 0;
        }
        /*  本 `switch` 枚举穷尽，没有 `default:`。
         *
         * 用 `default: return 0;` 表达"这些 tag 不往下看"，会同时承担两件事：
         *   ① 语义：`Sort` / `Var` / `Const` 是叶子；`Ind` / `Case` / `Fix` / `LetIn`
         *      本函数有意不深入；
         *   ② 兜底：将来加一个 tag 时，编译器不会告诉你。
         * ⇒ 把 ① 写成显式分支（语义逐 tag 可读），并用 `case LZ2_TAG_COUNT` 把 ② 交给
         *    编译器：项目构建以 `-Werror=switch` 把新增 tag 变成编译失败。 */
        case LZ2_T_SORT:
        case LZ2_T_VAR:
        case LZ2_T_CONST:
            return 0;                       /* 叶子：不可能再提到别的项 */
        case LZ2_T_LETIN: {
            /*  三个字段全是子项：`a` = 类型、`b` = 值、`c` = 体。
             *
             *  此处曾与 `CASE` / `FIX` / `IND` 一起 `return 0`（"带表或不深入"）。
             *  但 `LetIn` 的三个字段都是**项**，一个递归构造子的类型/值/体里含本
             *  `Ind` 时，`mentions` 说"不含" ⇒ 该子项被重新进入改写 ⇒
             *  `Ind -> LetIn -> Ind` 的环只能靠重入深度闸兜住 ⇒ 报 `DEPTH_EXCEEDED`
             *  而不是按"间接自引用、原样保留"处理。审计实测 8/8。 */
            return mentions_rec(mc, (lz2_term)n->a, d - 1u) ||
                   mentions_rec(mc, (lz2_term)n->b, d - 1u) ||
                   mentions_rec(mc, (lz2_term)n->c, d - 1u);
        }
        case LZ2_T_CASE: {
            /*  `a` = motive、`b` = scrutinee（都是项）；`c` = 分支表。 */
            lz2_table tb;
            uint32_t tl = 0u, ti;

            if (mentions_rec(mc, (lz2_term)n->a, d - 1u)) return 1;
            if (mentions_rec(mc, (lz2_term)n->b, d - 1u)) return 1;
            tb.mark = (size_t)-1;
            tb.head = (uint32_t)n->c;
            tb.owner = a;
            if (tb.head == 0u) return 0;
            if (lz2_table_len_ex(a, tb, &tl) != LZ_OK) return 0;
            for (ti = 0u; ti < tl; ti += 1u) {
                uint32_t v2 = 0u;

                if (lz2_table_get(a, tb, ti, &v2) != LZ_OK) return 0;
                if (mentions_rec(mc, (lz2_term)v2, d - 1u)) return 1;
            }
            return 0;
        }
        case LZ2_T_FIX: {
            /*  `a` = 5 元引用表；`b` / `c` 必为 0（`arena_invariant` 保证）。 */
            lz2_table tb;
            uint32_t tl = 0u, ti;

            tb.mark = (size_t)-1;
            tb.head = (uint32_t)n->a;
            tb.owner = a;
            if (tb.head == 0u) return 0;
            if (lz2_table_len_ex(a, tb, &tl) != LZ_OK) return 0;
            for (ti = 0u; ti < tl; ti += 1u) {
                uint32_t v2 = 0u;

                if (lz2_table_get(a, tb, ti, &v2) != LZ_OK) return 0;
                if (mentions_rec(mc, (lz2_term)v2, d - 1u)) return 1;
            }
            return 0;
        }
        case LZ2_T_IND: {
            /*  三张表：`params` / `indices` / `ctors`。
             *
             *  `ctors` 的表元是 `Pi` 链，链里可以提到本 `Ind` —— 那正是递归归纳类型
             *  最常见的形态，也是本函数存在的理由。 */
            lz2_table tb;
            uint32_t tl = 0u, ti;
            uint32_t f;

            /*  Memoize the Ind nodes already explored by this top-level
             *  search.  Without it, looking for Point in a constructor field
             *  of type Nat repeatedly walks every self-referential table of
             *  Nat (and of every other earlier recursive Ind) once per
             *  branch: the depth bound terminates each path, but the number
             *  of paths is exponential and inferring the generated Point.rec
             *  type never returns.  A node revisited with no more remaining
             *  depth cannot discover anything new.  If the fixed memo fills,
             *  skip memoizing and continue the depth-bounded traversal: the
             *  answer stays exact and the depth still decreases per step. */
            {
                uint32_t si;
                int found = 0;
                for (si = 0u; si < mc->nseen; si += 1u) {
                    if (mc->seen[si] == v) {
                        if (mc->seen_d[si] >= d) return 0;
                        mc->seen_d[si] = d;
                        found = 1;
                        break;
                    }
                }
                if (found == 0) {
                    if (mc->nseen < (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
                        mc->seen[mc->nseen] = v;
                        mc->seen_d[mc->nseen] = d;
                        mc->nseen += 1u;
                    }
                }
            }

            for (f = 0u; f < 3u; f += 1u) {
                tb.mark = (size_t)-1;
                tb.head = (f == 0u) ? (uint32_t)n->a
                        : (f == 1u) ? (uint32_t)n->b
                                    : (uint32_t)n->c;
                tb.owner = a;
                if (tb.head == 0u) continue;
                if (lz2_table_len_ex(a, tb, &tl) != LZ_OK) return 0;
                for (ti = 0u; ti < tl; ti += 1u) {
                    uint32_t v2 = 0u;

                    if (lz2_table_get(a, tb, ti, &v2) != LZ_OK) return 0;
                    if (mentions_rec(mc, (lz2_term)v2, d - 1u)) return 1;
                }
            }
            return 0;
        }
        case LZ2_TAG_COUNT:
            break;                          /* 编译期哨兵：新 tag 会在本行失配 */
    }
    return 0;
}


static int mentions(const lz2_arena *a, lz2_term v, lz2_term e, uint32_t d) {
    mentions_ctx mc;
    mc.a = a;
    mc.e = e;
    mc.nseen = 0u;
    return mentions_rec(&mc, v, d);
}

/*  `rw_ind` 必须带 `offset`。
 *
 * `Ind` 的表元是外部类型（`params` 里 `Var j` 指向 `Ind` 外面第 j 个绑定，所以不 +1）；
 * 但若 `Ind` 自己处在 binder 之下，那些 `Var` 就不是自由的 —— 丢掉 `offset` 会让
 * lift / 代换把它们往上挪。 */
static lz2_err rw_ind(lz2_arena *a, lz2_term e, lz2_rewrite_fn f, void *ctx,
                      lz2_term *out, uint32_t depth, uint32_t offset) {
    lz2_table tin[3];
    lz2_table tout[3];
    uint32_t len[3];
    uint32_t s;
    lz2_err err;
    int changed = 0;
    lz2_term arity = LZ2_TERM_NONE;

    err = lz2_try_ind_params(a, e, &tin[0]);
    if (err != LZ_OK) return err;
    err = lz2_try_ind_indices(a, e, &tin[1]);
    if (err != LZ_OK) return err;
    err = lz2_try_ind_ctors(a, e, &tin[2]);
    if (err != LZ_OK) return err;

    /*  **arity 随重建保留，并在 P5 一并遍历。**
     *
     *  重建 `Ind` 必须给出与原件相同的 `d`，否则 `lift` / 代换会把一个
     *  `Nat : Sort 1` 变成 `Nat : 未声明` —— 一个静默的语义降级（宇宙从
     *  `Type 0` 掉回"推不出"）。`lz2_struct_eq` 把 `d` 算进结构，所以
     *  "重建后仍与原件结构相等"这条判据也会当场变红。
     *
     *  P5: arity 是层级模板的一部分（可能含 level param），与三张表处于同一
     *  外层 binder 偏移下。若它因 lift/subst/level 实例化而改变，下面的
     *  `lz2_ind_decl` 会用新 arity 重建节点。 */
    err = lz2_try_ind_arity(a, e, &arity);
    if (err != LZ_OK) return err;
    /* P5: the arity is a term too.  It may contain level parameters (P5
     * levelParams templates) and free term variables of enclosing binders
     * (when the Ind sits under a binder).  Traverse it at the same offset as
     * the Ind node's other table elements; a changed arity is rebuilt with
     * lz2_ind_decl below. */
    if (arity != LZ2_TERM_NONE) {
        lz2_term narity = LZ2_TERM_NONE;
        err = lz2_rewrite_d(a, arity, f, ctx, &narity, depth + 1u, offset);
        if (err != LZ_OK) return err;
        if (!lz2_struct_eq(a, narity, arity)) {
            arity = narity;
            changed = 1;
        }
    }

    for (s = 0u; s < 3u; s += 1u) {
        uint32_t j;
        err = lz2_table_len_ex(a, tin[s], &len[s]);
        if (err != LZ_OK) return err;
        /*  表宽不是结构深度，不能用 `DEPTH_EXCEEDED` 拒。
         *
         * 一个 129 元的 `Ind` 结构深度只有 2；用深度上限去拦表宽会返回一个名字错误、
         * 原因也错误的结果。宽度由表区容量（`a->tbl_cap`）与 `lz2_table_len_ex` 的迭代
         * 上界（`ntbl + 1`，已拒环）界定：逐元遍历是线性工作，不会无限递归。新表装不下
         * 时 `lz2_fill` 会具名返回 `ARENA_FULL`。 */
        err = lz2_table_new(a, &tout[s]);
        if (err != LZ_OK) return err;
        for (j = 0u; j < len[s]; j += 1u) {
            uint32_t v = 0u;
            lz2_term nv = LZ2_TERM_NONE;
            int elem_changed = 0;
            err = lz2_table_get(a, tin[s], j, &v);
            if (err != LZ_OK) return err;
            if (v == LZ2_TERM_NONE || v > a->nterms) return LZ_E_BAD_REF;
            /* 自引用与含本节点的表元：原样保留，不重入。
             *
             * 环在这种结构里必然是"某个表元就是本节点"或"表元里含本节点"：前者一句
             * 比较即可，后者由 `mentions` 在有限层内识别。
             *
             * 这一支不遍历，而返回值是 `LZ_OK`。后果必须写在这里，因为读代码的人会
             * 以为"拒绝"意味着"报错"：
             *   · 该表元里的自由 Var 不会被 lift，也不会被代换；
             *   · `for_each` 不会访问它的子项；
             *   · 调用方拿到的是 `LZ_OK` 与原句柄 ⇒ 一个"看起来成功、但类型项静默
             *     错位"的项。
             *
             * 为什么不改成具名拒绝：那会改掉"递归归纳可以 lift"这一行为（判据
             * `test_ctor_form_b` 与 `test_rewrite_ind_fix` 都钉住了当前的 `OK`）；
             * 为什么不加 visited 集：重建环状项需要不动点语义或后置回填，是引擎级
             * 改动。 */
            if (v == e) {
                nv = e;
            } else if (/* 层数取 64：`Vec` 一类的自引用落在第四个 binder 之后，4 层走不到 */
                mentions(a, v, e, 64u)) {
                nv = v;
            } else {
            /*  重入带 `depth + 1`。
             *
             * 引擎（`push_frame`）本来就有帧栈上限，但本处是真的 C 递归：每次重入都新建
             * 一个 `rw_state`（当前容量下约 6.7 KB）⇒ 各自的栈上限互不知情 ⇒
             * `Ind -> Pi -> Ind` 的间接环会让 C 栈耗尽，而不是给出可诊断的错误。
             *
             * ⇒ 重入深度由 `lz2_rewrite_d` 的深度闸统一限制，本处只负责把 `depth` 递增。 */
            {
                /* Parameter entries are types of parameter j under the j
                 * previous parameter binders; index entries are under all
                 * parameters and the j previous indices.  Pass that internal
                 * depth so lift/substitution leaves the template's own
                 * bound parameter references alone and shifts only genuine
                 * outer free variables. */
                uint64_t inner = 0u;
                uint64_t off2;
                if (s == 0u) inner = (uint64_t)j;
                else if (s == 1u) inner = (uint64_t)len[0] + (uint64_t)j;
                off2 = (uint64_t)offset + inner;
                if (off2 > (uint64_t)UINT32_MAX) return LZ_E_DEPTH_EXCEEDED;
                err = lz2_rewrite_d(a, v, f, ctx, &nv, depth + 1u,
                                    (uint32_t)off2);
            }
            if (err != LZ_OK) return err;
            }

            /*  判"改没改"必须用结构相等，不是句柄相等。
             *
             * 写成 `nv != v` 是错的，而且错得隐蔽：`rewrite` 对叶子也会重建节点
             * （`Sort` / `Var` / `Const` 在 ENTER 里原样返回，但只要外面有 `BUILD`，
             * `do_rebuild` 就会为新父节点重新分配孩子，而 `lz2_pi` 之类不复用旧节点）
             * ⇒ 一个不含任何 `Var` 的 ctor 链，`nv` 照样不等于 `v`。
             *
             * 后果：恒等回调也会被误判成"ctor 被改了" ⇒ 返回 `LZ_E_INTERNAL`。
             * ⇒ 判据改成 `lz2_struct_eq(a, nv, v)`：相等即语义未变，填原句柄（先于
             * `Ind`，次序不变量成立）；不等则说明 ctor 声明真的被改了，按重建处理。 */
            if (!lz2_struct_eq(a, nv, v)) {
                elem_changed = 1;
                changed = 1;
            }
            /* 结构没变 ⇒ 填原句柄（不是 `nv`）：这只是省一张表元，真正的作用是让"未
             * 改动"的 `Ind` 在下面走 `*out = e`。 */
            err = lz2_fill(a, &tout[s], elem_changed != 0 ? nv : v);
            if (err != LZ_OK) return err;
        }
    }

    if (!changed) {
        /* 三张表一个字节都没变 ⇒ 原句柄就是正确答案。
         * 这不是优化：`Ind` 的三个字段是表头，重建必然得到不同的表头 ⇒ 若在这里重建，
         * `lift 0` 与恒等回调都会改变结果句柄。⇒ "原样返回"是逐字节相同的充分条件。 */
        *out = e;
        return LZ_OK;
    }

    /*  重建必须用**同一个**入口：有 arity 的走 `lz2_ind_decl`，否则走
     *  `lz2_ind`。写成 `lz2_ind` 一处会静默丢掉 arity；写成总有 arity 的
     *  入口会把旧形态变成"声明的 d = 0"，与逐字节相同的要求冲突。 */
    if (arity != LZ2_TERM_NONE) {
        err = lz2_ind_decl(a, arity, tout[0], tout[1], tout[2], out);
    } else {
        err = lz2_ind(a, tout[0], tout[1], tout[2], out);
    }
    return err;
}
/*  重入版本：多一个 `depth`。公开入口 `lz2_rewrite` 等于 `depth = 0`。
 *
 * 为什么是加性的（多一个入口）而不是改签名：已有调用点分布在 `subst.c`、`sig.c` 与
 * 判据中，改签名会动全部；加一个 `_d` 让它们零改动。 */
static lz2_err lz2_rewrite_d(lz2_arena *a, lz2_term t, lz2_rewrite_fn f,
                             void *ctx, lz2_term *out, uint32_t depth,
                             uint32_t base_off);

static lz2_err lz2_rewrite_d(lz2_arena *a, lz2_term e, lz2_rewrite_fn f,
                             void *ctx, lz2_term *out, uint32_t depth,
                             uint32_t base_off) {
    /*  重入深度上限：超限 ⇒ 具名错误，而不是 C 栈溢出。
     *
     * 每层重入都新建一个 `rw_state`（当前容量下约 6.7 KB：384 个 frame 加 513 个结果
     * 槽），而这是真的 C 递归 —— 引擎自己的帧栈上限对重入无效，因为每个 `rw_state`
     * 各有一套栈。
     *
     * 上限取 8 的依据是用法而不是容量：递归构造子的典型形态（`Pi(Ind, Ind)`）只需要
     * 一层；互递归（两个 `Ind` 各自提到对方）需要沿访问集传播的状态，那是另一次结构性
     * 改动。8 因此是"够用且远小于栈预算"的值。
     *
     * 这把"崩溃"变成"具名错误"，但没有让深递归或互递归变得可用。 */
    if (depth > 8u) return LZ_E_DEPTH_EXCEEDED;
    rw_state st;
    lz2_err err;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    /* 白名单：引擎接受的构造子形状。
     *
     * 叶子（`Sort` / `Var` / `Const`）必须在白名单里：它们是项，回调对它们可能给出结果
     * （lift 要改 `Var` 的索引），而 ENTER 分支也处理它们。把叶子挡在门外，会让
     * `let d := C0 in v` 这种"体是裸 Var"的最小情形失败 —— ζ 的第一个用例就是它。
     *
     * `Pi` / `Lam` / `App` / `LetIn` / `Case` / `Construct` / `Ind` / `Fix` 也必须在内：
     * 引擎遇到白名单外的 tag 是拒绝而不是跳过，所以排除任意一个，调用方的操作就会在
     * 最简单的情形上得到 `LZ_E_BAD_REF`。`Construct` 的实参表、`Ind` 的三张表、`Fix`
     * 的五个字段都确定是子项，没有理由拒绝。
     *
     * 未列出的 tag ⇒ `LZ_E_BAD_REF`：显式失败，而不是"遍历时静默跳过"。
     *
     * 各构造子的字段归属：
     *   `Ind.params` / `Ind.indices` 的表元   是子项（类型项，可含 Var）
     *   `Ind.ctors` 的表元                    是子项，但自引用的表元原样保留（见 `rw_ind`）
     *   `Fix` 的 5 个字段                     全是子项（`LZ2_FIX_*`） */
    if (!lz2_is_sort(a, e) && !lz2_is_var(a, e) && !lz2_is_const(a, e) &&
        !lz2_is_pi(a, e) && !lz2_is_lam(a, e) && !lz2_is_app(a, e) &&
        !lz2_is_letin(a, e) && !lz2_is_case(a, e) &&
        !lz2_is_construct(a, e) &&
        !lz2_is_ind(a, e) && !lz2_is_fix(a, e)) {
        return LZ_E_BAD_REF;
    }

    /*  只清标量，不清两个数组。
     *
     * `stk` 与 `res` 都是严格栈：只读 `[0, sp)` 与 `[0, rp)`，两者都由随后的 push 写入。
     * 清整片数组不承载任何语义，纯粹是每次调用的白费。
     *
     * `res` 仍然整体填 `LZ2_TERM_NONE`：那是"未写槽"的显式初值，与栈语义无关。 */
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
    st.f = f;          /* 重建步骤重新进入引擎时需要它们 */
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

                /* `Construct(ind, idx, args)`：args 是可变长表，与上面那些"固定字段数"
                 * 的构造子不同 ⇒ 不能塞进 `do_rebuild` 的 `nkids` 分派（`nkids` 是
                 * `uint8_t`，而表长是运行时的）。
                 *
                 * 处理方式：就地迭代（不入栈）
                 *
                 *   ① 重写 `ind`（族引用本身可含 `Const` 层级实参，或含需重写的
                 *      子项），再逐个取 `args[i]`，各自重入引擎一次
                 *   ② 结果填成一张新表
                 *   ③ `lz2_construct(ind_out, idx, 新表)`，`idx` 原样
                 *
                 * `ind` 是子项（族引用里的层级参数、嵌套 Const 等必须随重写/实例化
                 * 一起变化）；`idx` 是一个数，不是子项。此前只重写 args、原样保留
                 * ind，会让 `Construct(Const(ind)@param, ...)` 在
                 * `lz2_term_instantiate_levels` 后仍带旧 param。
                 *
                 * 已知边界（栈深）：每个实参重入一次，每次新建一个 `rw_state`。嵌套
                 * `Construct` 的层数因此受重入深度闸限制，而不是受结构深度限制；超过闸
                 * 得到具名错误而不是崩溃。判据：`test_reduce_iota_zeta` 的 ι / φ 用例
                 * 覆盖浅层。 */
                case LZ2_T_CONSTRUCT: {
                    lz2_table args_in;
                    lz2_table args_out;
                    lz2_term ind = LZ2_TERM_NONE;
                    lz2_term ind_out = LZ2_TERM_NONE;
                    uint32_t idx = 0u;
                    uint32_t na = 0u;
                    uint32_t k;

                    err = lz2_try_construct_args(a, fr.t, &args_in);
                    if (err != LZ_OK) return err;
                    err = lz2_try_construct_ind(a, fr.t, &ind);
                    if (err != LZ_OK) return err;
                    if (ind == LZ2_TERM_NONE || ind > a->nterms)
                        return LZ_E_BAD_REF;
                    err = lz2_try_construct_idx(a, fr.t, &idx);
                    if (err != LZ_OK) return err;
                    /* ind 位于当前 binder 深度（与 args 相同），按该 offset 重写；
                     * idx 不是子项，保持原值。 */
                    err = lz2_rewrite_d(a, ind, f, ctx, &ind_out, depth + 1u,
                                        fr.offset);
                    if (err != LZ_OK) return err;
                    err = lz2_table_len_ex(a, args_in, &na);
                    if (err != LZ_OK) return err;
                    /* 同上：`Construct` 的实参个数不是结构深度。宽度由表区容量与
                     * `len_ex` 界定，不在这里用深度闸。 */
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
                        /*  重入时 `depth + 1`：`lz2_rewrite_d` 每次重入都新建一个
                         * `rw_state`，而引擎的帧栈上限看不到这种递归；深度闸是唯一能把它
                         * 变成具名错误的地方。 */
                        err = lz2_rewrite_d(a, v, f, ctx, &nv, depth + 1u,
                                            fr.offset);
                        /* 实参位于当前 binder 深度，不是入口的 `base_off`。若换成
                         * `base_off`，binder 之下的实参就会被当成"无外层绑定" ⇒
                         * lift / 代换会移动被绑定的 Var ⇒ 静默的 de Bruijn 错位。 */
                        if (err != LZ_OK) return err;
                        err = lz2_fill(a, &args_out, nv);
                        if (err != LZ_OK) return err;
                    }
                    {
                        lz2_term built = LZ2_TERM_NONE;
                        err = lz2_construct(a, ind_out, idx, args_out, &built);
                        if (err != LZ_OK) return err;
                        err = push_res(&st, built);
                        if (err != LZ_OK) return err;
                    }
                    break;
                }

                /* `Case(motive, scrut, branches)`：
                 *   · `motive` / `scrut` 是子项，都在 `offset` 层（`Case` 不是绑定子，
                 *     没有体）
                 *   · `branches` 是表头：表里的元素不是子项 ⇒ 不压 ENTER（压了会让重建
                 *     多弹一个结果，形状就错了）
                 *   · 重建走 `nkids == 4` 那条专用分支 */
                case LZ2_T_CASE:
                    err = push_frame(&st, FRAME_BUILD, fr.t, fr.offset, 4u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->b, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    err = push_frame(&st, FRAME_ENTER, n->a, fr.offset, 0u);
                    if (err != LZ_OK) return err;
                    break;

                /* `LetIn(ty, val, bod)`：绑定的体是 `c`（第 3 个字段）⇒ `c` 在
                 * `offset + 1` 层，`a` / `b` 在 `offset` 层。
                 *
                 * 压栈顺序与重建顺序相反（结果栈是 LIFO）：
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

                /* `Ind(params, indices, ctors)` —— 三张表，就地重走。
                 *
                 * 与 `Construct` 同形（表长是运行时的 ⇒ `nkids` 装不下），但三张表都要
                 * 走，且 `ctors` 的表元本身是一条 `Pi` 链。
                 *
                 * 三张表各自的 offset：
                 *   `params` / `indices`  ⇒ 原样。表元是"参数 / 索引的类型"，与 `Ind`
                 *     处在同一个绑定视角（`Ind` 不打开任何 binder）。
                 *   `ctors` 的表元        ⇒ 原样（链内由 `Pi` 的 +1 负责）。
                 *
                 * `ctors` 的表元可以重建：重建后的链是新的 `Pi` 节点，按新句柄填进新表，
                 * 而新 `Ind` 在填表之后才分配 ⇒ 表元仍先于本节点。
                 *
                 * `Ind` 本身不分配：三个字段全是表头 ⇒ 没改动时原句柄直接就是结果，这正
                 * 是逐字节相同的充分条件（判据断言 `out == ind`）。
                 *
                 * `Ind` 是成员类型而不是 binder：`params` 里 `Var j` 指的是 `Ind` 外面的
                 * 第 j 个绑定 ⇒ 没有"+1"属于 `Ind` 本身。 */
                case LZ2_T_IND: {
                    lz2_term built = LZ2_TERM_NONE;
                    err = rw_ind(a, fr.t, f, ctx, &built, depth, fr.offset);
                    if (err != LZ_OK) return err;
                    err = push_res(&st, built);
                    if (err != LZ_OK) return err;
                    break;
                }

                /* `Fix(A, R, wf, P, F)` —— 5 个字段全是子项。
                 *
                 * `F` 的外层 offset 不变，链内由 `Pi` 的 +1 管：
                 *   `F` 是完整项（`Pi x. Pi h. P x`），自己携带自己的 binder ⇒ 最外层与
                 *   `A` / `R` / `P` 同一视角，域在 `offset`、体在 `offset+1`。若在这里给
                 *   `F` 写 +2，链内会再加两次 ⇒ 自由 Var 被提 4 层 ⇒ 静默错位。
                 *
                 *   与 `Lam` 的对照（容易混）：`Lam(bod)` 的 `bod` 不是完整项，它就是被
                 *   binder 绑住的体 ⇒ 那里必须 +1。
                 *
                 * 与 `Ind` 的唯一差别：`Fix` 的字段是节点而不是表头，5 个字段全在 `refs`
                 * 里（`b` / `c` 留 0）⇒ 必须真的重建 `refs` 与节点，走 `nkids == 5`。
                 *
                 * 不做"未改动 ⇒ 返回原句柄"的优化：要判"没改"就得记住每个字段的原句柄
                 * （一个额外的数组），而省下的只是一次分配。返回新句柄是允许的 —— 断言
                 * 的是结构相同，不是句柄相同。 */
                case LZ2_T_FIX: {
                    /* `rw_fix` 只负责压栈（BUILD(5) + 5 个 ENTER）；
                     * 重建在 `do_rebuild` 的 `nkids == 5` 里做 —— 所以这里
                     * 不 push_res（否则结果栈上会有两个结果）。 */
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

    /* 结果栈应恰有一个元素：当前帧协议下必然 `rp == 1`，下面两行只在协议回归时可达。
     *
     * `rp == 0` ⇒ 引擎什么也没产出：真正的内部错误（算法逻辑错）。
     * `rp > 1` ⇒ 结果没有被折叠完：帧协议与重建协议失衡。
     *              （不是"结果栈先于帧栈溢出"：`push_res` 在容量不足时直接返回
     *              `LZ_E_DEPTH_EXCEEDED`，根本到不了这里。）
     *
     * 两者用不同的错误码，因为它们对调用者的含义不同：一个不可恢复，一个可恢复。
     * 把"可恢复"报成"不可恢复"是一种信息丢失。 */
    if (st.rp == 0u) return LZ_E_INTERNAL;
    if (st.rp != 1u) return LZ_E_ARENA_FULL;
    *out = st.res[0];
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* for_each：只访问，不替换子项                                          */
/* ------------------------------------------------------------------ */
/* 复用同一引擎，回调永不返回结果 ⇒ 引擎照常走出整棵项，但没有任何替换发生。
 *
 * 两件后果必须知道：
 *   · 父节点仍会被重建（`App` / `Pi` / `Lam` / `LetIn` / `Fix` 没有"未改动"短路），
 *     因此本次遍历会分配新节点，只是结果句柄被丢弃。要避免分配只能在引擎里加一条
 *     "只访问"模式，那等于第二个引擎。
 *   · 回调的错误原样记在 `fe_ctx.fired` 里，最后统一变成 `LZ_E_INTERNAL`：沿途的原始
 *     错误码不会被保留。 */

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

/* 公开入口：`depth = 0`。现有调用点因此不必改动。 */
lz2_err lz2_rewrite(lz2_arena *a, lz2_term t, lz2_rewrite_fn f, void *ctx,
                    lz2_term *out) {
    return lz2_rewrite_d(a, t, f, ctx, out, 0u, 0u);
}
