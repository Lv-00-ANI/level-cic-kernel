/* posjudge.c -- strict positivity of inductive declarations.
 *
 * WHAT THIS MODULE DOES
 *
 *   Given a declaration, decides whether every constructor argument satisfies strict
 *   positivity: the declared type must not occur in a negative position, and an
 *   occurrence under another type constructor is admitted only through the argument
 *   rule stated below.
 *
 *   Three judgments share the syntax. `lz2_sp` returns the three-valued polarity of one
 *   type expression; `lz2_occ_pol` refines it with two internal values (undecidable and
 *   "positive but not strictly positive"); `lz2_check_positivity` turns the refinement
 *   into a verdict on a whole declaration. What is not here: reduction, typing,
 *   environment access, and the construction of declarations (`sig.c`).
 *
 * A REJECTION IS THE SAFE ANSWER
 *
 *   The verdict is four-valued, and only LZ2_POS_OK permits a declaration. Folding
 *   undecidable into accepted admits a paradox through the inductive types; folding it
 *   into rejected makes the declaration language refuse legal declarations. The
 *   conservative direction is therefore chosen and kept: undecidable is reported as
 *   LZ2_POS_UNKNOWN, and `lz2_pos_to_err` -- the single conversion point -- maps every
 *   value except LZ2_POS_OK to LZ_E_BAD_REF.
 *
 *   A consumer that tests for one particular rejection instead of "not OK" lets
 *   UNKNOWN through. That is why the conversion is written once, in this file.
 *
 * STRICT POSITIVITY IS A PROPERTY OF THE TYPE, NOT OF ITS BODY
 *
 *   The check never reads a constant's body. It reads the declared type and the shapes
 *   inside it. A check that consulted bodies would answer differently depending on how
 *   much of the environment happened to be loaded, so the same declaration could be
 *   accepted in one session and rejected in another.
 *
 *   The constraint is enforced by the shape of the interface: no environment callback
 *   is threaded through this module, so a body is not reachable from here even by
 *   accident.
 *
 * POSITION, NOT OCCURRENCE
 *
 *   The question is not "does the type appear" but "in what position". The same type as
 *   a constructor's argument in a positive position is the normal case; the same type to
 *   the left of an arrow, in the domain of an argument's type, admits the paradox.
 *
 *   The distinction is carried in the traversal state, not recovered afterwards: by the
 *   time a traversal finishes, the information needed to recover it has been discarded.
 *
 * NESTED FORMS: "POSITIVE INSIDE POSITIVE", AND WHAT THAT GIVES UP
 *
 *   An occurrence under another type constructor is judged by the polarity of the
 *   argument occurrence itself. The argument rule maps a positive occurrence to positive
 *   for a uniform-parameter position and to "positive but not strictly positive" for an
 *   argument position. Full nested positivity would additionally require the enclosing
 *   constructor to use its parameter uniformly; the representation of `Ind` carries no
 *   role information, so uniformity cannot be checked here. `List T` is consequently
 *   admitted, and an occurrence that is only positive inside an argument of the declared
 *   type is rejected by the argument rule rather than by a uniformity test.
 *
 * WHAT IS GIVEN UP
 *
 *   Uniformity of nested occurrences, as above. Recognising the declared type through a
 *   constant alias: `Const` carries an object id while this judgment matches term
 *   handles, and the two identifier spaces are not interchangeable (see the CONST case).
 *   Any "unknown" answer from `lz2_sp`: its value domain has three values, so exhaustion
 *   and unreadable input are folded into NEG.
 *
 * HONEST BOUNDARY
 *
 *   Only the explicit slot stacks are bounded by the structural-depth constant and by
 *   OC_CAP. `lz2_occ_pol` also recurses in C on Pi, Lam, App, Construct, Case, Fix and
 *   LetIn nodes; that depth is bounded by the host stack, not by those constants, and no
 *   depth argument is threaded through those calls.
 *
 *   `lz2_sp` maps an unreadable handle to ABSENT, which is the accepting side; the other
 *   two traversals report "undecidable" for the same input.
 *
 *   `lz2_sp` answers NEG for Ind, Construct, Case, Fix and LetIn without inspecting them,
 *   so it is not a refinement of `occurs_free` on those constructors. The declaration
 *   check does not use those branches.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not decide whether a declaration is well typed, does not build the `Ind`
 *   node, and does not check the shape of a constructor type beyond the two forms the
 *   constructor scan recognises.
 */

#include "pos.h"

#include "stackcap.h"
#include "posjudge.h"

#include "subst.h"

#include <string.h>

#include "term.h"
#include "level.h"

/* ------------------------------------------------------------------ */
/* 自由变量出现（occursFree 的 C 版）                                   */
/* ------------------------------------------------------------------ */

/* Lean（Basic.lean）：
 *
 *   occursFree x t := (FV t).contains x
 *
 *   FV：sort/const 无；var y 是 [y]；pi/lam x a b 取 FV a ++ filter (· != x) (FV b)；
 *       app f a 取 FV f ++ FV a
 *
 * Lean 的 `FV` 是**名字**概念，`pi`/`lam` 会过滤掉绑定名。本仓的变量是 de Bruijn
 * 索引，没有名字，绑定关系已经由索引本身表达 ⇒ 本实现对 `pi`/`lam` 不过滤，
 * 它们与 `app` 走同一条分支。因此本函数与 Lean 的 `occursFree` 只在"变量都是自由
 * id 的项"上逐条等价；在含绑定的项上两者的答案是表示层差异，不是缺陷。
 *
 * 三态：
 *
 *      0   LZ2_OCCURS_ABSENT   确定不含 X
 *      1   LZ2_OCCURS_HAS      确定含 X
 *     -1   LZ2_OCCURS_UNKNOWN   判不了（槽栈上限 / 坏句柄 / 坏链）
 *
 * "保守"取决于调用点的极性 ⇒ 判定权在各调用点，本函数只报告事实。
 *
 * 显式栈，不是递归。预算必须由本模块的常量给出，而不是由宿主线程栈的大小决定；
 * 后者不由内核控制，按它取上限等于把容量交给调用环境。这里每个待考察项占一个槽，
 * 左右子项分别入栈，同时活着的槽数不超过项的结构深度加一。
 *
 * **超限时返回 UNKNOWN，不返回 0**。`0` 的语义是"树里不含 X"，而超限的含义是
 * "判不了"。两者若共用一个返回值，各调用点的极性会把"判不了"翻译成任意一个方向：
 *
 *     SP-3  if occurs_free(dom) then NEG else sp(bod)  ⇒ "域里没有 X" ⇒ 允许本该被拒的归纳
 *     SP-2  if occurs_free(arg) then bad               ⇒ "参数里没问题"  ⇒ 同样是放宽
 *
 * 统一方向是：**凡是 UNKNOWN 一律不放松**。三个调用点的映射写在各自的注释里。 */

#define LZ2_OCCURS_ABSENT  0
#define LZ2_OCCURS_HAS     1
#define LZ2_OCCURS_UNKNOWN (-1)

/* `occurs_free` 的压槽上下文：状态全部由调用方的栈帧持有，不落在文件级 storage。 */
typedef struct {
    lz2_term  *stk;                    /* 调用者的显式栈 */
    uint32_t  *sp;                     /* 栈顶（指针传入，不复制） */
    /*  **本字段没有任何写入点：唯一的赋值是 `occurs_free` 里的 `ctx.has = 0;`**。
     *
     *   它的语义是"已确认含 X"，而实际的命中判定在遍历循环的 `case LZ2_T_VAR`
     *   （`n->a == X` 时直接返回 `LZ2_OCCURS_HAS`），那条路径不经过本字段。
     *   回调 `occurs_push_cb` 只压栈，既不读也不写它。
     *
     *   保留字段与读取点（`if (ctx.has != 0) ...`）的理由：若将来有人在回调里写它，
     *   那个读取点立刻接得上；删掉读取点会让"写了却没人读"重新变成静默失效。
     *   当前该读取恒为假，因此它是一条防御，而不是判据。 */
    int        has;
} occurs_push_ctx;

/* `hdr_children` 的回调：只压栈，不判定。
 *
 *  若在回调里直接返回"命中"，`hdr_children` 会提前退出，表里剩下的元素不再被
 *  遍历；而 `occurs_free` 的判据是"存在**或**判不了"，此时结果碰巧相同，但那是
 *  巧合而不是判据 ⇒ 这里恒返回 0（继续遍历）。
 *
 *  压栈前必须查容量：不够时返回 1，`hdr_children` 把它原样抛给调用方，调用方据此
 *  给出 `LZ2_OCCURS_UNKNOWN`，不能给出"不含"。
 *
 *  本回调既不读也不写 `ctx->has`。 */
static int occurs_push_cb(void *vctx, uint32_t v, int is_tbl)
{
    occurs_push_ctx *ctx = (occurs_push_ctx *)vctx;

    (void)is_tbl;
    if (lz2_rem_short(*(ctx->sp), 1u, (uint32_t)LZ2_MAX_STRUCT_DEPTH)) {
        return 1;                      /* 栈满 ⇒ 判不了 */
    }
    ctx->stk[*(ctx->sp)] = v;
    *(ctx->sp) += 1u;
    return 0;
}

/* ============================================================================
 *  `lz2_occ_pol` 的第四个值：`LZ2_POL_UNK`（判不了）
 * ============================================================================
 *
 * 内部求值器 `lz2_occ_pol` 用五个值：
 *
 *     LZ2_POL_ABSENT   确定不含 T
 *     LZ2_POL_POS      确定在严格正位置
 *     LZ2_POL_NEG      确定在负位置（箭头左侧）
 *     LZ2_POL_UNK      判不了（超限 / 坏链 / 不可判定形态）
 *     LZ2_POL_NONPOS   出现在自变量位置（见下方常量）
 *
 *  **UNK 不是 `lz2_pol` 的第四个枚举值**：`pos.h` 已裁定该枚举是封闭的三态，需要
 *  第四态是规格变更，不是实现细节。这里的第四态只活在 `lz2_occ_pol` 的**内部值域**，
 *  出口处由 `pos_of_pol` 折叠成 `LZ2_POS_UNKNOWN`，折叠点只有一处。用 `(lz2_pol)`
 *  常量而不是新枚举成员，是为了在类型上写不出"把它塞进 `lz2_sp` 的返回值"这种事。
 *
 *  **为什么不给 `lz2_pol` 加枚举成员**：本仓的 `switch (lz2_pol)` 按三态穷尽书写；
 *  加一个成员会让每一处 `switch` 静默变成"少一个 case"，而缺的恰是"判不了"这一档。
 * ========================================================================= */
#define LZ2_POL_UNK ((lz2_pol)3)

/* 第五个内部值：`LZ2_POL_NONPOS`（正，但不是严格正）。
 *
 *  它不是 `lz2_pol` 的第四态（理由同上），而是 `lz2_occ_pol` 的值域，因此用 `int`
 *  常量加 `(lz2_pol)` 转换，而不是枚举成员：类型上就写不出"把它当作 `lz2_sp` 的
 *  返回值"。
 *
 *  语义：T 出现在**自变量**（非统一参数）位置，例如 `mk : List T → T` 里的 `T`。
 *  它是"正"的（不在箭头左侧），但标准 CIC 称之为 "non strictly positive
 *  occurrence" ⇒ 拒绝。与 `LZ2_POL_UNK` 一样只在本文件内存在，不导出；导出的是
 *  四态的 `lz2_pos_result`。 */
#define LZ2_POL_NONPOS ((lz2_pol)4)

/* ------------------------------------------------------------------ */
/* `Ind` 极性判定的**共享常量**（guard 内外都要用）                    */
/* ------------------------------------------------------------------ */
/*  角色与容量必须放在两个消费者都能看见的位置。
 *
 *  `lz2_sp` 的定义在 `#ifndef LZ2_SP_DEFINED` 之内（测试构建整份跳过它），而
 *  `lz2_occ_pol` 与 `lz2_check_positivity` 在 guard 之外 ⇒ 被两者共用的角色与容量
 *  若留在 guard 内，guard 之外的那一侧会看不到它们。
 *
 * ## 角色
 *
 *   OC_CTX_UNIFORM  统一参数位置 ⇒ T 的 Pos 就是严格正
 *   OC_CTX_ARG      自变量位置   ⇒ T 的 Pos 只是"正"，落成 NonPos ⇒ 拒绝
 *
 *  角色必须随项下传，且不得被任何缓存排除：同一个句柄在两种角色下的答案可以不同
 *  （POS 与 NONPOS），把角色排掉会让缓存算错，而不是变慢。 */
#define OC_CTX_UNIFORM 0u
#define OC_CTX_ARG     1u

/* 应用串参数表的容量（与 `lz2_sp` 的 `SP_ARG_CAP` 是同一个量）。 */
#define OC_ARG_CAP SP_ARG_CAP

/* 前置声明：`occurs_free` 的表头分支需要 `hdr_children`，而它的定义在
 *  `occurs_free` 之后（它要读 `lz2_tnode` 的字段表）。
 *  这不是"两份声明"：C 的 static 前置声明与定义是同一个函数。 */
static int hdr_children(uint32_t tagix, const uint32_t *f, uint32_t ntbl,
                        const struct lz2_table_ent *tbl,
                        int (*push)(void *ctx, uint32_t v, int is_tbl),
                        void *ctx);

/* `lz2_occ_pol` 没有独立的声明：它的定义在 `#endif` 之后（guard 之外）、
 *  `occurs_free` 之后，而它对本文件的唯一消费者 `lz2_check_positivity` 定义在更
 *  后面 ⇒ 按 C 的顺序规则，两者之间不需要前置声明。
 *  它保持 `static`：guard 只跳过 `lz2_sp`，不跳过它。 */
static int occurs_free(uint32_t X, const lz2_arena *a, lz2_term t)
{
    /* 每个待考察项占一个槽；左右子项分别入栈，同时在栈上的槽数不超过项的
     * 结构深度加一。槽栈是本函数的局部数组，容量由结构深度常量给出，与宿主
     * 线程栈无关。 */
    lz2_term stk[LZ2_MAX_STRUCT_DEPTH];
    uint32_t sp = 0u;
    /* 坏句柄：判不了，不是"不含"。方向见文件头的三态说明。 */
    if (lz2_get(a, t) == NULL) return LZ2_OCCURS_UNKNOWN;

    stk[sp] = t;
    sp += 1u;

    while (sp > 0u) {
        const struct lz2_tnode *n;

        sp -= 1u;
        n = lz2_get(a, stk[sp]);
        if (n == NULL) continue;

        switch ((lz2_tag)n->tag) {
        case LZ2_T_SORT:
        case LZ2_T_CONST:
            break;
        case LZ2_T_VAR:
            if (n->a == X) return LZ2_OCCURS_HAS;
            break;
        case LZ2_T_PI:
        case LZ2_T_LAM:
        case LZ2_T_APP:
            /* 不过滤绑定名：de Bruijn 下绑定关系由索引表达，`pi`/`lam` 与
             * `app` 走同一条分支（见文件头的表示层说明）。
             * 槽栈满 ⇒ 这个子树还没走完 ⇒ 只能是 UNKNOWN，不能是"不含 X"。 */
            if (lz2_rem_short(sp, 2u, (uint32_t)LZ2_MAX_STRUCT_DEPTH)) {
                return LZ2_OCCURS_UNKNOWN;
            }
            stk[sp] = n->a;
            sp += 1u;
            stk[sp] = n->b;
            sp += 1u;
            break;

        /* ---- CIC 扩展的五个构造子：必须遍历自己的全部子项，含表字段 ----
         *
         *  若在这里落到"不含 X"，SP-3（Pi 的域）与 SP-2（应用串头部）会把这个
         *  答案读成"这个子树里没有 X" ⇒ 含 X 的声明会得到 POS（本该是 NEG）
         *  ⇒ 正性检查被绕过。理由与文件头的"位置而非出现"同族：漏一个子项就是
         *  放宽一次判据。 */
        case LZ2_T_LETIN:
            /* 三个子项，槽栈需求与上面同形。 */
            if (lz2_rem_short(sp, 3u, (uint32_t)LZ2_MAX_STRUCT_DEPTH)) {
                return LZ2_OCCURS_UNKNOWN;
            }
            stk[sp] = n->a; sp += 1u;
            stk[sp] = n->b; sp += 1u;
            stk[sp] = n->c; sp += 1u;
            break;

        case LZ2_T_IND:
        case LZ2_T_CONSTRUCT:
        case LZ2_T_CASE:
        case LZ2_T_FIX:
            /* 表头的子项 = 标量字段里的项 + 表里的每一项。
             * 这里必须有表的遍历，否则"X 在参数表里"会被漏掉。
             *
             * 遍历逻辑收敛在 `hdr_children`（唯一一份），`occurs_free` 与
             * `lz2_occ_pol` 共用它：两份 mask 的漂移方向是"求值器漏了一个
             * 字段"，而那是放宽判据的方向。 */
            {
                uint32_t fields[3];
                occurs_push_ctx ctx;
                int rc;
                fields[0] = n->a;
                fields[1] = n->b;
                fields[2] = n->c;
                ctx.stk = stk;
                ctx.sp = &sp;
                /* `has` 必须显式初始化：本遍历的命中判定在下一轮循环的
                 * `case LZ2_T_VAR`，`hdr_children` 返回时它可能仍未被写过，
                 * 而下面要读它。置 0 使该读取恒为假（见字段处的说明）；保留
                 * 读取点是为了将来回调真的写它时接得上。 */
                ctx.has = 0;
                rc = hdr_children((uint32_t)n->tag, fields, a->ntbl, a->tbl,
                                  occurs_push_cb, &ctx);
                /* `rc != 0` 表示整张表没走完（栈满 / 坏链 / 环）⇒ 只能是
                 * UNKNOWN；给出"不含"会放宽判据。 */
                if (ctx.has != 0) return LZ2_OCCURS_HAS;
                if (rc != 0) return LZ2_OCCURS_UNKNOWN;   /* 栈满 / 坏链 / 环 */
            }
            break;

        case LZ2_TAG_COUNT:
            break;
        }
    }
    return LZ2_OCCURS_ABSENT;   /* 整棵树走完、没遇到 X ⇒ 确定不含 */
}


/* ------------------------------------------------------------------ */
/* 表头字段遍历 —— occurs_free 与 lz2_occ_pol 的**唯一一份**            */
/* ------------------------------------------------------------------ */

/* 表头字段遍历 —— `occurs_free` 与 `lz2_occ_pol` 的唯一一份。
 *
 *  **为什么必须共享**：两者若各写一份 mask，漂移的方向会是"求值器漏了一个
 *  字段" ⇒ "X 在参数里"被判成 ABSENT ⇒ 正性检查被绕过。这是本仓已知最贵的
 *  一类缺陷。
 *
 * ## 契约
 *   `push` 对每个子项调用一次。标量字段的 0 不交给它；表元按原值交给它
 *   （表元为 0 时也照交，由调用方按"不是项"处理）。
 *   `push` 返回非 0 ⇒ 调用方判不了（栈满）⇒ 立刻返回该值。
 *   正常走完 ⇒ 返回 0；坏链 / 环 ⇒ 返回 1（同样是"判不了"）。
 *
 * ## 为什么不贡献 `ind` 自身的句柄
 *
 *   本函数只报告"表里的子项"，不区分"这个子项是不是本归纳自己"。直接构造
 *   路径 `lz2_ind` 要求表元严格先于节点，那里不会有自引用；回填路径
 *   `lz2_ind_set_tables` 对 `ctors` 只校验句柄有效、不查次序（`table_ok_any`），
 *   表元**可以**是本归纳的句柄 ⇒ 自引用由 `lz2_occ_pol` 的 IND 叶子规则负责，
 *   本函数不为它另开出口。
 *
 *   代价：若将来引入别的自引用编码（例如用占位 `Const` 表示自身），本函数
 *   认不出来 —— 那是表示层的边界，不是本函数的选择。 */
static int hdr_children(uint32_t tagix, const uint32_t *f, uint32_t ntbl,
                        const struct lz2_table_ent *tbl,
                        int (*push)(void *ctx, uint32_t v, int is_tbl),
                        void *ctx)
{
    static const uint32_t hdr_mask[LZ2_TAG_COUNT] = {
        0u, 0u, 0u, 0u, 0u, 0u,   /* Sort..App 不走这里 */
        0x7u,                     /* IND       a|b|c 都是表 */
        0x4u,                     /* CONSTRUCT a=项 b=下标 c=表 */
        0x4u,                     /* CASE      a=项 b=项  c=表 */
        0x1u,                     /* FIX       a=表 b=c=0 */
        0u                        /* LETIN     不走这里 */
    };
    static const uint32_t scalar_mask[LZ2_TAG_COUNT] = {
        0u, 0u, 0u, 0u, 0u, 0u,
        0u,                       /* IND       没有标量项 */
        0x3u,                     /* CONSTRUCT a|b 是标量（b 是下标，见下） */
        0x3u,                     /* CASE      a|b 是标量项 */
        0u,                       /* FIX       没有标量项 */
        0u
    };
    uint32_t i;

    if (tagix >= LZ2_TAG_COUNT) return 1;      /* tag 写坏 ⇒ 判不了 */

    for (i = 0u; i < 3u; i += 1u) {
        uint32_t v;
        if ((scalar_mask[tagix] & (1u << i)) == 0u) continue;
        v = f[i];
        /*  `Construct.b` 是构造子下标，不是句柄 ⇒ 跳过。把它当句柄推进栈
         *   会读到别的节点 —— 那不只是多遍历，是假的出现或漏掉的出现。 */
        if (tagix == (uint32_t)LZ2_T_CONSTRUCT && i == 1u) continue;
        if (v == 0u) continue;
        {
            int r = push(ctx, v, 0);
            if (r != 0) return r;
        }
    }
    for (i = 0u; i < 3u; i += 1u) {
        uint32_t cur;
        uint32_t steps = 0u;
        if ((hdr_mask[tagix] & (1u << i)) == 0u) continue;
        cur = f[i];
        /*  链走坏（`cur > ntbl` / `next` 成环）时停止并把控制权交回调用方；
         *   "停止了"与"走完了"必须可区分 ⇒ 返回 1，由调用方给 UNKNOWN。 */
        while (cur != 0u && cur <= ntbl) {
            int r = push(ctx, tbl[cur - 1u].v, 1);
            if (r != 0) return r;
            cur = tbl[cur - 1u].next;
            steps += 1u;
            if (steps > ntbl) return 1;   /* 环 ⇒ 判不了 */
        }
        if (cur != 0u) return 1;          /* 坏链 ⇒ 判不了 */
    }
    return 0;
}


/* ------------------------------------------------------------------ */
/* sp：严格正性判定                                                    */
/* ------------------------------------------------------------------ */

/* Lean（Positivity.lean）：
 *
 *   def sp (X : Name) : Term → Pol
 *     | .sort _       => .absent
 *     | .var y        => if y = X then .pos else .absent
 *     | .const _      => .absent
 *     | t@(.app _ _)  => match spSpine X t with
 *                        | some p => p
 *                        | none   => .neg
 *     | .pi _ A B     => if A.occursFree X then .neg else sp X B
 *     | .lam _ A B    => Pol.plus (sp X A) (sp X B)
 *
 * **不读体**：这个函数没有 Env 参数，也调不到 whnf。极性只是项的形状函数。
 *
 * **与 Lean 的一处偏离**：`spSpine` 在"头部不是 X"时用 `occursFree`（二值）合成
 * 参数，而这里对每个参数求 `sp`。于是"参数本身含负位置 X"在 Lean 里贡献 POS，
 * 在这里贡献 NEG ⇒ 本实现更保守（多拒绝），不会多接受。
 *
 * ============================================================================
 *  显式栈
 * ============================================================================
 *
 * 裸递归的深度预算由宿主线程栈决定，而宿主栈的大小不由内核控制 ⇒ 容量被交给
 * 调用环境。改为显式栈后预算是一个常量，与宿主无关。
 *
 * 栈协议（槽栈 + 结果栈两张平行数组）：
 *
 *   SP_ENTER(t)        待判定
 *   SP_FOLD(op, n)     折叠：从结果栈弹 n 个子结果，按 op 合成
 *
 * 求值顺序必须逐字对照原递归，否则 `Pol.plus` 的操作数方向会反：
 *
 *   Pi   `if occurs_free(dom) then NEG else sp(bod)`
 *        ⇒ dom 的检查不需要 sp 的结果 ⇒ 立刻判；否则压 PIN(bod)
 *   Lam  `plus(sp(dom), sp(bod))`，累加值在左
 *        ⇒ 压 FOLD, ENTER(bod), ENTER(dom)：dom 先弹出、先算完
 *           ⇒ pres[dom] 在 pres[bod] 之下 ⇒ 折叠时 plus(下, 上)
 *   App  头部是 X 且参数含 X ⇒ NEG；否则按参数从左到右 foldl plus（累加值在左）
 *        ⇒ 逆序压 ENTER(args)，使 args[0] 先算完；折叠时正序 foldl
 *
 * 深度超限时的返回值。`Pol` 只有三个值，没有"不知道"，因此只能选一个方向：
 *
 *     选 NEG     ⇒ 更窄：把"判不了"当成"非严格正" ⇒ 归纳类型被拒（本实现）
 *     选 POS     ⇒ 更宽：把"判不了"当成"严格正" ⇒ 可能放行非严格正的归纳
 *     选 ABSENT  ⇒ 更窄，但会丢掉"X 出现过"这个事实
 *
 * 只有 NEG 是安全方向，并且与本文件对参数表溢出的既有政策一致。
 *
 * **诚实边界**：`lz2_sp` 因此不是对任意项定义的全函数，而是对能装进槽栈的项
 * 的全函数；调用者无法区分"真的非严格正"与"太深判不了"。这是本函数唯一牺牲
 * 的信息。
 *
 * ============================================================================
 *  memo：按句柄索引，共享子树只算一次
 * ============================================================================
 *
 * ## 为什么必须有 memo
 *
 * 共享不是极端构造，而是常态：`Π(x:Prop). Prop` 的域与余域是同一个句柄；同一棵
 * 子树可以在一项里出现多次。没有 memo 时求值次数等于该子树在 DAG 里的**路径
 * 条数**，在 `lam(t,t)` 这类形状上就是指数。
 *
 * 按句柄直接索引：arena 句柄是 1..nterms 的整数 ⇒ 可以按 t 直接寻址 ⇒ O(1)。
 * 线性探查加环形覆盖的替代方案是 O(n) 查表乘 O(2^n) 求值，而且环形覆盖会把
 * 热点冲掉。
 *
 * ## 表放在栈上
 *
 * 文件级 static 大表不可重入：两个调用会共用一张表。memo 因此是函数的局部
 * 数组，返回即失效，重入问题随之消失；代价是每帧的栈预算。
 *
 * 表项是 `sp_memo_ent`：两个 32 位键加一个 64 位"值 | epoch"。64 位成员要求
 * 8 字节对齐，因此一项占 16 字节，不可能压到 12 字节；把 epoch 挤进 `t` 的低位
 * 会让两个键共用同一段位，命中判定随之失效。三段的边界必须互不重叠。
 *
 * 两档共用同一个容量常量 `SP_MEMO_CAP`：
 *
 *   小 arena（nterms <= SP_MEMO_CAP）⇒ cap = nterms ⇒ 直接索引、无冲突
 *   大 arena                        ⇒ cap = SP_MEMO_CAP ⇒ 取模映射、有覆盖
 *
 * 两份数组（`memo_a` / `memo_b`）都在帧内声明，一次调用只用其中一份；栈预算按
 * 两份之和计，而不是取较大者。
 *
 * ## 语义不变性
 *
 *   1. 在"X 固定、arena 不变"的一次调用里，`Pol` 是项句柄的纯函数 ⇒ 缓存它不
 *      改变任何答案。
 *   2. 写点在"某个节点已经产出自己的结果"那一刻，不在入栈那一刻：入栈时还没有
 *      结果，缓存的是中间态。
 *   3. 表项带 `x` 与 `epoch` ⇒ 陈旧或冲突一律视为未命中；未命中只影响速度。
 *
 *   三点合起来给出唯一需要的性质：memo 只能改变求值次数，不能改变返回值。
 * ========================================================================= */


typedef enum {
    SP_ENTER = 0,
    SP_FOLD  = 1,
    /* **SP_PIN**：算完 `t` 后**不折叠**，直接把它的结果当本项的结果。
     *
     * 对应原递归里的 `return sp(bod)`（Pi）—— "本项的结果 = 子项的结果"。
     * 写成 FOLD + 重新 ENTER 会让子树被算两遍 => 指数爆炸（实测 depth 8 挂死）。 */
    SP_PIN   = 2
} sp_slot_kind;

/* FOLD 的动作。每个动作对应原递归里的一行。 */
typedef enum {
    SP_FOLD_PI  = 0,   /* SP-3 已在外层判过 => 这里只需取 bod 的结果 */
    SP_FOLD_LAM = 1,   /* Pol.plus (sp dom) (sp bod) */
    SP_FOLD_APP = 2    /* sp_spine 的"头部不是 X"分支：args foldl plus */
} sp_fold_op;

typedef struct {
    uint8_t  kind;     /* sp_slot_kind */
    uint8_t  op;       /* sp_fold_op（FOLD 时有效） */
    uint16_t _pad;
    /* ENTER：待判定的项
     * FOLD ：SP_FOLD_APP 的**参数个数**（头部已判完，只需折叠参数） */
    uint32_t t;
} sp_slot;

/* 应用串参数表的容量。
 *
 * 左深应用链 `((f a1) a2) ... an` 的参数个数等于链长，链长通常不超过项的结构
 * 深度，两者因此共用同一个常量，不引入第二名额。
 *
 * 注意结构深度不在构造时强制（`term.c` 不检查深度）⇒ 参数个数可以超过本容量。
 * `lz2_sp` 无法报告这个预算耗尽（返回类型只有三个值）⇒ 超额时给 NEG，不静默
 * 当成 Absent。方向是拒绝。 */
#define SP_ARG_CAP LZ2_MAX_STRUCT_DEPTH

/* ------------------------------------------------------------------ */
/* memo（X-44b）                                                      */
/* ------------------------------------------------------------------ */

/* 表项布局：两个 32 位键加一个 64 位"值 | epoch"。
 *
 * 64 位成员要求 8 字节对齐，因此一项占 16 字节，不可能压到 12 字节。把 epoch
 * 挤进 `t` 的低位会让两个键共用同一段位，命中判定随之失效（每次 get 都判成
 * 陈旧），三段的边界必须互不重叠。
 *
 * 为什么同时比 `t` 与 `X`（而不是只比 `t`）：同一次调用里 X 是常量，但表是每次
 * 调用重建的，而"重建"靠清表；一旦清表出错（epoch 回绕、或将来有人把表改成跨
 * 调用保留），漏比 X 就会静默算错。宁可每项多 4 字节，也不留一个"依赖调用级
 * 不变量"的隐式前提。 */
typedef uint64_t sp_memo_word;

typedef struct sp_memo_ent {
    uint32_t t;      /* 句柄（arena 的 1..nterms） */
    uint32_t x;      /* 这次调用被测的类型变量 */
    uint64_t val_ep; /* 低 2 位 = 值（lz2_pol），高位 = epoch（本次调用号） */
} sp_memo_ent;

#define SP_MEMO_VAL_BITS  2u
#define SP_MEMO_VAL_MASK  ((sp_memo_word)(((sp_memo_word)1u << SP_MEMO_VAL_BITS) - 1u))
#define SP_MEMO_EPOCH_MASK ((sp_memo_word)0x3FFFFFFFFFFFFFFFull)

/* 表的容量：见上面的两档。
 *   nterms <= LZ2_MAX_STRUCT_DEPTH  ⇒ 表大小 == nterms（直接索引，零冲突）
 *   否则                            ⇒ 表大小 == LZ2_MAX_STRUCT_DEPTH（取模）
 * 两档共用同一个上限常量。 */
#define SP_MEMO_CAP LZ2_MAX_STRUCT_DEPTH

/* 槽栈的容量。
 *
 * 容量必须写下来：裸递归靠宿主栈，显式栈若不自带容量，只是把"宿主决定"换成了
 * "编译器决定"。
 *
 * 取 2 x 结构深度。最坏形态是 Lam 链：每层留下一个待折叠的 FOLD 与一个待判定的
 * 体，根槽再加一个 ⇒ 同时在栈上的槽数约为层数加常数。当前常量下，255 层的 Lam
 * 链给出 ABSENT，256 层给出 NEG；更深的项也不再有答案，而 NEG 是拒绝。
 *
 * 因此这是容量上界，不是深度上限：每层占用更少的形态可以更深，超过容量时一律
 * NEG。 */
#define SP_CAP (LZ2_MAX_STRUCT_DEPTH * 2u)

/* ============================================================================
 *  编译期开关：`#ifndef LZ2_SP_DEFINED`
 * ============================================================================
 * 判据是"节点求值次数"，而计数器必须是纯读的（不 return、不短路、不改参数）。
 *
 *   在本函数里加 `#ifdef` 计数行 ⇒ 被数的是测试构建的代码路径，与产品路径分岔。
 *   由测试另写一份 ⇒ 两份定义同时出现在测试二进制里（链接期重定义）。
 *
 * ⇒ 产品构建编这一份；测试构建定义 `LZ2_SP_DEFINED` 后编影子副本。两份都在源码
 *   树里，受同一组告警检查。同步要求只有一条：两份的语义必须逐构造子相同。
 *
 *   本 guard 只包住 `lz2_sp`。`lz2_occ_pol` 与 `lz2_check_positivity` 在 guard
 *   之外，测试构建同样会编到它们。 */
/* ------------------------------------------------------------------ */
/* spWrong：被否定的实现                                                */
/* ------------------------------------------------------------------ */

/* Lean（Positivity.lean）：
 *
 *   def spWrong (X : Name) : Term → Pol
 *     | t => if t.occursFree X then .pos else .absent
 *
 * 它只看"X 是否出现"，不看"出现在哪一侧"，因此对 `T -> T` 这类项给出 POS。
 * 它不在产品路径上：存在的理由是差分判据需要它 —— 正确版给 NEG、错误版给 POS，
 * 两者不同才能证明"错误版被排除"。
 *
 * 与 Lean 保留 `spWrong` 是同一个理由：反例要能被执行，而不只是被描述。 */
lz2_pol lz2_sp_wrong(uint32_t X, const lz2_arena *a, lz2_term t)
{
    /* 只有 HAS 给 POS：错版的错在于"只看出现与否"，不在于方向。若把 UNKNOWN
     * 也算成 POS，差分判据会把两种错混在一起。 */
    return (occurs_free(X, a, t) == LZ2_OCCURS_HAS) ? LZ2_POL_POS
                                                    : LZ2_POL_ABSENT;
}

#ifndef LZ2_SP_DEFINED
/* ---- memo 的两个操作（写点唯一）----
 *
 * `sp_memo_get`：命中返回 1 并写 `*out`；未命中返回 0。
 *
 * 命中判据三项一起：`t` 相同、`x` 相同、`epoch` 相同。任何一项不符都算未命中
 * （不是错误），退化为原行为。冲突与陈旧因此永远不会变成错误答案 —— 这是缓存
 * 的正确性论证：未命中只损失速度。 */
static int sp_memo_get(const sp_memo_ent *memo, uint32_t cap,
                       sp_memo_word epoch, lz2_term t, uint32_t X,
                       lz2_pol *out)
{
    const sp_memo_ent *e = &memo[(uint32_t)((unsigned long long)t % (unsigned long long)cap)];

    if (e->t != t) return 0;                              /* 空项 / 冲突 */
    if (e->x != X) return 0;                              /* 不同的 X */
    if ((e->val_ep >> SP_MEMO_VAL_BITS) != epoch) return 0;  /* 陈旧 / 别的调用 */
    *out = (lz2_pol)(e->val_ep & SP_MEMO_VAL_MASK);
    return 1;
}

/* 写入一项。写点只在"节点已经产出结果"的分支里（见 `lz2_sp` 的 ENTER 分支）。
 *
 * 覆盖是有意的：同一格被后来的项占用 ⇒ 前一项变成未命中（只是变慢）。
 * 小档（cap == nterms）不会覆盖：`t % nterms` 对 `t ∈ [1, nterms]` 是单射，
 * 只有 `t == nterms` 与 `t == 0` 同格，而 0 不是合法句柄。 */
static void sp_memo_put(sp_memo_ent *memo, uint32_t cap, sp_memo_word epoch,
                        lz2_term t, uint32_t X, lz2_pol v)
{
    uint32_t idx = (uint32_t)((unsigned long long)t % (unsigned long long)cap);

    memo[idx].t = t;
    memo[idx].x = X;
    memo[idx].val_ep = (epoch << SP_MEMO_VAL_BITS)
                     | (sp_memo_word)((uint32_t)v & SP_MEMO_VAL_MASK);
}

/* 清表。**必要条件**（不是优化）：`get` 用 (t, x, epoch) 三项判命中，
 * 而清表把 `t` 置 0 —— 0 不是合法句柄 ⇒ 空项恒未命中。 */
static void sp_memo_clear(sp_memo_ent *memo, uint32_t cap, sp_memo_word epoch)
{
    uint32_t i;
    for (i = 0u; i < cap; i += 1u) {
        memo[i].t = 0u;
        memo[i].x = 0u;
        memo[i].val_ep = epoch << SP_MEMO_VAL_BITS;
    }
}

/* ------------------------------------------------------------------ */
/* 压槽 / 折叠的**小函数**（X-44b：memo 要在这些位置做"命中就跳过"）   */
/* ------------------------------------------------------------------ */
/* 为什么抽出来：
 *
 *   memo 命中只能省"下沉"。而 `lam(t,t)` 里的指数来自**每条路径都重新压一遍
 *   dom/bod**（即使那两棵子树都已在 memo 里）。实测：只加叶子 memo，
 *   depth 20 每调用 0.0118 s vs 0.0132 s —— **只快 11%**。
 *
 *   ⇒ 必须在这三处既能"压槽"也能"命中就跳过"，而两者只在
 *     "有没有结果"上不同 ⇒ 写成返回 int 的小函数最清楚：
 *
 *       sp_enter_pin  0 = 已压槽     1 = 命中（调用者压一个结果、continue）
 *       sp_enter_lam  0 = 已压槽     1 = 命中（调用者压一个结果、continue）
 *       sp_enter_app  0 = 已压槽     1 = 命中（调用者压一个结果、continue）
 *
 *    这三个函数**只压槽**；命中时**不压任何槽**（调用者负责压结果）。
 *     返回值是 `int` 而不是 bool：压槽是"主路径"，命中是"例外"，
 *     用 0/1 让 `if (sp_enter_lam(...) != 0) { ...continue; }` 读起来是
 *     "例外先走" 而不是 "if (!ok)"。
 *
 * ## 状态都是指针传入（没有文件级 static）
 *   `sp` / `slots` 由调用者的栈帧持有 ⇒ 与 `lz2_sp` 原有的显式栈协议一致。
 */

static int sp_enter_pin(sp_slot *slots, uint32_t cap, uint32_t *sp, lz2_term bod)
{
    if (lz2_rem_short(*sp, 1u, cap)) return -1;               /* 栈满 ⇒ 调用者给 NEG */
    slots[*sp].kind = (uint8_t)SP_PIN;
    slots[*sp].op = (uint8_t)SP_FOLD_PI;
    slots[*sp]._pad = 0u;
    slots[*sp].t = bod;
    *sp += 1u;
    return 0;
}

static int sp_enter_lam(sp_slot *slots, uint32_t cap, uint32_t *sp,
                        lz2_term dom, lz2_term bod)
{
    /* 压 FOLD, ENTER(bod), ENTER(dom)
     * => dom 先弹出先算完 => pres[dom] 在 pres[bod] 之下 ✓ */
    if (lz2_rem_short(*sp, 3u, cap)) return -1;               /* 栈满 ⇒ 调用者给 NEG */
    slots[*sp].kind = (uint8_t)SP_FOLD;
    slots[*sp].op = (uint8_t)SP_FOLD_LAM;
    slots[*sp]._pad = 0u;
    slots[*sp].t = 0u;
    *sp += 1u;
    slots[*sp].kind = (uint8_t)SP_ENTER;
    slots[*sp].op = (uint8_t)SP_FOLD_LAM;
    slots[*sp]._pad = 0u;
    slots[*sp].t = bod;
    *sp += 1u;
    slots[*sp].kind = (uint8_t)SP_ENTER;
    slots[*sp].op = (uint8_t)SP_FOLD_LAM;
    slots[*sp]._pad = 0u;
    slots[*sp].t = dom;
    *sp += 1u;
    return 0;
}

static int sp_enter_app(sp_slot *slots, uint32_t cap, uint32_t *sp,
                        const lz2_term *args, uint32_t na)
{
    /* 头部不是 X：压 FOLD(APP, n = 参数个数)，再**逆序**压 ENTER(args)
     * => args[0] 先被处理（原实现从第 0 个开始 foldl）。 */
    uint32_t i;
    if (lz2_rem_short(*sp, 1u + na, cap)) return -1;          /* 栈满 ⇒ 调用者给 NEG */
    slots[*sp].kind = (uint8_t)SP_FOLD;
    slots[*sp].op = (uint8_t)SP_FOLD_APP;
    slots[*sp]._pad = 0u;
    slots[*sp].t = na;
    *sp += 1u;
    for (i = na; i > 0u; i -= 1u) {
        slots[*sp].kind = (uint8_t)SP_ENTER;
        slots[*sp].op = (uint8_t)SP_FOLD_APP;
        slots[*sp]._pad = 0u;
        slots[*sp].t = args[i - 1u];
        *sp += 1u;
    }
    return 0;
}

/* **APP 的"全命中"折叠**（X-44b 第二步用）。
 *
 * 与 `sp_fold_app` 的**唯一区别**：结果不来自 `pres`，而来自 memo。
 * 为什么要有它：命中路径上不压槽 ⇒ 结果栈里没有那 na 个结果 ⇒
 * 折叠只能逐个从 memo 取。**顺序完全相同**（args[0] 起、acc 在左）。
 *
 *  调用前必须已经确认**每个** args[i] 都命中（少一个就会取到未初始化的
 *   `*out`，所以这里用返回值把"没命中"报出来，而不是静默给 ABSENT）。 */
static lz2_pol sp_fold_app_pres(const sp_memo_ent *memo, uint32_t cap,
                                sp_memo_word epoch, uint32_t X,
                                const lz2_term *args, uint32_t na)
{
    lz2_pol acc = LZ2_POL_ABSENT;
    uint32_t i;
    for (i = 0u; i < na; i += 1u) {
        lz2_pol v = LZ2_POL_ABSENT;
        (void)sp_memo_get(memo, cap, epoch, args[i], X, &v);
        acc = lz2_pol_plus(acc, v);
    }
    return acc;
}

/* 折叠：LAM ⇒ Pol.plus dom bod（**acc 在左**）；APP ⇒ args foldl plus（从左到右）。 */
static lz2_pol sp_fold_lam(lz2_pol dom_p, lz2_pol bod_p)
{
    return lz2_pol_plus(dom_p, bod_p);
}

static lz2_pol sp_fold_app(const lz2_pol *pres, uint32_t base, uint32_t na)
{
    lz2_pol acc = LZ2_POL_ABSENT;
    uint32_t i;
    for (i = 0u; i < na; i += 1u) {
        acc = lz2_pol_plus(acc, pres[base + i]);
    }
    return acc;
}

/* ============================================================================
 *  **CIC-A2**：`ind` 的极性 —— `lz2_occ_pol`（4 态，带 UNKNOWN）
 * ============================================================================
 *
 * ## 这个函数与 `lz2_sp` 是什么关系（**先读，再改任何一边**）
 *
 *   `lz2_sp` 是 Lean `Positivity.lean §2` 的 `sp` 的逐行翻译，值域 3。
 *   `lz2_occ_pol` 是**同一个语法的同一个函数**，值域 4（多一个 UNK）。
 *   两者对前三个值的**结论必须逐项相同** —— 这就是 `test_cic_positivity.c`
 *   组 E 的对拍判据（穷举深度 <= 3 的项，逐项比）。
 *
 *   ⇒ 这不是"第二份正性规则"：**规则只有一份**（`hdr_children` 的表 mask
 *     + 这里与 `lz2_sp` 逐 case 对应的形状）。多出来的只是"判不了"这个**事实**。
 *
 * ## 为什么不能直接复用 `lz2_sp`（三层理由，逐层落实）
 *
 *   ① **返回值**：`lz2_sp` 把 UNK 折叠成 NEG，`-Wswitch` 穷尽的 `lz2_pol`
 *      也没有第四个值（`pos.h:24-26`）。而 `lz2_check_positivity` 必须能
 *      区分"负位置"与"判不了"（P-59 要求 UNKNOWN ⇒ 拒绝，但**拒绝的理由**
 *      必须是可诊断的，否则"实现正确"就无从核对）。
 *
 *   ② **`X` 是谁**：`lz2_sp` 的 `X` 是一个**自由变量 id**（`Var` 节点里的数）。
 *      而归纳类型 `Ind` 在 kernel2 里**没有名字**（`term.h:334-339`：名字属于
 *      对象层，P-04 要求结构相等不看名字）⇒ 构造子参数里**无法**出现
 *      "指向 `ind` 自己的 `Var`"。（构造时 `table_pre_ok` 还禁止表元引用表头。）
 *      ⇒ 若照搬 `lz2_sp(X=ind)`，参数里出现 `ind` 自己是**根本不会被发现**的
 *        （`Var` 的数量永远不等于句柄 `ind`）—— 那是静默的绕过。
 *      ⇒ 所以这里的 `X` 是**句柄**，比较发生在 `n->a == X`（`Var`）
 *        **或** `n->a == X`（`Const`，对象层引用同一归纳）两处。
 *
 *   ③ **嵌套的归纳（SP-4）**：`lz2_sp` 的 `spSpine` 对"头部不是 X 的应用"
 *      用 `occursFree`（2 值命题）合并，于是 `List (Tree A)` 里
 *      `List` 的构造子看不到 —— 这正是 Lean `Positivity.lean` §6.3 登记的
 *      「✗ 未证：SP-4（嵌套类型）—— 本规范保守取 Absent」。
 *       **本函数据此更保守**：自变量通过时给 **NONPOS**（见 K-5.10 的
 *        "自变量（非统一参数）"一条），而不是 `lz2_sp` 的 POS。
 *        ⇒ 两者在这个位置**故意不同**，理由与对拍范围都写在测试组 E 里。
 *
 * ## 语法（逐条对 `Positivity.lean` 的 `sp` / `spSpine`）
 *
 *     occ(X, t) =
 *       | Sort _ , Const _                => ABSENT                       SP-1
 *       | Var y  , Const c                => (y == X) ? POS : ABSENT      SP-2（裸）
 *       | App_h f a₁…aₙ                     见下面两条                     SP-2（串）
 *       | Ind(params, indices, _)         => 1 + Π_i p(field_i)           K-5.10（本仓新增）
 *       | Construct(i, _idx, args)        => q(i) ⊕ Π args
 *       | Case(m, s, branches)            => occ(m) ⊕ occ(s) ⊕ Π branches
 *       | Fix(refs)                       => p(refs[4])                   K-5.11
 *       | LetIn(ty, val, bod)             => occ(ty) ⊕ occ(val) ⊕ p(bod)  K-5.11
 *
 *     App（`f` 不是 `X`）:
 *       ABSENT                  f ∈ {Sort, Const, App, Ind, Construct}  => Π p(aᵢ)
 *       ABSENT                  f ∈ {Lam, Pi}（β/依赖 redex）          => occ(f) ⊕ Π occ(aᵢ)
 *       POS                     f 是 X 且所有参数 ABSENT                => ABSENT
 *       NONPOS                  f 是 X 且某参数自变量                   => 自变量本身
 *       NEG/UNK                 f 是 X 且某参数非严格正                 => 传上去
 *
 *  上表里 `p` = 给**参数位置**的极性变换（K-5.10）：
 *     统一参数（params）⇒ `id`（`Tree` 在 `List (Tree)` 里仍是严格正）
 *     自变量（indices / 构造子实参）⇒ 遇到 POS 变成 NONPOS（List 的元素位置）
 *      **today**：`Ind` 的三张表**都不带角色**（`term.h:317-343` 没有字段
 *       表达"这是 params 还是 indices"以外的信息），所以内置归纳无从知道
 *       `List` 的参数是统一的还是自变量的 ⇒ 未知归纳一律给 UNKNOWN，
 *       被检查的归纳自己的 params 按**统一参数**处理（这是声明者自己的
 *       参数，CIC 与 Coq 都按统一处理）。
 * ========================================================================= */



typedef struct {
    lz2_pol *pres;                                 /* 结果栈（调用者提供） */
    uint32_t cap;
} occ_fold_ctx;



lz2_pol lz2_sp(uint32_t X, const lz2_arena *a, lz2_term t,
               lz2_term *argbuf, uint32_t argc)
{
    /* 槽栈与结果栈是本函数的局部数组。
     *
     * 它们不能是文件级 static：两个线程并发进入时各自的 sp/rp 会指向同一块槽栈，
     * 互相覆盖；而本函数把 POS 当接受、NEG 当拒绝，一次覆盖就是健全性方向的错。
     * 局部数组把"每帧一份"变成结构事实，而不是纪律。
     *
     * 容量：slots 为 2 x 结构深度 x 8 字节，pres 为 2 x 结构深度 x 4 字节，memo
     * 两份各为结构深度 x 16 字节。合计约为结构深度的 56 倍字节；本函数不递归，
     * 这笔开销每帧只有一份。
     *
     * 不改成"调用者提供缓冲区"：那要改签名，并扩散成一次接口迁移；局部数组的
     * 调用者改动为零。 */
    sp_slot slots[SP_CAP];
    lz2_pol   pres[SP_CAP];
    uint32_t sp = 0u;
    uint32_t rp = 0u;

    /* argbuf/argc 保留在签名里，但实现不使用：参数表由内部按 SP_ARG_CAP 管理。
     * 预算耗尽时返回 NEG（三值域无法报告"判不了"），方向是拒绝。 */
    (void)argbuf;
    (void)argc;

    /* ---- X-44b：按句柄索引的 memo（**栈上**，两档互斥）----
     *
     * 上面两个 `static`（slots / pres）是**既有**问题（P-51.1 同族），
     * 本轮不动它们 —— 动它们会把 X-44 的这次修复扩散成一次内存协议迁移。
     * **新表不加重它**：memo 在栈上，函数返回即失效。
     *
     * 两档（见 `SP_MEMO_CAP` 的说明）：
     *   小 arena（nterms <= LZ2_MAX_STRUCT_DEPTH）⇒ cap = nterms ⇒ **直接索引**
     *   大 arena                                  ⇒ cap = LZ2_MAX_STRUCT_DEPTH ⇒ 取模
     *
     *  两档**互斥使用**；两份声明都在栈帧里 ⇒ 栈预算取较大者
     *   （1024 项 x 8 字节 = 8 KiB）。见文件头的设计说明。 */
    sp_memo_ent memo_a[SP_MEMO_CAP];
    sp_memo_ent memo_b[SP_MEMO_CAP];
    sp_memo_ent *memo;
    uint32_t memo_cap;
    sp_memo_word epoch;

    if (a->nterms <= SP_MEMO_CAP) {
        memo_cap = (a->nterms == 0u) ? 1u : (uint32_t)a->nterms;
        memo = memo_a;
    } else {
        memo_cap = SP_MEMO_CAP;
        memo = memo_b;
    }
    /* 清表：`t = 0` 不是合法句柄 ⇒ 空项恒未命中（见 `sp_memo_clear`）。
     * epoch 从 1 起 ⇒ 与"空项"的 epoch 也不撞。 */
    epoch = 1ull;
    sp_memo_clear(memo, memo_cap, epoch);

    if (lz2_get(a, t) == NULL) return LZ2_POL_ABSENT;   /* 若：坏句柄 => ABSENT */

    slots[0].kind = (uint8_t)SP_ENTER;
    slots[0].op = (uint8_t)SP_FOLD_PI;
    slots[0]._pad = 0u;
    slots[0].t = t;
    sp = 1u;

    while (sp > 0u) {
        sp_slot cur;

        sp -= 1u;
        cur = slots[sp];

        /* ---------------- PIN ---------------- */
        if (cur.kind == (uint8_t)SP_PIN) {
            /* PIN 是**两步**：这次弹出只是"数到它"，下一步才让子项求值。
             *
             *   第 1 次弹出 SP_PIN(t)  => 压回一个 ENTER(t)（委托给普通求值）
             *   子项算完、结果留在 pres 上 => PIN 的语义就满足了
             *
             *  **不能简单地 `continue`**：那样 PIN 里的 `t` 根本不会被求值，
             *   结果栈为空 ⇒ 最后 `rp != 1` ⇒ 恒返回 NEG。
             *   实测：depth 4 就返 NEG（应 ABSENT），步数只有 2。
             *  **也不能压 ENTER 再压 PIN**（会无限循环）：只压 ENTER，
             *   PIN 自己不再入栈 —— 因为"本项的结果 = 子项的结果"由
             *   结果栈本身保证：子项的结果压上去，正好就是本项要的那一个。 */
            if (lz2_rem_short(sp, 1u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
            slots[sp].kind = (uint8_t)SP_ENTER;
            slots[sp].op = (uint8_t)cur.op;   /* 折叠时由父槽决定，这里只是占位 */
            slots[sp]._pad = 0u;
            slots[sp].t = cur.t;
            sp += 1u;
            continue;
        }

        /* ---------------- FOLD ---------------- */
        if (cur.kind == (uint8_t)SP_FOLD) {
            lz2_pol r;

            switch ((sp_fold_op)cur.op) {
            case SP_FOLD_PI:
                /* **不可达**：Pi 压的是 SP_PIN（见 ENTER 分支），不是 FOLD。
                 * 保留这个 case 只为让 `-Wswitch` 仍然穷尽 sp_fold_op；
                 * 出口取保守方向（NEG），不静默。 */
                return LZ2_POL_NEG;

            case SP_FOLD_LAM: {
                lz2_pol dom_p;
                lz2_pol bod_p;
                if (rp < 2u) return LZ2_POL_NEG;           /* 不可能：防御 */
                rp -= 1u;
                bod_p = pres[rp];
                rp -= 1u;
                dom_p = pres[rp];
                /* **acc 在左**（Lean: Pol.plus (sp X A) (sp X B)） */
                r = sp_fold_lam(dom_p, bod_p);
                break;
            }

            case SP_FOLD_APP: {
                /* 参数**从左到右** foldl（acc 在左）。
                 * 结果按 args[0] 先算完的顺序压在结果栈上 => 它们就是正序，
                 * 直接 for 一遍即等价于 foldl。 */
                uint32_t na = cur.t;
                if (rp < na) return LZ2_POL_NEG;           /* 不可能：防御 */
                rp -= na;
                r = sp_fold_app(pres, rp, na);
                break;
            }

            default:
                return LZ2_POL_NEG;                        /* 不可能：防御 */
            }

            /* **折叠结果不写 memo**（见设计说明第 3 条）：折叠槽没有"我是哪个句柄"，
             * 而多缓存这一层只会多一个同步点，不会提升正确性。
             * 实测：`lam(t,t)` 里每个结果恰好被父槽消费一次 ⇒ 叶子 memo 已足够。 */
            if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
            pres[rp] = r;
            rp += 1u;
            continue;
        }

        /* ---------------- ENTER ---------------- */
        {
            const struct lz2_tnode *n;
            lz2_pol mhit;

            /* ---- X-44b：**命中检查**（O(1)：小档直接索引 / 大档取模）----
             *
             * 只在 ENTER 查：结果由这条分支产生，而 ENTER 是"开始算它"（还没出结果）。
             * 命中 ⇒ 直接压结果、**不下沉**（这就是把"路径条数"压成"句柄个数"的一步）。
             *
             *  `continue` 安全：ENTER 没有压待办槽，只压了**一个结果**
             *   （与原路径同数）。PIN 不同 —— 它命中时压的是 ENTER，不是结果。 */
            if (sp_memo_get(memo, memo_cap, epoch, cur.t, X, &mhit) != 0) {
                if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                pres[rp] = mhit;
                rp += 1u;
                continue;
            }

            n = lz2_get(a, cur.t);

            if (n == NULL) {
                /* 读不到的句柄按 ABSENT 处理。这是本函数与 `occurs_free` /
                 * `lz2_occ_pol` 的唯一分叉：那两者给"判不了"。 */
                if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                pres[rp] = LZ2_POL_ABSENT;
                rp += 1u;
                sp_memo_put(memo, memo_cap, epoch, cur.t, X, LZ2_POL_ABSENT);
                continue;
            }

            switch ((lz2_tag)n->tag) {
            case LZ2_T_SORT:
            case LZ2_T_CONST:
                if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                pres[rp] = LZ2_POL_ABSENT;
                rp += 1u;
                sp_memo_put(memo, memo_cap, epoch, cur.t, X, pres[rp - 1u]);
                break;

            case LZ2_T_VAR:
                if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                pres[rp] = (n->a == X) ? LZ2_POL_POS : LZ2_POL_ABSENT;
                rp += 1u;
                sp_memo_put(memo, memo_cap, epoch, cur.t, X, pres[rp - 1u]);
                break;

            case LZ2_T_PI:
                /* SP-3：域里出现 X => Neg（箭头左侧一律禁止）。
                 * 这一条**不需要 sp(dom) 的结果** => 立刻判（与原递归同序：
                 * 原实现也是先 occurs_free(dom) 再 sp(bod)）。
                 * `occurs_free` 自己是显式栈，**不占本函数的槽栈**。 */
                {
                    /* **S1-2 调用点①（SP-3 的域）**：
                     *   HAS     ⇒ 域里出现 X ⇒ NEG（规则本身）
                     *   UNKNOWN ⇒ **同样 NEG**（判不了不得当成"域里没有 X"）
                     *   ABSENT  ⇒ 落到下面的 PIN(bod) */
                    int of = occurs_free(X, a, n->a);
                    if (of != LZ2_OCCURS_ABSENT) {
                        if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                        pres[rp] = LZ2_POL_NEG;
                        rp += 1u;
                        sp_memo_put(memo, memo_cap, epoch, cur.t, X, LZ2_POL_NEG);
                        break;
                    }
                }
                /* 原递归：`return sp(bod)` —— **本项的结果就是 bod 的结果**。
                 *
                 * ⇒ 压 **一个 PIN(bod)**：算完 bod 后它的结果直接成为 Pi 的结果。
                 * **不压 FOLD、也不压 ENTER(dom)**：
                 *   · 不压 FOLD —— 折叠一个"已经是答案"的结果就是把它重算一遍
                 *     ⇒ 实测指数爆炸（depth 8 挂死，见 探针）
                 *   · 不压 ENTER(dom) —— `pi(t,t)` 里 dom == bod，会**再算一次**；
                 *     而 SP-3 已用 occurs_free 判过 dom，且结果不参与 sp 的值。
                 *
                 * 求值次数与原递归**逐字一致**：每个 Pi 只走 1 次 sp(bod)。 */
                {
                    lz2_pol bod_hit;
                    /* **Pi 的结果 = bod 的结果**（SP-3 已判过 dom）
                     * ⇒ bod 有结果 ⇒ 本项结果立刻可得，不需下沉。 */
                    if (sp_memo_get(memo, memo_cap, epoch, n->b, X, &bod_hit) != 0) {
                        if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                        pres[rp] = bod_hit;
                        rp += 1u;
                        sp_memo_put(memo, memo_cap, epoch, cur.t, X, bod_hit);
                        break;
                    }
                    {
                        int rc = sp_enter_pin(slots, (uint32_t)SP_CAP, &sp, n->b);
                        if (rc < 0) return LZ2_POL_NEG;  /* 栈满 ⇒ 保守 NEG */
                    }
                }
                break;

            case LZ2_T_LAM:
                /* 压 FOLD, ENTER(bod), ENTER(dom)
                 * => dom 先弹出先算完 => pres[dom] 在 pres[bod] 之下 ✓ */
                {
                    lz2_pol dom_hit;
                    lz2_pol bod_hit;
                    /* **两个子项都有结果 ⇒ plus 立刻可得**（折叠是纯函数）。
                     * 只有一个有 ⇒ **不写**（那会缓存中间态 ⇒ 算错）。 */
                    if (sp_memo_get(memo, memo_cap, epoch, n->a, X, &dom_hit) != 0
                        && sp_memo_get(memo, memo_cap, epoch, n->b, X, &bod_hit) != 0) {
                        lz2_pol both = sp_fold_lam(dom_hit, bod_hit);
                        if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                        pres[rp] = both;
                        rp += 1u;
                        sp_memo_put(memo, memo_cap, epoch, cur.t, X, both);
                        break;
                    }
                    {
                        int rc = sp_enter_lam(slots, (uint32_t)SP_CAP, &sp, n->a, n->b);
                        if (rc < 0) return LZ2_POL_NEG;  /* 栈满 ⇒ 保守 NEG */
                    }
                }
                break;

            case LZ2_T_APP: {
                /* 与 `spSpine` 同一条判据，但**有一处偏离**（见文件头的 sp 说明）：
                 *
                 *   头部是 X 且参数无 X  => POS
                 *   头部是 X 且参数有 X  => NEG（Lean 返回 none，上层译为 NEG）
                 *   头部不是 X            => 对每个参数求 sp，从左到右 foldl plus
                 *
                 * 第三行是偏离：Lean 用 `occursFree`（二值）合成参数，这里用参数
                 * 的极性。含负位置 X 的参数在 Lean 里贡献 POS，在这里贡献 NEG；
                 * 方向是更保守。 */
                lz2_term head = LZ2_TERM_NONE;
                lz2_term args[SP_ARG_CAP];
                int ovf = 0;
                uint32_t na;
                uint32_t i;

                na = lz2_get_app_args(a, cur.t, &head, args, SP_ARG_CAP, &ovf);
                if (ovf || na == LZ2_APP_ARGS_OVERFLOW) {
                    /* 参数表溢出 => **不能静默当成 Absent**（旧 sp_spine 同样处理：
                     * 返回 none => 上层给 NEG）。保守方向。 */
                    if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                    pres[rp] = LZ2_POL_NEG;
                    rp += 1u;
                    sp_memo_put(memo, memo_cap, epoch, cur.t, X, LZ2_POL_NEG);
                    break;
                }

                if (lz2_is_var(a, head) && lz2_get(a, head)->a == X) {
                    /* SP-2：头部是 X，参数里不能再有 X。
                     * **S1-2 调用点②**：UNKNOWN ⇒ **bad**（判不了不得当成"没问题"）。
                     * 修前这里是 `if (occurs_free(...))` ⇒ UNKNOWN(-1) 会**非零**
                     * ⇒ 看起来碰巧也是 bad，但那是"碰巧"（-1 是真值），不是判据；
                     * 显式写出来才守得住。 */
                    int bad = 0;
                    for (i = 0u; i < na; i += 1u) {
                        int of = occurs_free(X, a, args[i]);
                        if (of != LZ2_OCCURS_ABSENT) { bad = 1; break; }
                    }
                    if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                    pres[rp] = bad ? LZ2_POL_NEG : LZ2_POL_POS;
                    rp += 1u;
                    sp_memo_put(memo, memo_cap, epoch, cur.t, X, pres[rp - 1u]);
                    break;
                }

                /* 头部不是 X：压 FOLD(APP, n = 参数个数)，再逆序压 ENTER(args) */
                {
                    /* **全部参数都有结果 ⇒ foldl 立刻可得**。
                     * 少一个就**不写**（中间态）⇒ 照常下沉。 */
                    int all_hit = 1;
                    for (i = 0u; i < na; i += 1u) {
                        lz2_pol ghost;
                        if (sp_memo_get(memo, memo_cap, epoch, args[i], X, &ghost) == 0) {
                            all_hit = 0;
                            break;
                        }
                    }
                    if (all_hit != 0) {
                        lz2_pol r_app = sp_fold_app_pres(memo, memo_cap, epoch, X, args, na);
                        if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                        pres[rp] = r_app;
                        rp += 1u;
                        sp_memo_put(memo, memo_cap, epoch, cur.t, X, r_app);
                        break;
                    }
                    {
                        int rc = sp_enter_app(slots, (uint32_t)SP_CAP, &sp, args, na);
                        if (rc < 0) return LZ2_POL_NEG;  /* 栈满 ⇒ 保守 NEG */
                    }
                }
                (void)i;
                break;
            }

            /* ---- CIC 扩展的五个构造子：默认 NEG ----
             *
             * 这里的默认方向必须是 NEG，不能是 ABSENT：ABSENT 的含义是"X 不在
             * 这里" ⇒ 正性检查会通过。若某个构造子把 X 放在参数里而被当成 ABSENT，
             * 判据就被绕过。
             *
             * 因此 `lz2_sp` 对 Ind/Construct/Case/Fix/LetIn 一律 NEG（不看内容），
             * 它在这几个构造子上不是 `occurs_free` 的细化。声明级判定走
             * `lz2_occ_pol`，不读这些分支。 */
            case LZ2_T_IND:
            case LZ2_T_CONSTRUCT:
            case LZ2_T_CASE:
            case LZ2_T_FIX:
            case LZ2_T_LETIN:
                if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                pres[rp] = LZ2_POL_NEG;
                rp += 1u;
                sp_memo_put(memo, memo_cap, epoch, cur.t, X, LZ2_POL_NEG);
                break;

            case LZ2_TAG_COUNT:
                /* 11 个构造子全部枚举过了 ⇒ 走到这里是 tag 被写坏。
                 * **同样取 NEG**（保守方向），而不是 ABSENT。 */
                if (lz2_rem_short(rp, 0u, (uint32_t)SP_CAP)) return LZ2_POL_NEG;
                pres[rp] = LZ2_POL_NEG;
                rp += 1u;
                break;
            }

            /* 这里不写 memo：走到这里的是"压了槽的分支"（PI 的 PIN / LAM / APP
             * 未短路），它们还没有结果，而 `pres[rp - 1u]` 是上一个结果。把它记成
             * `cur.t` 的值会算错，不是变慢。写点只放在"节点已产出结果"的 case 里。 */
            continue;
        }
    }

    if (rp != 1u) return LZ2_POL_NEG;   /* 结果栈不唯一 => 内部错，保守 */
    return pres[0];
}



#endif /* LZ2_SP_DEFINED */
/* 参数角色的映射：POS 在统一参数位置仍是 POS，在自变量位置变成 NONPOS；
 * 其余值原样传递。 */
static lz2_pol occ_with_param_rule(lz2_pol p, int is_uniform)
{
    if (p == LZ2_POL_ABSENT) return LZ2_POL_ABSENT;
    if (p == LZ2_POL_UNK) return LZ2_POL_UNK;      /* 判不了 ⇒ 仍是判不了 */
    if (p == LZ2_POL_NEG) return LZ2_POL_NEG;
    /* p == POS：在**统一参数**里仍是严格正；在**自变量**里只是正 */
    return (is_uniform != 0) ? LZ2_POL_POS : LZ2_POL_NONPOS;
}

/* ⊕ 的四态扩展（不是 `lz2_pol_plus` 的替代品 —— 那个仍是产品语义）。
 *
 * 规则由两条不可协商的判据决定：
 *
 *   · p ⊕ UNK = UNK：判不了不得被吞成"有结论"。
 *   · NONPOS 与 NEG 同时出现 ⇒ NEG：有负位置优先于"非严格"，两者都拒绝，
 *     但报告"负位置"是更强的理由。
 *   · 其余按 ABSENT 是单位元、NONPOS 与 POS 合并取 NONPOS。
 *
 * 接受面只由 `pos_of_pol` 决定：只有 ABSENT 与 POS 映射为 OK。 */
static lz2_pol occ_join(lz2_pol a, lz2_pol b)
{
    if (a == LZ2_POL_ABSENT) return b;
    if (b == LZ2_POL_ABSENT) return a;
    if (a == LZ2_POL_UNK || b == LZ2_POL_UNK) return LZ2_POL_UNK;
    if (a == LZ2_POL_NEG || b == LZ2_POL_NEG) return LZ2_POL_NEG;
    if (a == LZ2_POL_NONPOS || b == LZ2_POL_NONPOS) return LZ2_POL_NONPOS;
    return LZ2_POL_POS;
}


/* ------------------------------------------------------------------ */
/* lz2_occ_pol：4 态极性（`lz2_check_positivity` 的核心）              */
/* ------------------------------------------------------------------ */

/* ## 显式栈
 *
 *     OC_ENTER(t, ctx)   待判定
 *     OC_FOLD(kind, n)   折叠：弹 n 个子结果，按 kind 合成
 *
 *  `ctx` 是"这一项处在什么位置"：
 *
 *     OC_CTX_UNIFORM   统一参数位置（被检查归纳自己的 params 与 ctors 表）
 *     OC_CTX_ARG       自变量位置（indices 与构造子实参）
 *
 *  两种角色都可达：`lz2_check_positivity` 对 indices 传 ARG，对 params 与 ctors
 *  传 UNIFORM，本函数内部对构造子实参也传 ARG。
 *
 *  本求值器没有 memo，因此角色只随栈项下传；若将来加缓存，角色必须进入键，
 *  否则同一个句柄在两种角色下的答案会被混用（POS 与 NONPOS）。
 *
 *  注意：显式栈只约束槽栈，不约束本函数的 C 递归（Pi / Lam / App / Construct /
 *  Case / Fix / LetIn 分支会再次进入本函数）。 */
typedef enum {
    OC_ENTER = 0,
    OC_FOLD  = 1
} oc_slot_kind;

typedef enum {
    OC_FOLD_PI = 0,       /* SP-3 已判过域 ⇒ 结果 = bod 的结果 */
    OC_FOLD_LAM = 1,      /* occ(dom) ⊕ occ(bod) */
    OC_FOLD_APP = 2,      /* 头部不是 X：Π p(args)（或 occ(f) ⊕ Π occ(args)） */
    OC_FOLD_IND = 3,      /* Ind 的三张表：Π occ(field) */
    OC_FOLD_TABLE = 4     /* Construct/Case/Fix 的表：Π occ(v) ⊕ 标量项 */
} oc_fold_op;

typedef struct {
    uint8_t  kind;        /* oc_slot_kind */
    uint8_t  op;          /* oc_fold_op（FOLD 时有效） */
    uint8_t  ctx;         /* 角色（OC_CTX_*） */
    uint8_t  _pad;
    uint32_t t;           /* ENTER：项句柄；FOLD：子结果个数 */
} oc_slot;

/*  `OC_CTX_*` / `OC_ARG_CAP` 定义在文件上半部（guard 之外），因为
 *   `lz2_check_positivity` 也要用它们；这里不重复定义。 */
#define LZ2_OCC_HANDLE 0x80000000u
#define LZ2_OCC_ID(x)  ((x) & ~LZ2_OCC_HANDLE)

#define OC_CAP (LZ2_MAX_STRUCT_DEPTH * 4u)

static int oc_push(oc_slot *st, uint32_t cap, uint32_t *sp,
                   oc_slot_kind kind, oc_fold_op op, uint8_t ctx, uint32_t t)
{
    if (lz2_rem_short(*sp, 1u, cap)) return 1;
    st[*sp].kind = (uint8_t)kind;
    st[*sp].op = (uint8_t)op;
    st[*sp].ctx = ctx;
    st[*sp]._pad = 0u;
    st[*sp].t = t;
    *sp += 1u;
    return 0;
}

/* `Ind` 的字段数目与角色。三张表的角色分别是：
 *   params  -> OC_CTX_UNIFORM
 *   indices -> OC_CTX_ARG
 *   ctors   -> OC_CTX_UNIFORM
 * 角色在调用处显式写出，改变某个字段的角色只需改那三行。 */
#define OC_IND_NFIELDS 3u

static lz2_pol lz2_occ_pol(uint32_t X, const lz2_arena *a, lz2_term t,
                          uint8_t ctx)
{
    /* 槽栈（**栈上**，函数返回即失效 ⇒ 可重入，P-51.1）。
     * 结果栈同容量：每个 ENTER 至多产生 1 个结果。 */
    oc_slot st[OC_CAP];
    lz2_pol pres[OC_CAP];
    uint32_t sp = 0u;
    uint32_t rp = 0u;

    if (lz2_get(a, t) == NULL) return LZ2_POL_UNK;   /* 坏句柄 ⇒ 判不了 */
    if (oc_push(st, (uint32_t)OC_CAP, &sp, OC_ENTER, OC_FOLD_PI, ctx, t) != 0) {
        return LZ2_POL_UNK;
    }

    while (sp > 0u) {
        oc_slot cur;

        sp -= 1u;
        cur = st[sp];

        /* ---------------- FOLD ---------------- */
        if (cur.kind == (uint8_t)OC_FOLD) {
            lz2_pol r = LZ2_POL_ABSENT;
            uint32_t n = cur.t;
            uint32_t i;

            if (rp < n) return LZ2_POL_UNK;          /* 不可能：防御 */
            rp -= n;
            for (i = 0u; i < n; i += 1u) {
                r = occ_join(r, pres[rp + i]);
            }
            if (rp < (uint32_t)OC_CAP) {
                pres[rp] = r;
                rp += 1u;
            } else {
                return LZ2_POL_UNK;                  /* 不可能：防御 */
            }
            continue;
        }

        /* ---------------- ENTER ---------------- */
        {
            const struct lz2_tnode *nd = lz2_get(a, cur.t);

            if (nd == NULL) {
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = LZ2_POL_UNK;
                rp += 1u;
                continue;
            }

            switch ((lz2_tag)nd->tag) {
            case LZ2_T_SORT:
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = LZ2_POL_ABSENT;
                rp += 1u;
                break;

            case LZ2_T_VAR:
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                /* handle 模式下不匹配 Var：`Var(id)` 的 id 与 `Ind` 的句柄是两个
                 * 标识空间，比较它们会把一个变量当成正在声明的类型。 */
                pres[rp] = (((X & LZ2_OCC_HANDLE) == 0u) && (nd->a == X))
                               ? LZ2_POL_POS : LZ2_POL_ABSENT;
                rp += 1u;
                break;

            case LZ2_T_CONST:
                /*  `Const` 在这里恒为 ABSENT。
                 *
                 *  `Var(i)` 的 `n->a` 是变量 id，`Const(o)` 的 `n->a` 是对象编号，
                 *  `Ind` 的句柄是 arena 下标 —— 三个标识空间，值域互不相干。把
                 *  `Const` 的 o 与项句柄比较是两种标识混用：可能误报（把别的节点
                 *  当成 T），也可能漏报。
                 *
                 *  在声明级判定里，`Const` 不是"正在声明的这个 Ind"：后者尚未成为
                 *  对象层条目。要支持"常量别名指向本归纳"，必须给本函数加一个模式
                 *  参数（`x_is_const`），而不是直接比较 —— 那正是上面记的混用错误。
                 *
                 *  能力边界：`lz2_check_positivity_c` 用 `cid` 单独处理这条路径；
                 *  本函数不处理，因此"用常量别名写出的自引用"在这里看不见。 */
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = LZ2_POL_ABSENT;
                rp += 1u;
                break;
            case LZ2_T_PI: {
                /* SP-3：域里出现 X（**任何**极性）⇒ NEG。
                 * 用 4 态判定而不是 `occurs_free`：这样"域里判不了"
                 * 会作为 UNK 传上来，而**不会**被当成"域里没有 X"。
                 *  这是内层调用**只此一处**（见文件头"为什么允许内层调用"）。 */
                lz2_pol dom_p = lz2_occ_pol(X, a, nd->a, cur.ctx);
                lz2_pol r;

                if (dom_p == LZ2_POL_UNK) {
                    r = LZ2_POL_UNK;
                } else if (dom_p != LZ2_POL_ABSENT) {
                    r = LZ2_POL_NEG;       /* 箭头左侧出现 ⇒ 非严格正 */
                } else {
                    /* 域里确定没有 X ⇒ **结果就是余域的结果**（`lz2_sp` 的 PIN 同义）
                     * ⇒ 直接压 ENTER(bod)，不压 FOLD（折叠一个"已是答案"的结果
                     *   就是把它重算一遍 ⇒ 实测指数爆炸，见 X-44b 的说明）。 */
                    r = lz2_occ_pol(X, a, nd->b, cur.ctx);
                }
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = r;
                rp += 1u;
                break;
            }

            case LZ2_T_LAM: {
                /* 与 `lz2_sp` 的 `Pol.plus (sp dom) (sp bod)` 对应
                 * （**acc 在左**，虽然 ⊕ 交换，但见 `lz2_sp` 头部的说明）。 */
                lz2_pol d = lz2_occ_pol(X, a, nd->a, cur.ctx);
                lz2_pol b = (d == LZ2_POL_UNK) ? LZ2_POL_UNK
                                               : lz2_occ_pol(X, a, nd->b, cur.ctx);
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = occ_join(d, b);
                rp += 1u;
                break;
            }

            case LZ2_T_APP: {
                /* 与 `spSpine` 对应，并加上参数角色（SP-2 / SP-5）。
                 *
                 *   头部是 X：
                 *     所有实参 ABSENT             => ABSENT ⇒ 裸 X ⇒ POS
                 *     某实参在自变量位置出现 T     => NONPOS（`List X` / `P X args`）
                 *     其余（NEG / NONPOS / UNK）   => 原样传上去
                 *   头部不是 X：
                 *     头部是 App/Const/Sort 等     => Π p(argᵢ)，p 取统一参数规则
                 *     头部是 Lam/Pi（redex）       => occ(头部) ⊕ Π p(argᵢ)
                 *
                 * 与 `lz2_sp` 的差异只有"参数按极性还是按出现"以及多出的 UNK；
                 * 接受面由 `pos_of_pol` 统一决定。 */
                lz2_term head = LZ2_TERM_NONE;
                lz2_term args[OC_ARG_CAP];
                uint32_t na;
                int ovf = 0;
                uint32_t i;

                na = lz2_get_app_args(a, cur.t, &head, args, OC_ARG_CAP, &ovf);
                if (ovf != 0 || na == LZ2_APP_ARGS_OVERFLOW) {
                    if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                    pres[rp] = LZ2_POL_UNK;    /* 参数表放不下 ⇒ **判不了** */
                    rp += 1u;
                    break;
                }

                if (lz2_is_var(a, head) && lz2_get(a, head)->a == X) {
                    /* SP-2 的 4 态版 */
                    lz2_pol acc = LZ2_POL_ABSENT;
                    for (i = 0u; i < na; i += 1u) {
                        lz2_pol pd = lz2_occ_pol(X, a, args[i], OC_CTX_ARG);
                        /* 自变量的位置：X 只是"正"，不是"严格正"
                         * （K-5.10：`List` 的元素位置）。 */
                        acc = occ_join(acc, occ_with_param_rule(pd, 0));
                    }
                    if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                    /* 裸 `X`（acc == ABSENT）⇒ **正**（这是 `Pos`, 不是 `Absent`：
                     * 与 `lz2_sp` 对 `Var X` 的规则一致）。 */
                    pres[rp] = (acc == LZ2_POL_ABSENT) ? LZ2_POL_POS : acc;
                    rp += 1u;
                    break;
                }

                {
                    /* 头部不是 X：先看头部本身（redex 时它可能含 X） */
                    const struct lz2_tnode *hnd = lz2_get(a, head);
                    lz2_pol hp = LZ2_POL_ABSENT;
                    lz2_pol acc;

                    if (hnd == NULL) {
                        if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                        pres[rp] = LZ2_POL_UNK;
                        rp += 1u;
                        break;
                    }
                    switch ((lz2_tag)hnd->tag) {
                    case LZ2_T_LAM:
                    case LZ2_T_PI:
                        hp = lz2_occ_pol(X, a, head, cur.ctx);
                        break;
                    case LZ2_T_LETIN: {
                        /*  `LetIn(ty, val, bod)` 归约成 `bod[0 := val]`（ζ）。
                         *
                         *  它曾被与下面八个 tag 一起当作 `hp = ABSENT`（"头里没有 X"）。
                         *  但 ζ-redex 会**把体暴露到头部**：审计实测
                         *  `App(Pi(X,S0), S0)` 判 NEGATIVE(1)，而把它包进
                         *  `LetIn` 当头部之后判 **POS_OK(0)** —— 同一对项，多一层 LetIn
                         *  就从不正性变成正性。
                         *
                         *  `ty` / `val` / `bod` 三者与整个 `LetIn` 处于同一极性
                         *  （这一层不翻转），因此取三者的 join。 */
                        hp = occ_join(occ_join(lz2_occ_pol(X, a, (lz2_term)hnd->a, cur.ctx),
                                               lz2_occ_pol(X, a, (lz2_term)hnd->b, cur.ctx)),
                                      lz2_occ_pol(X, a, (lz2_term)hnd->c, cur.ctx));
                        break;
                    }
                    case LZ2_T_APP:
                    case LZ2_T_CONST:
                    case LZ2_T_SORT:
                    case LZ2_T_VAR:
                    case LZ2_T_IND:
                    case LZ2_T_CONSTRUCT:
                    case LZ2_T_CASE:
                    case LZ2_T_FIX:
                        hp = LZ2_POL_ABSENT;
                        break;
                    case LZ2_TAG_COUNT:
                        hp = LZ2_POL_UNK;      /* tag 写坏 ⇒ 判不了 */
                        break;
                    }
                    acc = hp;
                    for (i = 0u; i < na; i += 1u) {
                        lz2_pol pd = lz2_occ_pol(X, a, args[i], cur.ctx);
                        acc = occ_join(acc, occ_with_param_rule(pd, 1));
                    }
                    if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                    pres[rp] = acc;
                    rp += 1u;
                }
                break;
            }

            case LZ2_T_IND: {
                /*  **SELF-POS**：handle 模式下命中目标 `Ind` ⇒ 直接 POS（叶子），
                 *  不遍历三张表。
                 *
                 * 两个作用同时成立：
                 *   ① 能力：回填的自引用（`ctors` 里就是 `Ind(ind)`）被认出来
                 *      ⇒ `Nat := O | S Nat` 可判正性
                 *   ② 安全：不遍历 ⇒ 自环被切断，不靠 OC_CAP 兜底
                 *
                 *  必须在 `uint32_t fields[3]` 声明之前返回，否则会先计算表长。 */
                if (((X & LZ2_OCC_HANDLE) != 0u) && (t == LZ2_OCC_ID(X))) {
                    if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                    pres[rp] = LZ2_POL_POS;
                    rp += 1u;
                    break;
                }
                /* IND-EARLIER：在 X 之前分配的 `Ind` 不能引用 X ⇒ ABSENT，不下沉。
                 *
                 * 这个快捷键把"一个合法的嵌套归纳"从无界递归里救出来：否则
                 * `occ_pol(W, nat)` 会走进 nat 的构造子表、再回到 W。
                 *
                 * **前提**：表元不超过节点句柄。`lz2_ind` 对三张表都强制"严格先于
                 * 本节点"，该前提在直接构造路径上成立；但 `lz2_ind_set_tables` 对
                 * `ctors` 只校验句柄有效（`table_ok_any`），后填的表可以指向更晚分配
                 * 的节点 ⇒ 在那条路径上"t < X 就不能引用 X"并不精确，本快捷方式会
                 * 把可能引用 X 的节点当成 ABSENT。这是本判据的已知边界。 */
                if (((X & LZ2_OCC_HANDLE) != 0u) && (t < LZ2_OCC_ID(X))) {
                    if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                    pres[rp] = LZ2_POL_ABSENT;
                    rp += 1u;
                    break;
                }


                /*  被检查归纳自己的极性：`1 + Π_i p(field_i)`。
                 *
                 * 规则：出现在参数的**类型**里就是出现；参数位置是统一参数
                 * （`Tree` 在 `List (Tree)` 里仍严格正）。
                 *
                 * 这里不能落到 ABSENT（那等于接受）：若 `Ind` 的参数里含 X 而这里给
                 * ABSENT，正性检查就被绕过。三个字段的角色见 `ctxs[]` 的赋值。 */
                uint32_t fields[3];
                uint8_t  ctxs[3];
                uint32_t tot = 0u;
                uint32_t f;

                fields[0] = nd->a; ctxs[0] = OC_CTX_UNIFORM;  /* params  */
                fields[1] = nd->b; ctxs[1] = OC_CTX_ARG;      /* indices */
                fields[2] = nd->c; ctxs[2] = OC_CTX_UNIFORM;  /* ctors   */

                for (f = 0u; f < OC_IND_NFIELDS; f += 1u) {
                    lz2_table tb;
                    uint32_t len = 0u;
                    tb.mark = (size_t)a->ntbl;
                    tb.head = fields[f];
                    if (lz2_table_len_ex(a, tb, &len) != LZ_OK) {
                        if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                        pres[rp] = LZ2_POL_UNK;
                        rp += 1u;
                        break;
                    }
                    tot += len;
                }
                if (f < OC_IND_NFIELDS) break;   /* 已压 UNK，拘下一层 */

                if (tot == 0u) {
                    if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                    pres[rp] = occ_with_param_rule(LZ2_POL_ABSENT, 1);
                    rp += 1u;
                    break;
                }
                if (oc_push(st, (uint32_t)OC_CAP, &sp, OC_FOLD, OC_FOLD_IND,
                            cur.ctx, tot) != 0) {
                    return LZ2_POL_UNK;
                }
                for (f = 0u; f < OC_IND_NFIELDS; f += 1u) {
                    lz2_table tb;
                    uint32_t len = 0u;
                    uint32_t k;
                    tb.mark = (size_t)a->ntbl;
                    tb.head = fields[f];
                    if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ2_POL_UNK;
                    for (k = 0u; k < len; k += 1u) {
                        uint32_t v = 0u;
                        if (lz2_table_get(a, tb, k, &v) != LZ_OK) return LZ2_POL_UNK;
                        if (oc_push(st, (uint32_t)OC_CAP, &sp, OC_ENTER,
                                    OC_FOLD_PI, ctxs[f], v) != 0) {
                            return LZ2_POL_UNK;
                        }
                    }
                }
                continue;
            }

            case LZ2_T_CONSTRUCT: {
                /* `Construct` 作为类型表达式出现（构造子作为函数）：归纳本身 ⊕
                 * 实例表。`_idx` 是下标而不是项，不能当句柄遍历。 */
                lz2_pol acc = lz2_occ_pol(X, a, nd->a, cur.ctx);
                lz2_table tb;
                uint32_t len = 0u;
                uint32_t k;

                tb.mark = (size_t)a->ntbl;
                tb.head = nd->c;
                if (lz2_table_len_ex(a, tb, &len) != LZ_OK) {
                    acc = LZ2_POL_UNK;
                } else {
                    for (k = 0u; k < len; k += 1u) {
                        uint32_t v = 0u;
                        if (lz2_table_get(a, tb, k, &v) != LZ_OK) {
                            acc = LZ2_POL_UNK;
                            break;
                        }
                        acc = occ_join(acc, occ_with_param_rule(
                                       lz2_occ_pol(X, a, v, OC_CTX_ARG), 0));
                    }
                }
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = acc;
                rp += 1u;
                break;
            }

            case LZ2_T_CASE: {
                lz2_pol acc = occ_join(lz2_occ_pol(X, a, nd->a, cur.ctx),
                                       lz2_occ_pol(X, a, nd->b, cur.ctx));
                lz2_table tb;
                uint32_t len = 0u;
                uint32_t k;

                tb.mark = (size_t)a->ntbl;
                tb.head = nd->c;
                if (lz2_table_len_ex(a, tb, &len) != LZ_OK) {
                    acc = LZ2_POL_UNK;
                } else {
                    for (k = 0u; k < len; k += 1u) {
                        uint32_t v = 0u;
                        if (lz2_table_get(a, tb, k, &v) != LZ_OK) {
                            acc = LZ2_POL_UNK;
                            break;
                        }
                        acc = occ_join(acc, lz2_occ_pol(X, a, v, cur.ctx));
                    }
                }
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = acc;
                rp += 1u;
                break;
            }

            case LZ2_T_FIX: {
                /* `Fix(A,R,wf,P,F)` 里只有 `refs[4]`（F）表示计算；其余四个是索引
                 * （宿主类型、关系、关系良好的证明、目标家族），它们不决定"结果
                 * 是什么"。若把索引也当值位置，`A = 被递归的归纳` 会让每一个按结构
                 * 递归写的函数被拒（包括 Nat.rec）—— 那是完备性丢失，不是健全性。
                 *
                 * 本规则依赖字段顺序（`LZ2_FIX_*`）与表长 5：长度不对时给 UNK。
                 * 一个长度正确而顺序错乱的 `Fix` 会被判错，方向可能更窄。 */
                lz2_table tb;
                uint32_t len = 0u;
                lz2_pol r;

                tb.mark = (size_t)a->ntbl;
                tb.head = nd->a;
                if (lz2_table_len_ex(a, tb, &len) != LZ_OK
                    || len != (uint32_t)LZ2_FIX_NFIELDS) {
                    r = LZ2_POL_UNK;               /* 形状不对 ⇒ 判不了 */
                } else {
                    uint32_t v = 0u;
                    if (lz2_table_get(a, tb, (uint32_t)LZ2_FIX_F, &v) != LZ_OK) {
                        r = LZ2_POL_UNK;
                    } else {
                        r = lz2_occ_pol(X, a, v, cur.ctx);
                    }
                }
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = r;
                rp += 1u;
                break;
            }

            case LZ2_T_LETIN: {
                /* 类型标注与值都读；体在 λ 的 binder 之下 ⇒ 同 `Lam` 的处理
                 * （de Bruijn 下"绑定与否"由索引表达，`occurs_free` 不过滤 ——
                 *  见文件头的表示层说明）。 */
                lz2_pol r = occ_join(lz2_occ_pol(X, a, nd->a, cur.ctx),
                                     lz2_occ_pol(X, a, nd->b, cur.ctx));

                if (r != LZ2_POL_UNK) {
                    r = occ_join(r, lz2_occ_pol(X, a, nd->c, cur.ctx));
                }
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = r;
                rp += 1u;
                break;
            }

            case LZ2_TAG_COUNT:
                /* 11 个构造子全部枚举过 ⇒ 走到这里是 tag 被写坏。
                 * **UNK**（判不了），不是 ABSENT（那是"接受"）。 */
                if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                pres[rp] = LZ2_POL_UNK;
                rp += 1u;
                break;
            }
        }
    }

    if (rp != 1u) return LZ2_POL_UNK;    /* 结果栈不唯一 ⇒ 内部错，判不了 */
    return pres[0];
}


/* ------------------------------------------------------------------ */
/* lz2_check_positivity                                              */
/* ------------------------------------------------------------------ */

/* 结果合并：取最保守（UNK > NEGATIVE > NOT_POSITIVE > OK）。
 *
 *  不提前返回结论：判据若在遍历中途返回，后面构造子的诊断会被跳过，于是"实现
 *  正确"无从核对。这里每个参数都判，只在最后合并；代价是常数倍时间，收益是
 *  "结果与顺序无关"，可以写成性质断言。
 *
 *  错误路径仍然立即返回：错误不是结论。 */
static lz2_pos_result pos_of_pol(lz2_pol p);

/* **参数类型的极性映射**（不是 `pos_of_pol`）。
 *
 *   `pos_of_pol(POS)`   = OK             T 在值位置 ⇒ 严格正 ⇒ 接受
 *   `pos_param_ty(POS)` = NOT_POSITIVE   T 在参数的类型里 ⇒ 非严格正 ⇒ 拒绝
 *
 * ## 为什么需要这条降级
 *
 *  `mk : (T -> X)` 的参数类型是裸 `T`。SP-3 只在"Pi 的域里出现 T"时触发，而这里
 *  SP-3 判的是外层 Pi 的域（`T -> X` 本身），并不给 NEG。若不降级，`occ_pol` 对
 *  裸 `Var(SELF)` 给 POS，`pos_of_pol(POS)` 给 OK ⇒ 一个 Coq 拒绝的定义被接受。
 *
 * ## 它看不到什么（本设计的取舍）
 *
 *  `pos_param_ty` 只收到极性，收不到形状，因此无法区分
 *
 *    参数类型就是本归纳（`S : Nat -> Nat` 的 `Nat`） ⇒ 值位置 ⇒ OK
 *    参数类型是别的类型构造子的应用（`List T`）     ⇒ NONPOS ⇒ 拒绝
 *    参数类型里 T 在 Pi 的域（`(T -> T)`）          ⇒ NEG ⇒ 拒绝
 *
 *  第一行由 `lz2_check_positivity` 的**形状优先**规则单独给出（参数类型就是
 *  `ind` ⇒ OK），不经过本函数。裸 `Var(SELF)` 不满足"就是 ind 的句柄"，因此会被
 *  降到 NOT_POSITIVE —— 方向是拒绝，不是接受。
 *
 *  判据：`test_cic_positivity` 的 B-1 / F-1 必须为 NOT_POSITIVE，而 `Nat` 的回填
 *  路径必须为 OK。 */
static lz2_pos_result pos_param_ty(lz2_pol p)
{
    if (p == LZ2_POL_POS) return LZ2_POS_NOT_POSITIVE;
    return pos_of_pol(p);
}

static lz2_pos_result pos_join(lz2_pos_result a, lz2_pos_result b)
{
    if (a == LZ2_POS_UNKNOWN || b == LZ2_POS_UNKNOWN) return LZ2_POS_UNKNOWN;
    if (a == LZ2_POS_NEGATIVE || b == LZ2_POS_NEGATIVE) return LZ2_POS_NEGATIVE;
    if (a == LZ2_POS_NOT_POSITIVE || b == LZ2_POS_NOT_POSITIVE) {
        return LZ2_POS_NOT_POSITIVE;
    }
    return LZ2_POS_OK;
}

/* 一个参数类型 `t` 的极性 ⇒ 声明层面的结果。
 *
 *  用 `if` 而不是 `switch (lz2_pol)`：`lz2_occ_pol` 的值域是
 *   **4+1 个 int 常量**（`lz2_pol` 枚举之外的 `UNK` / `NONPOS`），
 *   写成 `switch` 会被 `-Wswitch` 判成"枚举外的 case"（实测报错）。
 *   ⇒ 这里**先判两个外来的值**，再对三个枚举值穷尽。
 *   这是一处**有意的**类型妥协：`lz2_pol` 不加值（不破坏 8 个调用点），
 *   而外来值只活在 `lz2_occ_pol` 的**内部** → 出口在这里收口。 */
static lz2_pos_result pos_of_pol(lz2_pol p)
{
    if (p == LZ2_POL_UNK) return LZ2_POS_UNKNOWN;
    if (p == LZ2_POL_NONPOS) {
        /* 正但非严格正（如 `List T` / `P T x` 的 T）
         * ⇒ Coq 的 "non strictly positive occurrence" ⇒ 拒绝。 */
        return LZ2_POS_NOT_POSITIVE;
    }
    switch (p) {
    case LZ2_POL_ABSENT:
    case LZ2_POL_POS:
        return LZ2_POS_OK;          /* 不出现 / 严格正 ⇒ 接受 */
    case LZ2_POL_NEG:
        return LZ2_POS_NEGATIVE;    /* 箭头左侧出现 T ⇒ 拒绝（G-1/G-2） */
    default:
        return LZ2_POS_UNKNOWN;     /* 越界值 ⇒ 判不了（P-59 ⇒ 拒绝） */
    }
}

    /*  **回填入口的适用范围**（本段替换了旧的"尚不可用"警告：那些阻塞点已解除）
     *
     *  `lz2_ind_set_tables` 现在对 `ctors` 只校验句柄有效，不再要求表元先于本节点
     *  ⇒ `S : Pi(Nat, Nat)` 的 Pi 节点（句柄大于 ind）可以进表，`Nat` 因此可以构造
     *  出来。`test_posjudge_formb` 的 ① 与 `test_nat_case` 都断言本入口给出
     *  `LZ2_POS_OK`。
     *
     *  本入口假定自引用在项里写成 `Ind(ind)` 的**句柄**并被 HANDLE 位标记出来；
     *  它不使用 `self` 变量：回填的 `Ind` 没有名字，也没有约定的自由变量。
     *
     *  两个边界：① 用常量别名写出的自引用看不见（见 CONST 分支）；② 后填表可以
     *  指向更晚的节点，因此 IND-EARLIER 的"更早的节点不能引用它"只在直接构造
     *  路径上精确。 */
lz2_pos_result lz2_check_positivity_backfilled(const lz2_arena *a, lz2_term ind) {
    /*  `X = HANDLE | ind` 交给旧入口。选这个值的原因：
     *
     *    `X != 0`、`X != SELF_ANON`、`X != ind` ⇒ 旧入口的三条守卫全部通过；
     *    HANDLE 位使 `Var` 的 id 永不与 X 相等（两个标识空间），
     *    而 `Ind` 的叶子规则用 `ID(X) = ind` 认出"正在声明的这个归纳"。
     *
     *  `ind >= 0x7FFFFFFF` 会与 `SELF_ANON` 撞车 ⇒ 显式拒绝（UNKNOWN）。
     *
     *  注意本入口**不能**替代旧入口：若某个声明的自引用写成 `Var(self)`，HANDLE
     *  模式下的 `Var` 一律不匹配 ⇒ 那种写法在这里不可见。 */
    if (a == NULL) return LZ2_POS_UNKNOWN;
    if ((uint32_t)ind >= 0x7FFFFFFFu) return LZ2_POS_UNKNOWN;
    /*  句柄必须真的指向一个归纳节点。
     *
     *  若不查：一个范围内但并非 `Ind` 的句柄会一路传到内部的出现性判定，
     *  而那里对无法解析的句柄返回"不出现"（`LZ2_POL_ABSENT`，一个**确定**的结论）。
     *  ⇒ 结果是 POS_OK —— 一个在无法判断的输入上给出的接受。
     *
     *  方向与全文政策相反：判不了应当落在拒绝侧（UNKNOWN），不是接受侧。 */
    {
        const struct lz2_tnode *n = lz2_get(a, ind);

        if (n == NULL || n->tag != (uint8_t)LZ2_T_IND) return LZ2_POS_UNKNOWN;
    }
    return lz2_check_positivity(a, ind, LZ2_OCC_HANDLE | (uint32_t)ind);
}

lz2_pos_result lz2_check_positivity(const lz2_arena *a, lz2_term ind,
                                    uint32_t self)
{
    lz2_table ctors;
    uint32_t n_ctors = 0u;
    uint32_t i;
    lz2_pos_result total = LZ2_POS_OK;

    if (a == NULL) return LZ2_POS_UNKNOWN;
    if (lz2_get(a, ind) == NULL) return LZ2_POS_UNKNOWN;   /* 坏句柄 */

    /* 没有约定标识 ⇒ "T 出现"无法被认出来 ⇒ 那是更宽的方向（漏报负位置）
     * ⇒ 给 UNKNOWN（= 拒绝）。不能"当作没有 T" —— 那正是把"判不了"当成
     * "不存在"。 */
    if (self == LZ2_POS_SELF_ANON) return LZ2_POS_UNKNOWN;
    /*  `self` 是未校验的自由参数，三条守卫必须先挡住两类混淆：
     *
     *   `self == ind`：把 `Ind` 节点的**句柄**当成变量 id。这会让叶子规则
     *     `t == ID(X)`（此时等于 ind）与"节点自身"重合，两个标识空间被压成一个；
     *     后果是变量的编号恰好等于句柄时被当成 T，或者真正的 T 认不出来。
     *
     *   `self == 0`：0 是空句柄（`LZ2_TERM_NONE`），不是标识；接受它会让 `Var(0)`
     *     （第一个绑定变量）被当成归纳类型。
     *
     *  更根本的修法是让入口从 `ind` 自己派生 X（`Ind` ⇒ 句柄，`Const` ⇒ 编号），
     *  那要改 API；在语义完整之前，本节只做入口校验：零 API 变更，堵住混淆。 */
    if (self == 0u) return LZ2_POS_UNKNOWN;
    if (self == (uint32_t)ind) return LZ2_POS_UNKNOWN;

    /* ① 形状：必须是 `Ind`，且通过 `lz2_ind_wellformed`（ctors 非空、params 与
     *    indices 先于本节点）。零构造子在上游的 `lz2_ind` 已被拦掉，这里再判一次：
     *    输入可能来自对象层，那条路径不经过 `lz2_ind`。 */
    if (lz2_ind_wellformed(a, ind) != LZ_OK) return LZ2_POS_UNKNOWN;

    /* ② indexed（indices 非空）：索引位置走 `OC_CTX_ARG`。
     *
     *  相对"indexed 一律 UNKNOWN"这是**放宽**：索引不含 T 的声明现在可以通过，
     *  而在此之前全部被拒。方向由成对判据守住 —— 索引里出现 T 的形态仍然拒绝。
     *
     *  **诚实边界**：索引表里的每一项被当成独立的类型表达式判，而 arena 的 `Ind`
     *  没有索引的绑定或名字 ⇒ "索引依赖参数"不可见。对 `Vec A : Nat -> Type`
     *  （索引不含 T）正确；对"索引里出现 T"的形态保守地拒绝。 */
    {
        lz2_table tb;
        uint32_t n_idx = 0u;
        uint32_t k;

        if (lz2_try_ind_indices(a, ind, &tb) != LZ_OK) return LZ2_POS_UNKNOWN;
        if (lz2_table_len_ex(a, tb, &n_idx) != LZ_OK) return LZ2_POS_UNKNOWN;
        for (k = 0u; k < n_idx; k += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, tb, k, &v) != LZ_OK) return LZ2_POS_UNKNOWN;
            /* ②' **索引规则**：与参数不同 —— 角色是 ARG。 */
            total = pos_join(total, pos_param_ty(
                lz2_occ_pol(self, a, v, OC_CTX_ARG)));
        }
    }

    /* ③ 逐个构造子、逐个参数 */
    /* ③ params 也必须扫描。
     *
     *  若只扫 indices 与 ctors，`params = [T -> T]` 这个形态完全没有判据：
     *  `Ind(params=[Pi(T,T)], ctors=[Sort0])` 会被接受，而 T 出现在 Pi 的域里
     *  是负位置。
     *
     *  本块与 indices 块同形，但多一条形状优先规则：参数类型**就是** `ind`
     *  ⇒ 值位置 ⇒ OK。加这一扫描只会多拒绝，不会多接受。 */
    {
        lz2_table tb;
        uint32_t n_p = 0u;
        uint32_t k;

        if (lz2_try_ind_params(a, ind, &tb) != LZ_OK) return LZ2_POS_UNKNOWN;
        if (lz2_table_len_ex(a, tb, &n_p) != LZ_OK) return LZ2_POS_UNKNOWN;
        for (k = 0u; k < n_p; k += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, tb, k, &v) != LZ_OK) {
                return LZ2_POS_UNKNOWN;
            }
            total = pos_join(total,
                             ((lz2_term)v == ind)
                                 ? LZ2_POS_OK
                                 : pos_param_ty(lz2_occ_pol(self, a, v,
                                                            OC_CTX_UNIFORM)));
        }
    }

    if (lz2_try_ind_ctors(a, ind, &ctors) != LZ_OK) return LZ2_POS_UNKNOWN;
    if (lz2_table_len_ex(a, ctors, &n_ctors) != LZ_OK) return LZ2_POS_UNKNOWN;

    for (i = 0u; i < n_ctors; i += 1u) {
        uint32_t cterm = 0u;
        lz2_table params;
        uint32_t n_params = 0u;
        uint32_t k;

        if (lz2_table_get(a, ctors, i, &cterm) != LZ_OK) return LZ2_POS_UNKNOWN;
        if (lz2_get(a, cterm) == NULL) return LZ2_POS_UNKNOWN;

        /* 构造子表元有两种形态，都必须判：
         *
         *   形态 A：表元本身就是参数类型（零元构造子落在这里）
         *   形态 B：表元是 Lam/Pi 绑定链，参数类型在它的域里
         *
         *  `lz2_ind` 不检查表元的形状 ⇒ 两种形态都能进 arena。只认一种的写法会
         *  静默放过另一种，而那正是绕过通道。 */
        if (lz2_is_binding(a, cterm)) {
            /* 形态 B：先收集所有 lambda/pi 链上的域，再判。
             * 用一张**栈上的**小表（`Lam` 链长度 <= 项深）。 */
            lz2_term doms[OC_ARG_CAP];
            uint32_t nd = 0u;
            lz2_term cur = cterm;

            while (lz2_is_binding(a, cur)) {
                lz2_term dom = LZ2_TERM_NONE;
                if (nd >= (uint32_t)OC_ARG_CAP) return LZ2_POS_UNKNOWN;
                if (lz2_try_binding_dom(a, cur, &dom) != LZ_OK) return LZ2_POS_UNKNOWN;
                doms[nd] = dom;
                nd += 1u;
                if (lz2_try_binding_bod(a, cur, &cur) != LZ_OK) return LZ2_POS_UNKNOWN;
            }
            /*  **参数的类型里出现 T ⇒ 非严格正**（B-1 的修法，见 pos_param_ty）。
             *   原写 `pos_of_pol(...)` ⇒ `occ_pol(Var7)` 在 X=7 时给 POS
             *   ⇒ `pos_of_pol(POS)` = OK ⇒ **`mk : (T -> X)` 被判严格正**
             *   ⇒ 允许 `Type : Type`。 */
            for (k = 0u; k < nd; k += 1u) {
                /* SHAPE-137: 形态优先于极性。
                 * 参数类型**就是** `ind` ⇒ 值位置 ⇒ POS_OK
                 *（`Nat` 的 `S : Nat -> Nat`、`mk : T -> ...`。
                 * `pos_param_ty` 只收极性 ⇒ 做不了这个区分
                 * —— 见本文件 L2109-2119 的自述。） */
                total = pos_join(total,
                                 (doms[k] == ind)
                                     ? LZ2_POS_OK
                                     : pos_param_ty(lz2_occ_pol(self, a, doms[k],
                                                                OC_CTX_UNIFORM)));
            }
            /* 绑定链走完剩下的 `cur` 是返回类型。它不是参数，不参与"参数是否
             * 严格正"，但它的极性仍要被看过：把 `ind` 放在返回类型的负位置同样是
             * 非严格正，漏掉这一步会静默通过。 */
            if (!lz2_is_binding(a, cterm)) {
                /* 形态 A：没有 binder 链，整项就是参数类型（下面处理） */
            }
            total = pos_join(total, pos_of_pol(lz2_occ_pol(self, a, cur,
                                                           OC_CTX_UNIFORM)));
            continue;
        }

        /* 形态 A：表元本身就是参数类型 ⇒ 直接判。零元构造子（表元 == ind）由
         * 形状优先规则接受。 */
        params.mark = (size_t)-1;
        params.head = 0u;
        (void)params;
        params.mark = (size_t)a->ntbl;
        params.head = cterm;
        n_params = 1u;
        for (k = 0u; k < n_params; k += 1u) {
            /* 同形态 B：参数的类型含 T ⇒ 非严格正。 */
            /* SHAPE-137: 同上。形态 B 的**零元**构造子
             * （`ctors[i] == Ind`，如 `O : Nat`、`tt : Bool`）落在本分支
             * （它不是 binding）⇒ 必须先按形态判。 */
            total = pos_join(total,
                             (cterm == ind)
                                 ? LZ2_POS_OK
                                 : pos_param_ty(lz2_occ_pol(self, a, cterm,
                                                            OC_CTX_UNIFORM)));
        }
    }

    return total;
}

lz2_err lz2_pos_to_err(lz2_pos_result r)
{
    /* **唯一的转换点**：OK ⇒ OK，其余三态一律 BAD_REF。
     *  P-59 的执行形式：**只有** `LZ2_POS_OK` 能走到 `LZ_OK`。
     *   写成"if (r == NEGATIVE) bad"会让 UNKNOWN 静默通过。 */
    return (r == LZ2_POS_OK) ? LZ_OK : LZ_E_BAD_REF;
}

const char *lz2_pos_result_name(lz2_pos_result r)
{
    switch (r) {
    case LZ2_POS_OK:          return "strictly-positive";
    case LZ2_POS_NEGATIVE:    return "negative-occurrence";
    case LZ2_POS_NOT_POSITIVE:return "not-strictly-positive";
    case LZ2_POS_UNKNOWN:     return "unknown(reject)";
    default:                  return "invalid(reject)";
    }
}

/* ------------------------------------------------------------------ */
/* spine / spineFold  （名字无关的纯语法操作）                        */
/* ------------------------------------------------------------------ */

/* Lean（Subst.lean）：
 *
 *   def spine : Term → Term × List Term
 *     | .app f a => let p := spine f in (p.1, p.2 ++ [a])
 *     | t        => (t, )
 *
 *   def spineFold (h : Term) (args : List Term) : Term :=
 *     args.foldl (fun t a => .app t a) h
 *
 * **为什么这两个函数不需要名字表示**：
 *   它们只看 `app` 链的**形状**，完全不碰变量。
 *   ⇒ 名字版与 de Bruijn 版是**同一个函数**。
 *   ⇒ T-S-9 / T-S-9b 可以直接对拍，**不需要转译层**。
 */

/* spine 的三个函数：
 *
 *   lz2_spine_head(a, t)                 `f a1 … an` 的头部 f
 *   lz2_spine_nargs(a, t, &ovf)          参数个数；计数溢出时 *ovf = 1 并返回 0
 *   lz2_spine_fold(a, h, args, n, &out)  把参数表折回二元 app
 *
 * 它们只看 app 链的形状，完全不碰变量 ⇒ 名字版与 de Bruijn 版是同一个函数，
 * 可以直接对拍，不需要转译层。
 *
 * 容量由调用者负责：计数函数不设上限，只报告 32 位回绕；`lz2_get_app_args`
 * 则在容量不足时返回 `LZ2_APP_ARGS_OVERFLOW`。 */
uint32_t lz2_spine_head(const lz2_arena *a, lz2_term t)
{
    for (;;) {
        /* **X-19 第二步**：守卫与取值合并（原来是 `if (!is_app) return;
         * t = app_fn(...)` 两步）。 */
        lz2_term fn = LZ2_TERM_NONE;
        if (lz2_try_app_fn(a, t, &fn) != LZ_OK) return t;
        t = fn;
    }
}

/* 参数表候选数（不计入溢出）。 */
uint32_t lz2_spine_nargs(const lz2_arena *a, lz2_term t, uint32_t *overflow)
{
    uint32_t n = 0;
    *overflow = 0;
    for (;;) {
        /* **X-19 第二步**：守卫与取值合并。 */
        lz2_term fn = LZ2_TERM_NONE;
        if (lz2_try_app_fn(a, t, &fn) != LZ_OK) return n;
        t = fn;
        n += 1;
        if (n == 0xFFFFFFFFu) { *overflow = 1; return 0; }
    }
}

/* 把 spine 折回二元 app（＝ Lean 的 spineFold）。
 *
 * 用法：`lz2_spine_fold(a, head, args, n, &out)`
 * ⇒ out 应当等于原项（T-S-9）。 */
lz2_err lz2_spine_fold(lz2_arena *a, lz2_term head,
                       const lz2_term *args, uint32_t n, lz2_term *out)
{
    lz2_term t = head;
    uint32_t i;
    for (i = 0; i < n; i += 1) {
        lz2_term r = 0;
        lz2_err e = lz2_app(a, t, args[i], &r);
        if (e != LZ_OK) return e;
        t = r;
    }
    *out = t;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* etaContract  （Lean: Reduce.lean 的 etaContract）                                */
/* ------------------------------------------------------------------ */

/* **逐构造子对照**（Lean: Reduce.lean 的 etaContract）：
 *
 *   def etaContract : Term → Option Term
 *     | .lam x _ (.app f (.var y)) => if y = x && !f.occursFree x then some f else none
 *     | _ => none
 *
 * 只有一个形态能命中：`lam(x, _, app(f, var(y)))`，且 y = x、x ∉ FV(f)。域类型
 * 不参与判定。
 *
 * 表示层差异：Lean 的 `y = x` 是名字相等，而 C 侧的变量是 de Bruijn 索引 ⇒ 本实现
 * 把 `var(0)` 视为"指向本层绑定"。
 *
 * 逐构造子：
 *   sort / var / const / pi / app  ⇒ 不可收缩
 *   lam x A b：b 不是 app ⇒ 不可收缩；b = app g c 且 c 不是 var(0) ⇒ 不可收缩；
 *             g 里出现 var(0) ⇒ 不可收缩；否则收缩为 g（降一层）。 */
int lz2_eta_contract(lz2_arena *a, lz2_term t, lz2_term *out,
                     lz2_term *argbuf, uint32_t argc)
{
    lz2_term bod, fn, arg;

    /* **X-19 第二步**：这一段的守卫与取值原本交替出现
     *   （`if is_lam` → `bod = binding_bod` → `if is_app(bod)` → `fn/arg = app_*`）。
     * 改成一串 try ⇒ 每一步的"守卫 + 取值"是**同一个动作**，中间插不进别的代码。 */
    {
        uint32_t y_name = 0u;
        if (lz2_try_binding_bod(a, t, &bod) != LZ_OK) return 0;   /* Lean: 非 lam → none */
        if (lz2_try_app_fn(a, bod, &fn) != LZ_OK) return 0;       /* 体不是 app → none */
        if (lz2_try_app_arg(a, bod, &arg) != LZ_OK) return 0;
        /* 参数必须是**指向本层绑定**的 var：`lz2_try_bvar_idx` 一次判完
         * "是不是 var" + "索引是几"（原来分两步：is_var 然后 get()->a）。 */
        if (lz2_try_bvar_idx(a, arg, &y_name) != LZ_OK) return 0;
        if (y_name != 0u) return 0;      /* 对应 Lean 的 y = x（最内层绑定） */
    }

    /* Lean: `!f.occursFree x`。C 侧 x 是 var(0)：f 里出现"指向本层绑定"的变量时
     * 不能收缩，否则会把一个自由变量带出 binder。
     *
     * UNKNOWN（判不了）也算"出现" ⇒ 放弃收缩。方向是不收缩，可逆。 */
    if (occurs_free(0u, a, fn) != LZ2_OCCURS_ABSENT) return 0;  /* x ∈ FV(f) → none */

    /*  **必须 `lower(fn, 1)`**。
     *
     * de Bruijn 下，λ 体是**逐字存储**的，其自由 Var 的编号是"进入 binder 之后"
     * 的语境。去掉 binder 就少一层 ⇒ 结果必须整体降 1。
     *
     * 旧版 `*out = fn` 把体留在**内层视角**：实测 `conv(λx:a x, Var 1) => YES`
     * （把一个函数判成一个变量）、`conv(λx:a x, Var 0) => NO`（它本该相等）。
     * 仓库别处已遵守这条：`infer.c` 的 `lower(cod_ty, 1)`。 */
    {
        lz2_term lowered = LZ2_TERM_NONE;
        lz2_err le = lz2_lower(a, fn, 1u, &lowered);

        if (le != LZ_OK) return 0;      /* 降层失败⇒放弃收缩（宁可不收缩） */
        *out = lowered;
    }
    (void)argbuf; (void)argc;
    return 1;
}

/* ------------------------------------------------------------------ */
/* 三个“错版”实现（W-7 / W-1 / W-11）                               */
/* ------------------------------------------------------------------ */
/* **它们不在产品路径上。**
 *
 * 存在的唯一理由：差分判据要证明"错误版与正确版不同"。若删掉它们，对拍只能
 * SKIP。它们是反例存储，不是可选功能。
 *
 * 隔离手段是行为约定（没有 src 调用者），不是预处理开关：本文件当前没有用
 * `#ifdef` 包住它们，因此它们会编进所有构建。
 *
 * W-7 的错版：`isPropWrong` 只看 T 是不是 `sort 0`，把"T 是 Prop"当成了"T 的
 * 类型是 Prop"。 */
int lz2_is_prop_wrong(const lz2_arena *a, lz2_term T)
{
    /* **X-19 第二步**：守卫与取值合并。 */
    lz2_level lv = 0u;
    if (lz2_try_sort_level(a, T, &lv) != LZ_OK) return 0;
    return lv == 0u;
}

/* **W-1 的错版**：`piLevelWrong` —— 把 B 的**层级**当参数。
 *
 * Lean: `def piLevelWrong (domTyLvl bodLvl : Level) : Level :=
 *          if toNat bodLvl = 0 then .zero else .max (domLvl domTyLvl) bodLvl`
 *
 * ⚠ **它并不"错"：它与正确的 `lz2_level_of_pi` 完全相同。**
 *
 * 这里的注释曾写"与正确版的差别：正确版用 `predOf codTyLvl`，错版用 `bodLvl`
 * 本身"。实测否证了那句话：把两个函数在 96×96 = 9216 个 (dom, cod) 格上逐格比较，
 * **差异为 0**。
 *
 * 结构上也说得通：两者都在 `bod == 0` 时早退，否则取 `max(dom_lvl(dom), bod)`。
 * 没有任何一版用 `predOf`，所以那句"差别"描述的是一份不存在的实现。
 *
 * ⇒ 本函数**不能**充当"错误版与正确版不同"这条判据的反例 ——
 *    它示范不了任何东西。它零调用，且即便被调用也只会给出与正确版相同的答案。
 *    处置（删除 / 重新设计一个真正的错版）未定，见 `posjudge.h` 的说明。 */
lz2_level lz2_pi_level_buggy(lz2_level dom_ty_lvl, lz2_level bod_lvl)
{
    lz2_level d;
    if (bod_lvl == 0u) return 0u;
    d = lz2_dom_lvl(dom_ty_lvl);
    return (d > bod_lvl) ? d : bod_lvl;
}

/* **W-11 的错版**：`inferNoCtx` —— 不带上下文。
 *
 * Lean: `def inferNoCtx : Term → Option Term`
 *         | .sort l => some (.sort (.succ l))
 *         | .var _  => none      ← 无法查，只能放弃
 *         | _       => none
 * ⇒ 对拍要证明：`inferNoCtx(var x) = none`，而带 ctx 的版本能查到。
 */
int lz2_infer_no_ctx(lz2_arena *a, lz2_term t, lz2_term *out)
{
    /* **X-19 第二步**：守卫与取值合并。 */
    lz2_level lv = 0u;
    if (lz2_try_sort_level(a, t, &lv) == LZ_OK) {
        /* **LVL-OVF**：走唯一的 `+1`。到顶时无法构造 `Sort (lv+1)`
         * ⇒ 保守地返回 0（"推不出"），不回绕成 `Sort 0`。 */
        int ok = 1;
        lz2_lvl s = lz2_level_succ(lv, &ok);
        if (!ok) return 0;
        return lz2_sort(a, s, out) == LZ_OK;
    }
    return 0;   /* var / const / pi / lam / app → none */
}


/* ==================================================================== */
/*  `Const(cid)` 自引用的局部目判据            */
/* ==================================================================== */
/*
 * `lz2_occ_pol` 对 `Const` 恒返 `ABSENT`；它自己的 `case LZ2_T_CONST` 注释已写明：
 * 要支持常量自引用，必须给它加**模式参数**（8+ 调用点，含递归）。
 * 在那个多点重构完成之前，本函数提供一个**完整但窄**的能力：
 *
 *   表元 = `Sort k`                  ⇒ OK（不含 T）
 *   表元 **就是** `Const(cid)`        ⇒ OK（"构造子接受一个本归纳的参数" ⇒ 严格正）
 *   表元 **就是** 本归纳句柄            ⇒ OK（零参构造子）
 *   其余任何形状                    ⇒ UNKNOWN（拒绝）—— 保守方向
 *
 * → `Nat := [Sort0, Const(cid)]` 成立；`T -> Sort0` 之类**不**会通过（不是上述形态）。
 *  能力边界：**不**处理嵌套正性（`List T`）、**不**处理参数化归纳；它们都落到
 * "拒绝"——**只会多拒绝，不会多接受**。完整版仍需 `x_is_const` 重构（工单 #8）。
 */
lz2_pos_result lz2_check_positivity_c(const lz2_arena *a, lz2_term ind, uint32_t cid)
{
    lz2_table ctors;
    uint32_t n = 0u;
    uint32_t i;

    if (a == NULL) return LZ2_POS_UNKNOWN;
    if (!lz2_is_ind(a, ind)) return LZ2_POS_UNKNOWN;
    /*  params / indices 也必须查。
     *
     *  旧版只遍历 `ctors`：`Ind(params=[Const(cid)], ctors=[Sort0])` 因此被判 OK，
     *  而参数类型里的 T 被静默接受 —— 那正是嵌套正性要拒的形态。
     *
     *  params / indices 与 ctors 的规则不同：这两张表只允许 `Sort k`；
     *  `Const(cid)` 与本归纳句柄在这里一律 UNKNOWN（拒绝）。因此本函数在
     *  params/indices 上比 ctors 上更窄，"只会多拒绝"这句话因此成立。 */
    {
        lz2_table extra;
        uint32_t m = 0u;


        /* params */
        if (lz2_try_ind_params(a, ind, &extra) != LZ_OK) return LZ2_POS_UNKNOWN;
        if (lz2_table_len_ex(a, extra, &m) != LZ_OK) return LZ2_POS_UNKNOWN;
        for (i = 0u; i < m; i += 1u) {
            uint32_t v = 0u;
            const struct lz2_tnode *e;

            if (lz2_table_get(a, extra, i, &v) != LZ_OK) return LZ2_POS_UNKNOWN;
            if (v == (uint32_t)ind) return LZ2_POS_UNKNOWN;   /* 参数类型是本归纳 ⇒ 拒绝 */
            e = lz2_get(a, (lz2_term)v);
            if (e == NULL) return LZ2_POS_UNKNOWN;
            if (e->tag == (uint8_t)LZ2_T_SORT) continue;
            if (e->tag == (uint8_t)LZ2_T_CONST && (uint32_t)e->a == cid) return LZ2_POS_UNKNOWN;
            return LZ2_POS_UNKNOWN;
        }
        /* indices */
        if (lz2_try_ind_indices(a, ind, &extra) != LZ_OK) return LZ2_POS_UNKNOWN;
        if (lz2_table_len_ex(a, extra, &m) != LZ_OK) return LZ2_POS_UNKNOWN;
        for (i = 0u; i < m; i += 1u) {
            uint32_t v = 0u;
            const struct lz2_tnode *e;

            if (lz2_table_get(a, extra, i, &v) != LZ_OK) return LZ2_POS_UNKNOWN;
            if (v == (uint32_t)ind) return LZ2_POS_UNKNOWN;
            e = lz2_get(a, (lz2_term)v);
            if (e == NULL) return LZ2_POS_UNKNOWN;
            if (e->tag == (uint8_t)LZ2_T_SORT) continue;
            if (e->tag == (uint8_t)LZ2_T_CONST && (uint32_t)e->a == cid) return LZ2_POS_UNKNOWN;
            return LZ2_POS_UNKNOWN;
        }
    }

    if (lz2_try_ind_ctors(a, ind, &ctors) != LZ_OK) return LZ2_POS_UNKNOWN;
    if (lz2_table_len_ex(a, ctors, &n) != LZ_OK) return LZ2_POS_UNKNOWN;
    if (n == 0u) return LZ2_POS_UNKNOWN;

    for (i = 0u; i < n; i += 1u) {
        uint32_t v = 0u;
        const struct lz2_tnode *e;

        if (lz2_table_get(a, ctors, i, &v) != LZ_OK) return LZ2_POS_UNKNOWN;
        if (v == (uint32_t)ind) continue;                                    /* 零参：直接返回本归纳 */
        e = lz2_get(a, (lz2_term)v);
        if (e == NULL) return LZ2_POS_UNKNOWN;
        if (e->tag == (uint8_t)LZ2_T_SORT) continue;                          /* 不含 T */
        if (e->tag == (uint8_t)LZ2_T_CONST && (uint32_t)e->a == cid) continue; /* 参数类型就是本归纳 */
        return LZ2_POS_UNKNOWN;
    }
    return LZ2_POS_OK;
}

/* 本文件在此结束。 */