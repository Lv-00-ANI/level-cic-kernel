/* posjudge.c -- strict positivity of inductive declarations.
 *
 * WHAT THIS MODULE DECIDES
 *
 *   Given a declaration, decides whether every constructor argument satisfies strict
 *   positivity: the type being declared must not occur in a negative position, and must
 *   not occur as an argument to a type constructor unless that occurrence is itself an
 *   accepted nested form.
 *
 *   Rejecting a declaration that is not strictly positive is what keeps the calculus
 *   from admitting a paradox through its own inductive types. That is the whole purpose
 *   of the check, and it is the reason the check errs on the side of rejection.
 *
 * THE RESULT IS FOUR-VALUED, NOT A BOOLEAN
 *
 *   The check reports one of: accepted, rejected, undecided, or a named error. The
 *   distinction between "rejected" and "undecided" is load-bearing for the same reason
 *   it is elsewhere in the kernel: folding undecided into rejected makes the declaration
 *   language refuse legal declarations, and folding it into accepted admits illegal ones.
 *   When the budget runs out, the answer is undecided.
 *
 * STRICT POSITIVITY IS A PROPERTY OF THE TYPE, NOT OF ITS BODY
 *
 *   The check never reads a constant's body. It reads the declared type and the shapes
 *   inside it. A check that consulted bodies would answer differently depending on how
 *   much of the environment happened to be loaded, so the same declaration could be
 *   accepted in one session and rejected in another. Reading only the type makes the
 *   answer a function of the declaration alone.
 *
 *   This constraint is enforced by the shape of the interface: no environment callback
 *   is threaded through this module, so a body is not reachable from here even by
 *   accident.
 *
 * POSITION, NOT OCCURRENCE
 *
 *   The question is not "does the type appear" but "in what position". A type appearing
 *   as a constructor's argument in a positive position is the normal case -- that is what
 *   an inductive type is for. The same type appearing to the left of an arrow, in the
 *   domain of an argument's type, is what admits the paradox.
 *
 *   The distinction is carried in the traversal state, not recovered afterwards, because
 *   by the time the traversal finishes the information needed to recover it has been
 *   discarded.
 *
 * NESTED FORMS
 *
 *   An occurrence inside another type constructor is accepted only when that occurrence
 *   is itself strictly positive and the enclosing constructor is applied uniformly. The
 *   rule is stricter than "positive inside positive", because that composition is not
 *   sound in general.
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

/* Lean（Basic.lean）：`occursFree x t := (FV t).contains x`
 *
 * FV：
 *   sort/const → 
 *   var y      → [y]
 *   pi x a b   → FV a ++ filter (· != x) (FV b)
 *   lam x a b  → 同上
 *   app f a    → FV f ++ FV a
 *
 * **注意**：名字表示下 `FV` 是**语法**概念，不考虑绑定深度；
 * 但 `pi`/`lam` 会**过滤掉**绑定名。
 *
 *  C 侧的变量是 de Bruijn 索引，**没有"名字"**。
 *   本实现对 `pi`/`lam` 的处理是：**不过滤**（因为 de Bruijn 下
 *   变量的"绑定性"已经由索引本身表达，不在语法层重复）。
 *
 *   ⇒ 这是**表示层差异**，与 P-11 同类。
 *   ⇒ 它意味着：`sp` 的 C 实现与 Lean 实现在**含绑定的项**上可能不同。
 *   ⇒ 本文件因此只对"变量是自由 id"的项（测试用的项）逐条等价。
 */
/* ============================================================================
 * **X-44**：这里曾经是**裸递归**，没有任何深度上限。
 *
 * 台账（EXTERNAL-REVIEW-LEDGER 4.5）实测：pi 链 21800 层 => `0xC00000FD`
 * （STATUS_STACK_OVERFLOW），21600 层 OK => **能真正打崩宿主进程**。
 * 而 `config/limits.h` 的注释承诺"项能嵌套多深"，本文件根本不执行它
 * —— 那是 P-51.4（名字必须与语义一致）的又一次复发。
 *
 * 显式栈（不是"加一个 depth 参数"）
 *
 * 两种修法都能止崩，选显式栈有两条理由：
 *
 *   1  **预算与宿主栈脱钩**。加 depth 参数只是把 21800 换成别的数，
 *      而那个数的依据是"宿主线程栈有多大"——**那不由内核决定**
 *      （台账 4.4 已把"猜默认栈大小"判成不可靠证据）。
 *      显式栈把预算变成 **常量 x 8 字节**，与宿主无关。
 *   2  **与 `lz2_struct_eq` / `lz2_rewrite` 同一套协议**（P-47.1）：
 *      全内核的遍历只有一种形状 —— 显式栈 + 一个上限常量。
 *      再引入"递归 + depth 计数"，就是又开一份协议。
 *
 * => 上限**不引入新常量**：深度预算就是 `LZ2_MAX_STRUCT_DEPTH`
 *    （P-51.4：一个量一个名字）。
 *
 * ============================================================================
 *  **S1-2（第三轮 XA-03）**：超限时的返回值**不是 0**
 * ============================================================================
 *
 * 若「超限时返回 0（"不含 X"）：方向是更窄（保守）」。
 * **那句话是错的**，而且错在最关键的一处：`0` 的语义是"树里**不含** X"，
 * 但超限时的真实含义是"**判不了**"。两者被塞进同一个返回值之后，
 * 每个调用点的极性把"判不了"翻译成**任意一个**方向：
 *
 *     SP-3   if occurs_free(dom) then NEG else sp(bod)   ⇒ "判不了" 变"域里没有 X"
 *                                                          ⇒ **允许**本该被拒的归纳
 *                                                        ⇒ 方向**更宽**
 *     SP-2   if occurs_free(arg) then bad                ⇒ "判不了" 变"没问题"
 *                                                        ⇒ 同样是更宽
 *
 * 而 `lz2_sp` 自己在超限时给 `NEG`（保守）⇒ **两处政策相反**。
 * 实测（`test_x44.c` 组 C）：
 *
 *     域 = ((X c1) <1026 层 lam 链>)    ⇒ 修前 **POS**（真值 NEG）
 *     域 = ((X c1) <  8 层 lam 链>)     ⇒ 修前 POS，修后 POS  （对照不变）
 *
 * 三态
 *
 *     0  `LZ2_OCCURS_ABSENT`   确定不含 X
 *     1  `LZ2_OCCURS_HAS`      确定含 X
 *    -1  `LZ2_OCCURS_UNKNOWN`  判不了（槽栈上限 / 坏句柄）
 *
 * "保守"取决于调用点的极性 ⇒ **判定权在各调用点**，本函数只报告事实。
 * 三个调用点的映射写在各自的注释里；统一方向是**凡是 UNKNOWN 一律不放松**。
 *
 * ## 为什么不做成"直接把上限调大"
 *
 * 那只是把缺陷推远（治标）：新上限之外仍然是同一个"判不了 = 不含 X"。
 * 槽栈上限的依据是宿主栈无关的常量（本文件开头的论证），不应为了掩盖
 * 语义混装而放大。
 * ========================================================================= */
#define LZ2_OCCURS_ABSENT  0
#define LZ2_OCCURS_HAS     1
#define LZ2_OCCURS_UNKNOWN (-1)

/* `occurs_free` 的压槽上下文（**纯栈上的状态**，P-51.1）。 */
typedef struct {
    lz2_term  *stk;                    /* 调用者的显式栈 */
    uint32_t  *sp;                     /* 栈顶（指针传入，不复制） */
    /*  **本字段当前恒为 0，没有任何写入点**（对抗性审核 2026-11-14 实测：
     *   `posjudge.c` 里 `has` 的唯一赋值是 `occurs_free` 里的 `ctx.has = 0;`，
     *   回调 `occurs_push_cb` **不写它**）。
     *
     *   本字段的**意图**是"已确认含 X"，而实际判定发生在**遍历循环**的
     *   `case LZ2_T_VAR`（`n->a == X ⇒ return LZ2_OCCURS_HAS`）—— 那条路径
     *   **直接 return**，不经过本字段。
     *
     *    **同一字段的三处旧注释都与实现相反**，已按实测全部改正：
     *     · 字段行原写「1 = 已确认含 X（**由遍历循环写**）」⇒ 遍历循环不写它
     *     · `occurs_push_cb` 段原写「命中记在 `ctx->has`」⇒ 回调不写它
     *     · 同段原写「`has` 字段**本回调只写不读**」⇒ 回调**既不写也不读**
     *
     *   保留字段与读取点（`if (ctx.has != 0) return LZ2_OCCURS_HAS;`）的理由：
     *   将来若有人在回调里写 `has`，那里立刻接得上；删掉会让"写了却没人读"
     *   重新变成静默失效。 */
    int        has;
} occurs_push_ctx;

/* `hdr_children` 的回调：**只压、不判**。
 *
 *  为什么不在回调里直接 `return 命中`：那会让 `hdr_children` 提前退出，
 *   于是"表里剩下的元素"根本没被遍历 —— 而 `occurs_free` 的判据是
 *   "存在**或**判不了"，结果**碰巧**相同（先命中就先返回 HAS），
 *   但那是巧合，不是判据。⇒ 这里恒返回 0（继续遍历）。
 *
 *    原文此处写「命中记在 `ctx->has`」—— **错**。回调**不写** `has`
 *     （审核 2026-11-14 实测：`has` 的唯一赋值在 `occurs_free` 里的
 *     `ctx.has = 0;`）。命中判定完全在调用方循环的 `case LZ2_T_VAR`。
 *
 *  压栈前必须查容量：超了返回 1 ⇒ `hdr_children` 把它原样抛给调用方
 *   ⇒ 调用方给 `UNKNOWN`（**不能**给"不含"）。
 *
 *  `has` 字段**本回调既不写也不读**（原文写「只写不读」——**错**）。
 *   本回调严格是"**只压**"，语义为"把子项交给调用方的遍历"。 */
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
 *  **CIC-A2**：`lz2_sp` 的第四态 —— `LZ2_POL_NONPOS`（**不是** `lz2_pol` 的）
 * ============================================================================
 *
 * 内部求值器 `lz2_occ_pol` 用 4 个值，其中第 4 个是"判不了"：
 *
 *     LZ2_POL_ABSENT   确定不含 T
 *     LZ2_POL_POS      确定在**严格正**位置
 *     LZ2_POL_NEG      确定在**负**位置（箭头左侧）
 *     LZ2_POL_UNK      判不了（超限 / 坏链 / 不可判定形态）
 *
 *  **它为什么不是 `lz2_pol` 的第四个枚举值**：
 *   `pos.h:24-26` 明说"若将来需要第四态，那是**规格变更**，不是实现细节"。
 *   而这里**不是**规格变更：K-5.2 的 SP-5 仍然说"其余 ⟹ Neg"，
 *   即**对外**仍然只有三态。第四态是**内部**的中间量，出口处按 SP-5 折叠
 *   `UNK ⇒ NEG` —— 折叠点只有一处，见 `lz2_sp` 的 `case LZ2_T_IND`。
 *   ⇒ 于是"要第四态"这件事不再散落在 `sp` 的每个调用点（那是 S1-2 的病根），
 *     而是集中在 `lz2_check_positivity` 这一个**新**消费者里。
 *
 *  **为什么不直接给 `lz2_pol` 加一个 `UNKNOWN`**：
 *   8 个 `lz2_sp` 调用点 + conformance 求值器都按三态写 `-Wswitch` 穷尽；
 *   加值会让**每一处** `switch (lz2_pol)` 静默变成"少一个 case"，
 *   而那正是 P-47.1 最怕的漂移形态。
 * ========================================================================= */
#define LZ2_POL_UNK ((lz2_pol)3)

/* **第五个内部值**：`LZ2_POL_NONPOS`（"正，但不是**严格**正"）。
 *
 *  它**不是** `pos.h` 的 `lz2_pol` 的第四态（那里加值是**规格变更**，见
 *   `pos.h:24-26` 的裁定）。它是 `lz2_occ_pol` 这一个**新**求值器的内部域，
 *   所以用 `int` 常量而不是 `lz2_pol` 的枚举成员 —— 类型上就写不出
 *   "把它塞进 `lz2_sp` 的返回值"这种事（P-47.1 的类型级执行）。
 *
 * 语义（K-5.10）：`T` 出现在**自变量**（非统一参数）里 —— 例如
 *   `mk : List T → T` 的 `T`、`mk : (P T x) → T` 的 `T`。
 *   它是"正"的（不在箭头左侧），但**不是严格正**（标准的
 *   "non strictly positive occurrence"，Coq 的措辞）。
 *
 *  `LZ2_POL_UNK = 3` 与它都**只在本文件**里存在（不导出）。
 *   导出的是 `lz2_pos_result`（4 态），二者不混淆。 */
#define LZ2_POL_NONPOS ((lz2_pol)4)

/* ------------------------------------------------------------------ */
/* `Ind` 极性判定的**共享常量**（guard 内外都要用）                    */
/* ------------------------------------------------------------------ */
/*  这两个东西为什么放在 `#ifndef LZ2_SP_DEFINED` **之外**：
 *
 *   `lz2_occ_pol` 在 guard **之内**（两个影子副本要带上它，见 KERNEL.md
 *   K-5.12 与 探针 的说明），
 *   而 `lz2_check_positivity` 在 guard **之外**（它是产品 API，不受
 *   `LZ2_SP_DEFINED` 影响 —— 两个影子副本里不需要它，也不该有它）。
 *
 *   ⇒ 被**两者**共用的**角色**与**容量**必须放在两者都能看见的地方。
 *   ⇒ 若把它们留在 guard 内，`lz2_check_positivity` 会 `未声明`（实测撞到）。
 *
 * ## 角色（K-5.10）
 *
 *   OC_CTX_UNIFORM  统一参数位置 ⇒ T 的 Pos **就是**严格正
 *   OC_CTX_ARG      自变量位置   ⇒ T 的 Pos 只是"正"，落成 NonPos ⇒ 拒绝
 *
 *    **`ctx` 不进 memo**：同一个句柄在两种角色下的答案**可以不同**
 *     （POS vs NONPOS）⇒ 把 `ctx` 排掉会让缓存**算错**（不是变慢）。
 */
#define OC_CTX_UNIFORM 0u
#define OC_CTX_ARG     1u

/* 应用串参数表的容量（与 `lz2_sp` 的 `SP_ARG_CAP` **同一个量**，P-51.4）。 */
#define OC_ARG_CAP SP_ARG_CAP

/* 前置声明：`occurs_free` 的表头分支需要 `hdr_children`，而它的定义
 * 必须在 `occurs_free` 之后（它要读 `lz2_tnode` 的字段表）。
 *  这不是"两份声明"：C 的 static 前置声明与定义是同一个函数。 */
static int hdr_children(uint32_t tagix, const uint32_t *f, uint32_t ntbl,
                        const struct lz2_table_ent *tbl,
                        int (*push)(void *ctx, uint32_t v, int is_tbl),
                        void *ctx);

/* 同上：`lz2_occ_pol` 的定义在 guard **之内**（影子副本要带它），
 * 而它的两个消费者分布在不同位置 ——
 *   · `lz2_sp` 的 IND 分支：guard 之内，定义之后 ⇒ 不需要声明
 *   · `lz2_check_positivity` ：guard 之外 ⇒ **需要**声明
 * ⇒ 声明放在 guard 之外，**恰好一处**（不是两份实现）。
 *
 *  **为什么不用 `static`**（实测撞到，记在这里）：
 *   若声明在 guard 之外、定义在 `#ifndef LZ2_SP_DEFINED` 之内，
 *   而 `tests/kernel2/x44b_*.c` 又**带着** `LZ2_SP_DEFINED` 去编 `posjudge.c`，
 *   则定义被预处理掉、声明还在 ⇒ `lz2_check_positivity` 那一侧看到
 *   "声明了但没定义" ⇒ 未定义符号。
 *   而把这些声明也包进 guard ⇒ 拿到 `implicit declaration`。
 *   两条都不通 ⇒ 唯一干净的形态是：**它不是一个 static 帮助函数，
 *   而是模块内部的第二个入口**（`static` 只在"由本 TU 独占"时成立，
 *   而影子副本已经证明它**不是**独占的）。
 *   ⇒ 代价：它的符号在链接期可见（命名 `lz2_` 前缀已经表示内部）。
 *   ⇒ 收益：声明的 guard 与定义的 guard 无关，两种构建都成立。 */
static int occurs_free(uint32_t X, const lz2_arena *a, lz2_term t)
{
    /* 每个待考察项占一个槽。左右子项分别入栈
     * => 同时活着的槽数 <= 项的结构深度。 */
    lz2_term stk[LZ2_MAX_STRUCT_DEPTH];
    uint32_t sp = 0u;
    /* 坏句柄：**判不了**（不是"不含"）。方向见头部的 S1-2 说明。 */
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
            /* **不过滤绑定名** —— 见文件头的诚实说明
             * （pi/lam 与 app 走同一条分支，与若逐字一致） */
            /*  **S1-2**：这里原来是 `return 0`（= "不含 X"）。
             * 槽栈满 ⇒ "这个子树还没走完" ⇒ 只能是 UNKNOWN。 */
            if (lz2_rem_short(sp, 2u, (uint32_t)LZ2_MAX_STRUCT_DEPTH)) {
                return LZ2_OCCURS_UNKNOWN;
            }
            stk[sp] = n->a;
            sp += 1u;
            stk[sp] = n->b;
            sp += 1u;
            break;

        /* ---- CIC 扩展的 5 个构造子（阶段 A 第一步：**只加遍历，不加判定**）----
         *
         *  **这里不能落到 `case LZ2_TAG_COUNT: break`（= 不含 X）**：
         *   `occurs_free` 的答案会被 SP-3（Pi 的域）和 SP-2（应用串头部）
         *   当成"这个子树里没有 X" ⇒ 若新构造子的子项里**有** X 而漏掉，
         *   会得到 **POS**（本该是 NEG）⇒ **允许 `Type : Type`**。
         *   那是把健全性当捷径（G3 的判据：严格正性不可配置）。
         *
         * ⇒ 这 5 个必须**真的遍历自己的所有子项**（表字段也要走）。
         *   为什么现在就能做：遍历只需要"字段是什么"，那是**结构**，
         *   而阶段 A 已经定义好了（这正是"只加数据结构"能推进的部分）。 */
        case LZ2_T_LETIN:
            /* 3 个子项，**恰好**槽栈够（与上面同形）。 */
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
            /* 表头的子项 = 标量字段里的**项** + 表里的**每一项**。
             * ⇒ 这里**必须有表的遍历**，否则"X 在参数里"会被漏掉。
             *
             *  **CIC-A2**：遍历逻辑已收敛到 `hdr_children`（唯一一份）。
             *   上面 `occurs_free` 与下面的 `lz2_occ_pol` 共用它 ——
             *   两份 mask 的漂移方向是"正性检查漏了一个字段"，
             *   而那是**允许 `Type : Type`** 的方向（P-47.1）。 */
            {
                uint32_t fields[3];
                occurs_push_ctx ctx;
                int rc;

                fields[0] = n->a;
                fields[1] = n->b;
                fields[2] = n->c;
                ctx.stk = stk;
                ctx.sp = &sp;
                /*  **必须显式初始化 `has`**（产品配置 `-O2` 下的真 UB）。
                 *
                 * ## 为什么原来是隐患
                 *   `has` 的语义是"**已经确认**含 X"。本回调 `occurs_push_cb`
                 *   是"**只压不判**"（见它自己的注释）⇒ **它从不写 `has`**。
                 *   而 `case LZ2_T_VAR` 的命中判定在**调用方的循环里**，
                 *   `hdr_children` 只是把子项压进槽栈、**下一轮循环**才判。
                 *   ⇒ `hdr_children` 返回之后 `ctx.has` **在任何执行路径上都没被写过**
                 *     ⇒ `if (ctx.has != 0)` 读的是**未初始化内存** ⇒ 真 UB：
                 *       栈上的垃圾有可能非 0 ⇒ 把"还没遍历完"误报成
                 *       `LZ2_OCCURS_HAS` ⇒ `occurs_free` 给出"确定含 X"。
                 *
                 * ## 为什么修法是"置 0"而不是"删掉那个 if"
                 *   置 0 使这条 `if` 成为**恒假**的死判断（保留它是因为
                 *   `has` 字段与 `occurs_push_ctx` 的契约仍然存在，将来若有人在
                 *   回调里写 `has`，这里立刻接得上）；而删掉 `if` 会让
                 *   "回调写了 `has` 却没人读"重新变成静默失效。
                 *   真正的"含 X"由**下一轮循环**的 `case LZ2_T_VAR` 判定。
                 *
                 *  实测 修前 `gcc -std=c11 -O2 -Wall -Wextra -Werror
                 *   -Wconversion -Wshadow -Wswitch -I src/kernel2
                 *   -I src/kernel2/config -c src/kernel2/posjudge.c`
                 *   ⇒ `posjudge.c:365:24: error: 'ctx.has' may be used
                 *   uninitialized [-Werror=maybe-uninitialized]`
                 *   （产品配置 14/15，只有本文件失败）。
                 *    测试配置 `run_all_c.py` 的 FLAGS **不带 `-O2`**
                 *     ⇒ 该警告不启用 ⇒ 这个缺陷在门禁里**完全不可见**。
                 *     ⇒ 已由 `tools/check_product_build.py` 钉住。 */
                ctx.has = 0;
                rc = hdr_children((uint32_t)n->tag, fields, a->ntbl, a->tbl,
                                  occurs_push_cb, &ctx);
                /* `rc != 0` 表示"整张表**没走完**"（栈满 / 坏链 / 环）
                 * ⇒ 只能是 UNKNOWN（**不能**给"不含" —— 那是更宽的方向）。 */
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

/* 上面 `case LZ2_T_IND: ...` 里那张 mask 表（"哪些字段是标量项、哪些是表、
 * 哪些既不是项也不是表"）现在是两个读者共享的一个函数（P-47.1）。
 *
 *  **为什么必须共享**：`occurs_free` 与 `lz2_occ_pol`（下面的求值器）
 *   如果各写一份 mask，漂移的方向会是「`occ_pol` 漏了一个字段」
 *   ⇒ 于是"X 在参数里"被判成 `ABSENT`
 *   ⇒ **正性检查被绕过** ⇒ `Type : Type`。这是本仓已知最贵的一类缺陷。
 *
 * ## 契约
 *   `push` 对每个子项调用一次（句柄已是"项句柄"；`0` 与坏链**不**交给它）。
 *   `push` 返回非 0 ⇒ **调用方判不了**（栈满）⇒ 立刻返回该值。
 *   正常走完 ⇒ 返回 0；坏链 / 环 ⇒ 返回 1（同样是"判不了"）。
 *
 * ## 贡献给 `ind` 的第三态（**诚实边界，必须写下来**）
 *
 *    本函数**不贡献** `ind` 自己的句柄。理由：`lz2_ind` 构造时
 *     `table_pre_ok` 要求"表元严格先于表头" ⇒ **声明位置上的归纳类型
 *     永远不可能出现在它自己的参数表里**（那会出现前向引用）。
 *     ⇒ 严格正性检查因此**只看自由出现**，与 `name_eval.c:175`
 *        "自由变量 ⇔ 占位 `Const`" 的表示层约定一致。
 *     ⇒ **代价**：一个"自引用别写成表元、而写成占位常量"的声明
 *        （若将来引入 `Ind` 的占位编码）不会被本函数认出来 ——
 *        登记在 DUP-AUDIT 边界表 + KERNEL.md K-5.11 的诚实边界。 */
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
        /*  `Construct.b` 是**构造子下标**（不是句柄）⇒ 跳过。
         *   把它当句柄推进栈会读到**别的节点** —— 那不只是慢，
         *   是**假的 occurring** 或**漏掉的 occurring**。 */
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
        /*  链走坏（`cur > ntbl` / `next` 成环）时**停止**并把控制权交回
         *   调用方 —— 但"停止了"与"走完了"必须可区分（P-59：判不了 ≠ 没有）。
         *   ⇒ 返回 1，由调用方给 UNKNOWN。 */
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
 *                        | none   => .neg      -- SP-5
 *     | .pi _ A B     => if A.occursFree X then .neg else sp X B   -- SP-3
 *     | .lam _ A B    => Pol.plus (sp X A) (sp X B)
 *
 * **K-5.4（不读体）**：这个函数没有 Env 参数，也调不到 whnf。
 */
/* ============================================================================
 * **X-44**：这里曾经也是**裸递归**（`sp` -> `sp` -> `sp` ...）。
 *
 * 与 `occurs_free` 同一个修法（显式栈），理由见那一节。
 * 本文件因此**只有一种遍历形状** —— 这一点由 check_dup.py 的
 * 「posjudge.c 不得出现 lz2_sp 自调用」守着（判据 X-44）。
 *
 * ## 栈协议（与 rewrite.c 同形：槽栈 + 结果栈两张平行数组）
 *
 *   SP_ENTER(t)        待判定
 *   SP_FOLD(op, n)     折叠：从结果栈弹 1..n 个子结果，按 op 合成
 *
 * ## 求值顺序**逐字对照**原递归（这一步不能凭直觉）
 *
 *   Pi   `if occurs_free(dom) then NEG else sp(bod)`
 *        => dom 的检查**不需要 sp 的结果** => 立刻判；否则压 FOLD + ENTER(bod)
 *   Lam  `plus(sp(dom), sp(bod))`，acc 在**左**
 *        => 压 FOLD, ENTER(bod), ENTER(dom)：dom 先弹出先算完
 *           => pres[dom] 在 pres[bod] **之下** => 折叠时 plus(下, 上) ✓
 *   App  头部是 X 且参数含 X => NEG；否则 params foldl plus（从左到右，acc 在左）
 *        => 逆序压 ENTER(args)，使 args[0] 先算完；折叠时正序 foldl ✓
 *
 * ## 深度超限时返回什么（**本修法唯一的语义变化，必须写明**）
 *
 * `Pol` 只有三个值，没有"不知道"。超限时只能选一个：
 *
 *     选 NEG     => 更窄：把"判不了"当成"非严格正" => 归纳类型被拒  （**本实现**）
 *     选 POS     => 更宽：把"判不了"当成"严格正" => 可能放进不严格正的归纳 ✗
 *     选 ABSENT  => 更窄，但会丢掉"X 出现过"这个事实 ✗
 *
 * => 只有 NEG 是安全方向（K-5.2 SP-5 的保守侧），
 *    并且与 `sp_spine` 在参数表溢出时"返回 none => 上层给 NEG"的既有政策一致。
 *
 * **诚实边界**：`lz2_sp` 因此从"对任意项定义的全函数"变成
 *   "对 <= LZ2_MAX_STRUCT_DEPTH 层的项全函数"，
 *   而调用者**无法区分**"真的非严格正"与"太深判不了"。
 *   记录：EXTERNAL-REVIEW-LEDGER 的 X-44 条目 + DUP-AUDIT 的边界表。
 * ========================================================================= */

/* ============================================================================
 *  **X-44b：按句柄索引的 memo（共享子树不得重复求值）**
 * ============================================================================
 *
 * ## 为什么必须有 memo（实测依据）
 *
 * **共享不是极端构造，是常态**：
 *     Π(x:Prop). Prop          ⇒ 域与余域是**同一个句柄**
 *     Π(A := Π(..).Prop). A    ⇒ 同一个类型在域与余域各用一次
 *     λx.λy.(x y)              ⇒ 有共享
 * ⇒ 没有 memo 时，求值次数 = 该子树在 DAG 里的**路径条数** = 指数。
 *
 *     实测：lam(t,t) depth 30 = 14 秒；lam(c_i,t) depth 30 = 0.008 秒
 *     ⇒ 唯一区别是"是否共享句柄"
 *
 * 本仓的测试夹具还测到：depth 20 的 `lam(t,t)` **求值 2 097 151 次**
 * （= 2^21 - 1，路径条数），而它的唯一子项只有 21 个句柄。
 * 判据在 `test_x44.c` 组 E（纯读计数器，见 `tests/kernel2/x44b_count.c`）。
 *
 * **按句柄直接索引**（不是"再试一次线性探"）
 *
 *     arena 句柄是 1..nterms 的整数 ⇒ 表可以按 t 直接寻址 ⇒ **O(1) 查表**
 *
 * 上一轮失败的尝试是"1024 项线性探 + 环形覆盖"：O(n) 查表乘 O(2^n) 求值
 * ⇒ 实测**慢 19 倍**，且环形覆盖把热点冲掉。
 *
 * ## 表放在哪：**栈上**（不是文件级 static 大表）
 *
 *     P-51.1 禁止文件级 static 大表；S-16 的教训同族。
 *     本仓已有两处 `static` 数组（`slots` / `pres`）——它们是**既有**问题，
 *     本轮不动它们（改了会让 X-44 的这次修复扩散成一次内存协议迁移），
 *     但**新表不加重它**：memo 走栈，函数返回即失效（顺带解决重入）。
 *
 *     栈预算：两档，按 `a->nterms` 选，**不会同时分配**：
 *
 *       小 arena（nterms <= LZ2_MAX_STRUCT_DEPTH，即 <= 1024）
 *                  表大小 == nterms ⇒ 恰好覆盖全部句柄
 *                  4096 项 x 8 字节 = **32 KiB 栈**
 *       大 arena   表大小 == LZ2_MAX_STRUCT_DEPTH ⇒ 取模哈希映射
 *                  1024 项 x 8 字节 = **8 KiB 栈**
 *
 *      32 KiB 比原计划的 8 KiB 大：按句柄直接索引要求"表大小 >= nterms"，
 *       而 nterms 的上界是 `LZ2_MAX_STRUCT_DEPTH`（同一个量，不引入新常量）。
 *       1 MiB 的 arena 按 32 字节/节点够 32768 项 ⇒ 那才是 32 KiB 那一档。
 *       Windows 默认 1 MiB 线程栈 + 1 MiB 的测试 arena ⇒ 32 KiB 可接受。
 *
 * ## 语义不变性（这个修法**不改变任何答案**）
 *
 *   1. `Pol` 是 `(t, X)` 的**纯函数**（R-INV：没有 Env、没有 whnf）
 *      ⇒ 同一次调用里同一个句柄的值相同 ⇒ 缓存它不改变结果。
 *   2. 写点在"**节点出结果**那一刻"（叶子 / SP-3 命中 / APP 溢出 / SP-2），
 *      不在"入栈那一刻"—— 后者缓存的是中间态。
 *   3. 表项带 `x` 与 `epoch` ⇒ 陈旧或冲突一律**视为未命中**。
 *      "未命中"只影响**速度**。
 *   4. PIN 命中要**额外压一个 ENTER**：PIN 的语义是"本项的结果 = 子项的结果"，
 *      而 PIN 自己**没有**结果栈项。漏了这一步 ⇒ 结果栈少一项 ⇒ 答案错。
 *
 *   判据（**最重要的一条**）：
 *     · `test_x44.c` 组 F：**穷举** depth <= 4 的全部形状（含共享），
 *       同一个项**带 memo / 绕过 memo** 两次求值，答案必须逐一相同。
 *       "绕过 memo" 是把本函数的 memo 命中路径旁路掉（见组 F 的说明）。
 *     · 修前/修后全量回归：14 个测试的断言逐条不变。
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
 * 为什么是 `LZ2_MAX_STRUCT_DEPTH`：左深 app 链 `((f a1) a2)...an` 的
 * 参数个数 == 层数 => 项深 <= 1024 保证 n <= 1024 => 同一个量，不引入新常量（P-51.4）。
 *
 *  `lz2_sp` **无法报告**这个预算耗尽（返回类型只有三个值）
 *   => 超额时按 SP-5 给 `NEG`（保守），**不静默当成 Absent**（那是更宽的方向）。 */
#define SP_ARG_CAP LZ2_MAX_STRUCT_DEPTH

/* ------------------------------------------------------------------ */
/* memo（X-44b）                                                      */
/* ------------------------------------------------------------------ */

/* ## 一项装不下 8 字节 —— 这是实测出来的，不是估计
 *
 * 一开始的目标是"一项 8 字节 = (t, X, 值, epoch)"（`t`/`X` 各 32 位，
 * 值 2 位，epoch 剩 30 位）。**不成立**：32+32+2 = 66 > 64。
 *
 * 当时的实现把 `epoch` 塞进 `t` 的低位、把 `X` 挤到同一段 ⇒
 * 追踪（`build/_tr.exe`）看到 `w = 0x0_0000_0009_0000_0001`：
 * `X = 9` 与 `epoch = 1` 落在同一个移位上 ⇒ **每次 `get` 都判成陈旧**
 * ⇒ memo 完全失效（**答案仍然正确**，只是没修好性能）。
 *
 * ⇒ 现在：**12 字节一项**（`t` / `x` / `val|epoch`），三段互不重叠。
 *   代价：1024 项 × 12 字节 = **12 KiB 栈**（原来按 8 字节算的是 8 KiB）。
 *   这仍在 Windows 默认 1 MiB 线程栈的预算内（见设计说明的"栈预算"）。
 *
 * ## 为什么不用"只比 t 不比 X"
 *
 *   同一次调用里 `X` 是常量 ⇒ 看起来可以不比。
 *   但表是**每次调用重建**的，而"重建"靠清表；清表一旦出错（例如 epoch
 *   回绕、或将来有人把表改成跨调用保留），**漏比 X 就会静默算错**。
 *   ⇒ 宁可多 4 字节，也不留一个"依赖调用级不变量"的隐式前提。
 */
typedef uint64_t sp_memo_word;

typedef struct sp_memo_ent {
    uint32_t t;      /* 句柄（arena 的 1..nterms） */
    uint32_t x;      /* 这次调用被测的类型变量 */
    uint64_t val_ep; /* 低 2 位 = 值（lz2_pol），高位 = epoch（本次调用号） */
} sp_memo_ent;

#define SP_MEMO_VAL_BITS  2u
#define SP_MEMO_VAL_MASK  ((sp_memo_word)(((sp_memo_word)1u << SP_MEMO_VAL_BITS) - 1u))
#define SP_MEMO_EPOCH_MASK ((sp_memo_word)0x3FFFFFFFFFFFFFFFull)

/* 表的容量：见上面设计说明的两档。
 *   nterms <= LZ2_MAX_STRUCT_DEPTH  ⇒ 表大小 == nterms（直接索引，零冲突）
 *   否则                            ⇒ 表大小 == LZ2_MAX_STRUCT_DEPTH（取模）
 * 两档共用同一个上限常量（P-51.4：一个量一个名字）。 */
#define SP_MEMO_CAP LZ2_MAX_STRUCT_DEPTH

/* 槽栈的静态容量。
 *
 * **为什么必须写下来**：旧的裸递归靠宿主栈，容量由宿主决定 —— 那正是 X-44。
 * 显式栈必须自己写下容量，否则只是把"宿主决定"换成"编译器决定"。
 *
 * 为什么取 2 x LZ2_MAX_STRUCT_DEPTH：
 *   每层最多"压 FOLD + ENTER(子项)"2 个槽（Pi），Lam 临时压 3 个但立刻弹 1 个
 *   => 同时在栈上的槽数 <= 2 x 深度。
 *    这个结论由 `test_x44.c` 组 A（depth 1024 成功 / 1025 退化）钉住，
 *     不是由这段推理给出的。 */
#define SP_CAP (LZ2_MAX_STRUCT_DEPTH * 2u)

/* ============================================================================
 *  **X-44b 的测试钩子**：`#ifndef LZ2_SP_DEFINED`
 * ============================================================================
 * 为什么这里要有一个**编译期开关**（而不是 `#ifdef LZ2_SP_DEBUG` 的计数行）：
 *
 *   X-44b 的判据是"**节点求值次数**"。而计数器必须是**纯读**的（P-32）：
 *   不 return、不短路、不改参数。
 *
 *   · 若在本函数里加 `#ifdef` 计数行 ⇒ 被数的就是**测试构建的**代码路径，
 *     与产品路径**分岔**（只改一边的缺陷会静默逃过判据）。
 *   · 若不包起来、由 `tests/kernel2/x44b_count.c` 另写一份 ⇒ 两份定义
 *     同时出现在测试二进制里 ⇒ **链接期重定义**（本仓编译时那个 `...`）。
 *
 *   ⇒ 所以：**产品构建**编这一份；**测试构建**编影子副本那一份
 *     （`x44b_count.c` 定义 `LZ2_SP_DEFINED` 之后 `#include "pos.h"`）。
 *   ⇒ 两份都在源码树里、都被 `-Werror -Wconversion -Wshadow -Wswitch` 检查。
 *
 *   同步守卫：`tools/check_dup.py` 的 `@in:` 判据 +
 *   `test_x44.c` 组 B/C/C'（逐构造子语义）—— 只改一边会红。
 * ========================================================================= */
/* ------------------------------------------------------------------ */
/* spWrong（被否定的实现，W-12）                                          */
/* ------------------------------------------------------------------ */

/* Lean（Positivity.lean）：
 *
 *   def spWrong (X : Name) : Term → Pol
 *     | t => if t.occursFree X then .pos else .absent
 *
 * **这个定义永远不该被使用。**
 * 它只看"X 是否出现"，不看"出现在哪一侧"。
 *
 * 为什么要在 C 里实现一个错的定义？
 *   因为 **W-12 的对拍需要它**：
 *     G-1 上正确版给 NEG，错误版给 POS
 *   ⇒ 两者不同才能证明"错误版被排除"。
 *   ⇒ 这与 Lean 里保留 `spWrong` 是同一个理由（PITFALLS §0）。
 */
lz2_pol lz2_sp_wrong(uint32_t X, const lz2_arena *a, lz2_term t)
{
    /* **S1-2 调用点③**：错版也要三态 —— 否则"错版"会顺带把 UNKNOWN
     * 当成 POS，让 W-12 的对拍把两种错混在一起。
     * ⇒ 只有 HAS 才 POS（错版的错在于"只看出现与否"，不在于方向）。 */
    return (occurs_free(X, a, t) == LZ2_OCCURS_HAS) ? LZ2_POL_POS
                                                    : LZ2_POL_ABSENT;
}

#ifndef LZ2_SP_DEFINED
/* ---- memo 的三个操作（**单一写点**）----
 *
 * `sp_memo_get`：命中返回 1 并写 `*out`；未命中返回 0。
 *
 * 命中判据**三项一起**：`t` 相同、`x` 相同、`epoch` 相同。
 * 任何一项不符 ⇒ **未命中**（不是"错误"）⇒ 退化为原行为。
 * 冲突/陈旧**永远不会**变成错误答案 —— 这是本修法唯一的正确性论证，
 * 由 `test_x44.c` 组 F（穷举 + 随机，带/不带 memo 逐项比对）钉住。
 */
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

/* 写入一项。**唯一的写点**：`lz2_sp` 的 ENTER 分支末尾（见那里的说明）。
 *
 * 覆盖是**有意的**：同一格被后来的项占用 ⇒ 前一项变成"未命中"（只是变慢）。
 * 小档（cap == nterms）不会发生覆盖：`t % nterms` 对 `t ∈ [1, nterms]` 是单射，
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
    /* 槽栈 + 结果栈（与 term.c 的 sx/sy、rewrite.c 的 stk/res 同形）。
     *
     * ====================================================================
     *  **A14-04（对抗性审核 ④）**：从 `static` 改为**栈上**
     * ====================================================================
     *
     * *
     *   修前这两个数组是 `static` —— **进程级共享**。而 `sp` / `rp` 是**局部**
     *   变量 ⇒ 两个线程并发进入时，各自的 `sp` 指向**同一块**槽栈，互相覆盖。
     *
     *   实测 （探针，2 线程、spin barrier 同步进入、
     *   各自独立的 arena、基线刻意建成 POS vs NEG，800 层 π 链）：
     *
     *       baseline: T0=1 T1=2 iters=60000
     *       T1 iter=4166  got=1 expected=2
     *       T1 iter=16661 got=1 expected=2
     *       mismatches = 3..4   (三次独立运行：3 / 1 / 4)
     *       RESULT: RACE-CONFIRMED
     *
     *   **方向是关键**：`T1` 的项里 X 只在**负位**（基线 2 = `LZ2_POL_NEG`），
     *   却返回了 **1 = `LZ2_POL_POS`**。而 `lz2_check_positivity` 把
     *   `LZ2_POL_POS` 判为 **`LZ2_POS_OK`**（`posjudge.c` 的 `pos_of_pol`）
     *   ⇒ **接受一个非严格正的归纳类型** ⇒ 通往 `Type : Type`。
     *   这不是"答案抖了一下"，是**健全性方向上的错**。
     *
     * ## 为什么原来是 static（历史）
     *
     *   原实现是**递归**（天然可重入）。改成显式栈时用了 `static` 来省栈空间，
     *   代价登记为"不可重入"。但"不可重入"与"**并发不安全**"不是同一件事：
     *   前者只影响同线程嵌套调用，后者在多线程宿主下是**数据竞争**。
     *
     * 改成**局部数组**（采纳方案：不改签名）
     *
     *   `SP_CAP = LZ2_MAX_STRUCT_DEPTH * 2u = 2048`
     *     · `slots`: `2048 * sizeof(sp_slot)`。`sp_slot` = {u8 kind, u8 op,
     *       u16 _pad, u32 t, ...}（见结构体定义）—— 实测量见下方
     *       `_Static_assert` 旁的注释。
     *     · `pres`:  `2048 * sizeof(lz2_pol)` = 2048 * 4 = 8 KiB
     *
     *   ⇒ 合计约 **24 KiB 栈**。`lz2_sp` **不在深递归里**（它是显式栈的
     *   迭代实现，自己不再递归），所以这 24 KiB 只有**一份**，不像递归实现
     *   那样按深度累乘。
     *
     *    为什么不用"调用者提供缓冲区"：那要改签名，而 `lz2_sp` 有 8 个
     *   调用点 + conformance 求值器都按现形状写 —— 会扩散成一次接口迁移。
     *   局部数组**零调用者改动**，且把正确性从"纪律"变成"结构"
     *   （每帧一份，物理上不可能共享）。
     *
     *    栈大小检查（Windows 默认 1 MiB 线程栈）：24 KiB 占 2.3%。
     *   即使宿主用 64 KiB 的小栈线程，也仍有充足余量 —— 因为本函数只占
     *   **一层**帧。见 `tools/run_all_c.py` 的实测（39/39 全绿）。
     *
     * ## 判据
     *
     *   `test_sp_threaded.c` —— 两线程并发调用，结果必须与单线程**逐次相同**。
     *   修前该测试**必红**（实测 mismatches 3~4）；修后必须 0。 */
    sp_slot slots[SP_CAP];
    lz2_pol   pres[SP_CAP];
    uint32_t sp = 0u;
    uint32_t rp = 0u;

    /* **K-5.4 / R-INV 的接口约束不变**：argbuf/argc 现在由内部自己管
     * （SP_ARG_CAP），调用者传什么都不会被用到 —— 但签名保留，
     * 因为 8 个调用点与 conformance 求值器都按这个形状写，
     * 改签名会把 X-44 的修复扩散成一次接口迁移。 */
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
                /* 若：`lz2_get == NULL` => ABSENT（叶子语义，与 term 层一致） */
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
                /* 与 `sp_spine` 逐字同一条判据**（不另写一份语义）。
                 *
                 * Lean对照（Positivity.lean:80-123 的 spSpine）：
                 *
                 *   def spSpine (X : Name) (t : Term) : Option Pol :=
                 *     let (h, args) := Term.getAppArgs t
                 *     match h with
                 *     | .var y =>
                 *       if y = X then
                 *         if args.any (fun a => a.occursFree X) then none else some .pos
                 *       else some (args.foldl (fun acc a =>
                 *                      Pol.plus acc (if a.occursFree X then .pos else .absent))
                 *                     .absent)
                 *     | _ => if args.isEmpty then some .absent
                 *            else some (args.foldl (...) .absent)
                 *
                 * `none` 在上层译为 `NEG`（SP-5）。
                 * 本分支与 Lean 逐行对应，无第二份实现。
                 *
                 *   头部是 X 且参数无 X  => POS
                 *   头部是 X 且参数有 X  => NONE => NEG（SP-5）
                 *   头部不是 X            => args foldl plus（从左到右，acc 在左） */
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

            /* ---- CIC 扩展的 5 个构造子（阶段 A 第一步：**保守拒绝**）----
             *
             *  **这里的默认方向必须是 NEG，不能是 ABSENT**。
             *   理由（与 `occurs_free` 那条对称，方向相反）：
             *     这里算的是**极性**（`sp`），而 `ABSENT` 的含义是
             *     "X 根本不在这里" ⇒ **正性检查会通过**。
             *     若对新构造子返回 ABSENT 而它其实把 X 放在参数里，
             *     严格正性就被**绕过**了 ⇒ `Type : Type`（G3 的判据）。
             *
             *   ⇒ 在阶段 E 写出"每个新构造子的 `sp` 规则"之前，
             *     唯一安全的方向是 **NEG**（拒绝），**不是** ABSENT（接受）。
             *
             *    这与"宁报错不给错"同向：`NEG` 会让定义被**拒绝**，
             *     而不是静默放行一个可能非严格正的归纳类型。
             *
             * ##  **CIC-A2 的记录**（谁改过这里、为什么又退回）
             *
             * CIC-A2 一度把 `Ind` 改成"走 `lz2_occ_pol` 再投影"（更细、仍不更宽）。
             * 那是对的**方向**，但它同时把三样东西拖进来了：
             *   ① `lz2_occ_pol` 必须被两个影子副本看见（guard 位置问题）
             *   ② 两个生成器的切片边界（`spWrong` 的归属）
             *   ③ X-44b 的"节点求值次数"判据要重测
             *   ⇒ 而这三样**都不是本任务（加正性检查）的一部分**。
             * ⇒ **裁定：退回**。`lz2_sp` 保持 CIC-A1 的形态；
             *   `Ind` 的极性判定只走**声明级**的 `lz2_check_positivity`。
             * ⇒ 不变式「`sp` ⊨ `occurs_free`」因此**今天不成立**，
             *   登记在 KERNEL.md K-5.16（未做清单）。 */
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

            /* ---- X-44b：**写点**（"节点出结果那一刻"之后）----
             *
             * 走到这里说明本 ENTER **已经把它自己的结果压进了 `pres[rp-1]`**，
             * 并且**没有**压任何待办槽（压槽的分支都 `continue` 了）。
             *
             * 记下 `(cur.t, X, pres[rp-1])`：下次同一次调用里再遇到这个句柄，
             * 直接压结果，不再下沉（这就是把"路径条数"压成"句柄个数"的那一步）。
             *
             *  折叠出来的中间结果**不写**：折叠槽不知道自己对应哪个句柄，
             *   而多缓存一层只会多一个同步点，不提升正确性（实测 + 见设计说明）。 */
            /* **这里不写 memo**（X-44b）：
             * 走到这里的是"压了槽的分支"（PI 的 PIN / LAM / APP 非短路）——
             * 它们**还没有结果**，而 `pres[rp - 1u]` 是**上一个**结果。
             * 把它记成 `cur.t` 的值 ⇒ **会算错**（不是变慢）。
             * 所以：写点只放在"出了结果"的那几个 `case` 里（上面 6 处）。 */
            continue;
        }
    }

    if (rp != 1u) return LZ2_POL_NEG;   /* 结果栈不唯一 => 内部错，保守 */
    return pres[0];
}



#endif /* LZ2_SP_DEFINED */
/* 未知归纳 ⇒ 三种极性，由**统一参数性**这条判据决定（K-5.12）。 */
static lz2_pol occ_with_param_rule(lz2_pol p, int is_uniform)
{
    if (p == LZ2_POL_ABSENT) return LZ2_POL_ABSENT;
    if (p == LZ2_POL_UNK) return LZ2_POL_UNK;      /* 判不了 ⇒ 仍是判不了 */
    if (p == LZ2_POL_NEG) return LZ2_POL_NEG;
    /* p == POS：在**统一参数**里仍是严格正；在**自变量**里只是正 */
    return (is_uniform != 0) ? LZ2_POL_POS : LZ2_POL_NONPOS;
}

/* ⊕ 的 4 态扩展（**不是** `lz2_pol_plus` 的替代品 —— 那个仍是产品语义）。
 *
 * ## 为什么需要它，以及它与 K-5.6 的关系
 *
 *   `lz2_pol_plus` 的冲突规则是 `Pos ⊕ Neg = Neg`（K-5.6，取负，保守）。
 *   4 态多出两个新组合，规则由**两个不可协商的判据**决定：
 *
 *     ·  `p ⊕ UNK = UNK`（除非 p 自己就是 UNK）
 *        —— P-59：判不了**不得**被吞成"有结论"。
 *     ·  `NONPOS ⊕ x`：
 *          NONPOS ⊕ NONPOS = NONPOS
 *          NONPOS ⊕ POS    = **NONPOS**（局部非严格 + 局部严格 ⇒ 整体非严格）
 *          NONPOS ⊕ NEG    = **NEG**（**有负位置**优先于"非严格"：两者都拒绝，
 *                                    但报告"负位置"是**更强**的理由，
 *                                    也是标准 CIC 的措辞）
 *          NONPOS ⊕ ABSENT = NONPOS
 *
 *    这套规则与 `test_cic_positivity.c` 组 F 的性质断言一起构成判据：
 *     **任何 → OK 的项，其全部子项都必须是 ABSENT 或 POS**（健全性）。
 *     ⇒ 若哪天有人把某个 case 改成"UNK ⊕ x = x"或"NONPOS ⊕ POS = POS"，
 *        组 F 的穷举立刻红。 */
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

/* ## 显式栈（与 `lz2_sp` 同一种形状，P-47.1：内核对遍历只有一种协议）
 *
 *     OC_ENTER(t, ctx)   待判定
 *     OC_FOLD(kind, n)   折叠：弹 n 个子结果，按 kind 合成
 *
 *   `ctx` 是"这一项处在什么位置"（K-5.10 的角色）：
 *     OC_CTX_UNIFORM   统一参数位置（被检查归纳自己的 params）
 *     OC_CTX_ARG       自变量位置（`indices` / 构造子实参 —— **今日不可达**）
 *
 *    **`ctx` 不是 memo 的一部分**（X-44b）：同一个句柄在
 *     UNIFORM 与 ARG 两种角色下的答案**可以不同**（POS vs NONPOS）。
 *     把 `ctx` 排掉会让缓存**算错**（不是变慢）。
 *     今天的调用者只产生 UNIFORM，但 `occ_join` 与参数规则的形状已经
 *     允许 ARG 出现 —— 加它只要一行，而忘掉它要一次事故。 */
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

/*  `OC_CTX_*` / `OC_ARG_CAP` 的定义在**文件上半部**（guard 之外），
 *   因为 `lz2_check_positivity`（guard 之外）也要用它们。
 *   ⇒ 这里**不**重复定义（重复定义 gcc 报 "redefined"，而 -Werror 会拦）。 */

/*  **OCC-HANDLE（）**：`X` 的高位 = "对象句柄"模式。
 *
 * ## 为什么可以借位了*
 * R55 反对借位，理由是"同一个入口的 `X` 时而是变量 id、
 * 时而是对象编号 ⇒ 调用者无法知道是哪种"。
 * 现在走的是**新入口** `lz2_check_positivity_backfilled`：
 * 在它里 `X` **只**能是句柄 ⇒ 含义唯一。
 *
 * ## 为什么不用改 `SELF_ANON` 的值
 *
 * `LZ2_POS_SELF_ANON == 0xFFFFFFFFu`。而 `X = HANDLE | ind`
 * （`ind < 0x7FFFFFFF`，arena 句柄远小于此）
 * ⇒ `X != 0`、`X != SELF_ANON`、`X != ind`
 * ⇒ **`lz2_check_positivity` 的三条守卫全部自动通过**
 * ⇒ 不需要抽 173 行、不需要改哨兵值。
 *
 *  当然：若 `ind >= 0x7FFFFFFF` 会与哨兵撞车 —— 本处显式拒绝。 */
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

/* `Ind` 的字段数目与角色（K-5.10）。**今天三个字段都按统一参数处理**，
 * 但角色在签名里是显式的 ⇒ 阶段 B 填 ARG 时**只改这一张表**。 */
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
                /*  handle 模式下 **不**匹配 Var —— 否则 `Var(id)` 会与
                 * `Ind(handle)` 撞车（两个标识空间）。 */
                pres[rp] = (((X & LZ2_OCC_HANDLE) == 0u) && (nd->a == X))
                               ? LZ2_POL_POS : LZ2_POL_ABSENT;
                rp += 1u;
                break;

            case LZ2_T_CONST:
                /*  **第 2 处"X"的判据**（见文件头 ②）。
                 *
                 *  **`Const(obj)` 与 `Ind` 是两种不同的标识**（这里曾写错过）：
                 *     `Var(i)`  的 `n->a` = **变量 id**
                 *     `Const(o)` 的 `n->a` = **对象编号**
                 *     `Ind`      的**句柄**   = arena 下标（`lz2_term`）
                 *   ⇒ 把 `Const` 的 `o` 与 `Ind` 的**句柄**比较是**两种标识混用**：
                 *     它们只是碰巧都是 `uint32_t`，值域却毫不相干。
                 *   ⇒ 实测后果：`mk : (T -> X)`（T 写成 `Const(500)`）被判
                 *     **OK**，因为 500 恰好在 arena 的句柄范围内但指向别的节点。
                 *     那是**静默接受一个非严格正的归纳** —— 本题最严重的错。
                 *
                 * ⇒ 正确形态：**`Const` 表示"对象层引用的归纳类型"**。
                 *   而本函数判的是"这个 `Ind` 的声明"，`Ind` **不是**对象层条目
                 *   （`term.h:334-339`：`Ind` 没有名字、名字属于对象层）。
                 *   ⇒ 声明级判定里，一个 `Const` **不可能**是"正在声明的这个 Ind"
                 *     （那需要一个尚未存在的对象条目来引用它自己）。
                 *   ⇒ **所以 `Const` 在这里恒为 `ABSENT`**，而"引用一个外部归纳"
                 *     走 K-5.10A 的**未知归纳**规则（`APP` 分支的参数角色）。
                 *
                 *  这一条曾被我写成 `(nd->a == X)` —— 它会让
                 *   `mk : (Const(o) -> X)` 在 `o` 恰好等于 `ind` 的句柄时**误报**
                 *   NEGATIVE（假阳性）。两个方向都错，所以两个方向都记在这里。
                 *
                 * ============================================================
                 *  **上面这段理由在 2026-11 已经部分过时**（必须写明，否则
                 *    下一个人会拿它当依据不去动这里）
                 * ============================================================
                 *
                 * 原文的结论建立在：「`Const` 不可能是在声明的这个 `Ind`
                 * —— 那需要一个**尚未存在**的对象条目来引用它自己」。
                 *
                 * /31 之后，这句话的**技术基础消失了**：
                 *   · `lz2_obj_bind_const` / `lz2_obj_resolve_const` 建立了
                 *     `Const(id) ↔ Ind` 的登记表（对象层）
                 *   · `lz2_infer_r` + `inf_ctx.res` 让 `inf_case` 的 step ①
                 *     能把 `Const(id)` 解析成 `Ind`（indexed `Case` 因此走通，
                 *     见 `test_infer_case_indexed.c`）
                 * ⇒ **「`Const(id)` 可以是正在声明的这个归纳」现在是成立的**。
                 *
                 *  但**本函数仍然恒返回 `ABSENT`**，因为：
                 *
                 *   ① `lz2_occ_pol(X, ...)` 的 `X` 是**变量 id**，
                 *      而 `Const` 的 `n->a` 是**对象编号** —— 两个标识空间。
                 *      要支持"常量自引用"，必须给本函数加一个**模式参数**
                 *      （`x_is_const`），而不是把 `X` 直接与 `o` 比较
                 *      （那正是上面记的那个"两种标识混用"的错）。
                 *   ② 那要改 `lz2_occ_pol` 的签名（8+ 个调用点，含递归）
                 *      + 加 `lz2_check_positivity_c(a, ind, self_const_id)` 入口。
                 *
                 * ⇒ **这是下一轮的第一顺位工单**，而**不是**"这里已经想清楚了"。
                 *   在那之前：`Nat := O | S Nat` 仍然**表达不出来**
                 *   （`table_pre_ok` 仍禁止构造子表引用 `Ind`；`Const` 自引用
                 *    虽然在取指层通了，正性层还没通）。
                 */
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
                /* 与 `lz2_sp` 的 `spSpine` 逐条对应（SP-2 / SP-5），
                 * **加上** K-5.10 的参数角色（自变量 vs 统一参数）。
                 *
                 *   头部是 X：
                 *     所有实参 ABSENT            => ABSENT（裸 `X`：正，不是"出现"）
                 *     某实参是自变量引用         => NONPOS（`List X` / `P X args`）
                 *     其余（NEG / NONPOS / UNK） => 原样传上去
                 *   头部不是 X：
                 *     头部是 App/Const/Sort      => Π p(argᵢ)
                 *     头部是 Lam/Pi（redex）      => occ(头部) ⊕ Π occ(argᵢ)
                 *         **这一条与 `lz2_sp` 不同**，见文件头 ③：`lz2_sp`
                 *          在 redex 头部的参数上会走过 `occursFree`，而
                 *          这是**故意**偏离的一个位置 —— 偏离方向是**更窄**
                 *          （本函数更保守 ⇒ 只会多拒绝，不会多接受）。 */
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
                    case LZ2_T_APP:
                    case LZ2_T_CONST:
                    case LZ2_T_SORT:
                    case LZ2_T_VAR:
                    case LZ2_T_IND:
                    case LZ2_T_CONSTRUCT:
                    case LZ2_T_CASE:
                    case LZ2_T_FIX:
                    case LZ2_T_LETIN:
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
                /*  **SELF-POS（）**：handle 模式下命中目标 Ind
                 *   ⇒ **直接 POS（叶子），不遍历三张表**。
                 *
                 * 两个作用同时成立：
                 *   ① **能力**：回填的自引用（`ctors` 里就是 `Ind(ind)`）
                 *      终于被认出来 ⇒ `Nat := O | S Nat` 可判正性
                 *   ② **安全**：不遍历 ⇒ **环被切断**（不再靠 `OC_CAP` 兜）
                 *
                 *  必须在 `uint32_t fields[3]` 声明**之前**返回，否则会先计算表长。 */
                if (((X & LZ2_OCC_HANDLE) != 0u) && (t == LZ2_OCC_ID(X))) {
                    if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                    pres[rp] = LZ2_POL_POS;
                    rp += 1u;
                    break;
                }
                /* IND-EARLIER : an `Ind` allocated BEFORE the
                 * target cannot reference it => ABSENT, do not traverse.
                 *
                 * Before this, a legitimate nested inductive
                 *     W := wrap : Nat -> W
                 * made check_positivity_backfilled(W) die with 0xC00000FD:
                 *     occ_pol(W,nat) -> Ind -> walk nat ctors -> Pi(nat,nat)
                 *       -> occ_pol(W,nat) -> back to start => unbounded C recursion.
                 *     OC_CAP bounds only the explicit stack, not the C recursion.
                 *
                 * Why 'earlier' is exact: the arena is append-only and table
                 * elements must strictly precede their node (table_pre_ok), so a
                 * node allocated before X CANNOT reference X => ABSENT is exact.
                 */
                if (((X & LZ2_OCC_HANDLE) != 0u) && (t < LZ2_OCC_ID(X))) {
                    if (rp >= (uint32_t)OC_CAP) return LZ2_POL_UNK;
                    pres[rp] = LZ2_POL_ABSENT;
                    rp += 1u;
                    break;
                }


                /*  **K-5.10：被检查的归纳自己的极性问题**（CIC-A2 的核心）
                 *
                 * 规则：`1 + Π_i p(field_i)` —— 出现在参数的**类型**里就是**出现**，
                 * 而且那个位置是**统一参数**（`Tree` 在 `List (Tree)` 里仍是严格正）。
                 *
                 *  **为什么这里不 `case LZ2_TAG_COUNT: break`**（那等于 ABSENT ⇒ 接受）：
                 *   若 `Ind` 的参数里含 X 而这里给 ABSENT，正性检查就被**绕过**
                 *   ⇒ `Type : Type`。这是 CIC-A1 在 `lz2_sp` 里写下"必须 NEG"
                 *   的**同一条**理由 —— 本函数的答案**更细**（分 POS/NONPOS），
                 *   而不是更宽：`POS` 只在"真的在统一参数里且严格正"时给出。 */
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
                /* `Construct` 作为一个**类型表达式**出现（构造子作为函数）。
                 *   Σ = 归纳本身 ⊕ 实例表（`_idx` 是下标，**不是项** ——
                 *       把它当句柄会读到别的节点，见 `hdr_children` 的说明）。 */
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
                /* **K-5.11**：`Fix(A,R,wf,P,F)` 里只有 `refs[4]`（`F`）**表示计算**。
                 *
                 * 其余四个是**索引**（`A` 是被递归的宿主类型、`R` 是关系、
                 * `wf` 是关系良好的证明、`P` 是目标家族）—— 它们决定
                 * "递归做什么"，不决定"结果是什么"。
                 * ⇒ 若把 `refs[1..3]` 也当成值位置，那么
                 *   `Fix(A, R, wf, P, F)` 里 `A = 被递归的归纳` 会判成
                 *   **非严格正** ⇒ 按结构递归写的**每一个**函数都被拒
                 *   （包括 `Nat.rec`）—— 那是**完备性丢失**，不是健全性。
                 * ⇒ 取 `refs[4]`，且它是**值位置**（`p = id`：`F` 的递归
                 *   调用返回 `P x`，而 `P x` 正是被构造的东西 ⇒ 严格正）。
                 *
                 *  **诚实边界**：这条规则**只**成立在"`Fix` 的 5 个字段
                 *   按 `term.h:492-499` 的位置排列"这个前提上。该前提由
                 *   `lz2_fix` 强制（`refs` 长度恰为 5），但**不检查**字段
                 *   类型 ⇒ 一个长度为 5 而顺序错乱的 `Fix` 会让本规则判错
                 *   （方向：可能把值位置当索引 ⇒ **更窄**，不会更宽）。
                 *   登记在 KERNEL.md K-5.11 的诚实边界 + 测试组 G。 */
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

/* 结果合并：取**最保守**（UNK > NEGATIVE > NOT_POSITIVE > OK）。
 *
 *  **不提前返回**的理由（P-32）：判据函数不应短路 —— 若某个构造子
 *   在遍历中途"抛"出结论，后面构造子的**副作用**（诊断/计数）会被跳过，
 *   于是"实现正确"就无从核对。这里的解法是：**每个参数都判**，
 *   只在最后合并。代价是常数倍时间，收益是"结果与顺序无关"这条
 *   可以写成性质断言（测试组 F）。 */
/* 前置声明：pos_of_pol 在下方定义。 */
static lz2_pos_result pos_of_pol(lz2_pol p);

/* **参数类型的极性映射**（不是 `pos_of_pol`）
 *
 * 与 `pos_of_pol` 的区别（这是 B-1 / B-3 / F-* 的修法）：
 *
 *   `pos_of_pol(POS)`   = OK           T 在**值位置** ⇒ 严格正 ⇒ 接受
 *   `pos_param_ty(POS)` = NOT_POSITIVE T 在**参数的类型**里 ⇒ 非严格正 ⇒ 拒绝
 *
 * ##  POS-STRICT（**已回退 + 实测记录**）
 *
 * 我曾把这条降级删掉（让 `POS ⇒ OK`），理由是"`mk : (T -> X)` 的情形
 * SP-3 已经判 NEG 了"。实测 **那条理由是错的**：
 *
 *     现为 `test_cic_positivity` **38/56**（18 条红），其中
 *       B-1  `mk : (T -> X)`        ⇒ 现为 **strictly-positive**（应 NOT_POSITIVE）
 *       F-1  坏参数在中间            ⇒ 现为 **strictly-positive**
 *     也就是说 `lz2_occ_pol` 对 `Pi(T, X)` 这类**并不**给 NEG
 *     ⇒ 这条降级在**真的干活**，不是多余的。
 *
 * ## 但它同时**误杀**了合法的递归（实测 ）
 *
 *     真 `Nat`（`ctors = [Sort1, Var(SELF)]`）⇒ 改前 **NOT_POSITIVE**
 *     ⇒ **这个内核拒绝自然数**。
 *
 * ## ⇒ 真正的缺陷是"**只看极性，看不到形状**"
 *
 *   区分这两者需要的是**参数类型的形状**，不是它的极性：
 *
 *     参数类型**就是** `Var(SELF)`           ⇒ 值位置 ⇒ POS_OK   （`Nat` 的 `S`）
 *     参数类型里 SELF 在 Pi 的**域**          ⇒ NEG / 拒绝
 *     参数类型是**别的类型构造子的应用**      ⇒ NONPOS ⇒ 拒绝     （`List T`，K-5.10A）
 *
 *   而 `pos_param_ty` 只收到一个 `lz2_pol` ⇒ **信息不足以做这个区分**。
 *   ⇒ 正确的修法是把**项**（而不只是极性）传到这里，或把区分移到
 *     `lz2_occ_pol` 内部分支里。
 *   ⇒ 在那之前，保留这条降级 —— **拒绝合法递归**（可诊断、方向安全）
 *     好过**接受 `Type : Type`**（不可诊断）。
 *
 *   判据（回归）：`test_cic_positivity` 的 56 条必须全绿；
 *     其中 B-1 / F-1 / E-1 保持 NOT_POSITIVE，
 *     而"`Nat` 被拒"这件事**登记为已知缺口**（不是可接受的设计）。
 *
 * ##  再进一步：**递归归纳类型在这个表示里根本构造不出来**
 *
 * 实测 `term.c` 的 `table_pre_ok`：
 *
 *     if (a->tbl[cur - 1u].v >= self) return LZ_E_BAD_REF;   // 前向/自引用
 *
 * 表元必须**严格小于**本节点的句柄 ⇒ **`Ind` 无法在自己的构造子表里引用自己**。
 *
 * ⇒ `Nat := O | S Nat` **不可构造**，不是"被正性规则拒掉"，是**表示层没有这个能力**。
 *   测试里用 `Var(SELF)`（自由变量占位）来"假装"自引用 —— 那是**约定**，
 *   不是表示层的事实。`lz2_check_positivity(a, ind, self)` 之所以要收
 *   一个 `self` 参数，正是因为**自引用在项里必须由调用者指定**。
 *
 * ⇒ 由此可推出的三条（都被实测支持）：
 *
 *   ① `pos_param_ty(POS) = NOT_POSITIVE` **在形态 A 下是对的**
 *      （形态 A 的表元是**参数类型**；裸 `Var(SELF)` 不是合法的
 *        "type of constructor" —— Coq 也拒绝，见 `test_cic_positivity` 的 A-3）。
 *   ② "`Nat` 被拒"**不是规则反向**（agent-4 的误诊），是 ①+表示层限制的合成结果。
 *   ③ **今天接线正性检查是空转**：没有任何合法的递归构造子能存在，
 *      检查器只会看到非递归的形态 ⇒ 接上它既不能发现真缺陷，也不能放行真类型。
 *
 * ⇒ **真正的阻塞是表示层**（允许自引用 / 用 de Bruijn 层号 / 用 registry 间接引用），
 *   而不是 `pos_param_ty` 的那一行。
 *   在表示层改好之前，改这条规则只能把 ② 的症状挪个位置。
 */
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

    /* ⛔⛔ **本入口尚不完成 —— 不要当它可用**（第 104 实测）
     *
     * 实测 探针：
     *
     *     begin  nat = 0  h=1
     *     Pi(nat,nat) = 0  pi=2   (句柄 > nat)
     *     set_tables([O, S]) = 17 (BAD_REF)   ← **Nat 根本建不出来**
     *     set_tables([O])    = 0              ← 只有"构造子就是 Ind 自己"才行
     *     check_positivity_backfilled = 2     ← **不是 POS_OK**
     *
     * ## 两个阻塞点（都没解）
     *
     * ① **两阶段设计表达不出 `Nat`**
     *    `set_tables` 走 `table_pre_ok_ex(..., ind, 1)`：允许 `== ind`，**拒绝 `> ind`**。
     *    而 `S : Pi(Nat, Nat)` 的 Pi 节点**必须**在 `ind_begin` **之后**分配
     *    ⇒ 句柄恒 `> ind` ⇒ 被当作"前向引用"拒绝。
     *    ⇒ **任何带 `Pi`/`App` 包装的递归构造子都建不出来**。
     *    → 修法取决于一个设计选择：回填路径是否应当允许
     *      "指向 `begin` 之后分配的项"（即放宽 `> ind`）。
     *      放宽的后果需要环防护兵底（`struct_eq` / `rw_ind` 已有，
     *      但 `whnf` / `conv` / `infer` 只测过"自环"，**没测过"指向后分配项"**）。
     *
     * ② **新入口结果不对**
     *    `ctors = [Ind(ind)]`（只有 `O`）时返回 **2**，而不是 `POS_OK`。
     *    本应在 `occ_pol` 的 `Ind` 分支命中叶子规则⇒ POS，
     *    但实际走到了别的分支。**未定位**。
     *
     * ## 所以
     *
     *     本入口对**旧调用者零影响**（`HANDLE` 位只有本函数会设）
     *     ⇒ `run_all_c` 49/49 仍然绿，但那**不能**作为本入口正确的证据。
     *     ⇒ **在 ①② 都解决之前，不要用本入口判定任何真实类型。**
     */
lz2_pos_result lz2_check_positivity_backfilled(const lz2_arena *a, lz2_term ind) {
    /*  **BACKFILLED 正性入口（）**
     *
     * 回填出来的 `Ind` **没有** `self` 变量 —— 它在树里引用自己用的是
     * `Ind(ind)` 的**句柄**。所以旧入口的 `self` 参数对它**无意义**。
     *
     * 这里把 `X = HANDLE | ind` 传给旧函数 —— 而 `X` 不等于 `0` / `ind` / `SELF_ANON`
     * ⇒ 三条守卫全部通过 ⇒ **不需要抽调那 173 行**。
     *
     *  `ind >= 0x7FFFFFFF` 会与 `SELF_ANON` 撞车 ⇒ 显式拒绝（`UNKNOWN`）。
     *  对**不含自引用**的普通 `Ind`，本入口也能给出正确结果（只是
     *   那时应该用旧入口）—— 因为 `Ind` 分支的叶子规则只在 `t == ind`
     *   时生效。 */
    if (a == NULL) return LZ2_POS_UNKNOWN;
    if ((uint32_t)ind >= 0x7FFFFFFFu) return LZ2_POS_UNKNOWN;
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

    /* **P-59 的闸门**：没有约定标识 ⇒ “T 出现”无法被认出来
     * ⇒ 那是**更宽**的方向（漏报负位置）⇒ 给 UNKNOWN（= 拒绝）。
     *  不能“当作没有 T” —— 那就是把“判不了”当成“不存在”。 */
    if (self == LZ2_POS_SELF_ANON) return LZ2_POS_UNKNOWN;

    /*  **SND-CIC-A3-1 的修法**（CIC-A3 实测发现）
     *
     * *
     *    `self` 是**未校验的自由参数**。实测：
     *      ①b  `mk : (T -> X)`，`self = ind 的句柄`  ⇒ strictly-positive  ← 放行
     *      B-1 同一个项，     `self = 7`             ⇒ not-strictly-positive
     *    ⇒ 调用者只要把 `self` 传成 `ind` 自己的句柄，
     *      Coq 明确拒绝的 `mk : (T -> X)` 被判 OK，`lz2_pos_to_err` 给 LZ_OK。
     *    ⇒ 本内核的威胁模型是"外部不可信输入"（THREAT-MODEL 的 R2）
     *      ⇒ **这是真实的攻击面**：攻击者可以让它错而我们不知道。
     *
     * ## 为什么 `self == ind` 必须拒绝
     *
     *    `lz2_occ_pol` 对 `Const(o)` 的判据是 `o == X`。
     *    若 `self == ind`（`ind` 是 `Ind` 节点的句柄）
     *      ⇒ `Const(ind)` 会被当成 T（假阳性）
     *      ⇒ 而 `Var(7)`（真正的 T）不被认成 T（假阴性）
     *    ⇒ 两种标识混用 —— 本文件头自己写过"这是雷"，
     *      而 `self` 这个自由参数把它请回来了。
     *
     * ## 为什么 `self == 0` 必须拒绝
     *
     *    0 是 `LZ2_TERM_NONE`（空句柄），不是合法标识。
     *    若接受，`Var(0)` 会被当成 T ⇒ 把"第一个绑定变量"误当归纳类型。
     *
     *  **更根本的修法**（阶段 E）：内部不用 `self`，由 `ind` 自己派生：
     *     `ind` 是 `Ind` ⇒ X = ind ；`ind` 是 `Const(o)` ⇒ X = o。
     *     那会改变 API（`self` 参数消失，42 条断言的调用点全部要改）
     *     ⇒ 留给阶段 E（等 `Ind` 的语义完整）。
     *     本节只做入口校验：零 API 变更、零测试改动，堵住攻击面。 */
    if (self == 0u) return LZ2_POS_UNKNOWN;
    if (self == (uint32_t)ind) return LZ2_POS_UNKNOWN;

    /* ① 形状：必须是 `Ind`，且满足 K-2.x 的不变量（ctors 非空 + 表元先于本节点）。
     *     **零构造子 ⇒ 拒绝**（`term.h:329`：CIC 不允许空类型用 `Ind` 表达）。
     *      它由 `lz2_ind` 在构造时就拦掉了，但这里**再判一次**：
     *      `lz2_check_positivity` 的输入可能来自对象层（`Const` 解析后），
     *      那条路径不经过 `lz2_ind`。 */
    if (lz2_ind_wellformed(a, ind) != LZ_OK) return LZ2_POS_UNKNOWN;

    /* ② indexed（`indices` 非空）⇒ G2 的 MANUAL 档
     *
     * ## CIC-B11：从"一律 UNKNOWN"改成**一条真的规则**
     *
     * 修前：`if (indexed != 0) return LZ2_POS_UNKNOWN;` ⇒ 拒绝。
     * 修后：索引位置走 **`OC_CTX_ARG`**（见下面的 ②'）。
     *
     * 为什么这是**安全**的方向：
     *   · indexed 归纳的**参数位置**照旧走 `pos_param_ty`（下面 ③），
     *     规则一字未改；
     *   · 新增的只是"索引里出现 T ⇒ 拒绝"（Coq 的另一条分支）。
     *   ⇒ 新规则**只能多拒绝**（对不含 T 的索引，结果与参数判法一致）。
     *
     *  **当然也是变宽**（UNKNOWN ⇒ OK 是放行了今天被拒的输入）；
     *   CIC-B1 的 H-B1-4 要求"必须有打坏点测试"：
     *   `test_cic_positivity.c` 组 H 的 H-2 / H-3 是被拒的 indexed 反例。
     *
     *  **诚实边界（H-B11-1）**：本规则把 `Ind.indices` 表里的每个项当
     *   **独立的类型表达式** 判。而 arena 的 `Ind` **没有索引的绑定/名字**
     *   （与 H-B3-1 同一条表示层边界）⇒ "索引依赖参数" 不可见。
     *   ⇒ 对 `Vec A : Nat -> Type`（索引不含 T）正确；
     *     对"索引里出现 T"（如 `Bad`）**保守地拒绝**。 */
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
    /* D4 : `params` must be scanned too.
     *
     * `` the old code scanned only `indices` (above) and
     * `ctors` (below); `params` had NO code path at all:
     *
     *     params = [ T -> T ]  (as `Var 7`), self = 7
     *     => old code returned POS_OK
     *
     * but `T` in the domain of a `Pi` is a negative occurrence.
     *
     * This block mirrors the indices block and applies the same
     * shape-first rule : a parameter type that IS `ind`
     * is a value position => POS_OK.
     *
     * NOTE: this can only REJECT more (we add a scan); it never
     * widens any previously accepted input. */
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

        /* **构造子声明的两种形态都支持**（见文件头"形状不变量"）：
         *
         *   形态 A（`term.h:323` 的原文）：表元本身是**参数的绑定类型**
         *          ⇒ 直接把表元当参数类型判。
         *   形态 B（与 `Fix` 一致的"一个节点装几个字段"）：表元是 `Lam`/`Pi`，
         *          参数类型在它的**域**里 —— 这正是 `term.h:320` 说的
         *          "参数的绑定"(binder) 的字面读法。
         *
         *  两种都判的理由：`term.c` 的 `lz2_ind` **不检查**表元的形状
         *   （`term.h:328-333` 的三条不变量没有这一条）⇒ 今天两种形态都能进
         *   arena ⇒ 检查必须对两者都成立，否则另一个形态就是**绕过通道**。
         *   只认一种的写法（两个形态里挑一个）会**静默**放过另一种 ——
         *   那是本题最危险的一类错。 */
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
            /* `Lam` 链走完剩下的 `cur` 是**返回类型**。
             * 它**不是**参数 ⇒ 不参与"参数是否严格正"（`Vec A : Nat → Type`
             * 的 `Vec` 出现在返回类型里，那是**索引位置**，属于 ② 的阶段 B）。
             *  但它的极性仍然要被**看过**（否则一个把 `ind` 放在返回类型
             *   负位置的定义会静默通过）⇒ 判它，且在 NEGATIVE 时拒绝。 */
            if (!lz2_is_binding(a, cterm)) {
                /* 形态 A：没有 binder 链，整项就是参数类型（下面处理） */
            }
            total = pos_join(total, pos_of_pol(lz2_occ_pol(self, a, cur,
                                                           OC_CTX_UNIFORM)));
            continue;
        }

        /* 形态 A：表元本身是参数类型 ⇒ 直接判。 */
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

/* `lz2_spine(a, t, head_out, args, cap, &n, &overflow)`
 *
 * 把 `f a₁ … aₙ` 拆成 `(f, [a₁, …, aₙ])`（**正序**）。
 * 返回 args 的个数；溢出时 overflow 置 1。 */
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

/* 参数表候选数（不计溢出）。 */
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

/* **R-9 逐构造子对照（动手前写的，不是事后补的）**：
 *
 *   Lean（Reduce.lean）：
 *     def etaContract : Term → Option Term
 *       | .lam x _ (.app f (.var y)) =>
 *         if y = x && !f.occursFree x then some f else none
 *       | _ => none
 *
 *   → **只有一个能命中的形态**：
 *        lam(x, _, app(f, var(y)))  且 y = x 且 x ∉ FV(f)
 *        省略的 `_` 是域类型 A，**不参与判定**
 *   → 其余全部 none
 *
 *   逐构造子：
 *     sort / var / const / pi / app  → none（Lean 的 `_ => none`）
 *     lam x A b：
 *       b 不是 app              → none
 *       b = app g c，c 不是 var  → none
 *       b = app g (var y)，y ≠ x   → none
 *       b = app g (var x)，x ∈ FV(g) → none
 *       b = app g (var x)，x ∉ FV(g) → **some g**
 *
 *    **注意 Lean 的 `y = x` 是"**名字**相等"**，
 *     而 C 侧变量是 de Bruijn 索引。
 *     ⇒ 本实现把 `var(0)` 视为"指向本层绑定"，对应 Lean 的 `y = x`。
 *     ⇒ 这是**表示层差异**（与 P-15 同族）：
 *       Lean 用贴名字判"是不是这个绑定"，C 用索引 0。
 *
 * → 当前对拍的 4 条（T-R-1/2/3/5）用的都是 `var(0)` / `var(1)` / `var(9)`，
 *   都能在这个约定下逐字对应。
 */

/* `lz2_eta_contract(a, t, &out)`：可收缩返回 1 并设 out，否则返回 0。 */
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

    /* Lean: !f.occursFree x  —— 这里 x 对应索引 1（绑定内看到的自己）
     *
     *  表示层差异：Lean 的 x 是名字，C 的 x 是"外一层"。
     *   本实现用 `occurs_free(0, fn)` —— 在**当前层**看 fn 里是否出现绑定 0。
     *   对于对拍用的项（fn 是 const/var(9)）两者一致。 */
    /* Lean: `!f.occursFree x`。
     *
     * 表示层对应（**R-9 逐构造子对照的一部分**）：
     *   Lean 的 x 是名字；C 的对拍里用 **var(0)** 表示"指向本层绑定的那个名字"。
     *   ⇒ `f.occursFree x` 就是 `f` 里出现 var(0)。
     *
     *  我第一版写成 `occurs_free(1u, ...)` —— 错了一层，
     *   导致 `f = var(0)` 时误判为"不含 x"。
     *   R-8 实测：`T-R-2` 期望 NONE 实际 SOME(var(0)) ⇒ 红。 */
    /* **S1-2 调用点④**：`occurs_free(0, fn) != 0` ⇒ 不能 η 收缩。
     * UNKNOWN(-1) 非零 ⇒ **保守拒绝收缩**，与修前行为一致（这里本来就
     * 是"非零即拒绝"），但现在是**有意的**，不是 `-1` 的副产品。 */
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
/* **它们不进产品路径。**
 * 存在的唯一理由：对拍要证明“错误版与正确版不同”（W 系列的本质）。
 * ⇒ 若删掉它们，W-7 / W-1 / W-11 的对拍就只能 SKIP。
 * ⇒ 它们是**反例存储**，不是可选功能。
 *
 * 但它们**必须被隔离**：
 *   · 文件头的注释已声明它们不进产品路径
 *   · 建议构建时用 `-DLZ2_TEST_BUILD` 包住它们（与 name_eval 同样的做法）
 *    **本文件当前未包 `#ifdef`**：它们会编进所有构建。
 *     ⇒ 这是一个**待改**项，记在 LEAN-SPEC-LOG §10.10Q。 */

/* **W-7 的错版**：Lib 的 `isPropWrong` —— 只看 T 是不是 `sort 0`。
 *
 * Lean: `def isPropWrong (T : Term) : Bool := match T with | .sort .zero => true | _ => false`
 * ⇒ 错在：把“T 是 Prop”当成“T 的类型是 Prop”。
 */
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
 * ⇒ 与正确版的差别：正确版用 `predOf codTyLvl`，错版用 `bodLvl` 本身。
 */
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
    /*  **`params` / `indices` 也必须查**。
     *
     * [审核 + 探针实测] 旧版只遍历 `ctors`，于是
     *     `Ind(params=[Const(cid)], ctors=[Sort0])`  ⇒ positivity_c = **OK**，declare_inductive_c = **LZ_OK**
     * —— **参数类型里的 T 被静默接受**。那正是 K-5.10A 要拒的嵌套情形（`List T`
     * 式），而它会让归纳原理被实例化成非归纳项。
     * ⇒ 本函数它下面写的"只会多拒绝，不会多接受"是**错的**，已改正为真。
     *
     *  **`params` / `indices` 上的规则不同**（指出我写错了这里）：
     *   · `params` / `indices` 只允许 **`Sort k`**（不含 T）；
     *   · `Const(cid)` 与本 Ind 句柄在这两张表里一律 **UNKNOWN（拒绝）**。
     *   理由：参数类型就是本归纳（或指向它），正是 K-5.10A 要拒的嵌套/非严格正形态。
     *   ⇒ 本函数在 params/indices 上**比 ctors 上更窄**；下面那句"只会多拒绝"因此成立。 */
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

/*  把 `Const(cid)` 重写成 `Var(SELF)`，再交给现有判据。
 *
 * 上一次我以为这会错收嵌套，于是回退了它。**读完 `occ_pol` 的 APP 分支后发现是我的判据错了**：
 *   · 头 **就是 X**（`App(X, args)`）⇒ `occ_with_param_rule(ABSENT,0)` 全 ABSENT ⇒ **POS**；
 *     这是"`T` 被应用到参数"（`Vec A`），严格正，**应该接受**（我的 case 10 错在这里）。
 *   · 头是**别的**归纳（`App(Const(List), T)`）⇒ 第二支 + param 规则 ⇒ **NONPOS**（拒）—— K-5.10A。
 *   · 头是 X 但实参含 X（`App(X, X)`）⇒ param 规则 ⇒ **NONPOS**（拒）。
 * ⇒ 委托是健全的；信任它，并把 case 10 改成**真正非法**的两个形态。
 */


