/* posjudge.h -- 严格正性判定（公开接口
 *
 * 对照物：design/kernel/lean-spec/Positivity.lean §2（spSpine / sp）
 * 条文：K-5.2（SP-1..SP-5）、K-5.3（R-INV）、K-5.4（不读体）
 *
 * ============================================================================
 * 与 pos.h 的分工
 * ============================================================================
 *   pos.h     —— 极性**代数**（flip / plus / times），纯枚举运算，不碰 Term
 *   posjudge.h—— 极性**判定**（sp / spSpine），读 Term，仍不碰 Env
 *
 * ⇒ 这个分法是 R-INV 的执行方式（K-5.3 / K-5.4）：
 *   判定只能读**签名**（Term），不能读**体**（Env.getBody）。
 *   而 `posjudge.h` **不 include 任何 Env 头** ⇒ 结构上做不到读体。
 */
#ifndef LZ2_POSJUDGE_H
#define LZ2_POSJUDGE_H

#include "pos.h"
#include "term.h"

/* 严格正性判定：类型变量 `X` 在类型表达式 `t` 中的出现极性。
 *
 * Lean: `def sp (X : Name) : Term → Pol`
 *
 * ## 参数
 *   X      类型变量的标识（Lean 里是 Name，这里是 de Bruijn 索引或自由变量编码）
 *   a      arena
 *   t      被检查的类型表达式
 *   argbuf  **调用方提供的**参数表缓冲区（应用串剥离时用）
 *   argc   argbuf 的容量
 *
 * ## 为什么要传 argbuf
 *   不传缓冲区的话，本函数内部就要 `malloc` 或用一个固定大小的 static。
 *   两者都不好：
 *     · `malloc` —— 内核不做堆分配（arena 之外不开新分配）
 *     · `static` —— 不可重入，多线程下错（P-6 的"静态单例"那一类）
 *
 *   ⇒ 调用方提供缓冲区是唯一正确的做法。
 *    **前提**：`argc` 必须 >= 项的最大应用参数个数。
 *     不满足时 `lz2_get_app_args` 返回 `LZ2_APP_ARGS_OVERFLOW`，
 *     而 `sp` **无法报告这个错误**（它的返回类型只有三个值）。
 *   ⇒ 这是本接口的一个**真实缺陷**，记在这里：
 *     要么调用方保证容量（用 `lz2_get_app_num_args` 预先算），
 *     要么把返回类型改成 `Option Pol`（但那会让 `sp` 不再是"全函数"）。
 */
lz2_pol lz2_sp(uint32_t X, const lz2_arena *a, lz2_term t,
               lz2_term *argbuf, uint32_t argc);

/* 被否定的实现（W-12）：只看 X 是否出现，不看位置。
 *
 * **永远不该在生产路径上调用它。**
 * 存在的唯一理由是：W-12 的对拍要证明"错误版与正确版不同"。 */
lz2_pol lz2_sp_wrong(uint32_t X, const lz2_arena *a, lz2_term t);

/* ------------------------------------------------------------------ */
/* 严格正性**判定**（对归纳类型 `Ind` 而言）—— CIC-A2                  */
/* ------------------------------------------------------------------ */

/* ## 与 `lz2_sp` 的分工（**必须先读这一段，否则会写错第二份规则**）
 *
 *   `lz2_sp(X, a, t)` 回答的是**一个类型表达式 `t` 里 X 的极性**，
 *     值域只有 3 个（`pos.h` 的 `lz2_pol`）：ABSENT / POS / NEG。
 *      它**没有** UNKNOWN —— 而 `occurs_free` 有（判不了）。
 *     ⇒ `lz2_sp` 把"判不了"折叠进了 `NEG`（K-5.2 SP-5 的保守侧）。
 *
 *   `lz2_check_positivity(a, ind)` 回答的是**一个归纳类型的声明合不合法**，
 *     值域 4 个（见下）。它要求 **UNKNOWN 可与 NEGATIVE 区分**（P-59：
 *     缺省方向是拒绝，但"为什么拒绝"必须能被诊断）。
 *
 *   ⇒ 两者因此**不是同一个函数的三态版本**：前者判极性，后者判声明。
 *     但后者**不得**重新表达一次正性规则（P-47.1）—— 它的极性核心
 *     `lz2_occ_pol` 与 `lz2_sp` 逐构造子一一对应，而 `lz2_sp` 对 `Ind`
 *     的规则**就是** `lz2_occ_pol` 的投影（`posjudge.c` 里那一行）。
 *
 * ## 值域
 *
 *      LZ2_POS_OK            严格正（可以进签名）
 *      LZ2_POS_NEGATIVE      T 出现在**负位置**（域里）⇒ 拒绝
 *      LZ2_POS_NOT_POSITIVE  T 出现但**不是严格正**（非负失败，见 K-5.10）
 *      LZ2_POS_UNKNOWN       判不了 ⇒ **拒绝**（P-59；消费方转 BAD_REF）
 *
 * ##  P-59 是**类型层面**的纪律，不是返回值层面的
 *
 *   消费方**只能**写 `if (r != LZ2_POS_OK) reject;`。
 *   写成 `if (r == LZ2_POS_NEGATIVE) reject;` 就会把 UNKNOWN 当通过
 *   ⇒ 允许 `Type : Type`。`tests/kernel2/test_cic_positivity.c` 组 D
 *   用"UNKNOWN 的样本必须被拒绝"钉住这条。
 *
 * ## 把结果转成错误码（**唯一的转换点**，消费方不得各写一遍）
 *
 *      LZ_OK            ⇒ LZ_OK
 *      其余三态         ⇒ LZ_E_BAD_REF
 *
 *   为什么不新增错误码：K-8.1 是**封闭枚举**（`term.h:541-549` 有同样的裁定）。
 */
typedef enum {
    LZ2_POS_OK = 0,
    LZ2_POS_NEGATIVE = 1,
    LZ2_POS_NOT_POSITIVE = 2,
    LZ2_POS_UNKNOWN = 3
} lz2_pos_result;

/* 检查：归纳类型 `ind` 的所有构造子参数是否严格正。
 *
 * ## 判据（**逐条对应条文**，详见 `design/kernel/KERNEL.md` §5.6）
 *
 *   ① `ind` 不是 `Ind`（坏句柄 / 别的 tag）            ⇒ UNKNOWN
 *   ② `ctors` 为空**或**形状不合法（`lz2_ind_wellformed`）⇒ UNKNOWN
 *   ③ `indices` 非空（indexed，G2 的 MANUAL 档）        ⇒ UNKNOWN
 *      ⇒ **这就是接口留位**：阶段 B 在这里填"索引位置的正性规则"，
 *        今天的 UNKNOWN 是**能力梯度**，不是缺口（见 K-5.12）。
 *   ④ 对每个构造子的**每一个参数类型**，判 `lz2_occ_pol(ind, ·)`：
 *        ABSENT / POS             ⇒ 该参数通过
 *        NEG                      ⇒ NEGATIVE（T 在负位置）
 *        NONPOS（T 在正位置但非严格正）⇒ NOT_POSITIVE
 *        UNKNOWN（判不了 / 超限）  ⇒ UNKNOWN
 *      **合并取最保守**（UNKNOWN > NEGATIVE > NOT_POSITIVE > OK），
 *      且**不提前返回**（P-32：判据函数不短路，报告第一个 failing 构造子）。
 *
 * ## 返回值的**确定性**（可复现，不是碰巧）
 *
 *   每个构造子的极性**不依赖声明顺序**（它对 `ind` 的子项求值，而子项句柄
 *   都 `< ind`；参数表里不会出现 `ind` 自己 —— 构造时 `table_pre_ok` 保证）。
 *   ⇒ 同一档里"第一个 failing 构造子"由表的正序唯一确定。
 */
/* `self` = “本归纳”的**约定自由变量 id**（`Var(self)` 即 `T`）。
 *
 *  **为什么需要这个参数**：`Ind` 没有名字（`term.h:334-339`），
 * 而 `table_pre_ok` 禁止表元引用表头 ⇒ 参数里**无法**用名字或句柄
 * 指向它自己。⇒ 只能用一个**约定的自由变量 id**（与 `lz2_sp` 的 `X` 同一约定）。
 *
 *  **不给约定**（`LZ2_POS_SELF_ANON`）时：“T 出现在参数里”**无法被认出来**
 *   ⇒ 那是**更宽**的方向 ⇒ 必须给 `UNKNOWN`（= 拒绝），而不是“当作没有 T”。
 *   判据：`test_cic_positivity.c` 组 G。 */
#define LZ2_POS_SELF_ANON ((uint32_t)0xFFFFFFFFu)

/*  **回填 Ind 的正性入口**（）。
 *
 * 回填的 `Ind` 用 **`Ind(ind)` 句柄**引用自己，没有 `self` 变量
 * ⇒ 旧入口的 `self` 参数对它无意义。本入口直接逐 `ind`。
 *
 * 实现上它把 `X = 0x80000000 | ind` 传给旧函数 —— 该值不等于
 * `0` / `ind` / `SELF_ANON` ⇒ 旧函数的三条守卫全部通过。 */
lz2_pos_result lz2_check_positivity_backfilled(const lz2_arena *a, lz2_term ind);

lz2_pos_result lz2_check_positivity(const lz2_arena *a, lz2_term ind,
                                    uint32_t self);

/* 结果 ⇒ 错误码（**唯一转换点**，见上）。 */
lz2_err lz2_pos_to_err(lz2_pos_result r);

/* 结果名（诊断用）。 */
const char *lz2_pos_result_name(lz2_pos_result r);

/* ------------------------------------------------------------------ */
/* spine（应用串）—— 名字无关的纯语法操作                          */
/* ------------------------------------------------------------------ */

/* Lean: `spine t` 的头部（最内层的函数位）。 */
uint32_t lz2_spine_head(const lz2_arena *a, lz2_term t);

/* Lean: `(spine t).2.length` —— 参数个数。 */
uint32_t lz2_spine_nargs(const lz2_arena *a, lz2_term t, uint32_t *overflow);

/* Lean: `spineFold h args` —— 把参数表折回二元 app。 */
lz2_err lz2_spine_fold(lz2_arena *a, lz2_term head,
                       const lz2_term *args, uint32_t n, lz2_term *out);

/* ------------------------------------------------------------------ */
/* etaContract                                                         */
/* ------------------------------------------------------------------ */

/* Lean: `etaContract t` —— `λx. f x`（x ∉ FV(f)）收缩成 `f`。
 *
 * 返回 1 = 可收缩（out 为 f），0 = 不可收缩（对应 Lean 的 none）。
 *
 * 请注意 `posjudge.c` 里的逐构造子对照表与表示层差异说明。
 * ⇒ **这不是 R-INV 的一部分**（它不是正性判定），
 *   放在这个文件里只是因为它与 sp 共享 occurs_free。 */
int lz2_eta_contract(lz2_arena *a, lz2_term t, lz2_term *out,
                     lz2_term *argbuf, uint32_t argc);

/* ------------------------------------------------------------------ */
/* 错版实现（W 系列的对拍需要）—— **不进产品路径**                   */
/* ------------------------------------------------------------------ */
/*  ⚠ 这三个函数**当前没有任何调用者**：产品路径不用它们，判据也不调它们。
 *
 *  "有一个错版"本身不构成对照。一个对照要能示范"正确实现与它不同"，
 *  而那需要一条判据真的去比较两者 —— 这里没有。
 *
 *  关于"它是否真的错"：一次审计报告称 `lz2_pi_level_buggy` 与真正的
 *  `lz2_level_of_pi` 在一个 96×96 的 domain/codomain 网格上输出逐字节相同
 *  ⇒ 不可区分 ⇒ 示范不了任何东西。
 *
 *  **但这条我未能复现，且它与定义处的说明矛盾**：定义处说本函数用 `bod_lvl`
 *  本身，而正确版用 `predOf codTyLvl` —— 若两者真的如此，它们在 `cod >= 1`
 *  且 `dom_lvl(dom) < cod` 时必然给出不同结果。
 *
 *  ⇒ 两种可能：(一) 那条审计结论有误；(二) 正确版实际也用了 `bod_lvl`，
 *    于是定义处的说明才是错的。**在分清之前，不要据此删除这个函数** ——
 *    也不能据此声称它是有效对照。这一步需要实测，而实测尚未做。
 *
 *  另外两个（`lz2_is_prop_wrong` / `lz2_sp_wrong`）尚未做过同样的对比，
 *  因此"它们是否真的不同"也未证实。
 *
 *  ⇒ 三种处置，都未实施：删掉（公开 API 变更，需确认无仓外使用者）；
 *    或给三者各写一条"错版与真版在某些输入上不同"的判据
 *    —— 对 `pi_level_buggy` 而言那条判据会当场变红，而那正是应发生的事。 */

 /* W-7：错误的 isProp 判据（只看 T 是不是 sort 0）。 */
 int lz2_is_prop_wrong(const lz2_arena *a, lz2_term T);

/* W-1 / W-10：错误的 Pi 层级（把 B 的层级当参数）。 */
lz2_level lz2_pi_level_buggy(lz2_level dom_ty_lvl, lz2_level bod_lvl);

/* W-11：不带上下文的 infer。返回 1 = some（out 有效），0 = none。 */
int lz2_infer_no_ctx(lz2_arena *a, lz2_term t, lz2_term *out);

#endif /* LZ2_POSJUDGE_H */

/*  `Const(cid)` 自引用。只接受 `Sort k` / `Const(cid)` / 直接返回本归纳；
 * 其余一律 UNKNOWN（拒绝）。嵌套正性与参数化归纳**不在内**（只会多拒绝）。 */
lz2_pos_result lz2_check_positivity_c(const lz2_arena *a, lz2_term ind, uint32_t cid);
