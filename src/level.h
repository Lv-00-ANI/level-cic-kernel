/* LevelZero 内核 v2 · 宇宙层级
 *
 * 对照 Lean 4：src/kernel/level.h（198 行）/ level.cpp（489 行）
 *
 * ## 照做什么
 *
 *   Lean 的 level 是**结构化的表达式**，不是数字：
 *     inductive level
 *     | zero | succ : level → level | max : l → l → l
 *     | imax | param | mvar
 *
 *   并提供：
 *     · to_offset(l) → (l', k)   把 succ^k l 拆成 (l, k)
 *     · normalize(l)             规范形式
 *     · is_equivalent(l1, l2)    经 normalize 后比较
 *     · is_geq(l1, l2)           任意赋值下 l1 ≥ l2
 *     · is_explicit(l)           是否是显式数（零或 succ 链）
 *
 * ## 改造（我们的场景）
 *
 *   我们的层级**只有具体的自然数**（无 param / mvar —— 那是 N3，前端负责）。
 *   ⇒ 表示就是一个 unsigned int。
 *   ⇒ to_offset / normalize / is_equivalent / is_geq 全部退化成整数运算。
 *
 *   **但保留 Lean 的接口形状**，因为这些函数是"判定的唯一位置"（D-3）：
 *     lz2_level_of_pi()      ← 对应 Lean 的 mk_imax / infer_pi 的层级部分
 *     lz2_dom_lvl()          ← K-2.8 的 dom_lvl(Prop) = const 1
 *
 * ## 不照做
 *
 *   · imax 构造子（N-4）。**注意**：Lean 有 imax（level.h:24,30），
 *     但它的 mk_imax 内部就在做两分支化简（level.cpp:105-116）。
 *     我们不提供这个语法构造，只保留 K-2.8 的两分支规则。
 *   · param / mvar（N3：赋值与求解在前端）
 */
#ifndef LZ2_LEVEL_H
#define LZ2_LEVEL_H

#include "theta.h"   /* ★ ARCH-M1-01：`lz2_theta` 已下沉到 theta.h（M1 层）。
                     *   修前这里只能写前置声明，而 `level.c` 又得
                     *   include `infer.h` 才能拿到 `_depth` / `_lookup_ex`
                     *   ⇒ M1 → M8 的真实边。现在它完全消失。 */

/* 层级就是自然数：0 = Prop，n+1 = Type n */
typedef unsigned int lz2_lvl;

/* ⚠ **这两个不进 config.h**（它们不是"可调阈值"）：
 *
 *   它们是 K-2.8 的**语义定义**，不是容量/预算：
 *     "Prop 是第 0 级" / "Type 0 是第 1 级" 是**规则的一部分**。
 *
 *   判据（P-51.5）：
 *     可调阈值  → 改它只改行为边界，不改分支  → 进 config.h
 *     语义定义  → 改它**改变分支结构**本身        → **不进**
 *
 *   ⇒ 若把 `LZ2_LVL_PROP` 改成 1，`lz2_dom_lvl` 的 Prop 特判就全错 ——
 *     那是**改变逻辑**，不是改阈值。 */
#define LZ2_LVL_PROP 0u
#define LZ2_LVL_TYPE0 1u

/* **D-3 判据具名、只此一处** —— K-2.8 的 dom_lvl
 *
 *   Π-2:  Sort(Π) = max(dom_lvl(A), w)
 *   dom_lvl(Prop) = const 1     ← 这一行就是它在代码里的唯一位置
 *   dom_lvl(Type n) = n
 *
 * 旧实现把这条散在三处，R2-01 的 Pi 层级 9/9 全错就是这个后果。 */
lz2_lvl lz2_dom_lvl(lz2_lvl level_of_domain);

/* **层级的后继 —— 全内核唯一的层级 `+1` 处**（P-47.1 / LVL-OVF）

 *   `lz2_lvl` 是 `unsigned int`，`0xFFFFFFFF` 的后继无法表示。
 *   ⇒ 本函数是**唯一**允许对层级做 `+1` 的地方。
 *
 *   契约：
 *     能表示   ⇒ `*ok = 1`，返回 `l + 1`
 *     无法表示 ⇒ `*ok = 0`，返回 `0`（**调用者必须检查 `*ok`**）
 *   `ok` 可为 NULL（调用者确定不会溢出时）。
 *
 * ## 为什么要有它（`[实测]`，2026-11 的 LVL-OVF）
 *
 *   修前全仓有 **4 处**裸 `+1u` 作用在层级上：
 *
 *       infer.c   inf_sort                   ← 已就地修（本轮也改走本函数）
 *       infer.c   inf_ind_step               ← 回绕
 *       infer.c   inf_sig_tail_level         ← 回绕
 *       posjudge.c lz2_infer_no_ctx          ← 回绕（**在产品构建里**，不在 #ifdef 内）
 *
 *   `[实测]` 构造一个签名里提到 `Type_(MAX-1)` 的归纳类型：
 *
 *       内核判 **YES**，推出的宇宙 = `0x00000001`（回绕）
 *       饱和模型应为        `0xFFFFFFFE`
 *   ⇒ **一个提到最大层级的归纳被认证成 `Type 0`**。
 *
 *   逐点加守卫只能把洞一个个堵上 —— 而"下一个 `+1`"会在别处长出来。
 *   ⇒ 把边界收在**一个函数**里，让裸 `+1` 根本没地方写。
 *
 * ## 为什么不在 `lz2_sort` 里拒 `LZ2_LVL_MAX`
 *
 *   因为 `Sort MAX` **必须可构造** —— 它是 `Sort (MAX-1)` 的类型
 *   （`infer(Sort (MAX-1)) = Sort MAX`）。拒掉它会让最大层级的项无法存在。
 *   ⇒ 边界不在构造子，在**后继**。
 */
#define LZ2_LVL_MAX 0xFFFFFFFFu
lz2_lvl lz2_level_succ(lz2_lvl l, int *ok);

/* K-2.8 的两分支规则：
 *
 *   Π-1  cod_sort == 0 (Prop)  ⇒  Sort(Π) = 0
 *   Π-2  cod_sort == w         ⇒  Sort(Π) = max(dom_lvl(dom_sort), w)
 *
 * 这是 **Pi 层级判定的唯一位置**。 */
lz2_lvl lz2_level_of_pi(lz2_lvl dom_sort, lz2_lvl cod_sort);

/* **P-47.2 的封装**：从 "A 的类型" 与 "B 的类型" 直接算出 Π 的类型层级。
 *
 *   A_ty / B_ty 是 **类型项**（如 `Sort 2`），不是层级。
 *   内部做：`sort_level(A_ty)` → `sort_level(B_ty)` → `lz2_level_of_pi`
 *
 * **为什么要它**（P-17 的教训）：
 *
 *   旧写法是 `infer.c` 自己取 `sort_level`、自己决定减不减 1、
 *   再调 `lz2_level_of_pi`。
 *   ⇒ `infer.c` **重新表达了** "dom_sort 是什么"这件事。
 *   ⇒ 它的理解与 `lz2_level_of_pi` 的参数语义漂移 ⇒ P-17。
 *
 *   现在用这个封装：`infer.c` 里**不再出现** `dom_sort` / `cod_sort` / "减 1"。
 *   ⇒ 由 `tools/check_dup.py` 的 grep 卡口保证（`dom_sort` 在 infer.c 里出现 0 次）。
 *
 * 返回：LZ_OK 表示 `*out` 有效；
 *         LZ_E_STUCK 表示 `A_ty` 或 `B_ty` 不是 `Sort`（不是类型）。 */
lz2_err lz2_level_of_pi_of_types(const lz2_arena *a,
                                 lz2_term A_ty, lz2_term B_ty,
                                 lz2_lvl *out);

/* **CIC-C2 工包 2**：类型项本身是 `Var` 时，Π 的 cod 层级怎么定。
 *
 * 语义与**终止性论证**见 `level.c` 的实现注释。要点：
 *
 *   沿「层 i → 该层类型项」的链走，**只允许 `j < i`**（严格下降，良基），
 *   取所有可达宇宙层级的 **max**；`j >= i`（向上 / 自指 / 环）⇒ `LZ_E_STUCK`。
 *
 * `layer` 是"那个 `Var` 指向 Θ 的第几层"（0 = 最内层，与 `lookup_ex` 同序）。
 * `scratch` 由**调用者**提供（Θ 不透明、内核不带堆），容量须 `>= 2 * depth`。
 *
 * 为什么在 level.c 而不在 infer.c：P-47.2 —— 层级规则只此一处。 */
lz2_err lz2_level_of_pi_of_var_layer(lz2_arena *a, const lz2_theta *th,
                                     uint32_t layer, uint32_t *scratch,
                                     uint32_t n_scratch, lz2_lvl *out);

/* Lean 的 to_offset：把 succ^k l 拆成 (l, k)。
 * 我们的表示下：offset = l，base = 0。为接口完整性保留。 */
void lz2_to_offset(lz2_lvl l, lz2_lvl *base, unsigned *k);

/* Lean 的 normalize：我们的表示已经是规范形式，直接返回。 */
lz2_lvl lz2_level_normalize(lz2_lvl l);

/* Lean 的 is_equivalent：经 normalize 比较。 */
int lz2_level_equiv(lz2_lvl l1, lz2_lvl l2);

/* Lean 的 is_geq：任意赋值下 l1 ≥ l2。 */
int lz2_level_geq(lz2_lvl l1, lz2_lvl l2);

/* 序（用于诊断与排序，不参与判定） */
int lz2_level_lt(lz2_lvl l1, lz2_lvl l2);

#endif /* LZ2_LEVEL_H */
