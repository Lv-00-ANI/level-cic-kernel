/* LevelZero 内核 v2 · 测试期望的权威来源
 *
 * ## 为什么需要这个文件
 *
 * 本项目已发生**三次同类错误**，全部是"我手算期望值算错了"：
 *
 *   1  de Bruijn 构造错（λx.λy.y 的体该是 Var0，我写成 Var1）
 *   2  m 超过 k 越界
 *   3  infer(Π(Type1,Type5)) 我写 Sort 5，实际 Sort 6
 *
 * **三次都是"我算错了，实现是对的"。**
 *
 * 根因是结构性的：
 *   实现      有编译器 → 类型错、未定义行为会被抓
 *   测试期望  **没有任何东西检查** → 算错了就永远错，
 *             而且要等实现"看起来也不对"才发现
 *
 * ## 补法（A + B）
 *
 *   A  **公式化期望**：能用规范公式表达的，用公式算，不手算
 *      · K-2.8 的 Π 层级   → lz2t_expect_pi_level
 *      · 极性代数          → lz2t_expect_oplus / lz2t_expect_otimes
 *      · de Bruijn 索引    → lz2t_var_index（按"第几层绑定"查）
 *
 *   B  **独立第二实现**：不能用公式的（归约结果），用名字路径算
 *      · 已由 ne_crosscheck 承担
 *
 *   C（不采用）用 Lean 算期望 —— 只覆盖已形式化的部分，覆盖率太低
 *
 * ## 一个必须承认的弱点
 *
 * 补法 A 的公式来自 K-2.8 的**同一份规范**，所以如果规范本身错了，
 * 公式和实现会一起错。这是 A 的固有限制。
 *
 * ⇒ 补 A 的资金来自：**A 消除的是"心算错"，不是"规范错"。**
 *   后者要靠 B（独立实现）与 L5（形式化）。
 */
#ifndef LZ2_TEST_EXPECT_H
#define LZ2_TEST_EXPECT_H

#include "term.h"
#include "level.h"

#ifdef LZ2_TEST_BUILD

/* ------------------------------------------------------------------ */
/* A-1  层级：K-2.8 的公式化                                        */
/* ------------------------------------------------------------------ */

/* 从「域的层级」与「余域的类型层级」算出 Π 的类型层级。
 *
 * 输入是**规范里写的量**，不是"我算出来的数"：
 *   dom_lvl      K-2.8 里的 dom_lvl(A)
 *   cod_ty_lvl   B 的**类型**的层级（B : Sort cod_ty_lvl）
 *
 * 内部直接复用 lz2_level_of_pi —— **注意这是 A 的弱点**：
 * 公式与实现共用同一个函数，若该函数错，两者一起错。
 * 所以本函数只用于「消除心算」，不用于「验证公式」。
 * 验证公式要靠 test_level（直接对照 K-2.8 的表格）+ Lean。 */
lz2_lvl lz2t_expect_pi_level(lz2_lvl dom_lvl, lz2_lvl cod_ty_lvl);

/* 从「A 自身是 Sort 几」直接给出 dom_lvl。
 * 这是 K-2.8 的 dom_lvl 定义，写成测试侧的名字。 */
lz2_lvl lz2t_expect_dom_lvl_of_sort(lz2_lvl sort_of_A);

/* 从「B 自身是 Sort 几」给出 B 的类型层级。 */
lz2_lvl lz2t_expect_cod_ty_lvl_of_sort(lz2_lvl sort_of_B);

/* 组合：从 A、B 各自的 Sort 层数，直接给出 infer(Π A B) 应有的层级。
 *
 *   expect_pi(sa, sb)  ≡  lz2_level_of_pi(dom_lvl_of_sort(sa),
 *                                          cod_ty_lvl_of_sort(sb))
 *
 * 测试写：
 *   ck(is_sort_n(a, ty, lz2t_expect_pi(2u, 6u)), "...");
 * 而不是：
 *   ck(is_sort_n(a, ty, 6u), "...");   ← 心算，可能错
 *
 * **用这个函数时，测试不必知道结果是几** —— 这正是 A 的价值。 */
lz2_lvl lz2t_expect_pi(lz2_lvl sort_of_A, lz2_lvl sort_of_B);

/* ------------------------------------------------------------------ */
/* A-2  极性代数                                                    */
/* ------------------------------------------------------------------ */

typedef enum { LZ2T_POL_ABSENT = 0, LZ2T_POL_POS = 1, LZ2T_POL_NEG = 2 } lz2t_pol;

/* K-5.6 的 ⊕（同位置多次出现）
 *   Absent ⊕ x = x
 *   Pos ⊕ Pos  = Pos
 *   Neg ⊕ Neg  = Neg
 *   Pos ⊕ Neg  = Neg（冲突保守） */
lz2t_pol lz2t_expect_oplus(lz2t_pol a, lz2t_pol b);

/* K-5.6 的 ⊗（嵌套极性）
 *   Absent ⊗ x = Absent
 *   x ⊗ Absent = Absent
 *   Pos ⊗ x    = x
 *   Neg ⊗ x    = flip(x) */
lz2t_pol lz2t_expect_otimes(lz2t_pol a, lz2t_pol b);

lz2t_pol lz2t_expect_flip(lz2t_pol p);

/* ------------------------------------------------------------------ */
/* A-3  de Bruijn 索引                                              */
/* ------------------------------------------------------------------ */

/* 按"第几层绑定（0 = 最内层）"查它在给定栈深下的索引。
 *
 *   lz2t_var_index(depth, which)  ≡  depth - 1 - which
 *
 * 例：栈深 2（λx, λy），which=0 是 y ⇒ 索引 1？不对 ——
 *     最内层是 y，它在 λy 的体内是 Var0。
 *     depth=2, which=0 ⇒ 2-1-0 = 1 ✗
 *
 * **正确**：栈里依次是 x(0), y(1)，sp=2。
 *   y = 最内层 = Var0 ⇒ 索引 = sp - 1 - which = 2-1-0 = 1 ✗
 *
 * 再想：栈 names[0]=x, names[1]=y，sp=2。
 *   lookup_idx(ns, i) = names[sp-1-i]
 *   i=0 ⇒ names[1] = y  ✓（Var0 是 y）
 *   i=1 ⇒ names[0] = x  ✓（Var1 是 x）
 *   ⇒ **索引 i 就是 i**，不需要换算。
 *
 * 反过来说，"第 which 层绑定（0=最内）"的索引就是 which。
 * ⇒ 本函数只是为了让测试写 `lz2t_var_index_for(1)` 而非裸 1。
 * ⇒ **它的价值在于强制测试说明是"哪一层"，而不是一个数字。** */
uint32_t lz2t_var_index_for(uint32_t which_layer_from_inside);

#endif /* LZ2_TEST_BUILD */

#endif /* LZ2_TEST_EXPECT_H */
