/* LevelZero 内核 v2 · 批量代入（公开接口）
 *
 * 对照 Lean 4：instantiate.cpp（249 行）
 *
 * ## 为什么单独成文件
 *
 * Lean 的 instantiate 是独立模块（`instantiate.h/.cpp`），
 * 因为**三处都要用**：
 *   · whnf 的 β（type_checker.cpp:512）
 *   · infer 的 App 分支（B[x := a]）
 *   · inductive 的递归子生成
 *
 * 旧实现（src/kernel）把替换写在 reduce.c 里，infer 需要时只能自己再写一遍
 * —— 那是"同一语义两处实现"的来源之一。
 *
 * ⇒ 本模块是**唯一的代入实现**（D-3 判据）。
 */
#ifndef LZ2_SUBST_H
#define LZ2_SUBST_H

#include "term.h"

/* 批量代入。
 *
 * 在**当前层**（offset = 已进入的 binder 层数）把索引在 [offset, offset+k) 的变量换掉：
 *   Var(i), i <  offset        ⇒ 不动（它是**当前 binder** 的变量）
 *   offset <= i < offset+k     ⇒ lift(args[i - offset], offset)
 *   Var(i), i >= offset + k    ⇒ Var(i - k)
 *
 * ⚠️ **R478 修正（审核 #477 实测）**：旧行写的 `args[k-1-i]` 是**错的**，与下面
 * "与实现一致" 的两行互相矛盾；实测：`Var(1), k=2, [C5,C7] -> Const(7)`（错公式会得 C5）。
 *
 * **args 的顺序**：args[0] 对应**最内层**的绑定（即 Var(0)），
 * args[k-1] 对应最外层（Var(k-1)）。
 *
 * 这与 Lean 的 `instantiate(a, start=0, n, subst)` 一致 ——
 * Lean 的 subst[vidx - s1]，vidx=0 时取 subst[0]。
 *
 * 例：((λx.λy.x) X) Y
 *   whnf 剥两层 λ，args = [Y, X]（**倒序**，因为 Lean 用 get_app_rev_args）
 *   body = Var1（x）
 *   1 < 2 ⇒ 取 args[2-1-1] = args[0] = Y？ ✗
 *
 *   **注意**：上面这个例子说明 args 的顺序必须与 vidx 的语义一致。
 *   Lean 的 get_app_rev_args 给 [an,…,a1]，
 *   而 `((λx.λy.x) X) Y` 的 an=Y, a1=X ⇒ rev=[Y,X]
 *   body 里 x 是 Var1（在 λx.λy 内）
 *   Lean: subst[vidx - s1] = subst[1] = X ✓
 *
 *   ⇒ 所以规则是 `args[vidx - s1]`，不是 `args[k-1-(vidx-s1)]`。
 *   ⇒ 本接口约定：args 是 **Lean 的 rev 顺序**（args[0] = 最外层参数 an）。
 */
lz2_err lz2_subst_var(lz2_arena *a, lz2_term body, uint32_t k,
                      const lz2_term *args, lz2_term *out);

/* 提升：把 t 里**自由**的 Var 索引全部 +d（受绑定遮蔽的不动）。
 *
 * 这是 de Bruijn 表示下唯一正确的「进入一层绑定」操作：
 *
 *   在 `k` 层绑定之内，一个绑定的索引从 `i` 变成 `i + k`。
 *   ⇒ 把一个**开放项**放进更深的 `d` 层绑定之下时，它的自由索引必须 +d。
 *   ⇒ **常量不是变量**：`Const c` 没有索引，lift 不动它（回调只碰 Var）。
 *
 * **为什么它是公开函数**（P0-8）：`lz2_theta_push_ex` 要把类型项放进新的
 * 一层绑定之下，必须调用它。lift 以前是 `subst.c` 里的 static `lift_cb`，
 * 没有公开入口 ⇒ Θ 只能原样存 ⇒ **依赖类型静默错位**。
 *
 * **为什么它必须走 `lz2_rewrite`**（K-7B.1）：全内核只有一处结构遍历。
 * 这里**不允许**另写一份递归。
 *
 * ## ★ REFACT-01 / P1：`d == 0` 是**恒等**，且**不分配**
 *
 * 出处：[Agda `Substitute/Class.hs`](https://github.com/agda/agda/blob/master/src/full/Agda/TypeChecking/Substitute/Class.hs#L174-L178)
 * `liftS 0 rho = rho`、`composeS rho IdS = rho`。
 * 移植到 C 就是本函数的**第一行判断**：
 *
 *     if (d == 0u) { *out = t; return LZ_OK; }   ← `subst.c`，**不碰 arena**
 *
 * 为什么它必须是**契约**而不是优化：`lz2_theta_lookup_ex` 在 `i == 0`
 * （最内层）时直接返回原句柄 —— 那条路径的正确性就建立在这里
 * （"位移 0 ⇒ 拿到的就是存进去的那个项"）。若哪天有人把短路删掉，
 * 结果**仍然正确**（rewrite 对 0 位移是恒等），所以**没有任何测试会红**
 * ⇒ 这正是必须写进头文件的那种前提。
 *
 * ⚠ 不要因为"已经实现了"就把这条删掉：`[实测]` 它**曾经只在** `infer.c`
 * 的 `i == 0` 分支里（局部短路），对所有其它以 0 调用的地方不起作用。
 *
 * ## 判据（PORT-01 / A1，`tools/py/gen_a1_shortcircuit.py`）
 *
 * 上面那句"若删掉**没有任何测试会红**"在 2026-11 之前是真的。
 * 现在不成立了 —— 这条契约由三层判据守着：
 *
 *   ① **形状**：`lz2_lift` / `lz2_lower` 的本体里，逐字那一行必须在
 *      `lz2_rewrite(` **之前**（短路在，且真的短路）。
 *   ② **句柄**：`d == 0` ⇒ `*out == t`（是**同一个**句柄，不是等价副本）。
 *   ③ **不分配**：`d == 0` 前后 `a->nterms` 不变；对照 `d == 1` **必须**分配
 *      （否则"不分配"这条断言是空的 —— d 被忽略也会让它通过）。
 *
 * ⇒ 三层的分工：① 管文本，③ 管行为。只做 ① 的话，把判断挪进 `lift_cb`
 *   就能绕过；只做 ③ 的话，"不分配但遍历"（省一次 rewrite 的拷贝）看不出来。
 * ⚠ **诚实边界**：②③ 证明的是 `d == 0` 这一条路径，**不是**"lift 整体正确"。
 *   lift 的整体正确性由 `lz2_rewrite` 的判据与 `test_regress_round2` 承担。 */
lz2_err lz2_lift(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out);

/* 下降：`lz2_lift` 的**逆**（把自由的 Var 索引 −d）。
 *
 * 它与 lift 是**同一个** de Bruijn 换视角操作的两个方向：
 *
 *     lift(t, +1)   进入一层绑定
 *     lower(t, −1)  离开一层绑定
 *
 * **P0-11 为什么要它**：`inf` 在扩展 Θ 之前读 `cod` / `bod`，
 * 扩展后它们的视角变了；推完之后得到的结果又回到旧视角
 * （因为它要和 `dom` 一起构成 Π）。⇒ 一进一出，两个方向都要。
 *
 * ⚠ **前提**：`t` 里的自由 Var 索引都 >= d。若出现 `Var i`（i < d），
 *   它指向"外面"，不属于本次下降的范围 —— 这种项不是合法的下降输入。
 *   本函数**不报错**，因为 `lz2_rewrite` 的回调签名没有错误通道；
 *   调用方（`inf_pi` / `inf_lam`）由 construction 保证前提成立。
 *   ⇒ 这是**已知的窄边界**，登记在 EXTERNAL-REVIEW-FOLLOWUP.md 的 P0-11。
 *
 * ## `d == 0` 同样在本体里短路（与 `lz2_lift` **同一个**判据守着）
 *
 *     if (d == 0u) { *out = t; return LZ_OK; }   ← `subst.c`
 *
 * 为什么不写成"由 `lz2_lift` 的说明类推"：那样的话它就是**读者要自己推导**
 * 的一条前提。⇒ 判据里 `lz2_lower` 是**单独一项**（`gen_a1_shortcircuit.py`
 * 的 `SHAPE` 表有两条）。 */
lz2_err lz2_lower(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out);

/* ★ **R283/R284（审核 #20 的 P2）**：该项在深度 `depth` 下是否**没有自由 Var**。
 * 用途：闭项的 `lift` 是恒等 ⇒ 调用者可以省掉那份副本（不改 `lz2_lift` 的契约）。
 * `*budget` 是节点预算；耗尽 ⇒ 返 0（"未证明闭"），调用者退回普通路径。 */
int lz2_term_is_closed(const lz2_arena *a, lz2_term t, uint32_t depth, uint32_t *budget);

#endif /* LZ2_SUBST_H */

/* R420: binder-aware "does `t` mention Var k" (conservative on table-bearing shapes). */
int lz2_mentions_var(const lz2_arena *a, lz2_term t, uint32_t k);
