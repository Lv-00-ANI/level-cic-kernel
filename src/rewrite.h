/* LevelZero 内核 v2 · 唯一遍历引擎
 *
 * 对照 Lean 4：src/kernel/replace_fn.h:100-162（replace_rec_fn）
 *
 * ## 照做什么
 *
 *   Lean 的内核只有**一处**"按节点改写"的引擎：
 *     replace_rec_fn::apply(e, offset)
 *     · 先问 f(e, offset)：若返回 Some，就用它（不再往下走）
 *     · 否则按 kind 分派，递归处理子项，再 update_* 重建
 *     · 绑定子（Pi/Lam）的体用 offset+1，域用 offset
 *
 *   全内核其余所有"走项"的操作都是它的实例：
 *     instantiate / lower_loose_bvars / has_loose_bvar / abstract …
 *
 * ## 改造（因为禁递归）
 *
 *   Lean 用 C++ 递归 + 栈。我们用**显式栈**，但保持同样的语义：
 *     · offset 在进入绑定子时 +1
 *     · f 返回 Some 时短路
 *     · 缓存（可选）
 *
 *   这是本项目唯一一处需要"自己发明栈协议"的地方。
 *   旧实现（src/kernel）有**五套**手写栈协议，栈深常量四个
 *   （4096 / 1024 / 1024 / 256），8 个 bug 里 4 个来自这里。
 *   ⇒ 现在只有一套。
 *
 * ## 不照做
 *
 *   · 循环引用计数（我们用 arena）
 *   · MData / Proj / Let / Lit / FVar / MVar（HARD-6 只有六个）
 *   · 递归（见上）
 */
#ifndef LZ2_REWRITE_H
#define LZ2_REWRITE_H

#include "term.h"

/* 遍历的最大深度见 term.h 的 LZ2_MAX_STRUCT_DEPTH。
 * 旧实现有四个不同的栈深常量（4096/1024/1024/256），那是 bug 的来源之一。
 * ⇒ 新实现只有**一个**。 */

/* 回调：对项 e（在 offset 层绑定内）返回替换结果。
 *
 *   has_result = 0  ⇒ 继续往下走
 *   has_result = 1  ⇒ 用 *out 取代 e，不再往下
 *
 * offset = 层数（进入 Pi/Lam 的体时 +1）。
 * 这正是 Lean 的 `f(e, offset)` 语义。 */
typedef struct lz2_rewrite_result {
    int      has_result;
    lz2_term out;
} lz2_rewrite_result;

typedef lz2_rewrite_result (*lz2_rewrite_fn)(void *ctx,
                                             const lz2_arena *a,
                                             lz2_term e,
                                             uint32_t offset);

/* 遍历并改写。
 *
 * 输入 e，输出 *out（可能与 e 相同）。
 * 返回 LZ_OK / LZ_E_DEPTH_EXCEEDED / LZ_E_ARENA_FULL / LZ_E_INTERNAL。
 *
 * **这是全内核唯一一处递归结构遍历。**
 * 任何"要对所有子项做点什么"的需求，都必须走这里（K-7B.1）。 */
lz2_err lz2_rewrite(lz2_arena          *a,
                    lz2_term            e,
                    lz2_rewrite_fn      f,
                    void               *ctx,
                    lz2_term           *out);

/* 简化入口：不做改写，只问"某个性质对所有子项是否成立"。
 * （Lean 的 for_each_fn.h 的对应物） */
typedef lz2_err (*lz2_visit_fn)(void *ctx, const lz2_arena *a,
                                lz2_term e, uint32_t offset);

lz2_err lz2_for_each(lz2_arena     *a,
                     lz2_term       e,
                     lz2_visit_fn   f,
                     void          *ctx);

/* ★★ **R697（审核 #694 的 D2）** —— **`LZ_E_DEPTH_EXCEEDED` 混了两件不同的事**，而且"深度上限"**不是深度**。
 * 审核实测的有效阈值（结构层数）：
 *
 *     形状                          最深 OK    铟住它的是什么
 *     左深 `App`（嵌 `fn`）          127         帧数闸 `sp >= MAX*LZ2_FRAMES_PER_LEVEL`
 *     右深 `App`（嵌 `arg`）         **254**     同上（每层只压 1 个帧）
 *     `Pi`/`Lam` 链                  **254**     同上
 *     `LetIn` 链（嵌 `bod`）         192         上面的帧数闸
 *     `Fix` 链（嵌 `F`）/（嵌 `A`）    96 / 51     上面的帧数闸
 *     `Case` 嵌**分支表**            **8**       **C 重入闸 `depth > 8u`**
 *     `Case` 嵌 `scrutinee`/`motive`  254 / 127   帧数闸
 *     `Construct` 嵌 `args`         **8**       C 重入闸
 *     `Ind` 嵌三表                   **8**       C 重入闸
 *
 * ⇒ 两件事被同一个错误码报出：(i) **结构太深**；(ii) **表元重入让引擎多层进入**（真正的约束是 C 栈，
 *   不是项的形状）。后者会**误拒合法项**：审核实测 **8 层嵌套 `match` 可以，9 层就 `DEPTH_EXCEEDED`**，
 *   而那个项的结构深度才 9。
 *
 * **调用者应当知道的**：收到 `LZ_E_DEPTH_EXCEEDED` 时**不能**据此断定"项太深"。
 * 修法（已登记为 D2）：把两套闸换成"每构造子层 +1 的 `depth` 计数 + 独立的、具名的 C 重入保护"；
 * `test_limits` 的二分起点已从 `lo = LZ2_MAX_STRUCT_DEPTH` 改为 **0**（旧区间 `[128,512]` 永远测不到
 * 低于常量的阈值 ⇒ **假绿**，R697 修）。 */

#endif /* LZ2_REWRITE_H */
