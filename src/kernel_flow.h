/* LevelZero 内核 v2 · 总流程（§7A.4 的 L4 / K-7A.12）
 *
 * ============================================================================
 * 这个文件是什么
 * ============================================================================
 *
 * 它是内核对**对象系统**的唯一封装面。按 §7A.4 的分层：
 *
 *   L2 判定业务     infer.c / conv.c / argcheck.c        （业务逻辑）
 *   L4 总流程       **本文件**                            （只编排，无业务）
 *
 * ## 它只做五件事（K-7A.12 的"可以做"清单）
 *
 *   ① 拥有 `lz2_env` 的装配起点（**唯一**装配点）
 *   ② 拥有 Θ / Δ / fuel 的生命周期：创建、借用、归还、失败回滚
 *   ③ **每次顶层调用前清 Δ**（R-δ-ONCE 的"一次调用"边界在这里定义）
 *   ④ 归一 Verdict 的形状（原样透传 —— 本内核的三态不给调用者打折）
 *   ⑤ 提供具名入口：check / infer / conv
 *
 * ## 它**不**做什么（K-7A.9 的五条硬禁令）
 *
 *   ✗ 任何 `switch (…->tag)`         ✗ 任何 `LZ2_T_*`
 *   ✗ 任何节点字段访问               ✗ `lz2_get` / `lz2_arena_*` 直调
 *   ✗ 任何"判定结果由本文件算出"
 *
 *   ⇒ 判据：`tools/check_flow_purity.py`（**已实现并注册进 `check_all` 的 CHECKS**；
 *   但它守的是"文件里有没有那几串字符"，不是"能力" —— 见下方"已知缺口" ③）。
 *
 * ============================================================================
 * 已知缺口（诚实登记，按 §7A.4.5 的同一格式）
 * ============================================================================
 *
 * ① `lz2_kernel_conv` 的 R-PI **窄于** `infer` 内部那次 conv。
 *    原因：proof-irrelevance 需要 `type_of` / `is_prop` 两个回调，而它们
 *    实现在 `infer.c` 的 `static` 里（`inf_conv_type_of` / `inf_conv_is_prop`），
 *    外部拿不到。本文件传 **NULL 回调** ⇒ 只剩结构比较。
 *
 *    `[方向安全性]` `conv.h` 的契约逐字写着：
 *        「A fake hook can only make conv NARROWER, never wider」
 *    ⇒ NULL 回调**不会产生假 YES**（这是唯一关乎可靠性的方向）。
 *
 *    ⚠ **但"更严格"这个说法是错的**（`[实测]`，对抗性审核 agent-9 的 D4）：
 *      在**同一预算**下，NULL 回调在 `conv.c:1027` 就返回（**0 消耗**），
 *      而完整 hooks 会先扣 3–4 单位、可能因此给 `INC/CUT_FUEL`。
 *      实测：`conv(Pi^12 相等对, fuel=1)` ⇒ NULL 给 **YES**、完整给 **INC**。
 *      ⇒ 那是"**更果断**"，不是"更严格"。
 *      两者不矛盾：`never wider` 说的是"**不会假 YES**"（成立），
 *      "更严格"说的是"答案集合更小"（**不成立**）。
 *    ⇒ 正确的表述：**它只会漏判相等，不会误判相等。**
 *
 *    ⚠ 要消除这个缺口，唯一正确的做法是把那两个回调从 `infer.c` 的
 *      `static` 提升成 `infer_int.h` 里的内部接缝 —— 那是 M8 的**公开头**
 *      搬家，影响面在 `argcheck.c`，登记为后续工单（**不在本轮**）。
 *
 * ② `infer.c` 里仍有 **4 处**逐字相同的 `lz2_conv_hooks` 装配
 *    （`872–877` / `1278–1282` / `2493–2496` / `3651–3656`）。
 *    本文件是**新增的**第五个装配点，**没有**消掉那 4 处 ——
 *    消它们要重构 `infer.c`（把 hooks 装配收进一个 `static` helper），
 *    那是**行为等价的重构**，本轮不做（避免与进行中的其它改动互相干扰）。
 *
 * ③ `check_flow_purity.py` **已存在**（2026-11）并注册进 CHECKS。
 *    但它有**已知的根本盲区**（对抗性审核实测，40 个探针 22 个绕过）：
 *      · 把 `switch` 搬进另一个 TU（非 `*_flow.c`）⇒ 完全绕过
 *      · `term.h` 把 `struct lz2_tnode` **完全公开** ⇒ `a->terms[t].tag`
 *        不需要 `lz2_get` 也能读 tag（实测编译通过）
 *      · 手写 `extern` 声明可绕开 `*_int.h` 禁令（`infer.h` 又公开了 `inf_ctx`）
 *      · 一个**空的** `foo_flow.c` 就能废掉"空集不得通过"的守卫
 *    ⇒ **它守的是字面，不是分层。** 换机制（链接期符号白名单 / TU 级 include 图）
 *      才是正解，登记为后续工单。
 */

/* ==== FLOW CONTRACT（I-3；判据 tools/check_flow_semantics.py / 规则见 design/kernel/LAYERS.md）====
 * FLOW kernel_flow
 * 输入域     `lz2_kernel *k`（由 `lz2_kernel_init` 构造、调用者拥有）＋同一 arena 里的项 `t`/`T`/`u`/`v`；`env` 可为 NULL（空环境语义，**不是**错误路径）
 * 输出域     三态 `lz2_verdict`：YES = 判定成立；NO = 确定不成立；INC = 本次判不了（**不得**折成 NO）；`check`/`infer` 另经 `lz2_kernel_fuel_spent` 报消耗步数
 * 失败方式   参数错或 Θ 初始化失败 ⇒ `LZ_E_INTERNAL`（后者透传其原码）；预算耗尽 ⇒ INC ＋ `LZ2_CUT_FUEL`；查不到常量 ⇒ INC ＋ `LZ2_CUT_LOOKUP`。**无静默跳过**
 * 组合语义   编排（非 pipeline）—— 有生命周期与补偿：每次顶层调用前清 Δ、Θ 的创建与失败回滚、fuel 的借用与归还
 * 不变量     任何入口返回后 `lz2_kernel_delta_depth(k) == 0`（K-3.5）；`k` 的预算**初值**不被任何入口改写；本文件不隐式清 Θ
 * ============================================================================================ */
#ifndef LZ2_KERNEL_FLOW_H
#define LZ2_KERNEL_FLOW_H

#include <stddef.h>
#include <stdint.h>

#include "conv.h"
#include "infer.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"

/* 总流程上下文（**不透明** —— K-7A.3）。
 *
 * 调用者拿不到它的字段 ⇒ 改不了 Δ / fuel / Θ 的内部状态，
 * 只能经由下面的具名函数。这是"生命周期归总流程所有"的**类型强制**。 */
typedef struct lz2_kernel lz2_kernel;

/* 控制块的字节数（不透明 ⇒ 与 `lz2_obj_pool_sizeof` 同形）。 */
size_t lz2_kernel_sizeof(void);

/* 在调用者提供的缓冲区上就地构造（8 字节对齐；不满足 ⇒ NULL）。 */
lz2_kernel *lz2_kernel_placement_new(void *buf);

/* 初始化。
 *
 *   `a`        项 arena（调用者拥有；本文件**不**分配项）
 *   `env`      Γ 的四回调（调用者装配；可为 NULL ⇒ "空环境"）
 *   `th_buf`   Θ 的存储（**`LZ2_THETA_MAX_BYTES` 字节**，8 对齐）。
 *             ⚠️ R537：旧写「用 `lz2_theta_sizeof()` 量」—— 那个符号**只在测试构建里存在**，
 *             产品调用者照着做会得 `undefined reference`。产品侧用前定义宏。
 *   `th_types` / `th_names` / `th_cap`  Θ 的两张表
 *
 * 成功 ⇒ `LZ_OK`；参数错 ⇒ `LZ_E_INTERNAL`；Θ 初始化失败 ⇒ 透传其错误码。
 *
 * ⚠ `env` 可以为 NULL，此时 `infer(Const c)` 会返回 `INC/CUT_LOOKUP`
 *   （`whnf` 的默认回调就是这样设计的）。**这不是错误路径，是空环境语义。** */
lz2_err lz2_kernel_init(lz2_kernel *k, lz2_arena *a, const lz2_env *env,
                        void *th_buf, lz2_term *th_types, uint32_t *th_names,
                        uint32_t th_cap);

/* ------------------------------------------------------------------ */
/* 三个具名入口                                                        */
/* ------------------------------------------------------------------ */
/* 每个入口都**自己**负责"清 Δ"这一步（R-δ-ONCE 的一次调用边界）。
 * ⇒ 调用者**不需要**知道 Δ 的存在 —— 它是总流程的内部状态。
 *
 * 每个入口都**不**改变 `k` 的预算（`fuel` 是初值；一次调用用掉多少
 * 由 `lz2_kernel_fuel_spent` 报）—— 注意：**`infer` 与 `check` 两条入口能报，
 * `conv` 不能**（`lz2_conv` 没有燃料出参；见 R504 的契约修正）。 */

/* `check(t : T)` = `infer(t)` 然后 `conv(infer(t), T)`（`infer.h` 的契约）。 */
lz2_verdict lz2_kernel_check(lz2_kernel *k, lz2_term t, lz2_term T);

/* `infer(t)`；`*out` 是类型项（**可能不是 whnf 形态** —— `infer.h` 允许）。 */
lz2_verdict lz2_kernel_infer(lz2_kernel *k, lz2_term t, lz2_term *out);

/* `conv(u, v)` —— **结构比较**（R-PI 恒不生效，见文件头缺口 ①）。
 *
 * ⇒ 它是"确定相等就答 YES、确定不等就答 NO、其余答 INC"的**保守**版本。
 *   要 R-PI，必须走 `lz2_kernel_check`（它内部经过 `infer` 的那次 conv）。 */
lz2_verdict lz2_kernel_conv(lz2_kernel *k, lz2_term u, lz2_term v);

/* ------------------------------------------------------------------ */
/* 预算与诊断                                                          */
/* ------------------------------------------------------------------ */

/* 最近一次入口调用**消耗掉的**归约步数（不是剩余量）。
 * 为什么是"消耗"：调用者关心的是"这次花了多少"，而剩余量可以由初值减出来。
 *
 * ★ **2026-11（D2）：`infer` 与 `check` 两条入口能报**（`check` 用的是 `lz2_check_fuel`，带预算出口；
 *   修前 `check` 这条恒为 0，因为 `lz2_check` 的签名没有出口）。
 *
 * ⚠ **R504（审核 #503 的 D-2 契约修正）：`conv` 这条入口不报，且不是漏写** ——
 *   `lz2_conv` **没有"剩余燃料"出参**（它只把 `*hooks->fuel` 读进局部、从不写回），
 *   所以调用方**无法**得知它花了多少。原文"三个入口都能报"是**假的**，已改为"两条"。
 *   要让它也报，需要给 `lz2_conv` 加出参（API 变更，独立工作项）。
 *   （同一行原来还有第二个隐患已修：`hooks.fuel` 曾指向 `k->fuel` 本体 —— 即**初值的可写指针**
 *    被交出去；下层若在任何路径上自减，预算就会跨调用累积。现已改为局部副本。） */
uint32_t lz2_kernel_fuel_spent(const lz2_kernel *k);

/* 设置下一次调用的预算初值（0 ⇒ 下一次调用立刻 `INC/CUT_FUEL`）。 */
lz2_err lz2_kernel_set_fuel(lz2_kernel *k, lz2_fuel f);

/* Θ 的当前深度（诊断用；不改变 Θ）。 */
uint32_t lz2_kernel_theta_depth(const lz2_kernel *k);

/* Δ 的当前层数（诊断用）。**K-3.5 的判据面**：任何入口返回之后必须是 0。 */
uint32_t lz2_kernel_delta_depth(const lz2_kernel *k);

#endif /* LZ2_KERNEL_FLOW_H */

/* ⚠️ **R504（审核 #503 的 D-2 契约修正）**：`spent` 的**适用范围只有 infer 与 check**。
 *
 * 审核实测：`conv` 的 `spent` **恒 0**，而本头文件原来写的是"三个入口都能报"。
 * 原因不是漏写一行：**`lz2_conv` 没有"剩余燃料"出参**（它只把 `*hooks->fuel` 读进局部），
 * 所以调用方**无法**得知它花了多少。⇒ 两种可行做法：
 *   (a) 给 `lz2_conv` 加出参（API 变更，另一件工作）；
 *   (b) **把契约改成实际能力**（本轮采用）。
 *
 * 本轮（R504）另一半仍然修了：`hooks.fuel = &k->fuel` **把初值的可写指针交出去**，
 * 底层一旦在任何路径上 `hooks->fuel->red -= 1` 就会直接改初值 ⇒ 预算跨调用累积
 * （审核的镜像实验实测 `YES→INC→INC`）。现已改为局部副本。
 */
