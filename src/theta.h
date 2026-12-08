/* LevelZero 内核 v2 · Θ（局部上下文）—— **不透明类型与它的公开 API**
 *
 * ============================================================================
 * ★ ARCH-M1-01：为什么这个文件从 `infer.h` 里分出来
 * ============================================================================
 *
 * 修前的形态（实测，`tools/check_modules.py` 修好后抓到的**环**）：
 *
 *     level.h  ──(不 include infer.h，只做前置声明`typedef struct lz2_theta`)
 *     level.c  ──(#include "infer.h"，为了 `lz2_theta_depth` / `_lookup_ex`)
 *     infer.h  ──(#include "level.h")
 *
 *     ⇒  循环：  level.c → infer.h → level.h
 *     ⇒  语义后果：**M1（层级）依赖 M8（推断）**，而 KERNEL.md §7A.1 规定
 *        M1 只能依赖 M0 ⇒ `check_modules.py` 的判据 (c) 报 `M1 -> M8 -> M1`。
 *
 * ## 为什么"前置声明"救不了它
 *
 *   `level.h:41-46` 的注释已经写明"不能 include infer.h，否则环形包含"。
 *   但那只是把**头文件**的环解掉了；`level.c` 仍然 include `infer.h`
 *   ⇒ **TU 级别的依赖方向没变**，`M1 → M8` 仍然真实存在。
 *
 * ## 正确切法：把"Θ 的类型 + Θ 的 API"从 M8 里切出来
 *
 *   Θ 不是"推断内核的私有状态"——它是**一个被多方读的公开数据结构**：
 *     · `level.c`   只读（`_depth` / `_lookup_ex`）
 *     · `argcheck.c` 读写（push / pop）
 *     · `infer.c`   读写（全部）
 *     · `subst.c`   读（`_lookup`）
 *
 *   ⇒ 它应该在**层级之上、推断之下**，即：`M1` → `theta.h` → `M8`。
 *   这个文件就是那个层。它**只**依赖 `term.h`（M0）。
 *
 * ## 不变量（与 `infer.h` 时代完全一致）
 *
 *   `lz2_theta` 仍然是**不透明类型**（REFACT-01）：正文 `struct lz2_theta`
 *   仍然只在 `infer.c` 里定义，本文件只有 `typedef struct lz2_theta lz2_theta;`。
 *   ⇒ 任何绕过 push / lookup 的读**编译不过**。
 */
#ifndef LZ2_THETA_H
#define LZ2_THETA_H

#include <stddef.h>
#include <stdint.h>

#include "term.h"

/* ------------------------------------------------------------------ */
/* Θ                                                                   */
/* ------------------------------------------------------------------ */

/* **K-4.5 的三条约束**：
 *   Θ-1  单调：**内容只能向上长，不得改写下方已有层**。
 *        ⚠️ **R537（审核 #534）**：旧写「只增不减」与本文件自己的 `pop_to` 相矛盾
 *        （快照栈**确实**会减深度）。真正的不变量是「已推入的层不被层变更所改写」，
 *        而非「深度永不下降」。
 *   Θ-2  无别名：Θ▷(x:A) 不修改原 Θ
 *   Θ-3  与 Γ 分离（Γ 由 env 提供，Θ 由本结构提供）
 *
 * 本实现用"快照栈"：push 返回一个新深度，调用者用 pop 回到该深度。
 * 不是"修改"，是"移动一个指针" ⇒ 天然满足 Θ-1 与 Θ-2。
 *
 * ⚠ **不透明**：正文在 `infer.c`。理由见 `infer.h` 里 REFACT-01 的长注释。 */
typedef struct lz2_theta lz2_theta;

/* **编译期上界**：调用者要在**文件级 / 结构体里**定一块存储，就需要一个常量。
 * `lz2_theta_sizeof()` 是**运行期函数号**，用它写 `char buf[lz2_theta_sizeof()]`
 * 在文件作用域是**变长数组**（编译不过）。
 *
 * ⚠ 它是「够用」不是「精确大小」：`sizeof(struct lz2_theta)` 小于它 ⇒ 多余字节（只浪费，不错）。
 *   `infer.c` 里有静态断言守着「不小于」这一条。
 * ⚠ 本宏**原在 `#ifdef LZ2_TEST_BUILD` 内**；下沉时必须**去掉那个 guard**——
 *   因为 `infer.c` 的 `_Static_assert` 在**产品构建**里也要用到它
 *   （实测：只搬函数、漏搬这个宏 ⇒ product 构建 `'LZ2_THETA_MAX_BYTES' undeclared`）。 */
#ifndef LZ2_THETA_MAX_BYTES
#define LZ2_THETA_MAX_BYTES 64u
#endif

/* 分配：**调用者提供存储**（无 malloc、无 static）。两族入口是 THETA-POOL-01 的结局：
 *   `lz2_theta_sizeof()`          给定当前实现的大小（运行期）
 *   `lz2_theta_placement_new()`   在**调用者的内存**上构造一个**空** Θ
 *                                 （`types/names = NULL`，`cap = sp = 0`）
 *
 * `placement_new` 返回 `NULL` 当且仅当 `buf == NULL` **或** `buf` 未按
 * `_Alignof(lz2_theta)` 对齐（对齐错 = UB ⇒ 显式报错）。没有对应的 `free`。 */
/* R537 (audit #534 D-3): the two symbols below exist ONLY in the test build (theta.c defines
 * them under #ifdef LZ2_TEST_BUILD). The old unconditional declarations made a product caller hit
 * `undefined reference` the moment it used them -- a header must not promise symbols the product
 * build lacks (P-23). Product code sizes its buffer with LZ2_THETA_MAX_BYTES (see kernel_flow.h). */
#ifdef LZ2_TEST_BUILD
size_t    lz2_theta_sizeof(void);
lz2_theta *lz2_theta_placement_new(void *buf);
#endif

lz2_err lz2_theta_init(lz2_theta *th, lz2_term *types, uint32_t *names,
                       uint32_t cap);
void    lz2_theta_clear(lz2_theta *th);

/* push：返回新的深度（调用者保存，稍后 pop 到它）。
 * 不修改原深度及其以下的内容 ⇒ Θ-2 无别名。
 *
 * `_ex` 是**正确**的那个：它把类型项整体 lift 1（P0-8）。
 * 旧入口 `lz2_theta_push` **不 lift**，只留给"明确知道自己已经写对索引"的低层夹具。 */
lz2_err lz2_theta_push_ex(lz2_arena *a, lz2_theta *th, lz2_term type,
                          uint32_t name, uint32_t *depth_out);
lz2_err lz2_theta_push(lz2_theta *th, lz2_term type, uint32_t name,
                       uint32_t *depth_out);
lz2_err lz2_theta_pop_to(lz2_theta *th, uint32_t depth);

/* 读：`_ex` 是**可失败**的那个（P0-11 的 rebase 由它负责）。 */
lz2_err lz2_theta_lookup_ex(lz2_arena *a, const lz2_theta *th, uint32_t i,
                            lz2_term *type_out);
lz2_err lz2_theta_lookup(const lz2_theta *th, uint32_t i, lz2_term *type_out);
lz2_err lz2_theta_lookup_by_name(lz2_arena *a, const lz2_theta *th,
                                 uint32_t x, lz2_term *type_out);

/* 观测：**语义**访问器（"现在有几层绑定"），不是结构访问器。 */
uint32_t lz2_theta_depth(const lz2_theta *th);

#endif /* LZ2_THETA_H */
