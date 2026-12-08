/* LevelZero 内核 v2 · 推断的内部接缝（**§7A.1 的 MX_INT**）
 *
 * ## 这个文件**不是**模块的公开接口
 *
 *   `infer.h`（M8）是对外接口：`lz2_infer` / `lz2_check` / `lz2_is_prop` /
 *   `lz2_check_args_against_sig` 四条。
 *   本文件声明的是**推断实现的内部函数**：它们**都要**一个已经填好的
 *   `inf_ctx *`，因此对任何外部调用者**不可用**（它们没有合法的 `inf_ctx`
 *   来源）—— 用途只有一个：让**测试钩子**（`testif.c`）能走到真实代码路径上，
 *   而不是复制一份判定逻辑（P-47.1）。
 *
 * ## ★ T3（2026-11-13）：为什么需要它
 *
 *   在此之前 `lz2_test_*` 三个钩子住在 `infer.c` 的末尾，因此能直接调
 *   `static` 的 `inf_case_matches` / `inf_ty_eq` / `inf_fix`。
 *   抽成独立 TU（`testif.c`）之后，那三个名字在**别的翻译单元**里 ⇒
 *   必须有一个**声明**。这个头就是这个声明表。
 *
 * ## 依赖方向（K-7A.1）
 *
 *   `infer_int.h → infer.h`（+ `conv.h`：`inf_ty_eq` 的返回值是 `lz2_verdict`，
 *   不需要；但它调 `lz2_conv` —— 那是**实现**的事，不在签名里 ⇒ 不 include）
 *   `testif.c（MX_TI）→ infer_int.h + infer.h`
 *   `infer.c（M8）   → infer_int.h`（**定义**那三个函数，「声明必须可见」，见下）
 *
 *   ⚠ `infer_int.h` **不得** include `testif.h`，`testif.h` 也**不得**
 *     include `infer_int.h` ⇒ 判据 (e)（头文件互引）保持绿。
 *   ⚠ `infer_int.h` 不进任何**公开**头 ⇒ `lz2_theta` 的不透明性不受影响
 *     （它只出现为前置类型 `lz2_theta *`，来自 `theta.h`）。
 *
 * ## ⚠ 「声明必须可见」不是风格
 *
 *   这三个函数在 `infer.c` 里原来是 `static`。去掉 `static` 之后若**没有**
 *   本头把它们声明出去，`-Wmissing-prototypes` 那一族会报（本仓的构建开
 *   `-Wall -Wextra -Werror`），更要紧的是：**定义处看不到声明** ⇒ 将来有人
 *   改了定义、忘了改钩子的假定，编译器**不会**说话。
 *   ⇒ `infer.c` **必须** include 本头（它就是为这件事存在的）。
 */
#ifndef LZ2_INFER_INT_H
#define LZ2_INFER_INT_H

#include "infer.h"

#include <stdint.h>

/* ------------------------------------------------------------------ */
/* `inf_case_matches` —— D5（分支可达性）的判定                        */
/* ------------------------------------------------------------------ */
/* 契约见 `infer.c` 里它的长注释：可达 ⟺ ∃σ. `Idx_k[σ] = ī`。
 *
 * ⚠ 调用者必须给它一个**合法的 `inf_ctx`**（`a` / `th` / `dl` / `fuel` 已填），
 *   并且必须在返回后校验 `lz2_theta_depth` 已还原（P-64）。
 *   本文件**不**替调用者做那两件事 —— 它们是 `testif.c` 的义务，且那里做了。 */
lz2_verdict lz2_inf_case_matches(inf_ctx *c, lz2_table idxk, uint32_t n,
                                 const lz2_term *actual);

/* ------------------------------------------------------------------ */
/* `inf_ty_eq` —— 两个**类型项**是否相等（`lz2_conv` 的唯一包装）        */
/* ------------------------------------------------------------------ */
/* 三个出口（K-4.2 / K-4.3）：
 *     相等   ⇒ YES
 *     不等   ⇒ `LZ_E_STUCK`（kind 仍是 INC）
 *     判不了 ⇒ INC **原样**传出（超预算不是"不等"）
 *   ⇒ `check_inc_passthrough.py` 的 K-4.2 判据钉的就是这个函数的**正文**，
 *     判据仍然指向 `infer.c`（正文没有搬走）。 */
lz2_verdict lz2_inf_ty_eq(inf_ctx *c, lz2_term x, lz2_term y);

/* ------------------------------------------------------------------ */
/* `inf_fix` —— `infer(Fix)` 的本体                                    */
/* ------------------------------------------------------------------ */
/* ⚠ `out` **今天从不被写**：整条规则的最后一个字段是 `wf`，而它只可能给 INC
 *   ⇒ 没有结果类型可交（有真 `Wellformed` 之后才写）。传 `NULL` 是合法的，
 *   也是 `testif.c` 那一路的做法。 */
lz2_verdict lz2_inf_fix(inf_ctx *c, lz2_term t, lz2_term *out);

/* ------------------------------------------------------------------ */
/* `fill_env` —— 缺回调时补默认实现                                     */
/* ------------------------------------------------------------------ */
/* `env` 为 NULL ⇒ 四个回调全部补成"查不到"的默认实现。
 * 为什么它要在本头：`testif.c` 的钩子要造一个**与产品路径同源**的
 * `lz2_env`（P-47.1：钩子不重复判定逻辑，也不重复环境装配）。 */
void lz2_inf_fill_env(const lz2_env *env, lz2_env *tmp);

#endif /* LZ2_INFER_INT_H */
