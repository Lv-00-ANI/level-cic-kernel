/* conv.h -- decidable equality on terms (the three-valued conversion judgment).
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   lz2_conv decides whether two terms are definitionally equal, and it answers with
 *   one of three verdicts rather than a boolean:
 *
 *       YES   the two terms are convertible
 *       NO    the two terms are provably NOT convertible
 *       INC   this call could not decide (budget exhausted, or an input it must refuse)
 *
 *   The distinction between NO and INC is the whole point of the interface. Folding
 *   INC into NO turns "I could not decide" into "definitely different", which makes
 *   the caller reject terms that are in fact well typed. Folding INC into YES turns
 *   it into "definitely equal", which admits ill-typed terms. Neither substitution is
 *   permitted anywhere in this kernel.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   Completeness. For well-typed, terminating inputs a complete algorithm would never
 *   need INC; this one may still answer INC when its budget runs out. INC is therefore
 *   a diagnostic result, not an error: the caller may retry with a larger budget.
 *
 *   Decidability of equality for open terms under an arbitrary environment. The
 *   verdict is relative to the environment callbacks supplied in lz2_conv_hooks.
 *
 * THE ONE INVARIANT THAT MATTERS
 *
 *   A hook the caller supplies can only make this function NARROWER, never wider:
 *     - a type_of hook that always fails disables proof-irrelevance, so only the
 *       structural comparison remains;
 *     - an is_prop hook that always answers 1 still requires the other premises.
 *   Concretely: no combination of hooks can turn a NO into a YES, or an INC into a YES.
 *   This is what makes it safe to pass caller-provided callbacks across the trust
 *   boundary at all.
 */
#ifndef LZ2_CONV_H
#define LZ2_CONV_H

#include "config.h"

/* A node-count bound kept for callers that still want one.
 *
 * It is NOT used by this module's decision path -- see lz2_struct_eq_decided in
 * term.h, which answers "did the comparison finish?" as a fact instead of estimating
 * it from a size. Estimating from a size is what made two earlier versions of this
 * kernel answer NO where the honest answer was INC: the estimate was derived from a
 * budget that had since changed.
 *
 * It remains here only because two criteria and two tools still read it. */
#define LZ2_CONV_EQ_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))
_Static_assert((LZ2_MAX_TERM_STR_CAP) >= 2u,
               "LZ2_CONV_EQ_NODES must leave at least one slot of headroom for struct_eq");

#include "term.h"
#include "level.h"
#include "whnf.h"
#include "infer.h"

/* Callbacks for proof-irrelevance (R-PI).
 *
 * typeOf lives in `infer`, and `infer` calls `conv` again. The cycle is cut by
 * passing the capability in as a parameter on each call -- the same way Lean's
 * Conv.lean cuts it. Passing it in, rather than reaching for a global, is what keeps
 * this module testable in isolation.
 *
 * Any hook may be NULL. The direction of failure is the safe one: see the module
 * header. */
typedef struct lz2_conv_hooks {
    int (*type_of)(void *ctx, lz2_term t, lz2_term *out);

    int (*is_prop)(void *ctx, lz2_term T);
    void *ctx;
    lz2_fuel *fuel;     /* shared budget: strictly non-increasing */

    /* ---- 只读观测：`infer` 进入过几层 binder（RPIDIAG-01 第 5 条） ----
     *
     * **这不是能力，是观测点**：conv **从不写**它，也**不用**它做判定。
     * 语义由协调者裁定为「infer 进入了几个 binder」——因为它回答的问题是
     * "Θ 过期了吗"，而 Θ 只随 **infer** 的 Π/λ 分支扩展。
     *
     * 判据（`test_regress_round2` 的 (5d)）：
     *     conv 全程 `*binders_entered` **不变** ⇒ conv 不扩展 Θ
     *     ⇒ 这是 K-4.4「Θ 与 Γ 分离」在 conv 层的**可观测**证据，
     *       而不是靠一句注释。
     *
     * NULL ⇒ 不观测（所有既有调用点保持原样）。 */
    uint32_t *binders_entered;
} lz2_conv_hooks;

/* Conv.lean:134-241 -- convCore (structural only, no R-PI). */
lz2_verdict lz2_conv_core(lz2_arena     *a,
                          const lz2_env *env,
                          lz2_delta     *delta,
                          const lz2_conv_hooks *hooks,
                          uint32_t       depth,
                          lz2_term       t,
                          lz2_term       u);

/* Conv.lean section 1.6 -- convRPI (the four K-4.8 premises).
 *
 * ## ★ 这个函数的 Verdict 语义**与 `lz2_conv` 不同**（CV-RPI-SEM-01，2026-11）
 *
 * 它是**一条规则**，不是**判定过程**。下面那行 `conv = rpi || core` 就是定义：
 *
 *     conv ≈ conv_rpi  ∨  conv_core
 *
 * ⇒ 因此：
 *
 *     YES  ⇒ R-PI 证出了 `t ≡ u`（可当"相等"用）
 *     NO   ⇒ **这条析取项没证出来**（调用方必须去试 `conv_core`）
 *              ⚠ **不是**"t 与 u 确定不等"
 *     INC  ⇒ 不确定（INCONSISTENT 不得降级成 NO，K-4.2）
 *
 * ## 为什么这条注释必须存在（一次真实的误读）
 *
 *   `lz2_conv_tristate` 的注释写着 `1 = YES, 0 = NO, -1 = INC`，那里的 NO
 *   **确实是**"不等"（它是判定过程）。但那条注释在**文件里的位置紧邻本函数**，
 *   `[实测]` 一次对抗性审核把它读成了本函数的契约，于是把
 *   「`conv_rpi(NULL hooks, Sort0, Sort0) => NO`」判成"公开 API 撒谎"。
 *
 *   ⇒ 判据（`test_kernel_flow.c` 的 `[CV-RPI-SEM]` 段）：
 *       `conv_rpi(NULL, s0, s0) == NO`  **且**  `conv(NULL, s0, s0) == YES`
 *     两件事同时成立才说明"规则 NO"与"过程 NO"是**两个不同的东西**。
 *     若有人把 `conv_rpi` 的 NO 改成 INC（或反之），那条判据会红。
 *
 * ⚠ 直调本函数的调用者：**不要**把它的 NO 当成"不等"。要么按析取项用
 *   （如 `lz2_conv` 那样回退），要么用 `lz2_conv` / `lz2_conv_tristate`。 */
lz2_verdict lz2_conv_rpi(lz2_arena     *a,
                         const lz2_env *env,
                         lz2_delta     *delta,
                         const lz2_conv_hooks *hooks,
                         uint32_t       rpi_depth,
                         lz2_term       t,
                         lz2_term       u);

/* Conv.lean -- conv = convRPITyped || convCore. */
lz2_verdict lz2_conv(lz2_arena     *a,
                     const lz2_env *env,
                     lz2_delta     *delta,
                     const lz2_conv_hooks *hooks,
                     lz2_term       t,
                     lz2_term       u);

/* 1 = YES, 0 = NO, -1 = INC (Inconclusive is not No, K-4.2). */
int lz2_conv_tristate(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_delta     *delta,
                      const lz2_conv_hooks *hooks,
                      lz2_term       t,
                      lz2_term       u);

#endif /* LZ2_CONV_H */
