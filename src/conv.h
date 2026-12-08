/* LevelZero kernel v2 - decidable equality (conv) header.
 *
 * STAGING COPY. See build/sf01/sync.ps1 for why this lives here.
 */
#ifndef LZ2_CONV_H
#define LZ2_CONV_H

#include "config.h"   /* R720: LZ2_MAX_TERM_STR_CAP lives here (the trusted-region bound derives from it) */

/* R215: the "small enough to trust struct_eq's 0" bound (see whnf.h's twin). */
/* ★★ **R720（与审核 #708 的 D1 同一形状，但在判定层）**：这个「可证小」的门槛
 * **必须从 `struct_eq` 的槽容量派生**。
 *
 * 旧写硬编码 **1024**，而 `lz2_struct_eq` 的待定对栈只有 `LZ2_MAX_TERM_STR_CAP`（= 2 × 深度上限）。
 * 于是 **257 … 1024 节点**的项：门槛说「可证小 ⇒ `struct_eq` 的 0 可信」，
 * 而 `struct_eq` 实际是**因为槽栈耗尽**返 0 ⇒ 门槛把"判不了"当成了**确定不等**。
 *
 * `[实测]` 两个**结构完全相同**的 1000 元 `Ind`（仅句柄不同）：`struct_eq`=0、`conv`=**NO**
 * —— 一个**假 NO**（会让 `check` 拒绝合法项）。这正是 R215 当年修过的同一个坑，
 * 只是当年的修法把门槛定在了一个**比真实槽容量大**的数上。
 *
 * ⇒ 钳到 `LZ2_MAX_TERM_STR_CAP - 1`（留一个槽余量）。方向安全：超出的项变成 **INC**，
 * 从而"判不了"不会被说成"确定不等"。 */
/* ⚠ **R751：判定路径已不再使用本宏**。conv.c 现在用 lz2_struct_eq_decided
 * 直接问比完了没有，不再用节点数这个**代理量**去猜。
 *
 * 保留它的理由：两个判据（	est_conv_eq_trust_region / 	est_whnf_eq_nodes_derived）与两个工具
 * 仍引用它；删除它需要同时改那四处，属独立工单。（LZ2_WHNF_EQ_NODES 的判据还断言两者相等。）*/
#define LZ2_CONV_EQ_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))
_Static_assert((LZ2_MAX_TERM_STR_CAP) >= 2u,
               "LZ2_CONV_EQ_NODES must leave at least one slot of headroom for struct_eq");


#include "term.h"
#include "level.h"
#include "whnf.h"
#include "infer.h"

/* R-PI's type-inference hooks. `typeOf` comes from `infer`, which calls
 * `conv` again -- the cycle is cut the same way Lean's Conv.lean cuts it:
 * pass the capability in as a parameter (D-4: explicit per call).
 *
 * A fake hook can only make conv NARROWER, never wider:
 *   - type_of returning 0 => R-PI never fires => structural compare only.
 *   - is_prop always true  => still needs (b)(c)(d) => still narrower.
 * test_soundness.c P0-7 pins this. */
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
