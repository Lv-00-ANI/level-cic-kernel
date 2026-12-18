/* conv.h -- decidable equality on terms (the three-valued conversion judgement).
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
 * WHAT THE HOOKS ARE AND WHAT THEY CAN DO
 *
 *   The hooks are capabilities, not filters. `type_of` and `is_prop` together enable the
 *   proof-irrelevance rule: two proofs of the same proposition are convertible even when
 *   their structures differ. Removing a hook removes that rule, so the relation becomes
 *   narrower (more NO and INC); supplying one adds verdicts that the four premises of
 *   the rule license.
 *
 *   The direction of that widening is sound because the added rule has its own premises
 *   (both terms have a type, the two types are convertible, the type is a proposition),
 *   and every premise is checked. No hook can make an arbitrary pair convertible, and no
 *   hook is consulted for a decision that the structural comparison already made.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   Completeness. For well-typed, terminating inputs a complete algorithm would never
 *   need INC; this one may still answer INC when its budget runs out. INC is therefore
 *   a diagnostic result, not an error: the caller may retry with a larger budget.
 *
 *   Decidability of equality for open terms under an arbitrary environment. The
 *   verdict is relative to the environment callbacks supplied in lz2_conv_hooks.
 */
#ifndef LZ2_CONV_H
#define LZ2_CONV_H

#include "config.h"

/* A node-count bound kept for callers that still want one.
 *
 * It is NOT used by this module's decision path. The decision path asks
 * `lz2_struct_eq_decided` whether the comparison finished, instead of estimating from a
 * size whether it would. A size is a proxy for the work, and a proxy goes stale as soon
 * as the real budget changes: an earlier version used exactly this estimate and answered
 * NO where the honest answer was INC.
 *
 * The bound remains because the criteria that pin the trust region read it. */
#define LZ2_CONV_EQ_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))
_Static_assert((LZ2_MAX_TERM_STR_CAP) >= 2u,
               "LZ2_CONV_EQ_NODES must leave at least one slot of headroom for struct_eq");

#include "term.h"
#include "level.h"
#include "whnf.h"
#include "infer.h"

/* Callbacks for proof irrelevance.
 *
 * `type_of` lives in the inference layer, and inference calls conversion again. The
 * cycle is cut by passing the capability in on each call rather than by reaching for a
 * global. Passing it in keeps this module usable without the inference layer, and keeps
 * the dependency visible in the signature.
 *
 * Any hook may be NULL; each absent hook removes the rule that needs it. The direction
 * of degradation is described in the module header.
 *
 * `fuel` is shared and strictly non-increasing: it is the one budget that both the
 * proof-irrelevance rule and the structural traversal consume. */
typedef struct lz2_conv_hooks {
    int (*type_of)(void *ctx, lz2_term t, lz2_term *out);

    int (*is_prop)(void *ctx, lz2_term T);
    void *ctx;
    lz2_fuel *fuel;     /* shared budget: strictly non-increasing */

    /* Observation channel: how many binders the inference layer has entered.
     *
     * This is not a capability and not an input to any decision. No function in this
     * module writes it, and every call site in this kernel passes NULL. It exists so
     * that a caller can observe whether conversion extends the local context; a future
     * writer, if any, must set it at binder entry and nowhere else.
     *
     * A caller that wants to check "conversion does not extend the context" passes the
     * address of a counter that its `type_of` hook maintains, and verifies that the
     * counter is unchanged after the call. */
    /*  Observation channel ... */
    uint32_t *binders_entered;
} lz2_conv_hooks;

/* Structural comparison.
 *
 * Compares the two terms without attempting proof irrelevance at the root; the recursive
 * entries under binders and inside tables do consult the hooks, because every conversion
 * entry point is an entry point for the rule.
 *
 * Returns `LZ_E_INTERNAL` through the verdict when the arena, the hooks or the fuel
 * pointer is NULL. `depth` is the starting depth reported in diagnostics. */
lz2_verdict lz2_conv_core(lz2_arena     *a,
                          const lz2_env *env,
                          lz2_delta     *delta,
                          const lz2_conv_hooks *hooks,
                          uint32_t       depth,
                          lz2_term       t,
                          lz2_term       u);

/* One application of the proof-irrelevance rule.
 *
 * This function is a rule, not a decision procedure, and its verdicts mean something
 * different from those of `lz2_conv`:
 *
 *     YES  the rule proved t and u convertible, so the pair may be treated as equal
 *     NO   the rule did not apply or did not prove the pair; the caller must still try
 *          the structural comparison. It does NOT mean "t and u are different"
 *     INC  the rule could not decide; the caller may try the structural comparison
 *
 * Treating this NO as "definitely unequal" is a known misreading, because the adjacent
 * declaration `lz2_conv_tristate` uses NO for the decision procedure's negative verdict.
 * A direct caller that does so will reject pairs that `lz2_conv` accepts. There is a
 * criterion covering this distinction: the rule answers NO for two identical sorts with
 * no hooks, while `lz2_conv` answers YES for the same pair.
 *
 * The four premises are: t has a type, u has a type, the two types are convertible, and
 * that type is a proposition. If a hook is NULL, or a premise fails, the answer is NO.
 * A recursion depth of `rpi_depth` at or beyond `LZ2_MAX_RPI_DEPTH` is
 * `LZ_E_DEPTH_EXCEEDED`, reported through the verdict. */
lz2_verdict lz2_conv_rpi(lz2_arena     *a,
                         const lz2_env *env,
                         lz2_delta     *delta,
                         const lz2_conv_hooks *hooks,
                         uint32_t       rpi_depth,
                         lz2_term       t,
                         lz2_term       u);

/* Decidable equality: the disjunction of the rule above and the structural comparison.
 *
 * A YES from either disjunct is returned immediately. A NO or INC from the rule falls
 * through to the structural comparison, because a rule that did not apply says nothing
 * about the pair. The result is therefore YES when either component succeeds, and the
 * structural comparison's verdict when neither does.
 *
 * Reflexivity is answered before the disjunction, but only when the handle is readable
 * and the budget is non-empty: a reflexive answer still requires that a decision was
 * attempted, so a zero budget yields INC rather than a success that was never computed. */
lz2_verdict lz2_conv(lz2_arena     *a,
                     const lz2_env *env,
                     lz2_delta     *delta,
                     const lz2_conv_hooks *hooks,
                     lz2_term       t,
                     lz2_term       u);

/* Same decision with a caller-owned level workspace.  A checking session can
 * share one workspace across all its conversion calls (P3); NULL behaves like
 * `lz2_conv`. */
lz2_verdict lz2_conv_ws(lz2_arena     *a,
                        const lz2_env *env,
                        lz2_delta     *delta,
                        const lz2_conv_hooks *hooks,
                        lz2_lvl_ws    *ws,
                        lz2_term       t,
                        lz2_term       u);

/* The verdict as 1 = YES, 0 = NO, -1 = INC.
 *
 * This is the decision procedure's verdict, so 0 here does mean "provably not equal".
 * The comment on `lz2_conv_rpi` explains why the same 0 from that rule does not. */
int lz2_conv_tristate(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_delta     *delta,
                      const lz2_conv_hooks *hooks,
                      lz2_term       t,
                      lz2_term       u);

#endif /* LZ2_CONV_H */
