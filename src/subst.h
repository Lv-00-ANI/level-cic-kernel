/* subst.h -- substitution and de Bruijn shifting.
 *
 * WHAT THIS MODULE DOES
 *
 *   Replaces a contiguous block of de Bruijn indices by a block of terms, and shifts the
 *   remaining indices by the difference in block size. It also provides the two shifts
 *   that move a term under a binder or out from under one, the closedness test used to
 *   avoid copying a term that the shift cannot change, and a conservative occurrence test
 *   for one index.
 *
 *   Every operation that must move a term across a binder -- beta reduction, zeta,
 *   pushing a type onto the local context, instantiating a constructor signature --
 *   goes through this module.
 *
 * WHY REPLACEMENT AND SHIFTING ARE ONE OPERATION
 *
 *   Removing k binders and inserting n terms changes the depth by (n - k). Every free
 *   index outside the replaced block is therefore off by that amount and must be shifted
 *   even though its term was not replaced. A substitution that rewrites only the
 *   replaced block produces terms that are individually well formed and jointly wrong;
 *   the error appears later, as an index that refers to a binder which no longer exists.
 *
 *   The two directions are named separately because the identity case differs: `lift`
 *   changes every free index, while `lower` must leave an index below the shift amount
 *   untouched. That asymmetry is the reason the two callbacks are separate functions
 *   rather than one function with a direction flag.
 *
 * WHAT THE ARGUMENT ARRAY MEANS
 *
 *   `args[j]` is the replacement for `Var(j)` as seen from the innermost binder of the
 *   replaced block: `args[0]` replaces the innermost binding, `args[k-1]` the outermost.
 *   Equivalently, this is the order produced by collecting an application spine from the
 *   outside in (the last applied argument first), which is the order the reducer
 *   produces. A caller that holds a left-to-right argument list must reverse it at the
 *   call site; the reversal is deliberately not performed here.
 *
 * WHAT IS GIVEN UP
 *
 *   `lower` does not validate its precondition. An index smaller than the shift amount
 *   lies outside the range being lowered, and the callback leaves it unchanged instead
 *   of reporting an error, because the rewrite callback has no failure channel for
 *   semantic rejections. Resource failures are reported; a violated precondition is not.
 *
 *   The closedness test answers "not proven closed" when its budget runs out, never
 *   "open". The cost of that bias is a copy that was not needed; the alternative would be
 *   a claim that a term is closed when it is not.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not decide which substitution a rule needs, and it does not type anything.
 *   The binder depth at which a call is made is the caller's responsibility: the walk
 *   maintains the depth itself, but the starting depth is not a parameter of
 *   `lz2_subst_var` and is fixed at zero.
 */
#ifndef LZ2_SUBST_H
#define LZ2_SUBST_H

#include "term.h"

/* Substitution of a contiguous block of indices.
 *
 * At binder depth `offset` (maintained by the traversal, starting at zero), for each
 * free variable:
 *
 *   Var i, i <  offset            no replacement; it belongs to an enclosing binder
 *   Var i, offset <= i < offset+k replaced by lift(args[i - offset], offset)
 *   Var i, offset + k <= i        replaced by Var(i - k)
 *
 * `k == 0` is the identity: `*out` receives `body` itself and no node is allocated.
 * This case is not an optimisation; it is the contract that lets a caller substitute an
 * empty block without knowing whether the term is closed.
 *
 * Failure: `LZ_E_INTERNAL` for a NULL argument, and otherwise the first error reported
 * by the rewrite engine or by an allocation inside the callback. A partially substituted
 * term is never returned, because such a term is well formed enough to be used and would
 * therefore propagate a wrong index silently.
 *
 * The caller must pass `args` in the order described above (`args[0]` for the innermost
 * binding). `lz2_subst_var` performs no reversal. */
lz2_err lz2_subst_var(lz2_arena *a, lz2_term body, uint32_t k,
                      const lz2_term *args, lz2_term *out);

/* Shift every free variable index upward by `d`.
 *
 *   Var i, i >= depth and free    becomes Var (i + d)
 *   everything else               unchanged
 *
 * The depth is maintained by the traversal: entering the body of a Pi, Lam or Let
 * increases it, the domain does not. Constants have no index, so they are never shifted;
 * this is what keeps a global constant from being mistaken for a bound variable.
 *
 * `d == 0` returns the same handle without allocating. A term proven closed within a
 * budget also returns the same handle without allocating: shifting a closed term is the
 * identity, and recognising it also removes the traversal depth limit from that case.
 * When closedness cannot be proven, the term is shifted normally.
 *
 * Allocation or depth failures are returned; a term that was not shifted is never
 * reported as success. */
lz2_err lz2_lift(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out);

/* Shift every free variable index downward by `d`; the inverse of `lz2_lift`.
 *
 *   Var i, i >= depth and i >= d    becomes Var (i - d)
 *   Var i, i >= depth and i <  d    unchanged (outside the lowered range)
 *   Var i, i <  depth               unchanged (bound inside the term)
 *
 * The precondition is that every free index in `t` is at least `d`; a term that violates
 * it is not a legal input for a lowering. The function does not report that violation:
 * the offending index is left where it is, which is the only behaviour that does not
 * underflow an unsigned index into a handle that points at an unrelated term. Resource
 * failures are still reported.
 *
 * `d == 0` returns the same handle without allocating. */
lz2_err lz2_lower(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out);

/* Whether `t` has no free variable at or above `depth`, within `*budget` nodes.
 *
 * Returns 1 only when closedness was established, 0 when it was not. Running out of
 * budget, exceeding the structural depth bound, or meeting a shape that carries a table
 * all answer 0: those shapes are not inspected, because a false "closed" would let a
 * caller skip a shift that was needed, while a false "not proven" only costs a copy.
 *
 * `LZ2_TERM_NONE` answers 1 vacuously; a caller that needs a well-formed term must check
 * the handle separately. `*budget` is decremented once per visited node. */
int lz2_term_is_closed(const lz2_arena *a, lz2_term t, uint32_t depth, uint32_t *budget);

#endif /* LZ2_SUBST_H */

/* Whether `t` mentions the variable `k`, accounting for binders.
 *
 * The answer is exact for the spine shapes (Var, Const, Sort, Pi, Lam, App) and
 * conservative for every shape that carries a table or that this function does not
 * enumerate: those answer 1. The asymmetry is deliberate. Reporting an occurrence that
 * does not exist costs one substitution that would have been skipped; missing one skips
 * a substitution that was required and yields a wrong type.
 *
 * `LZ2_TERM_NONE` and a NULL arena answer 0; an unreadable node answers 1. */
int lz2_mentions_var(const lz2_arena *a, lz2_term t, uint32_t k);
