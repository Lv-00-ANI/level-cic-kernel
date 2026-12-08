/* theta.h -- the local context: an opaque type and its public operations.
 *
 * WHAT THIS MODULE DOES
 *
 *   Holds one entry per enclosing binder: the type of the variable that binder
 *   introduces, plus an optional diagnostic name. Inference reads it to answer "what is
 *   the type of variable i"; pushing onto it is how a binder is entered.
 *
 *   The type itself is defined in theta.c. This header exposes only a handle and the
 *   operations on it, so no code outside theta.c can read `types[j]` or write `sp`.
 *   Every read therefore goes through `lookup`, and the shifting described below cannot
 *   be bypassed by a caller that believes it knows better.
 *
 * EXTENDING THE CONTEXT DOES NOT DESTROY EARLIER DEPTHS
 *
 *   A push writes the entry at the current depth and increments the depth; it never
 *   touches an entry below that depth. A caller may hold the depth returned by a push,
 *   leave nested work, and call `pop_to` to return to it, at which point the context is
 *   exactly as it was. This is what makes the context usable in an inference that
 *   backtracks or re-enters subterms.
 *
 *   What this is not: the structure itself is mutated, and a later push after a pop may
 *   overwrite the slot of a popped entry. A caller that needs two live extensions of the
 *   same depth must keep the deeper one alive and unwind in stack order.
 *
 * ENTRY TYPES ARE SHIFTED ON THE WAY IN AND ON THE WAY OUT
 *
 *   A type stored for a binder must be expressed at the depth of that binder, so
 *   `push_ex` shifts the type by one as it stores it. Reading an entry at the current
 *   depth shifts it back by the difference between the storing depth and the reading
 *   depth. Getting this wrong does not produce an ill-formed term; it produces a
 *   well-formed term that is off by one binder, which then surfaces as a failure
 *   somewhere else in the type.
 *
 *   A type proven closed is stored unchanged: shifting it is the identity, and
 *   recognising that avoids copying it at every binder. The decision is made by a
 *   budgeted closedness test, so an unprovable case simply takes the copying path.
 *
 *   `lz2_theta_push` and `lz2_theta_lookup` are the unshifted pair, kept for fixtures
 *   that construct indices at the target depth themselves. Mixing a member of one pair
 *   with a member of the other produces the off-by-one described above, silently.
 *
 * A LOOKUP FAILURE IS A NAMED ERROR
 *
 *   A variable at or beyond the current depth is reported as `LZ_E_BAD_DEBRUIJN`, not
 *   clamped and not guessed. Clamping would make an out-of-scope reference resolve to
 *   the outermost binder, which produces a plausible but wrong type.
 *
 *   A NULL handle is distinguished from a missing level: a NULL context is reported as
 *   `LZ_E_INTERNAL`, because the caller did not supply a context at all, while a level
 *   beyond the depth is a lookup that did not find the entry.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not decide whether a type is well formed, and it does not check that the
 *   pushed type belongs to the arena the caller intends. It stores handles and moves
 *   them; the caller owns their lifetime and the arena they refer to.
 */
#ifndef LZ2_THETA_H
#define LZ2_THETA_H

#include <stddef.h>
#include <stdint.h>

#include "term.h"

/* An opaque handle to a local context. The structure is defined in theta.c; callers
 * cannot declare one by value, so they cannot read or write its fields. */
typedef struct lz2_theta lz2_theta;

/* A compile-time upper bound on the size of a context, for callers that must reserve
 * storage at file scope or inside another structure.
 *
 * It is an upper bound, not the exact size: the actual structure is smaller, and the
 * surplus is wasted space rather than a correctness problem. The bound is needed because
 * a runtime function (below) cannot size a file-scope array.
 *
 * The test build asserts that this bound is at least the real size, so enlarging the
 * structure without enlarging the bound is a compilation failure. Product code uses this
 * macro directly (see kernel_flow.h), which is why it must not be placed inside the
 * test-only guard. */
#ifndef LZ2_THETA_MAX_BYTES
#define LZ2_THETA_MAX_BYTES 64u
#endif

/* Storage for the context is supplied by the caller. There is no allocation and no
 * global pool.
 *
 * `lz2_theta_sizeof` reports the current size of the structure; `lz2_theta_placement_new`
 * constructs an empty context in caller-provided memory (types and names NULL, capacity
 * and depth zero). The two symbols exist only in the test build, so that the product
 * interface does not promise symbols the product build lacks. Product code sizes its
 * storage with `LZ2_THETA_MAX_BYTES` and initialises it with `lz2_theta_init`.
 *
 * `lz2_theta_placement_new` returns NULL exactly when `buf` is NULL or is not aligned
 * for the structure. A misaligned address is undefined behaviour in C, so it is
 * rejected rather than used. There is no matching free. */
#ifdef LZ2_TEST_BUILD
size_t    lz2_theta_sizeof(void);
lz2_theta *lz2_theta_placement_new(void *buf);
#endif

/* Attach caller-supplied entry storage and reset the depth to zero. `types` must be
 * non-NULL; `names` may be NULL, in which case lookup by name is unavailable. `cap` is
 * the number of entries the storage holds. */
lz2_err lz2_theta_init(lz2_theta *th, lz2_term *types, uint32_t *names,
                       uint32_t cap);
/* Forget every entry by setting the depth to zero. A NULL handle is a no-op: the
 * operation has no failure to report and must not crash on an absent context. */
void    lz2_theta_clear(lz2_theta *th);

/* Push the type of one binder and return the new depth.
 *
 * `lz2_theta_push_ex` is the entry for new code: it shifts the type by one before
 * storing it, which is what a type must undergo when it is placed under the binder that
 * it describes. Shifting can fail, so the returns are `LZ_E_INTERNAL` for a NULL arena
 * or context, `LZ_E_DEPTH_EXCEEDED` when the capacity is exhausted, and the allocation
 * error of the shift otherwise. Depth is not changed on failure.
 *
 * `lz2_theta_push` stores the type verbatim. It exists only for fixtures whose indices
 * are already expressed at the pushed depth; a product caller that uses it will produce
 * the silently misaligned types described in the module header.
 *
 * `pop_to` returns to an earlier depth. A depth greater than the current depth is
 * `LZ_E_INTERNAL`, because the caller asked to restore a state that never existed; a
 * NULL context is the same error. */
lz2_err lz2_theta_push_ex(lz2_arena *a, lz2_theta *th, lz2_term type,
                          uint32_t name, uint32_t *depth_out);
lz2_err lz2_theta_push(lz2_theta *th, lz2_term type, uint32_t name,
                       uint32_t *depth_out);
lz2_err lz2_theta_pop_to(lz2_theta *th, uint32_t depth);

/* Look up the type of a binding, counting levels from the innermost binder.
 *
 * `i == 0` is the innermost binder. `lz2_theta_lookup_ex` rebases the stored entry to
 * the current depth before returning it, so the result is expressed in the caller's
 * current view; it may fail with the allocation error of that shift. `lz2_theta_lookup`
 * returns the stored handle unchanged and is the fixture-facing member of the unshifted
 * pair.
 *
 * A level at or beyond the current depth is `LZ_E_BAD_DEBRUIJN`; a lookup by name that
 * finds nothing is the same error. A NULL argument is `LZ_E_INTERNAL`.
 *
 * `lz2_theta_lookup_by_name` scans the optional name table from the innermost entry
 * outward and returns the first match. When no name table was supplied, a lookup by
 * name cannot succeed, and the answer is `LZ_E_BAD_DEBRUIJN`. */
lz2_err lz2_theta_lookup_ex(lz2_arena *a, const lz2_theta *th, uint32_t i,
                            lz2_term *type_out);
lz2_err lz2_theta_lookup(const lz2_theta *th, uint32_t i, lz2_term *type_out);
lz2_err lz2_theta_lookup_by_name(lz2_arena *a, const lz2_theta *th,
                                 uint32_t x, lz2_term *type_out);

/* The number of binders currently represented. This reports the depth as data; it
 * exposes no entry and no capacity. A NULL handle reports zero rather than failing,
 * because observation is not lookup: an absent context has no entries to report, while a
 * lookup into one is a request that must be answered with an error. */
uint32_t lz2_theta_depth(const lz2_theta *th);

#endif /* LZ2_THETA_H */
