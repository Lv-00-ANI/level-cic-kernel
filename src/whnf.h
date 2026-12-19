/* whnf.h -- weak head normal form, and the environment the reducer consults.
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   lz2_whnf reduces a term until its HEAD is in normal form, and stops there. "Head"
 *   means the outermost node only: the arguments of an application are left alone, and
 *   the body of a lambda is left alone. That is exactly as much reduction as the
 *   conversion checker needs, and no more.
 *
 *   Five rules can fire on a head:
 *
 *       beta    (\x. b) a          -> b[x := a]         several arguments at once
 *       delta   Const c            -> its body         only when delta is allowed and
 *                                                      the environment has a body
 *       zeta    let x := v in b    -> b[x := v]
 *       iota    Case (Ctor i ...)  -> the matching branch
 *       fix     Fix f applied to   -> one unfolding     only when the argument has
 *               a constructor                            reduced to a constructor
 *
 *   Anything else is already a head normal form: sorts, variables, inductive types,
 *   constructors, applications whose head is a variable or a lambda-free form, lambdas
 *   themselves, and constants the environment declines to unfold.
 *
 *   The fixed-point rule carries a guard rather than a side condition on types: it fires
 *   only on a constructor-headed argument, so each unfolding descends on a subterm and
 *   cannot loop. Whether the guard is well formed is the inference layer's question.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   Full normalisation. This function does not descend into arguments or bodies; a
 *   caller that needs a normal form must traverse the structure itself.
 *
 *   Termination by itself. The number of steps is bounded by the budget passed in
 *   lz2_fuel, and running out yields INC rather than a wrong answer. The kernel's
 *   soundness does not rest on this function terminating; it rests on callers treating
 *   INC as "undecided".
 *
 * THE ONE INVARIANT THAT MATTERS
 *
 *   No existing node is ever modified. Reduction allocates new nodes; the input term
 *   keeps its handle and its contents. Consequently:
 *
 *     - "the result has the same handle as the input" means no rule fired;
 *     - two callers may hold the same term without coordinating, because neither can
 *       observe a change made by the other.
 *
 * THE ONE REDUCTION PARAMETER
 *
 *   There is no visibility set and no "face" argument. The only observable difference in
 *   reduction is whether a constant may be unfolded, and that is a single boolean,
 *   expressed by choosing one of the named entry points:
 *
 *       lz2_whnf_typing     delta allowed       the inference layer
 *       lz2_whnf_conv       delta allowed       the conversion checker
 *       lz2_whnf_nodelta    delta forbidden     callers that need the constant to stay
 *
 *   `typing` and `conv` behave identically today. They remain two names because they
 *   answer to different callers, and a future divergence would have a place to live;
 *   neither name adds a behaviour that the other lacks.
 *
 *   Strong reduction deliberately has no entry. Nothing in this kernel reduces to a full
 *   normal form, so an entry for it would be a second name for one of the three above.
 *
 * RELATIONSHIP TO NEIGHBOURS
 *
 *   Depends on term.h and level.h. Called by conv.h and infer.h. The environment is a set
 *   of callbacks, so this module never includes or reaches into the object layer: the
 *   only way a constant acquires a body is through the caller's get_body hook.
 *
 *   A constant the environment reports as missing is an error, not an opaque term: a
 *   reference to something that does not exist must not be silently accepted as a
 *   constant that exists without a body. A constant that exists and has no body
 *   (opaque, assumed, or declared by signature only) is legal and stops reduction.
 *   When no environment is supplied at all, reference integrity is not checked, because
 *   there is no one to ask.
 */
#ifndef LZ2_WHNF_H
#define LZ2_WHNF_H

#include "term.h"
#include "whnf_cache.h"
#include "recursor.h"

/* A node-count bound kept for callers that still want one.
 *
 * Not used by this module's decision path. It is derived from the slot capacity of the
 * structural comparison, because a bound written as a literal goes stale as soon as the
 * real capacity changes -- and when it went stale here, the failure direction was the
 * wrong one: terms that could not be compared were treated as definitely different. */
#define LZ2_WHNF_EQ_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))
_Static_assert((LZ2_MAX_TERM_STR_CAP) >= 2u,
               "LZ2_WHNF_EQ_NODES must leave at least one slot of headroom for struct_eq");
#include "level.h"

/* ------------------------------------------------------------------ */
/* Object-layer callbacks                                             */
/* ------------------------------------------------------------------ */

/* A body lookup has three outcomes, and they are not two.
 *
 *   OK        the constant exists and has a body that may be unfolded
 *   NO_BODY   the constant exists but has no body (opaque, assumed, signature only);
 *             reduction stops at the constant
 *   MISSING   there is no such constant; the reference is broken
 *
 * Collapsing NO_BODY and MISSING would make a reference to a non-existent constant look
 * like a legitimate opaque constant, which is the failure this type prevents. */
typedef enum {
    LZ2_LOOKUP_OK      = 0,
    LZ2_LOOKUP_NO_BODY = 1,
    LZ2_LOOKUP_MISSING = 2
} lz2_lookup;

/* The answer to "is this constant the WellFounded predicate the environment
 * declares?"  There are three answers because a callback must be allowed to say
 * "I do not know"; folding that into "no" would turn an undecided lookup into a
 * false type error.
 *
 *   NOT_DECLARED  definitely not one of the declared WellFounded constants
 *   DECLARED      explicitly declared by the environment
 *   UNKNOWN       the environment cannot decide right now
 *
 * The kernel never guesses this from a constant's type or shape.  A predicate
 * applied to R is not WellFounded merely because it has the right type; only a
 * DECLARED answer may make the Fix typing rule accept. */
typedef enum {
    LZ2_WF_NOT_DECLARED = 0,
    LZ2_WF_DECLARED     = 1,
    LZ2_WF_UNKNOWN      = 2
} lz2_wf_answer;

typedef struct lz2_env {
    /* The constant's type. Read by the inference layer, not by reduction. */
    lz2_lookup (*get_type)(void *ctx, uint32_t obj, lz2_term *out);

    /* The constant's body. Read by the delta rule; three-valued, see above. */
    lz2_lookup (*get_body)(void *ctx, uint32_t obj, lz2_term *out);

    /* P4: level-parameter arity of the object's declaration.  NULL means the
     * legacy environment where every object has arity 0.  A non-NULL callback
     * must return LZ2_LOOKUP_OK with the arity (0 included); MISSING/other is
     * a failure, never silently arity 0. */
    lz2_lookup (*get_level_arity)(void *ctx, uint32_t obj, uint32_t *out);

    /* Whether the constant may be unfolded. Must be a pure function of the object:
     * two calls with the same arguments must agree, because reduction consults it
     * between steps and a changing answer would make the result order-dependent. */
    int        (*is_transparent)(void *ctx, uint32_t obj);

    /* Declaration height. Reserved for a future reduction order; reduction does not
     * read it today. */
    uint32_t   (*get_height)(void *ctx, uint32_t obj);

    /* Optional WellFounded declaration, read only by `infer(Fix)`.
     *
     * NULL means the environment has not declared any WellFounded constant: Fix
     * keeps its previous behaviour and reports INC/CUT_LOOKUP after its other
     * fields check out.  A non-NULL callback is trusted to name the constant
     * explicitly; the inference rule compares the head constant of `wf`'s type
     * with this answer and never tests "is it some predicate of the right type".
     * In particular a predicate that is structurally well formed but not named
     * here is rejected with STUCK (or INC if the callback is UNKNOWN).
     *
     * The environment must supply the constant's type through `get_type` as
     * usual; this hook only identifies the constructor, it does not synthesize
     * its type or the Acc inductive. */
    lz2_wf_answer (*is_well_founded)(void *ctx, uint32_t obj);

    /* Recursor reduction metadata.  These are pure queries:
     *
     *   get_recursor       OK        obj is a recursor with complete metadata
     *                      NO_BODY   obj exists but is not a recursor
     *                      MISSING   obj is unknown to this environment
     *   get_recursor_rule  OK        a rule exists for ctor_index
     *                      NO_BODY   this constructor has no rule (legal: a
     *                                recursor with no iota rules stops)
     *                      MISSING   metadata unavailable
     *
     * whnf only attempts reduction when get_recursor answers OK and both
     * callbacks are non-NULL.  Any other answer means "not reducible", never
     * BAD_REF.  The type remains the get_type answer; these callbacks do not
     * duplicate it.  Output term handles live in the same arena as the terms
     * being reduced and the answers must be stable for the environment's
     * lifetime (the whnf cache key contains no environment content).
     *
     * NULL (both, or either one) preserves the old environment's behaviour:
     * no recursor reduction is attempted. */
    lz2_lookup (*get_recursor)(void *ctx, uint32_t obj,
                               lz2_recursor_shape *out);
    lz2_lookup (*get_recursor_rule)(void *ctx, uint32_t obj, uint32_t ctor_index,
                                    uint32_t *nfields_out, lz2_term *rhs_out);

    void *ctx;
} lz2_env;

/* ------------------------------------------------------------------ */
/* The delta set and the fuel                                        */
/* ------------------------------------------------------------------ */

/* The constants already unfolded during one judgement.
 *
 * The set belongs to the caller, not to this module: it is created at the start of a
 * judgement and reset at its end, so two judgements cannot share unfolding decisions.
 * A constant is added before its body is unfolded, so a cyclic declaration cannot make
 * reduction unfold the same constant twice in one judgement.
 *
 * The buffer is caller-supplied; `lz2_delta_add` reports `LZ_E_ARENA_FULL` when it is
 * full rather than silently allowing a second unfolding. */
typedef struct lz2_delta {
    uint32_t *ids;
    uint32_t  cap;
    uint32_t  n;
    /* P4: per-entry level signature, parallel to ids[0..n).  The signature is
     * 0 for a no-universe-argument constant (the arity-0 compatibility path).
     * It lives inline so the old `lz2_delta_init(d, buf, cap)` remains the
     * only initializer callers need. */
    uint32_t  sigs[LZ2_DELTA_SIG_CAP];
} lz2_delta;

void      lz2_delta_init(lz2_delta *d, uint32_t *buf, uint32_t cap);
void      lz2_delta_clear(lz2_delta *d);
int       lz2_delta_has(const lz2_delta *d, uint32_t obj);
lz2_err   lz2_delta_add(lz2_delta *d, uint32_t obj);
/* Signature-aware delta entries: same object with a different level
 * signature is a different unfolding and must not be blocked by an older
 * entry. */
int       lz2_delta_has_sig(const lz2_delta *d, uint32_t obj, uint32_t sig);
lz2_err   lz2_delta_add_sig(lz2_delta *d, uint32_t obj, uint32_t sig);

/* The reduction budget.
 *
 *   red     steps for the current frame; exhausting it yields INC/CUT_FUEL
 *   depth   a **decrementing** depth budget: each descent consumes one, and hitting zero
 *           yields INC/CUT_DEPTH. `whnf` consumes it for its own sub-calls (a `Case`
 *           scrutinee, a `Fix` argument).
 *   depth_cap
 *           an **absolute** ceiling on recursion depth, independent of how much budget
 *           is left. `infer` and `conv` compare their own depth counters against this.
 *
 * Why two numbers instead of one
 *
 *   They answer different questions. `depth` asks "how much deeper may this one traversal
 *   go before it must stop and say INC?" -- it is spent as the traversal proceeds, so two
 *   sibling sub-calls cannot both use the whole allowance. `depth_cap` asks "how deep may
 *   any traversal go at all?" -- a fixed bound derived from how the explicit stacks were
 *   sized, which does not shrink as work is done.
 *
 *   Folding them into one field, which is what this struct used to do, means the second
 *   question is answered by whatever the first one has left over. That is how a `conv`
 *   comparison ended up measuring a value that `whnf` had already decremented.
 *
 * A budget is not semantics: it bounds work, not the set of terms that have a normal
 * form. Hence its exhaustion is INC, never NO. */
typedef struct lz2_fuel {
    uint32_t red;
    uint32_t depth;       /* decrementing budget: consumed by whnf */
    uint32_t depth_cap;   /* absolute ceiling: read by infer and conv */
} lz2_fuel;

lz2_fuel lz2_fuel_default(void);

/* The absolute depth ceiling in force for a given budget.
 *
 * `LZ2_MAX_STRUCT_DEPTH` is what the explicit stacks were sized for, so no call may
 * exceed it. A caller may ask for **less** by setting `fuel.depth_cap`; this returns
 * that value. A caller cannot raise it.
 *
 * `0` means "use the build-time ceiling" -- and that case is evaluated **here**, in the
 * comparison, rather than only at the entry points. A caller that fills `lz2_fuel` with a
 * partial initialiser, or that calls `infer`/`conv` directly instead of going through
 * `whnf`, would otherwise present `depth_cap == 0` and be told the depth is already
 * exhausted. Zero has to mean "unset", not "no room", or every such caller breaks. */
static inline uint32_t lz2_depth_cap(lz2_fuel f)
{
    if (f.depth_cap != 0u && f.depth_cap < (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
        return f.depth_cap;
    }
    return (uint32_t)LZ2_MAX_STRUCT_DEPTH;
}

/* ------------------------------------------------------------------ */
/* whnf                                                               */
/* ------------------------------------------------------------------ */

/* Weak head reduction through the named entry points above.
 *
 * Exceeding the step budget returns INC/CUT_FUEL; exceeding the depth budget returns
 * INC/CUT_DEPTH. Neither is an error code: an undecided answer must not be reported as a
 * negative answer, and a caller that turns INC into NO rejects well-typed terms.
 *
 * A broken reference (see the module header) returns a verdict carrying
 * `LZ_E_BAD_REF`. `fuel_out`, when non-NULL, receives the remaining budget on every
 * path, including failures, so a caller can account for what a failed call consumed.
 *
 * `typing` and `conv` differ only in intent; both allow delta. */
lz2_verdict lz2_whnf_typing(lz2_arena      *a,
                            const lz2_env  *env,
                            lz2_delta      *delta,
                            lz2_fuel        fuel_io,
                            lz2_term        t,
                            lz2_term       *out,
                            lz2_fuel       *fuel_out);

lz2_verdict lz2_whnf_conv(lz2_arena      *a,
                          const lz2_env  *env,
                          lz2_delta      *delta,
                          lz2_fuel        fuel_io,
                          lz2_term        t,
                          lz2_term       *out,
                          lz2_fuel       *fuel_out);

/* The conversion-side entry with a caller-supplied memo table.
 *
 * With `cache == NULL` this is exactly `lz2_whnf_conv`. The cache is keyed on the length
 * of the delta set, so its lifetime must not outlive one judgement: the delta set is
 * cleared at a judgement boundary, and a cache kept across that boundary would answer a
 * later judgement with an earlier one's result. Entries are inserted only when the delta
 * length did not change during the computation. */
lz2_verdict lz2_whnf_conv_cached(lz2_arena      *a,
                                 const lz2_env  *env,
                                 lz2_delta      *delta,
                                 lz2_fuel        fuel_io,
                                 lz2_term        t,
                                 lz2_term       *out,
                                 lz2_fuel       *fuel_out,
                                 lz2_whnf_cache *cache);

/* The third named entry: delta forbidden.
 *
 * It keeps the full signature (environment, delta set, budget) so that "no delta with an
 * environment" is expressible and testable. The delta set is still passed because some
 * callers share one across several reductions, and the set is not consulted when delta is
 * forbidden.
 *
 * Delta is disabled by the entry, not by an empty delta buffer: a zero-capacity set would
 * turn delta into an `LZ_E_ARENA_FULL` error the moment a constant was unfolded, which is
 * a different behaviour from leaving the constant in place. */
lz2_verdict lz2_whnf_nodelta(lz2_arena      *a,
                             const lz2_env  *env,
                             lz2_delta      *delta,
                             lz2_fuel        fuel_io,
                             lz2_term        t,
                             lz2_term       *out,
                             lz2_fuel       *fuel_out);

/* Weak head reduction without an environment and without delta.
 *
 * A convenience for callers that have no object layer: beta, zeta and iota still fire,
 * and every constant stays where it is. It cannot report a missing constant, because
 * there is no environment to ask. */
lz2_verdict lz2_whnf_no_delta(lz2_arena *a, lz2_term t, lz2_term *out);

#endif /* LZ2_WHNF_H */

/* REDUCTION PRECONDITION: the input must be a WELL-TYPED term
 *
 * Every entry in this header assumes `t` is well typed. That is not a shortcut: it is the
 * standard division of labour in a kernel. The type checker rejects bad terms; the
 * reducer is correct on good ones.
 *
 * Three out-of-domain shapes are known and undefined; all three are reachable only from
 * an entry that does not type check:
 *
 *   (1) over-application    Case(motive, ((S O) O), branches)
 *         the extra argument is applied to the branch, producing a meaningless App
 *   (2) under-application   Case(motive, S, branches)
 *         no argument is consumed, so the whole Case collapses to the branch itself
 *   (3) cross-inductive     Case(a Nat motive, a constructor of another family)
 *         the Nat branch is selected, and it does not apply to the other family
 *
 * The reducer cannot close these gaps because the information is not in the term.
 * (1) and (2) need the constructor's arity, and a Construct node stores only a handle to
 * its inductive, which is not necessarily a usable constructor table at reduction time.
 * (3) needs an inductive identity on the Case node, which the representation does not
 * carry. All three are representation gaps -- store an arity, or an inductive handle on
 * Case -- not reduction-algorithm mistakes.
 *
 * This is a boundary, not a claim that the cases are fixed. Behaviour outside the domain
 * is undefined, but it must not crash: the depth guard exists for exactly that. A change
 * that defines these cases must change the representation first, and must land its
 * criterion before the change.
 */
