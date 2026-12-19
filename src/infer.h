/* infer.h -- type inference, and the local context it reads.
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   lz2_infer computes the type of a term. Every term constructor is covered: Sort, Var,
 *   Const, Pi, Lam, App, Ind, Construct, Case, Fix and LetIn.
 *
 *   The local context Theta is consulted for every Var. A variable that cannot be found
 *   in Theta is reported as `LZ_E_BAD_DEBRUIJN`, never guessed at. Theta is a stack of
 *   types whose earlier depths remain valid while deeper ones are pushed (theta.h).
 *
 *   A term that is not well typed yields a verdict carrying a named error. Running out
 *   of budget yields INC without an error. The caller must distinguish the two: INC
 *   means "retry with a larger budget", an error means "this term is not well typed".
 *
 *   A type is not unique. Definitional equality is conversion (conv.h), so two inferred
 *   types may differ syntactically while being the same type.
 *
 * THE LEVEL CONVENTION
 *
 *   This is the most error-prone point in the module, and it is a convention rather than
 *   a theorem. Read it before touching level arithmetic.
 *
 *   Let A be a term and let n be the level of A's type, so that infer(A) = Sort n.
 *   `lz2_level_of_pi` takes n itself, not n-1: it wants the level of each side's TYPE,
 *   because that is what a universe level names. Passing A's own level (n-1) instead is
 *   off by one, and the mistake is silent: the result is a well-formed level that is
 *   simply too low.
 *
 *   For Pi(A, B), the implementation computes the level of infer(A) and the level of
 *   infer(B), then applies the two-branch rule of level.h. Measured:
 *
 *       infer(Sort 0)               = Sort 1
 *       infer(Pi(Prop, Prop))       = Sort 1    both sides' types are Sort 1
 *       infer(Pi(Prop, Type 0))     = Sort 2
 *       Pi(A, B) with B : Prop      = Sort 0    the second argument's type is Sort 0
 *
 *   Because the error is silent, the rule is stated here and computed in one function;
 *   no call site re-derives it.
 *
 * THE DELTA SET IS PRIVATE TO ONE INFERENCE
 *
 *   The delta set records constants already unfolded. Handing the caller's set to every
 *   nested reduction would make "already unfolded" span several judgements: a constant
 *   unfolded by one inference would not be unfolded by the next, and the same input
 *   would produce a type on the first call and a stuck constant on the second. The
 *   context therefore carries its own copy, seeded from the caller's set. The caller's
 *   set is read and never written.
 *
 *   The copy has fixed capacity. More entries than the capacity are truncated, and a
 *   NULL or zero-capacity set yields an empty copy. Both directions are safe: fewer
 *   remembered constants means more unfolding work and possibly more INC, never a wrong
 *   type.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not perform coercions, higher-order unification (which needs metavariables,
 *   not represented here), or inductive type construction beyond the declaration forms
 *   of sig.h. It does not decide admissibility of a declaration; positivity is decided
 *   in posjudge.
 *
 * RELATIONSHIP TO NEIGHBOURS
 *
 *   Depends on term.h, level.h, whnf.h and theta.h. Calls conv.h, and conv.h calls back
 *   through the `type_of` hook -- the cycle is cut by passing the capability in, not by a
 *   global. Theta's type and operations live in theta.h rather than here, so that the
 *   level module can use Theta without including infer.h.
 */
#ifndef LZ2_INFER_H
#define LZ2_INFER_H

#include "term.h"
#include "level.h"
#include "whnf.h"

#include "theta.h"

/* ------------------------------------------------------------------ */
/* Inference context                                                  */
/* ------------------------------------------------------------------ */
/* The context is public because the test hooks construct one and because the entry
 * points that fill it and the helpers that read it are compiled in separate translation
 * units. It has no invariant of its own: every field is supplied by `infer_with`, and a
 * caller that builds one by hand must zero it first (`CTX-ZERO`), because the fields
 * that `infer_with` does not touch would otherwise hold stack garbage. */

struct lz2_conv_hooks;   /* forward declaration: this header must not include conv.h */

/* An optional resolver from a constant identifier to an inductive handle.
 *
 * The case rule needs the head of the scrutinee's type to be an `Ind` node, while sig.h
 * permits a constructor head to be `Const(id)`. The resolver closes that gap for callers
 * that own a `cid`-to-`Ind` registry.
 *
 * Verdict semantics:
 *
 *   YES      `out_ind` is an `Ind` handle; it replaces the constant
 *   INC      undecided; the verdict is propagated
 *   NO       not resolved; the previous behaviour is used
 *   error    treated as NO: a resolver failure must not turn a type error into a kernel
 *            defect marker, so it degrades to "not resolved"
 *
 * A NULL resolver, or a NULL `fn`, means no resolution is attempted. */
typedef lz2_verdict (*lz2_ind_resolver_fn)(void *ctx, uint32_t const_id,
                                           lz2_term *out_ind);

typedef struct lz2_resolver {
    lz2_ind_resolver_fn fn;
    void               *ctx;
} lz2_resolver;

struct lz2_inf_ctx {
    lz2_arena     *a;
    /* The environment is copied into the context rather than pointed at the caller's
     * stack. The conversion callbacks installed by `lz2_check` point back at this
     * context, and they run after `infer_with` has returned; the copy keeps the
     * environment alive for exactly as long as the context that owns it. */
    lz2_env        env_buf;
    const lz2_env *env;
    /* Optional constant-to-inductive resolver. Always assigned by `infer_with`, so it is
     * never uninitialised; NULL means no resolution. */
    const lz2_resolver *res;
    lz2_theta     *th;
    /* The private delta set described in the module header. Seeded from the caller's
     * set, never written back. */
    lz2_delta      dl;
    /* Storage for the private delta set: `NE_MAX_DELTA` entries, enough for every fixture
     * in this kernel. Keeping the array inside the context gives the set the same
     * lifetime as the context, which is the contract the pointer field above needs. */
    uint32_t       delta_buf[NE_MAX_DELTA];
    lz2_fuel       fuel;
    uint32_t       depth;
    /* P5: level-parameter scope of the declaration currently being checked.
     * Old entry points use n_params == 0. */
    lz2_lscope     level_scope;
    /* P3 level-decision workspace.  Embedded so a checking session reuses one
     * scratch buffer (no per-comparison allocation, no global state). */
    lz2_lvl_ws     lws;
    unsigned char  lws_buf[LZ2_LEVEL_WS_BYTES];
};

typedef struct lz2_inf_ctx inf_ctx;
/* ------------------------------------------------------------------ */
/* Inference                                                          */
/* ------------------------------------------------------------------ */

/* `lz2_infer` with an optional resolver. `res == NULL` behaves exactly like
 * `lz2_infer`; the resolver is the only difference and is described above. */
lz2_verdict lz2_infer_r(lz2_arena     *a,
                        const lz2_env *env,
                        lz2_theta     *th,
                        lz2_delta     *delta,
                        lz2_fuel       fuel_io,
                        lz2_term       t,
                        lz2_term      *out,
                        lz2_fuel      *fuel_out,
                        const lz2_resolver *res);

/* P5 scoped entry points.  Raw `Ind` / `Construct` templates use level
 * parameters `0..sc.n_params-1`; the old entry points are the sc.n_params==0
 * compatibility calls. */
lz2_verdict lz2_infer_r_scoped(lz2_arena     *a,
                               const lz2_env *env,
                               lz2_theta     *th,
                               lz2_delta     *delta,
                               lz2_fuel       fuel_io,
                               lz2_lscope     sc,
                               lz2_term       t,
                               lz2_term      *out,
                               lz2_fuel      *fuel_out,
                               const lz2_resolver *res);

lz2_verdict lz2_infer_scoped(lz2_arena     *a,
                             const lz2_env *env,
                             lz2_theta     *th,
                             lz2_delta     *delta,
                             lz2_fuel       fuel_io,
                             lz2_lscope     sc,
                             lz2_term       t,
                             lz2_term      *out,
                             lz2_fuel      *fuel_out);

/* Infer the type of `t`. `*out` receives a type term, not necessarily in weak head
 * normal form.
 *
 *   YES                      succeeded; `*out` is the type
 *   INC without an error     budget or depth exhausted; `*out` is not written
 *   INC with a named error   the term is not well typed
 *
 * `fuel_out`, when non-NULL, receives the remaining budget. The caller's delta set is
 * read to seed the private copy and is not modified. */
lz2_verdict lz2_infer(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_theta     *th,
                      lz2_delta     *delta,
                      lz2_fuel       fuel_io,
                      lz2_term       t,
                      lz2_term      *out,
                      lz2_fuel      *fuel_out);

/* Check that `t` has type `T`: infer the type, then compare it with `T` by conversion.
 *
 * This is the only implementation of the checking judgement. It does not compare weak
 * head normal forms structurally: conversion recurses under binders, so a redex inside a
 * Pi's body is respected, whereas a head-only comparison would reject two types that are
 * definitionally equal.
 *
 * The conversion verdict is returned unchanged. YES and NO mean what they say; INC is not
 * folded into NO, because an exhausted budget is not evidence of inequality.
 *
 * `fuel_out`, when non-NULL, receives the remaining budget on both the inference failure
 * path and the conversion path, so a caller accounting for spent budget sees a
 * meaningful value even when the check fails. */
lz2_verdict lz2_check_fuel(lz2_arena     *a,
                           const lz2_env *env,
                           lz2_theta     *th,
                           lz2_delta     *delta,
                           lz2_fuel       fuel_io,
                           lz2_term       t,
                           lz2_term       T,
                           lz2_fuel      *fuel_out);

lz2_verdict lz2_check_fuel_scoped(lz2_arena     *a,
                                  const lz2_env *env,
                                  lz2_theta     *th,
                                  lz2_delta     *delta,
                                  lz2_fuel       fuel_io,
                                  lz2_lscope     sc,
                                  lz2_term       t,
                                  lz2_term       T,
                                  lz2_fuel      *fuel_out);

lz2_verdict lz2_check_scoped(lz2_arena     *a,
                             const lz2_env *env,
                             lz2_theta     *th,
                             lz2_delta     *delta,
                             lz2_fuel       fuel_io,
                             lz2_lscope     sc,
                             lz2_term       t,
                             lz2_term       T);

/* `lz2_check_fuel` without the budget output. */
lz2_verdict lz2_check(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_theta     *th,
                      lz2_delta     *delta,
                      lz2_fuel       fuel_io,
                      lz2_term       t,
                      lz2_term       T);

/* Whether `T` is a proposition: whether the type of `T` reduces to `Sort 0`.
 *
 * This asks about T's type, not about T itself. Asking whether T is Prop would make two
 * different universes compare equal and would disable proof irrelevance for real
 * propositions.
 *
 * On YES, `*out_is_prop` is 1 when T's type is `Sort 0` and 0 otherwise. The 0 therefore
 * covers both "not a proposition" and "the type is not a universe at all"; there is no
 * third value, and the conversion checker treats 0 as "the rule does not apply". Inference or
 * reduction failures are returned as their own verdicts, and `*out_is_prop` remains 0.
 * A NULL output is `LZ_E_INTERNAL`. */
lz2_verdict lz2_is_prop(lz2_arena     *a,
                        const lz2_env *env,
                        lz2_theta     *th,
                        lz2_delta     *delta,
                        lz2_fuel       fuel_io,
                        lz2_term       T,
                        int           *out_is_prop);

/* ------------------------------------------------------------------ */
/* Positional checking of constructor arguments                       */
/* ------------------------------------------------------------------ */
/* Check, in order, whether `args[0..nargs-1]` fit the first `nargs` domains of the
 * signature `sig`.
 *
 * The signature is a Pi chain, and an argument is an external-view term. The two views
 * are related by substitution, not by a shift: domain j mentions the chain's first j
 * binders, so substituting the first j arguments into it yields a term in the caller's
 * view, which can then be compared with the inferred type of `args[j]`. Shifting either
 * side instead would move the wrong indices; lowering the domain would leave free
 * variables that the external view has no name for.
 *
 * The arguments are inferred at the depth the function was entered with. That depth is
 * restored before each inference, because the loop must not accumulate extensions: an
 * argument's `Var i` denotes the caller's level i, and reading it at a deeper level would
 * silently substitute a just-pushed type and make every position after the first compare
 * equal.
 *
 * A category mismatch is reported in two ways, and the difference is deliberate. When
 * the argument is a type, the argument's type is a universe, and the position expects an
 * element, the pair is definitely wrong: `LZ_E_STUCK`. When the position's domain is not
 * a universe and the argument itself is a sort, the judgement is out of its domain:
 * `INC` with `LZ2_CUT_LEVEL`. Neither case is a silent YES.
 *
 * Results:
 *
 *   all checked positions agree   YES; `*out_used` is the number checked
 *   a definite mismatch           a verdict carrying `LZ_E_STUCK`
 *   undecidable                   INC, propagated unchanged; `*out_used` says how far
 *   the chain is shorter than `nargs`, or breaks early   YES with `*out_used < nargs`
 *
 * The last row is the one callers most often get wrong: a short chain is not a failure of
 * this function, and the caller must compare `*out_used` with `nargs` to see that not
 * every argument was checked. A NULL arena or context is `LZ_E_INTERNAL`; a NULL argument
 * array with a nonzero count, or a missing signature, is `LZ_E_BAD_REF`; more arguments
 * than the fixed stack bound is `LZ_E_ARENA_FULL`.
 *
 * The context is restored to its entry depth on every exit path. */
lz2_verdict lz2_check_args_against_sig(lz2_arena     *a,
                                       const lz2_env *env,
                                       lz2_theta     *th,
                                       lz2_delta     *delta,
                                       lz2_fuel       fuel_io,
                                       lz2_term       sig,
                                       const lz2_term *args,
                                       uint32_t       nargs,
                                       uint32_t      *out_used);

#endif /* LZ2_INFER_H */
