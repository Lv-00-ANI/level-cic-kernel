/* level.h -- universe levels.
 *
 * WHAT THIS MODULE DOES
 *
 *   A level is a natural number: 0 denotes Prop, and n+1 denotes Type n. One choice
 *   collapses most of the usual level machinery. Normalisation is the identity,
 *   equivalence is numeric equality, and ordering is numeric comparison; the functions
 *   in this header give those operations names, so that a call site reads as a level
 *   operation rather than as arithmetic on an integer.
 *
 * WHAT IS GIVEN UP
 *
 *   Level polymorphism. A level that is a variable, or an expression over variables,
 *   cannot be represented, so a declaration cannot be polymorphic in its universe. Every
 *   level is concrete at the point the declaration is elaborated.
 *
 *   The practical cost is that the same declaration may have to be written at more than
 *   one level. That is acceptable here; it would not be acceptable to describe this
 *   calculus as more general than it is.
 *
 * THE ONE ARITHMETIC RULE THAT MATTERS
 *
 *   Pi(A, B) lives at a level determined by the levels of A's type and B's type, with a
 *   special case for B : Prop. The subtlety is what "the level of A" means: the function
 *   takes the level of A's TYPE, not the level of A itself. A caller that computes this
 *   for itself is off by one, and the result is a level that is well formed and wrong;
 *   no subsequent check can detect it, because both levels are legal values.
 *
 *   Consequently the computation exists once, below, and the wrappers that turn type
 *   terms into levels exist so that no caller re-derives the convention.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not decide whether a level is admissible in a position; admissibility is the
 *   argument checker's judgement. It does not inspect terms except in the two wrappers
 *   that read a universe from a type term, and it does not refuse to construct Sort MAX:
 *   that term must exist, because it is the type of Sort (MAX-1). The overflow boundary
 *   is therefore at successor, not at the sort constructor.
 */
#ifndef LZ2_LEVEL_H
#define LZ2_LEVEL_H

#include "term.h"
#include "theta.h"

/* P1: the value type is `lz2_lvl` (64-bit, see level_rep.h).  LZ2_LVL_PROP
 * and LZ2_LVL_TYPE0 are the two semantic constants; LZ2_LVL_MAX is the largest
 * concrete value.
 *
 * They are not tunable thresholds and therefore do not belong in config.h: the state-
 * ments "Prop is level 0" and "Type 0 is level 1" are part of the typing rule, not a
 * resource bound. Changing a threshold changes where behaviour stops; changing these
 * changes the rule itself. */
#define LZ2_LVL_PROP 0u
#define LZ2_LVL_TYPE0 1u

/* The level of a domain's type, as used by the Pi rule.
 *
 *   dom_lvl(Prop)   = 1
 *   dom_lvl(Type n) = n
 *
 * ⚠ The Prop case has **no effect on the Pi rule**, and must not be justified by one.
 *
 *   The Pi rule early-returns when the codomain is `Type 0`; in every other case it
 *   takes `max(dom_lvl, cod)` with `cod >= 1`, so `max(1, cod)` and `max(0, cod)` agree.
 *   The special case is therefore unobservable there, and removing it changes no Pi
 *   result. (Verified by exhausting a 96x96 grid of domain/codomain levels: both
 *   versions produce identical output.)
 *
 *   What it does affect is `lz2_dom_lvl` itself: the mapping above is the function's
 *   contract, and a criterion pins it directly. That is the only reason it exists.
 *
 *   An earlier version of this comment claimed that without the special case
 *   `Pi (x : Prop). B` would come out one level too small. That is false, for the reason
 *   given above -- the codomain-is-Type-0 case never reaches the maximum. A wrong
 *   justification is worse than none: it makes a removable line look load-bearing. */
lz2_lvl lz2_dom_lvl(lz2_lvl level_of_domain);

/* The successor of a level, with an explicit overflow report.
 *
 * This is the kernel's only addition to a level. `lz2_lvl` is `unsigned int`, so the
 * successor of `0xFFFFFFFF` cannot be represented. The contract is:
 *
 *   representable    sets `*ok = 1` and returns `l + 1`
 *   not representable sets `*ok = 0` and returns 0
 *
 * The caller must test `*ok` before using the value. `ok` may be NULL when the caller has
 * already established that the level cannot be maximal.
 *
 * Confining the addition here is what prevents a missed overflow: a guard added at one
 * call site does not protect the next `+1` written elsewhere, whereas a single function
 * leaves nowhere for a bare addition to be written. */
#define LZ2_LVL_MAX 0xFFFFFFFFu
lz2_lvl lz2_level_succ(lz2_lvl l, int *ok);

/* The two branches of the Pi rule.
 *
 *   cod_ty_lvl == 0   Sort(Pi) = Prop
 *   otherwise         Sort(Pi) = max(dom_lvl(dom_sort), cod_ty_lvl)
 *
 * `dom_sort` is the level of the domain's type; `cod_sort` is the level of the
 * codomain's type. The first branch does not consult the domain: a Pi whose codomain is
 * a proposition is itself a proposition, whatever the domain is.
 *
 * Passing the codomain's own level instead of the level of its type shifts the result by
 * one and can turn the first branch into the second, which is the error described in the
 * module header. */
lz2_lvl lz2_level_of_pi(lz2_lvl dom_sort, lz2_lvl cod_sort);

/* The Pi-level computation applied to two type terms.
 *
 * Reads the universe of each type term with `lz2_try_sort_level`, then calls
 * `lz2_level_of_pi`. `*out` is written only on success.
 *
 * Returns `LZ_E_STUCK` when either argument is not a `Sort` term, because then the
 * argument is not a type and the question has no answer. A NULL arena or a NULL `out`
 * is also reported as a failure; no partial result is written. */
lz2_err lz2_level_of_pi_of_types(const lz2_arena *a,
                                 lz2_term A_ty, lz2_term B_ty,
                                 lz2_lvl *out);

/* The Pi-level computation when a codomain type is a variable.
 *
 * A variable's type is found through the local context, and that type may itself be a
 * variable, so the answer is the maximum of the universe levels reachable by following
 * the chain "a level, then the type stored for it". The walk is breadth-first and each
 * level is visited once, so it terminates on every input.
 *
 * Links may point either way in the context; an index that points at a level beyond the
 * context, a repeated visit (a cycle), or a type on the chain that is neither a variable
 * nor a universe is a named failure. The error split is deliberate: a cycle is
 * `LZ_E_BAD_DEBRUIJN`, an out-of-range level in the chain is `LZ_E_STUCK`, and a scratch
 * area that is too small is `LZ_E_ARENA_FULL`. Reporting a cycle as "undecidable" would
 * make the two facts indistinguishable to a caller.
 *
 * `layer` counts levels from the innermost binder, the same convention as
 * `lz2_theta_lookup_ex`. `scratch` is supplied by the caller and must hold at least
 * `2 * depth` values (a queue and a visited bitmap); the context is opaque and the
 * kernel does not allocate, so the capacity must enter through the signature. */
lz2_err lz2_level_of_pi_of_var_layer(lz2_arena *a, const lz2_theta *th,
                                     uint32_t layer, uint32_t *scratch,
                                     uint32_t n_scratch, lz2_lvl *out);

/* Split a level into a base and a successor count.
 *
 * In this representation every level is a successor chain over Prop, so the base is 0
 * and the count is the level itself. The function exists so that callers written against
 * the general interface have a definition to call. Either output may be NULL. */
void lz2_to_offset(lz2_lvl l, lz2_lvl *base, unsigned *k);

/* The normal form of a level. Every value is already normal, so this is the identity. */
lz2_lvl lz2_level_normalize(lz2_lvl l);

/* Equivalence and ordering, both by numeric comparison of normal forms. */
int lz2_level_equiv(lz2_lvl l1, lz2_lvl l2);
int lz2_level_geq(lz2_lvl l1, lz2_lvl l2);

/* Strict ordering. Diagnostic and sorting only; no decision depends on it. */
int lz2_level_lt(lz2_lvl l1, lz2_lvl l2);

/* ==================================================================== */
/* P2/P3: level expressions, normalization and three-valued decisions   */
/* ==================================================================== */

/* Scratch workspace.  The kernel never allocates: every intermediate map,
 * entry, key and condition-set node comes out of this caller-owned buffer.  A
 * call restores `used` before returning, so one workspace can be reused across
 * a whole checking session.  An exhausted workspace is a resource result
 * (INC/CUT_RESOURCE at the decision layer), never a negative answer. */
lz2_err lz2_lvl_ws_init(lz2_lvl_ws *ws, void *buf, size_t cap);

/* Expression constructors.  A concrete operand stays a concrete value; a
 * symbolic one allocates an arena node.  `LZ2_E_LEVEL_OVERFLOW` means a
 * concrete part or successor count would exceed LZ2_LVL_MAX. */
lz2_err lz2_level_param(lz2_arena *a, uint32_t idx, lz2_lvl *out);
lz2_err lz2_level_succ_ex(lz2_arena *a, lz2_lvl l, lz2_lvl *out);
lz2_err lz2_level_max_ex(lz2_arena *a, lz2_lvl u, lz2_lvl v, lz2_lvl *out);
lz2_err lz2_level_imax_ex(lz2_arena *a, lz2_lvl u, lz2_lvl v, lz2_lvl *out);

/* Normalization into an arena node (may return LZ_E_ARENA_FULL).  The result
 * is in the Géran canonical form; normalize is idempotent up to structural
 * identity of the canonical expression. */
lz2_err lz2_level_normalize_ex(lz2_arena *a, lz2_lvl_ws *ws,
                               lz2_lscope sc, lz2_lvl l, lz2_lvl *out);

/* Three-valued equivalence / ordering.  Both return LZ_OK with `*out` set to
 * YES/NO/INC (INC carries LZ2_CUT_RESOURCE or LZ2_CUT_LEVEL); a malformed
 * handle or out-of-scope parameter is reported as an lz2_err and no verdict is
 * written.  A NULL/insufficient workspace yields INC, never NO. */
lz2_err lz2_level_equiv_ex(const lz2_arena *a, lz2_lvl_ws *ws,
                           lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                           lz2_verdict *out);
lz2_err lz2_level_leq_ex(const lz2_arena *a, lz2_lvl_ws *ws,
                         lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                         lz2_verdict *out);

/* Pi level rule in its unified form: imax(dom_sort, cod_sort).  The old
 * `lz2_level_of_pi` stays as the concrete fast/compatibility path. */
lz2_err lz2_level_of_pi_ex(lz2_arena *a, lz2_lvl_ws *ws,
                           lz2_lvl dom_sort, lz2_lvl cod_sort,
                           lz2_lvl *out);

/* P4 helpers: does the level contain a `param` node, and substitute
 * `param i` with `args[i]` rebuilding only changed level nodes.  Out-of-range
 * parameter indices are `LZ_E_BAD_REF`. */
lz2_err lz2_level_has_param(const lz2_arena *a, lz2_lvl l, int *has);
lz2_err lz2_level_subst_params(lz2_arena *a, lz2_lvl l,
                               const lz2_lvl *args, uint32_t nargs,
                               lz2_lvl *out);

/* P5: validate that every parameter occurrence in `l` is within `sc`. */
lz2_err lz2_level_scope_check(const lz2_arena *a, lz2_lscope sc, lz2_lvl l);

#endif /* LZ2_LEVEL_H */