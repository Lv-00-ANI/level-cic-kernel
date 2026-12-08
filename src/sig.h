/* sig.h -- constructor signatures and index instantiation.
 *
 * WHAT THIS MODULE DOES
 *
 *   Given an inductive declaration and a constructor index, produces the constructor's
 *   signature, and instantiates that signature's indices for a particular scrutinee.
 *
 *   The two operations look like bookkeeping and are not. An indexed inductive family
 *   has constructors whose return types mention indices that the constructor does not
 *   bind; those are supplied when a value is constructed or eliminated. Getting the
 *   substitution wrong does not produce an ill-formed type; it produces a well-formed
 *   type about the wrong index, which then makes an elimination look justified when it
 *   is not.
 *
 *   The signature of a constructor is a Pi chain whose body is the return type:
 *
 *       Pi(a1 : T1). ... Pi(ak : Tk). R
 *       R = App(... App(I, p1) ..., pm, i1 ... in)
 *
 *   The first m positions are the parameters, the last n the indices. The chain may
 *   bind more variables than R mentions: a parameter used only to build the value is
 *   still bound. The number of positions is therefore not the arity.
 *
 * ZERO NEW ALGORITHMS
 *
 *   This file introduces no algorithm of its own. Substitution goes through the kernel's
 *   single substitution implementation, application spines are walked by the same
 *   accessors the rest of the kernel uses, and tables are built by the same primitives.
 *   What remains here is the shape check and four administrative steps: fetch the
 *   signature, reverse the order, split at a position, build a table.
 *
 *   The rule behind that: a second implementation of an operation is not cheaper than a
 *   call to the first one, and it is guaranteed to differ somewhere.
 *
 * ORDER IS PART OF THE CONTRACT
 *
 *   A de Bruijn index in the body numbers the chain binders from the innermost outward:
 *   the outermost binder is `Var(k-1)` and the innermost is `Var(0)`. Substitution takes
 *   its argument array in the opposite order, with `args[0]` replacing `Var(0)`. The
 *   reversal therefore happens exactly once, in `lz2_construct_indices`, and callers of
 *   this interface supply the signature's own order. Applying the reversal twice, or
 *   not at all, produces a type that is well formed and wrong.
 *
 * WHAT THIS MODULE DOES NOT DECIDE
 *
 *   It does not decide whether a declaration is admissible. Strict positivity is decided
 *   elsewhere, and level constraints are decided elsewhere. This module assumes both
 *   have been settled and concerns itself only with what the signature is, not with
 *   whether it should have been allowed.
 *
 *   Keeping that separation is what lets the positivity check read only the declaration.
 *   If this module also enforced admissibility, the two rules would each rely on the
 *   other having been applied first.
 */
#ifndef LZ2_SIG_H
#define LZ2_SIG_H

#include "term.h"

/* ------------------------------------------------------------------ */
/* The prescribed shape of a constructor declaration                  */
/* ------------------------------------------------------------------ */
/* The shape rule applies to indexed families only; for a family without indices the
 * declaration is accepted as it is. There is exactly one implementation of the rule, and
 * both public entry points below reach it, so a check added in one path cannot be
 * bypassed through the other.
 *
 * Rejection is by `LZ_E_BAD_REF` except where the rejection is a resource limit, which
 * keeps its own error code. The distinction matters: "your declaration is malformed" and
 * "this buffer is too small" call for different reactions, and collapsing them makes the
 * second look like a mistake in the input.
 *
 * The rule checks four things:
 *
 *   - every table is readable and every element is a non-null term handle;
 *   - at least one constructor is present;
 *   - each constructor is a non-empty Pi chain whose body is an application spine, and
 *     the number of positions is exactly params + indices;
 *   - the first `params` positions are the corresponding chain variables, position j
 *     being `Var(k-1-j)` for a chain of k binders.
 *
 * The last check is what makes "the first m positions are parameters" a verified fact
 * rather than a convention. Without it, a signature that interleaves parameters and
 * indices still has the right position count, and an elimination that fills the first m
 * positions would put a parameter where an index was expected. */

/* The number of constructor binders this module can instantiate from stack storage.
 *
 * This is a buffer bound, not a semantic one. `lz2_construct_indices` needs a contiguous
 * array to hand to the substitution, and the kernel does not allocate; the first
 * `LZ2_SIG_STACK_ARGS` binders therefore use stack storage, and a constructor with more
 * binders is refused with `LZ_E_ARENA_FULL` instead of being truncated or guessed at.
 * The refusal is a named resource error, so a caller can distinguish "not supported at
 * this size" from "not a valid declaration". */
#define LZ2_SIG_STACK_ARGS 64

/* Validate that an `Ind` node has the shape prescribed above.
 *
 * `ind` must be an `Ind` node. When the family has no indices, the shape rules are not
 * applied, but the tables and their payloads are still checked: a null table element is
 * refused in both modes, so the two entry points agree on what is a readable
 * declaration.
 *
 * Errors: `LZ_E_BAD_REF` for a non-`Ind` node, an unreadable table, a null payload, an
 * empty constructor table, a constructor that is not a Pi chain, a body that is not an
 * application spine, a position count that does not match, or a parameter position that
 * is not the corresponding chain variable; `LZ_E_ARENA_FULL` when the buffer bound above
 * is exceeded; `LZ_E_INTERNAL` for a NULL arena or output.
 *
 * This is a precondition of the instantiation below, but it is also public: the moment a
 * declaration is constructed is the moment to check it, not the first time a value is
 * built from it. */
lz2_err lz2_check_inductive_sig(const lz2_arena *a, lz2_term ind);

/* Build an indexed inductive while checking the prescribed shape first.
 *
 * This is not another implementation of `lz2_ind`: it runs the shape check, then calls
 * `lz2_ind`, so tables, marks and header ordering are built in one place. Checking before
 * building means a rejected declaration leaves no orphan header in the arena; the table
 * headers themselves must already exist, and the check only reads them.
 *
 * Errors: those of the shape check, plus those of `lz2_ind` (arena or table area full),
 * plus `LZ_E_INTERNAL` for a NULL output. */
lz2_err lz2_ind_indexed(lz2_arena *a, lz2_table params, lz2_table indices,
                        lz2_table ctors, lz2_term *out);

/* ------------------------------------------------------------------ */
/* Index instantiation                                                 */
/* ------------------------------------------------------------------ */
/* Preconditions. A violation is a named error, never a guessed or inserted argument:
 *
 *   - `ind` is an `Ind` node, not a constant reference; a `Const` cannot be resolved to
 *     a constructor table here, and the answer is `LZ_E_BAD_REF`;
 *   - `idx` names a constructor; an index beyond the constructor count is
 *     `LZ_E_INTERNAL`, because the constructor node stores that index without checking it
 *     and the kernel expects an upstream check to have run;
 *   - for an indexed family, `nargs` equals the signature's binder count; a mismatch is
 *     `LZ_E_BAD_REF`. A family without indices is exempt, because its declaration has no
 *     application spine from which an arity could be derived.
 *
 * A family without indices is a legal call: the answer is an empty table and `LZ_OK`.
 * The empty table is a result, not an error; the caller reads its length to see what was
 * computed. Refusing the call would push the caller to write a second implementation of
 * "replace the arguments in the signature body", which is exactly the duplication this
 * module exists to prevent.
 *
 * The three steps, all deterministic:
 *
 *   S1  take the signature; for an indexed family, validate its shape;
 *   S2  substitute the arguments into the return type, left to right;
 *   S3  read the last n positions of the resulting application spine as the indices.
 *       For a family without indices, the answer is the empty table.
 *
 * Errors: `LZ_E_BAD_REF` for any shape or argument-count violation, for an `ind` that is
 * not an `Ind`, or for a return type that is not an application spine; `LZ_E_INTERNAL`
 * for a NULL output or a constructor index beyond the table; `LZ_E_ARENA_FULL` for an
 * allocation failure, for more positions than `LZ2_SIG_STACK_ARGS`, or for more binders
 * than the same bound. */
lz2_err lz2_construct_indices(lz2_arena *a, lz2_term ind, uint32_t idx,
                              const lz2_term *args, uint32_t nargs,
                              lz2_table *out_indices);

#endif /* LZ2_SIG_H */

/* The checked declaration path: well-formedness and strict positivity, reported as a
 * named error.
 *
 * `self` is the conventional free variable that the constructor table uses to stand for
 * the inductive type; `*out` receives the back-filled `Ind` in which that variable has
 * been replaced by a handle. The value `LZ2_POS_SELF_ANON` means "no convention", and is
 * refused.
 *
 * A product inductive declaration should go through a checked entry; `lz2_ind` is the
 * low-level node builder and performs no positivity check. This entry handles the
 * variable-based convention; `lz2_declare_inductive_c` below handles the
 * `Const(cid)`-based convention and is the path by which a recursive declaration such as
 * `Nat := [Sort 0, Const(cid)]` is accepted today.
 *
 * Known limitation. The variable-based convention cannot express a recursive constructor
 * whose return type is the inductive being defined: at the moment the constructor table
 * is built, the node that the table would have to reference does not exist yet, and the
 * representation requires table elements to precede the header that owns them.
 * Consequently this entry accepts non-recursive declarations and rejects the recursive
 * shapes whose positivity depends on that self-reference. The rejection is a boundary of
 * the representation, not of the positivity rule. Until the representation changes, a
 * recursive declaration must use the `Const(cid)` entry. */
lz2_err lz2_declare_inductive(lz2_arena *a, lz2_term ind, uint32_t self, lz2_term *out);

/* The checked declaration path for the `Const(cid)` self-reference convention.
 *
 * Positivity accepts `Sort`, `Const(cid)` and a handle to this inductive, and the shape
 * and well-formedness checks follow. The object layer remains responsible for the
 * `cid`-to-`Ind` registration; this function does not perform it. */
lz2_err lz2_declare_inductive_c(const lz2_arena *a, lz2_term ind, uint32_t cid, lz2_term *out);
