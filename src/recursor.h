/* recursor.h -- primitive recursor descriptors and the canonical builder.
 *
 * The kernel owns the recursor reduction rule (whnf.c) and the canonical
 * recursor derivation (recursor.c).  A recursor is a constant with:
 *
 *   - type / level arity, asked through the usual get_type / get_level_arity
 *     callbacks (the recursor descriptor below deliberately does NOT duplicate
 *     them);
 *   - the constructor-rule table, queried by get_recursor_rule;
 *   - no body and transparency 0: it reduces only by its iota rules.
 *
 * This header is included by whnf.h (for the environment callbacks) and by
 * recursor.c.  It depends on term.h only, so it does not create a cycle with
 * the object layer.
 */
#ifndef LZ2_RECURSOR_H
#define LZ2_RECURSOR_H

#include "term.h"

/* One rule of a recursor.
 *
 *   ctor_index  zero-based index in the inductive's constructor table.
 *   nfields     number of constructor arguments after the parameters; this
 *               excludes the induction hypotheses (which are separate).
 *   rhs         closed template (P1: no level parameters)
 *
 *                 lambda params. lambda motives. lambda minors. lambda bu. ...
 *
 *               with the binder order params -> motives -> minors -> fields.
 *               A recursive call inside the template is a Const(rec_obj)
 *               application with all parameters, motives and minors.
 */
typedef struct lz2_recursor_rule {
    uint32_t ctor_index;
    uint32_t nfields;
    lz2_term rhs;
} lz2_recursor_rule;

/* Shape of a recursor, as consumed by whnf.
 *
 * The recursor's application prefix is, in this order,
 *
 *     params[nparams] motives[nmotives] minors[nminors] indices[nindices]
 *     major [extras]
 *
 * so the zero-based index of the major is nparams+nmotives+nminors+nindices.
 * `k` is 0 in P1; K-like reduction is not implemented yet.  n_rules may be
 * zero (an empty recursor has no rules) and is at most nctors.
 */
typedef struct lz2_recursor_shape {
    uint32_t nparams;
    uint32_t nmotives;
    uint32_t nminors;
    uint32_t nindices;
    uint32_t nctors;
    uint32_t n_rules;
    uint8_t  k;
} lz2_recursor_shape;

/* The canonical object returned to the caller that installs a recursor. */
typedef struct lz2_recursor_spec {
    lz2_term       type;          /* template, owned by the arena passed below */
    uint32_t       level_arity;   /* P1: 0; P2: [u] ++ inductive levels */
    lz2_recursor_shape shape;
} lz2_recursor_spec;

/* Build the canonical recursor of one inductive from its Ind node.
 *
 * P1 supports: a single Ind, no indices, concrete levels, any number of
 * parameters, and elimination into the arity's result universe (it must be
 * a concrete Sort l with l >= 1).  Constructors are obtained only from the
 * Ind node's own params/ctors tables; nothing is read from a Lean export.
 *
 *   ind               the Ind node (arity and ctor/param tables must exist)
 *   rec_obj           object id the recursive calls in rules must use; it need
 *                     not be declared yet, but must be nonzero
 *   ind_level_arity   number of universe parameters of the inductive; P1
 *                     accepts only 0
 *   rules, rule_cap   caller-owned array; capacity must cover every ctor
 *                     (zero constructors permit rules == NULL)
 *   out               receives the type template, level_arity and shape
 *
 * Success: out->shape.n_rules == out->shape.nctors, rules[i].ctor_index == i,
 * out->shape.k == 0 and out->level_arity == 0.
 *
 * Failure: LZ_E_INTERNAL for a NULL/too-small argument, LZ_E_BAD_REF for a
 * malformed Ind or ctor signature, LZ_E_ARENA_FULL if term/table allocation
 * fails, LZ_E_DEPTH_EXCEEDED if the generated binder depth exceeds
 * LZ2_MAX_STRUCT_DEPTH, and LZ_E_RECURSOR_UNSUPPORTED for shapes outside P1
 * (indices, level parameters, Prop/large elimination, etc.).
 */
lz2_err lz2_recursor_spec_build(lz2_arena *a, lz2_term ind, uint32_t rec_obj,
                                uint32_t ind_level_arity,
                                lz2_recursor_rule *rules, uint32_t rule_cap,
                                lz2_recursor_spec *out);

/* P2 entry point: indexed inductives and universe-level parameters.
 *
 *   ind_obj   object id of the inductive declaration.  Required when
 *             ind_level_arity > 0: references to the inductive/constructors in
 *             the generated templates become Const(ind_obj) with the shared
 *             level arguments (the fresh motive universe u shifts them by 1).
 *             It may be 0 for the monomorphic P1 case.
 *
 * In addition to the P1 shapes, indices are taken from the Ind.indices table
 * (motive binds indices then the major; minor conclusions apply the motive to
 * the constructor's result indices; recursive calls receive the recursive
 * field's indices).  A universe-polymorphic Type-valued inductive gets a fresh
 * motive universe u (level_arity = ind_level_arity + 1); a Prop-valued one
 * uses small elimination into Sort 0 with level_arity = ind_level_arity and
 * no fresh u.  K-like reduction and eta are not implemented.  The builder is
 * a pure term generator: it does not install the recursor into an environment.
 */
lz2_err lz2_recursor_spec_build_ex(lz2_arena *a, lz2_term ind, uint32_t ind_obj,
                                   uint32_t rec_obj, uint32_t ind_level_arity,
                                   lz2_recursor_rule *rules, uint32_t rule_cap,
                                   lz2_recursor_spec *out);

/* Check that a candidate spec is exactly the canonical one.
 *
 * This is an audit/reverse-control helper; the installation path never
 * accepts caller-supplied rules.  Comparison is structural equality of the
 * generated type and of every rule (binder names are not part of term
 * equality).  It is intentionally not definitional equality: a candidate
 * that is only beta/eta-equivalent to the canonical one is reported as a
 * mismatch, which is the conservative answer for an audit API.
 *
 * candidate_rules must be indexed by constructor: n_candidate_rules entries,
 * rules[i].ctor_index == i.  `scratch` stores the canonical rules while the
 * comparison runs; its capacity must cover the number of constructors.
 *
 * Returns LZ_OK when equal, LZ_E_RECURSOR_MISMATCH when definitely different,
 * LZ_E_STUCK when structural comparison is undecided (resources), and other
 * errors from lz2_recursor_spec_build.
 */
lz2_err lz2_recursor_spec_check(lz2_arena *a, lz2_term ind, uint32_t rec_obj,
                                uint32_t ind_level_arity,
                                const lz2_recursor_spec *candidate,
                                const lz2_recursor_rule *candidate_rules,
                                uint32_t n_candidate_rules,
                                lz2_recursor_rule *scratch, uint32_t scratch_cap);

/* P2 counterpart of lz2_recursor_spec_check. */
lz2_err lz2_recursor_spec_check_ex(lz2_arena *a, lz2_term ind, uint32_t ind_obj,
                                   uint32_t rec_obj, uint32_t ind_level_arity,
                                   const lz2_recursor_spec *candidate,
                                   const lz2_recursor_rule *candidate_rules,
                                   uint32_t n_candidate_rules,
                                   lz2_recursor_rule *scratch, uint32_t scratch_cap);

#endif /* LZ2_RECURSOR_H */
