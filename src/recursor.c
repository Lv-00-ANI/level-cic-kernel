/* recursor.c -- canonical derivation of a primitive recursor from an Ind.
 *
 * P1 scope (see recursor.h): one Ind, no indices, concrete levels, parameters
 * allowed, elimination into the arity's own result universe.  The derivation
 * reads only the Ind node's arity and its params/ctors tables.  It never reads
 * a Lean export and never accepts caller-supplied rules on the install path.
 *
 * Terms are built with de Bruijn indices.  Every helper states at which binder
 * depth its input/output is valid; entering a function binder increments the
 * depth and references to outer binders are produced by rc_var_at(), which
 * converts a binder level (0 = outermost) to the current index.  No fvar or
 * global state is used.
 */
#include "recursor.h"

#include "subst.h"

#include <string.h>

typedef struct rc_fields {
    uint32_t nf;
    lz2_term dom[LZ2_MAX_STRUCT_DEPTH];      /* field j, valid at base+j */
    uint32_t rec_idx[LZ2_MAX_STRUCT_DEPTH];  /* recursive field indices, in order */
    uint32_t nrec;
} rc_fields;

typedef struct rc_build {
    lz2_arena *a;
    lz2_term   ind;
    uint32_t   p;            /* number of parameters */
    uint32_t   nctors;
    uint32_t   rec_obj;
    lz2_lvl    elim;         /* concrete result universe of the inductive */
    lz2_term   pdom[LZ2_MAX_STRUCT_DEPTH];   /* arity parameter domains */
    lz2_table  ctors;
} rc_build;

/* ------------------------------------------------------------------ */
/* Small term helpers                                                  */
/* ------------------------------------------------------------------ */

static lz2_err rc_var_at(const rc_build *b, uint32_t depth, uint32_t level,
                         lz2_term *out)
{
    if (level >= depth) return LZ_E_BAD_DEBRUIJN;
    return lz2_var(b->a, depth - 1u - level, out);
}

/* The family applied to the parameter variables in declaration order. */
static lz2_err rc_ind_app(const rc_build *b, uint32_t depth, lz2_term *out)
{
    lz2_term t = b->ind;
    uint32_t i;

    for (i = 0u; i < b->p; i += 1u) {
        lz2_term v = LZ2_TERM_NONE;
        lz2_err e = rc_var_at(b, depth, i, &v);
        if (e != LZ_OK) return e;
        e = lz2_app(b->a, t, v, &t);
        if (e != LZ_OK) return e;
    }
    *out = t;
    return LZ_OK;
}

/* motive : Pi (major : I params). Sort elim.  Valid at depth p. */
static lz2_err rc_motive_type(const rc_build *b, lz2_term *out)
{
    lz2_term dom = LZ2_TERM_NONE;
    lz2_term sort = LZ2_TERM_NONE;
    lz2_err e = rc_ind_app(b, b->p, &dom);

    if (e != LZ_OK) return e;
    e = lz2_sort(b->a, b->elim, &sort);
    if (e != LZ_OK) return e;
    return lz2_pi(b->a, dom, sort, 0u, out);
}

/* Instantiate the leading `p` binders of a constructor type with the
 * recursor's parameter variables at depth base.  The returned term is valid
 * at depth base and normally has only the field binders left. */
static lz2_err rc_subst_params(const rc_build *b, lz2_term ctor, uint32_t base,
                               lz2_term *out)
{
    lz2_term args[LZ2_MAX_STRUCT_DEPTH];
    lz2_term body = ctor;
    uint32_t j;

    if (b->p > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    if (base < b->p) return LZ_E_BAD_DEBRUIJN;
    /* Strip the parameter binders first.  lz2_subst_var substitutes the
     * innermost FREE block; it does not delete enclosing binders.  After
     * stripping, the parameters are exactly the free variables Var(0..p-1)
     * of the remaining field telescope, which is what the substitution wants. */
    for (j = 0u; j < b->p; j += 1u) {
        lz2_term bod = LZ2_TERM_NONE;
        lz2_err e;
        if (!lz2_is_pi(b->a, body)) return LZ_E_BAD_REF;
        e = lz2_try_binding_bod(b->a, body, &bod);
        if (e != LZ_OK) return e;
        body = bod;
    }
    if (b->p == 0u) { *out = body; return LZ_OK; }
    for (j = 0u; j < b->p; j += 1u) {
        /* args[j] replaces Var(j) = the j-th parameter counted from the
         * innermost one; parameters are levels p-1-j. */
        lz2_err e = rc_var_at(b, base, b->p - 1u - j, &args[j]);
        if (e != LZ_OK) return e;
    }
    return lz2_subst_var(b->a, body, b->p, args, out);
}

/* ------------------------------------------------------------------ */
/* Recursive field classification                                      */
/* ------------------------------------------------------------------ */

/* Classify one field by the *original* constructor type (where a recursive
 * result names the Ind node by the same handle used in the tables).
 *
 * Returns 1 in *out_rec for a recursive field.  A field whose result is a
 * Const is refused: it could be a type alias that unfolds to this Ind, and
 * the generator has no environment with which to decide.  A direct result
 * naming a different Ind is an ordinary (non-recursive) field.
 *
 * The field type is expected to be a Pi telescope ending in I params. */
static lz2_err rc_classify_field(const rc_build *b, lz2_term fdom,
                                 uint32_t fdom_depth, int *out_rec)
{
    lz2_term cur = fdom;
    uint32_t depth = fdom_depth;
    lz2_term fn = LZ2_TERM_NONE;
    lz2_term abuf[LZ2_MAX_STRUCT_DEPTH];
    const struct lz2_tnode *hn;
    int ovf = 0;
    uint32_t n, i;
    lz2_err e;

    *out_rec = 0;
    while (lz2_is_pi(b->a, cur)) {
        lz2_term bod = LZ2_TERM_NONE;
        e = lz2_try_binding_bod(b->a, cur, &bod);
        if (e != LZ_OK) return e;
        cur = bod;
        depth += 1u;
        if (depth > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    }

    n = lz2_get_app_args(b->a, cur, &fn, abuf,
                         (uint32_t)LZ2_MAX_STRUCT_DEPTH, &ovf);
    if (ovf || n == LZ2_APP_ARGS_OVERFLOW) return LZ_E_DEPTH_EXCEEDED;
    hn = lz2_get(b->a, fn);
    if (hn == NULL) return LZ_E_BAD_REF;

    if (hn->tag == (uint8_t)LZ2_T_IND) {
        if (fn != b->ind) return LZ_OK;        /* another inductive: not recursive */
        if (n != b->p) return LZ_E_RECURSOR_UNSUPPORTED;
        for (i = 0u; i < n; i += 1u) {
            const struct lz2_tnode *an = lz2_get(b->a, abuf[i]);
            if (an == NULL) return LZ_E_BAD_REF;
            if (an->tag != (uint8_t)LZ2_T_VAR ||
                an->a != depth - 1u - i)
                return LZ_E_RECURSOR_UNSUPPORTED;
        }
        *out_rec = 1;
        return LZ_OK;
    }
    if (hn->tag == (uint8_t)LZ2_T_CONST)
        return LZ_E_RECURSOR_UNSUPPORTED;
    return LZ_OK;
}

/* Collect the fields of constructor ci as they appear at depth base.
 * `dom[j]` is the type of field j, valid at base+j.  Recursive fields are
 * listed in rec_idx in their declaration order. */
static lz2_err rc_collect_fields(const rc_build *b, uint32_t ci, uint32_t base,
                                 rc_fields *f)
{
    lz2_term ct = LZ2_TERM_NONE;
    lz2_term orig = LZ2_TERM_NONE;
    lz2_term inst = LZ2_TERM_NONE;
    uint32_t i, j;
    lz2_err e;

    memset(f, 0, sizeof *f);
    e = lz2_table_get(b->a, b->ctors, ci, &ct);
    if (e != LZ_OK) return e;

    /* The constructor type must bind the parameters first. */
    orig = ct;
    for (i = 0u; i < b->p; i += 1u) {
        lz2_term bod = LZ2_TERM_NONE;
        if (!lz2_is_pi(b->a, orig)) return LZ_E_BAD_REF;
        e = lz2_try_binding_bod(b->a, orig, &bod);
        if (e != LZ_OK) return e;
        orig = bod;
    }
    e = rc_subst_params(b, ct, base, &inst);
    if (e != LZ_OK) return e;

    for (j = 0u; j < (uint32_t)LZ2_MAX_STRUCT_DEPTH; j += 1u) {
        if (!lz2_is_pi(b->a, orig) || !lz2_is_pi(b->a, inst)) break;
        {
            lz2_term odom = LZ2_TERM_NONE, obod = LZ2_TERM_NONE;
            lz2_term idom = LZ2_TERM_NONE, ibod = LZ2_TERM_NONE;
            int rec = 0;

            e = lz2_try_binding_dom(b->a, orig, &odom);
            if (e == LZ_OK) e = lz2_try_binding_bod(b->a, orig, &obod);
            if (e == LZ_OK) e = lz2_try_binding_dom(b->a, inst, &idom);
            if (e == LZ_OK) e = lz2_try_binding_bod(b->a, inst, &ibod);
            if (e != LZ_OK) return e;

            e = rc_classify_field(b, odom, b->p + j, &rec);
            if (e != LZ_OK) return e;
            f->dom[j] = idom;
            if (rec != 0) f->rec_idx[f->nrec++] = j;
            orig = obod;
            inst = ibod;
        }
    }
    if (lz2_is_pi(b->a, orig) || lz2_is_pi(b->a, inst))
        return LZ_E_DEPTH_EXCEEDED;
    if (lz2_is_pi(b->a, orig) != lz2_is_pi(b->a, inst)) return LZ_E_BAD_REF;
    f->nf = j;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* Induction hypotheses                                                */
/* ------------------------------------------------------------------ */

/* Build the type of the IH for a recursive field:
 *
 *     Pi xs. motive (field xs)
 *
 * fdom is the field's type, valid at fdom_depth.  outer_depth is the depth at
 * which the IH is used (after all fields and previous IHs); xs_base is the
 * depth at which the IH's own binder telescope starts. */
static lz2_err rc_ih_type(const rc_build *b, lz2_term fdom, uint32_t fdom_depth,
                          uint32_t outer_depth, uint32_t field_level,
                          uint32_t xs_base, lz2_term *out)
{
    lz2_term dom = LZ2_TERM_NONE, bod = LZ2_TERM_NONE;
    lz2_err e;

    if (outer_depth > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    if (lz2_is_pi(b->a, fdom)) {
        lz2_term dom_l = LZ2_TERM_NONE;
        lz2_term cod = LZ2_TERM_NONE;
        uint32_t delta;

        e = lz2_try_binding_dom(b->a, fdom, &dom);
        if (e == LZ_OK) e = lz2_try_binding_bod(b->a, fdom, &bod);
        if (e != LZ_OK) return e;
        if (outer_depth < fdom_depth) return LZ_E_BAD_DEBRUIJN;
        delta = outer_depth - fdom_depth;
        e = lz2_lift(b->a, dom, delta, &dom_l);
        if (e != LZ_OK) return e;
        e = rc_ih_type(b, bod, fdom_depth + 1u, outer_depth + 1u,
                       field_level, xs_base, &cod);
        if (e != LZ_OK) return e;
        return lz2_pi(b->a, dom_l, cod, 0u, out);
    }
    {
        /* field xs, with xs = the binders introduced at levels
         * xs_base .. outer_depth-1 */
        lz2_term app = LZ2_TERM_NONE;
        lz2_term mot = LZ2_TERM_NONE;
        uint32_t l;

        e = rc_var_at(b, outer_depth, field_level, &app);
        if (e != LZ_OK) return e;
        for (l = xs_base; l < outer_depth; l += 1u) {
            lz2_term v = LZ2_TERM_NONE;
            lz2_term nxt = LZ2_TERM_NONE;
            e = rc_var_at(b, outer_depth, l, &v);
            if (e != LZ_OK) return e;
            e = lz2_app(b->a, app, v, &nxt);
            if (e != LZ_OK) return e;
            app = nxt;
        }
        e = rc_var_at(b, outer_depth, b->p, &mot);
        if (e != LZ_OK) return e;
        return lz2_app(b->a, mot, app, out);
    }
}

/* Build the IH term itself, a lambda telescope over the field's xs:
 *
 *     lambda xs. Const(rec_obj) params motives minors (field xs)
 */
static lz2_err rc_ih_lam(const rc_build *b, lz2_term fdom, uint32_t fdom_depth,
                         uint32_t outer_depth, uint32_t field_level,
                         uint32_t xs_base, lz2_term *out)
{
    lz2_term dom = LZ2_TERM_NONE, bod = LZ2_TERM_NONE;
    lz2_err e;

    if (outer_depth > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    if (lz2_is_pi(b->a, fdom)) {
        lz2_term dom_l = LZ2_TERM_NONE;
        lz2_term cod = LZ2_TERM_NONE;
        uint32_t delta;

        e = lz2_try_binding_dom(b->a, fdom, &dom);
        if (e == LZ_OK) e = lz2_try_binding_bod(b->a, fdom, &bod);
        if (e != LZ_OK) return e;
        if (outer_depth < fdom_depth) return LZ_E_BAD_DEBRUIJN;
        delta = outer_depth - fdom_depth;
        e = lz2_lift(b->a, dom, delta, &dom_l);
        if (e != LZ_OK) return e;
        e = rc_ih_lam(b, bod, fdom_depth + 1u, outer_depth + 1u,
                      field_level, xs_base, &cod);
        if (e != LZ_OK) return e;
        return lz2_lam(b->a, dom_l, cod, 0u, out);
    }
    {
        lz2_term rec = LZ2_TERM_NONE;
        lz2_term app = LZ2_TERM_NONE;
        lz2_term fld = LZ2_TERM_NONE;
        uint32_t l;

        e = lz2_const(b->a, b->rec_obj, &rec);
        if (e != LZ_OK) return e;
        /* params, the single motive, and all minors (levels 0..p+nctors). */
        for (l = 0u; l <= b->p + b->nctors; l += 1u) {
            lz2_term v = LZ2_TERM_NONE;
            lz2_term nxt = LZ2_TERM_NONE;
            e = rc_var_at(b, outer_depth, l, &v);
            if (e != LZ_OK) return e;
            e = lz2_app(b->a, rec, v, &nxt);
            if (e != LZ_OK) return e;
            rec = nxt;
        }
        e = rc_var_at(b, outer_depth, field_level, &fld);
        if (e != LZ_OK) return e;
        app = fld;
        for (l = xs_base; l < outer_depth; l += 1u) {
            lz2_term v = LZ2_TERM_NONE;
            lz2_term nxt = LZ2_TERM_NONE;
            e = rc_var_at(b, outer_depth, l, &v);
            if (e != LZ_OK) return e;
            e = lz2_app(b->a, app, v, &nxt);
            if (e != LZ_OK) return e;
            app = nxt;
        }
        return lz2_app(b->a, rec, app, out);
    }
}

/* ------------------------------------------------------------------ */
/* Minor types, recursor type, rules                                   */
/* ------------------------------------------------------------------ */

/* Canonical constructor value at depth depth: Construct(ind, ci, params+fields). */
static lz2_err rc_construct_term(const rc_build *b, uint32_t ci, uint32_t depth,
                                 uint32_t fields_base, uint32_t nf,
                                 lz2_term *out)
{
    lz2_table t;
    uint32_t i;
    lz2_err e;
    lz2_term v = LZ2_TERM_NONE;

    if (b->p + nf > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    e = lz2_table_new(b->a, &t);
    if (e != LZ_OK) return e;
    for (i = 0u; i < b->p; i += 1u) {
        e = rc_var_at(b, depth, i, &v);
        if (e != LZ_OK) return e;
        e = lz2_fill(b->a, &t, v);
        if (e != LZ_OK) return e;
    }
    for (i = 0u; i < nf; i += 1u) {
        e = rc_var_at(b, depth, fields_base + i, &v);
        if (e != LZ_OK) return e;
        e = lz2_fill(b->a, &t, v);
        if (e != LZ_OK) return e;
    }
    return lz2_construct(b->a, b->ind, ci, t, out);
}

/* minor_ci : Pi bu. Pi IH.... motive (Construct(ind,ci,params,bu)).
 * Valid at `base` = p+1+ci (params, motive and previous minors in scope). */
static lz2_err rc_minor_type(const rc_build *b, uint32_t ci, uint32_t base,
                             lz2_term *out)
{
    rc_fields f;
    lz2_err e;
    lz2_term cons = LZ2_TERM_NONE;
    lz2_term mot = LZ2_TERM_NONE;
    lz2_term cur = LZ2_TERM_NONE;
    uint32_t h, j;
    uint32_t d;

    e = rc_collect_fields(b, ci, base, &f);
    if (e != LZ_OK) return e;
    if ((uint64_t)base + (uint64_t)f.nf + (uint64_t)f.nrec >
        (uint64_t)LZ2_MAX_STRUCT_DEPTH)
        return LZ_E_DEPTH_EXCEEDED;
    d = base + f.nf + f.nrec;

    e = rc_construct_term(b, ci, d, base, f.nf, &cons);
    if (e != LZ_OK) return e;
    e = rc_var_at(b, d, b->p, &mot);
    if (e != LZ_OK) return e;
    e = lz2_app(b->a, mot, cons, &cur);
    if (e != LZ_OK) return e;

    for (h = f.nrec; h > 0u; h -= 1u) {
        lz2_term ih = LZ2_TERM_NONE;
        uint32_t ih_index = h - 1u;
        uint32_t H = base + f.nf + ih_index;
        j = f.rec_idx[ih_index];
        e = rc_ih_type(b, f.dom[j], base + j, H, base + j, H, &ih);
        if (e != LZ_OK) return e;
        e = lz2_pi(b->a, ih, cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    for (j = f.nf; j > 0u; j -= 1u) {
        e = lz2_pi(b->a, f.dom[j - 1u], cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    *out = cur;
    return LZ_OK;
}

/* The whole recursor type at depth 0. */
static lz2_err rc_recursor_type(const rc_build *b, lz2_term *out)
{
    uint64_t total = (uint64_t)b->p + (uint64_t)b->nctors + 2u;
    lz2_term cur = LZ2_TERM_NONE;
    lz2_term v = LZ2_TERM_NONE;
    lz2_err e;
    uint32_t i, k;

    if (total > (uint64_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    {
        uint32_t d = (uint32_t)total;
        e = rc_var_at(b, d, b->p, &cur);
        if (e != LZ_OK) return e;
        e = rc_var_at(b, d, b->p + 1u + b->nctors, &v);
        if (e != LZ_OK) return e;
        e = lz2_app(b->a, cur, v, &cur);
        if (e != LZ_OK) return e;
    }
    {
        lz2_term dom = LZ2_TERM_NONE;
        e = rc_ind_app(b, b->p + 1u + b->nctors, &dom);
        if (e != LZ_OK) return e;
        e = lz2_pi(b->a, dom, cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    for (i = b->nctors; i > 0u; i -= 1u) {
        lz2_term mt = LZ2_TERM_NONE;
        uint32_t ci = i - 1u;
        e = rc_minor_type(b, ci, b->p + 1u + ci, &mt);
        if (e != LZ_OK) return e;
        e = lz2_pi(b->a, mt, cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    {
        lz2_term mt = LZ2_TERM_NONE;
        e = rc_motive_type(b, &mt);
        if (e != LZ_OK) return e;
        e = lz2_pi(b->a, mt, cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    for (k = b->p; k > 0u; k -= 1u) {
        e = lz2_pi(b->a, b->pdom[k - 1u], cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    *out = cur;
    return LZ_OK;
}

/* One rule RHS:
 *
 *   lambda params. lambda motives. lambda minors. lambda bu.
 *       minor_i bu IH...
 */
static lz2_err rc_make_rule(const rc_build *b, uint32_t ci, lz2_term *out_rhs,
                            uint32_t *out_nf)
{
    rc_fields f;
    lz2_err e;
    lz2_term cur = LZ2_TERM_NONE;
    lz2_term v = LZ2_TERM_NONE;
    uint32_t base = b->p + 1u + b->nctors;
    uint32_t D, j;
    uint32_t h;

    e = rc_collect_fields(b, ci, base, &f);
    if (e != LZ_OK) return e;
    if ((uint64_t)base + (uint64_t)f.nf > (uint64_t)LZ2_MAX_STRUCT_DEPTH)
        return LZ_E_DEPTH_EXCEEDED;
    D = base + f.nf;
    if (D > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;

    e = rc_var_at(b, D, b->p + 1u + ci, &cur);
    if (e != LZ_OK) return e;
    for (j = 0u; j < f.nf; j += 1u) {
        e = rc_var_at(b, D, base + j, &v);
        if (e != LZ_OK) return e;
        e = lz2_app(b->a, cur, v, &cur);
        if (e != LZ_OK) return e;
    }
    for (h = 0u; h < f.nrec; h += 1u) {
        lz2_term lam = LZ2_TERM_NONE;
        j = f.rec_idx[h];
        e = rc_ih_lam(b, f.dom[j], base + j, D, base + j, D, &lam);
        if (e != LZ_OK) return e;
        e = lz2_app(b->a, cur, lam, &cur);
        if (e != LZ_OK) return e;
    }

    for (j = f.nf; j > 0u; j -= 1u) {
        e = lz2_lam(b->a, f.dom[j - 1u], cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    for (j = b->nctors; j > 0u; j -= 1u) {
        lz2_term mt = LZ2_TERM_NONE;
        uint32_t bi = j - 1u;
        e = rc_minor_type(b, bi, b->p + 1u + bi, &mt);
        if (e != LZ_OK) return e;
        e = lz2_lam(b->a, mt, cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    {
        lz2_term mt = LZ2_TERM_NONE;
        e = rc_motive_type(b, &mt);
        if (e != LZ_OK) return e;
        e = lz2_lam(b->a, mt, cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    for (j = b->p; j > 0u; j -= 1u) {
        e = lz2_lam(b->a, b->pdom[j - 1u], cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    *out_rhs = cur;
    *out_nf = f.nf;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* Reading the inductive and the public builder                        */
/* ------------------------------------------------------------------ */

lz2_err lz2_recursor_spec_build(lz2_arena *a, lz2_term ind, uint32_t rec_obj,
                                uint32_t ind_level_arity,
                                lz2_recursor_rule *rules, uint32_t rule_cap,
                                lz2_recursor_spec *out)
{
    rc_build b;
    lz2_table params, indices;
    lz2_term arity = LZ2_TERM_NONE;
    lz2_term cur;
    lz2_lvl lvl = 0u;
    uint32_t p = 0u, n = 0u, i;
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (ind == LZ2_TERM_NONE || rec_obj == 0u) return LZ_E_BAD_REF;
    if (ind_level_arity != 0u) return LZ_E_RECURSOR_UNSUPPORTED;

    memset(&b, 0, sizeof b);
    b.a = a;
    b.ind = ind;
    b.rec_obj = rec_obj;

    e = lz2_try_ind_params(a, ind, &params);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    e = lz2_try_ind_indices(a, ind, &indices);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    e = lz2_try_ind_ctors(a, ind, &b.ctors);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    e = lz2_table_len_ex(a, indices, &n);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    if (n != 0u) return LZ_E_RECURSOR_UNSUPPORTED;      /* P1: no indices */
    e = lz2_table_len_ex(a, params, &p);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    e = lz2_table_len_ex(a, b.ctors, &n);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    if (p > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    if ((uint64_t)p + (uint64_t)n + 2u > (uint64_t)LZ2_MAX_STRUCT_DEPTH)
        return LZ_E_DEPTH_EXCEEDED;
    if (n > 0u && (rules == NULL || rule_cap < n)) return LZ_E_INTERNAL;
    b.p = p;
    b.nctors = n;

    e = lz2_try_ind_arity(a, ind, &arity);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    if (arity == LZ2_TERM_NONE) return LZ_E_RECURSOR_UNSUPPORTED;
    cur = arity;
    for (i = 0u; i < p; i += 1u) {
        lz2_term dom = LZ2_TERM_NONE;
        if (!lz2_is_pi(a, cur)) return LZ_E_BAD_REF;
        e = lz2_try_binding_dom(a, cur, &dom);
        if (e == LZ_OK) e = lz2_try_binding_bod(a, cur, &b.pdom[i]);
        if (e != LZ_OK) return LZ_E_BAD_REF;
        (void)dom;
        cur = b.pdom[i];
    }
    e = lz2_try_sort_level(a, cur, &lvl);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    if (!LZ2_LVL_IS_CONCRETE(lvl) || lvl == 0u)
        return LZ_E_RECURSOR_UNSUPPORTED;   /* P1: concrete, Type-valued */
    b.elim = lvl;

    {
        lz2_recursor_spec spec;
        memset(&spec, 0, sizeof spec);
        e = rc_recursor_type(&b, &spec.type);
        if (e != LZ_OK) return e;
        spec.level_arity = 0u;
        spec.shape.nparams = p;
        spec.shape.nmotives = 1u;
        spec.shape.nminors = n;
        spec.shape.nindices = 0u;
        spec.shape.nctors = n;
        spec.shape.n_rules = n;
        spec.shape.k = 0u;

        for (i = 0u; i < n; i += 1u) {
            lz2_term rhs = LZ2_TERM_NONE;
            uint32_t nf = 0u;
            e = rc_make_rule(&b, i, &rhs, &nf);
            if (e != LZ_OK) return e;
            rules[i].ctor_index = i;
            rules[i].nfields = nf;
            rules[i].rhs = rhs;
        }
        *out = spec;
    }
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* Optional candidate audit                                            */
/* ------------------------------------------------------------------ */

static lz2_err rc_struct_eq(const lz2_arena *a, lz2_term x, lz2_term y)
{
    int decided = 0;
    int eq = lz2_struct_eq_decided(a, x, y, &decided);
    if (eq != 0) return LZ_OK;
    return decided ? LZ_E_RECURSOR_MISMATCH : LZ_E_STUCK;
}

lz2_err lz2_recursor_spec_check(lz2_arena *a, lz2_term ind, uint32_t rec_obj,
                                uint32_t ind_level_arity,
                                const lz2_recursor_spec *candidate,
                                const lz2_recursor_rule *candidate_rules,
                                uint32_t n_candidate_rules,
                                lz2_recursor_rule *scratch, uint32_t scratch_cap)
{
    lz2_recursor_spec canon;
    lz2_err e;
    uint32_t nctors = 0u, i;

    if (a == NULL || candidate == NULL) return LZ_E_INTERNAL;
    {
        lz2_table ct;
        e = lz2_try_ind_ctors(a, ind, &ct);
        if (e != LZ_OK) return LZ_E_BAD_REF;
        e = lz2_table_len_ex(a, ct, &nctors);
        if (e != LZ_OK) return LZ_E_BAD_REF;
    }
    if (nctors > 0u && (scratch == NULL || scratch_cap < nctors))
        return LZ_E_INTERNAL;

    memset(&canon, 0, sizeof canon);
    e = lz2_recursor_spec_build(a, ind, rec_obj, ind_level_arity,
                                scratch, scratch_cap, &canon);
    if (e != LZ_OK) return e;

    if (candidate->level_arity != canon.level_arity) return LZ_E_RECURSOR_MISMATCH;
    if (candidate->shape.nparams != canon.shape.nparams ||
        candidate->shape.nmotives != canon.shape.nmotives ||
        candidate->shape.nminors != canon.shape.nminors ||
        candidate->shape.nindices != canon.shape.nindices ||
        candidate->shape.nctors != canon.shape.nctors ||
        candidate->shape.n_rules != canon.shape.n_rules ||
        candidate->shape.k != canon.shape.k)
        return LZ_E_RECURSOR_MISMATCH;
    if (n_candidate_rules != canon.shape.n_rules) return LZ_E_RECURSOR_MISMATCH;

    e = rc_struct_eq(a, canon.type, candidate->type);
    if (e != LZ_OK) return e;

    for (i = 0u; i < canon.shape.n_rules; i += 1u) {
        if (candidate_rules == NULL) return LZ_E_RECURSOR_MISMATCH;
        if (candidate_rules[i].ctor_index != i) return LZ_E_RECURSOR_MISMATCH;
        if (candidate_rules[i].nfields != scratch[i].nfields)
            return LZ_E_RECURSOR_MISMATCH;
        e = rc_struct_eq(a, scratch[i].rhs, candidate_rules[i].rhs);
        if (e != LZ_OK) return e;
    }
    return LZ_OK;
}
