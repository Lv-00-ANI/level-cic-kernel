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

#include "level.h"
#include "rewrite.h"
#include "subst.h"

#include <string.h>

typedef struct rc_fields {
    uint32_t nf;
    lz2_term dom[LZ2_MAX_STRUCT_DEPTH];      /* field j, valid at base+j */
    uint32_t rec_idx[LZ2_MAX_STRUCT_DEPTH];  /* recursive field indices, in order */
    uint32_t nrec;
    /* Result indices of the constructor type, valid at base+nf (the depth
     * after all field binders and before the IH binders). */
    lz2_term res_idx[LZ2_MAX_STRUCT_DEPTH];
    uint32_t nres;
} rc_fields;

typedef struct rc_build {
    lz2_arena *a;
    lz2_term   ind;
    uint32_t   p;            /* number of parameters */
    uint32_t   nctors;
    uint32_t   nindices;
    uint32_t   rec_obj;
    lz2_lvl    elim;         /* concrete result universe of the inductive */
    lz2_term   pdom[LZ2_MAX_STRUCT_DEPTH];   /* arity parameter domains */
    lz2_table  ctors;
    /* P2 level parameters.  For a polymorphic inductive the recursor has
     * [u] ++ inductive_levels for large elimination and the inductive's
     * parameters for small (Prop) elimination.  ind_lvl_off is 1 in the
     * former case and 0 in the latter. */
    uint32_t   ind_levels;
    uint32_t   rec_levels;
    uint32_t   ind_lvl_off;
    uint32_t   ind_obj;
    int        use_const_ind;
    lz2_term   ind_ref;      /* Ind or Const(ind_obj) with level arguments */
    lz2_term   repl_ind;     /* Const(ind_obj)@[0..k-1], inductive scope */
    lz2_term   idom[LZ2_MAX_STRUCT_DEPTH];   /* index domains, depth p+i */
    lz2_lvl_ws *ws;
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

/* The family applied to the parameter variables followed by the nindices
 * index variables at binder levels idx_base .. idx_base+nindices-1. */
static lz2_err rc_ind_app(const rc_build *b, uint32_t depth, uint32_t idx_base,
                          lz2_term *out)
{
    lz2_term t = b->ind_ref;
    uint32_t i;

    for (i = 0u; i < b->p; i += 1u) {
        lz2_term v = LZ2_TERM_NONE;
        lz2_err e = rc_var_at(b, depth, i, &v);
        if (e != LZ_OK) return e;
        e = lz2_app(b->a, t, v, &t);
        if (e != LZ_OK) return e;
    }
    for (i = 0u; i < b->nindices; i += 1u) {
        lz2_term v = LZ2_TERM_NONE;
        lz2_err e = rc_var_at(b, depth, idx_base + i, &v);
        if (e != LZ_OK) return e;
        e = lz2_app(b->a, t, v, &t);
        if (e != LZ_OK) return e;
    }
    *out = t;
    return LZ_OK;
}

/* motive : Pi indices. Pi (major : I params indices). Sort elim.
 * Valid at depth p (only the term parameters are in scope). */
static lz2_err rc_motive_type(const rc_build *b, lz2_term *out)
{
    lz2_term cur = LZ2_TERM_NONE;
    lz2_term dom = LZ2_TERM_NONE;
    lz2_lscope sc;
    uint32_t d = b->p + b->nindices;
    uint32_t i;
    lz2_err e;

    sc.n_params = b->rec_levels;
    e = lz2_sort_scoped(b->a, sc, b->elim, &cur);
    if (e != LZ_OK) return e;
    e = rc_ind_app(b, d, b->p, &dom);
    if (e != LZ_OK) return e;
    e = lz2_pi(b->a, dom, cur, 0u, &cur);
    if (e != LZ_OK) return e;
    for (i = b->nindices; i > 0u; i -= 1u) {
        e = lz2_pi(b->a, b->idom[i - 1u], cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    *out = cur;
    return LZ_OK;
}

/* Does fn denote this inductive family, at the recursive occurrence's own
 * universe arguments?  For a large-universe polymorphic inductive (u :: the
 * inductive's params) the recursive occurrences are Const(ind_obj) carrying
 * the shared parameters, not the bare template Ind. */
static int rc_is_family_head(const rc_build *b, lz2_term fn)
{
    const struct lz2_tnode *n = lz2_get(b->a, fn);

    if (n == NULL) return 0;
    if (n->tag == (uint8_t)LZ2_T_IND) return (fn == b->ind) ? 1 : 0;
    if (n->tag == (uint8_t)LZ2_T_CONST && b->use_const_ind != 0 &&
        n->a == b->ind_obj) {
        uint32_t i;
        if (lz2_const_level_count(b->a, fn) != b->ind_levels) return 0;
        for (i = 0u; i < b->ind_levels; i += 1u) {
            lz2_lvl got = 0u, want = 0u;
            lz2_lscope sc;
            lz2_verdict ev;
            if (lz2_const_level_get(b->a, fn, i, &got) != LZ_OK) return 0;
            if (lz2_level_param(b->a, i + b->ind_lvl_off, &want) != LZ_OK)
                return 0;
            sc.n_params = b->rec_levels;
            if (lz2_level_equiv_ex(b->a, b->ws, sc, got, want, &ev) != LZ_OK ||
                !lz2_v_is_yes(ev))
                return 0;
        }
        return 1;
    }
    return 0;
}

/* The result of a recursive field or of a constructor type must be the
 * family applied to the recurse's parameters and exactly nindices indices.
 * The parameters at `depth` are the outermost binders 0..p-1. */
static lz2_err rc_family_instance(const rc_build *b, lz2_term ty, uint32_t depth,
                                  lz2_term *idx_out, uint32_t *n_out)
{
    lz2_term fn = LZ2_TERM_NONE;
    lz2_term args[LZ2_MAX_STRUCT_DEPTH];
    int ovf = 0;
    uint32_t n, i;

    n = lz2_get_app_args(b->a, ty, &fn, args,
                         (uint32_t)LZ2_MAX_STRUCT_DEPTH, &ovf);
    if (ovf || n == LZ2_APP_ARGS_OVERFLOW) return LZ_E_DEPTH_EXCEEDED;
    if (!rc_is_family_head(b, fn)) return LZ_E_BAD_REF;
    if (n != b->p + b->nindices) return LZ_E_RECURSOR_UNSUPPORTED;
    for (i = 0u; i < b->p; i += 1u) {
        const struct lz2_tnode *an = lz2_get(b->a, args[i]);
        if (an == NULL || an->tag != (uint8_t)LZ2_T_VAR ||
            an->a != depth - 1u - i)
            return LZ_E_RECURSOR_UNSUPPORTED;
    }
    if (n_out != NULL) *n_out = b->nindices;
    if (idx_out != NULL) {
        for (i = 0u; i < b->nindices; i += 1u)
            idx_out[i] = args[b->p + i];
    }
    return LZ_OK;
}

/* The recursor constant used by an induction-hypothesis lambda, with the
 * recursor's own level parameters (u first, when there is a fresh u). */
static lz2_err rc_rec_const(const rc_build *b, lz2_term *out)
{
    if (b->rec_levels == 0u) return lz2_const(b->a, b->rec_obj, out);
    else {
        lz2_lvl args[LZ2_MAX_STRUCT_DEPTH];
        lz2_lscope sc;
        uint32_t i;
        lz2_err e;
        if (b->rec_levels > (uint32_t)LZ2_MAX_STRUCT_DEPTH)
            return LZ_E_DEPTH_EXCEEDED;
        for (i = 0u; i < b->rec_levels; i += 1u) {
            e = lz2_level_param(b->a, i, &args[i]);
            if (e != LZ_OK) return e;
        }
        sc.n_params = b->rec_levels;
        return lz2_const_lvls(b->a, sc, b->rec_obj, args, b->rec_levels, out);
    }
}

/* Rewrite one inductive-scope template into the recursor's level scope.
 * Self references become Const(ind_obj) with the shared level arguments;
 * another Ind is allowed only when it is level-closed (e.g. Nat), because
 * this code has no object id for it to retarget its level arguments. */
typedef struct rc_import_ctx {
    const rc_build *b;
    lz2_err err;
} rc_import_ctx;

static lz2_rewrite_result rc_import_cb(void *vctx, const lz2_arena *a,
                                       lz2_term e, uint32_t offset)
{
    rc_import_ctx *c = (rc_import_ctx *)vctx;
    lz2_rewrite_result r;
    const struct lz2_tnode *n;

    (void)offset;
    r.has_result = 0;
    r.out = e;
    if (c->err != LZ_OK) return r;
    n = lz2_get(a, e);
    if (n == NULL) { c->err = LZ_E_BAD_REF; return r; }
    if (n->tag != (uint8_t)LZ2_T_IND) return r;
    if (e == c->b->ind) {
        r.has_result = 1;
        r.out = c->b->repl_ind;
        return r;
    }
    {
        lz2_lscope zero = {0u};
        if (lz2_term_level_scope_check(a, zero, e) != LZ_OK) {
            c->err = LZ_E_RECURSOR_UNSUPPORTED;
            return r;
        }
    }
    r.has_result = 1;          /* level-closed other Ind: keep it as a leaf */
    r.out = e;
    return r;
}

static lz2_err rc_import_template(const rc_build *b, lz2_term t, lz2_term *out)
{
    rc_import_ctx ctx;
    lz2_term tmp = LZ2_TERM_NONE;
    lz2_err e;

    if (b->ind_levels == 0u) { *out = t; return LZ_OK; }
    if (b->repl_ind == LZ2_TERM_NONE) return LZ_E_INTERNAL;
    ctx.b = b;
    ctx.err = LZ_OK;
    e = lz2_rewrite(b->a, t, rc_import_cb, &ctx, &tmp);
    if (e != LZ_OK) return e;
    if (ctx.err != LZ_OK) return ctx.err;
    if (b->ind_lvl_off != 0u) {
        lz2_lvl args[LZ2_MAX_STRUCT_DEPTH];
        lz2_lscope sc;
        uint32_t i;
        if (b->ind_levels > (uint32_t)LZ2_MAX_STRUCT_DEPTH)
            return LZ_E_DEPTH_EXCEEDED;
        for (i = 0u; i < b->ind_levels; i += 1u) {
            e = lz2_level_param(b->a, i + b->ind_lvl_off, &args[i]);
            if (e != LZ_OK) return e;
        }
        sc.n_params = b->ind_levels;
        e = lz2_term_instantiate_levels(b->a, b->ws, tmp, args,
                                        b->ind_levels, sc, out);
        if (e != LZ_OK) return e;
    } else {
        *out = tmp;
    }
    return LZ_OK;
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
    uint32_t n;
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
    (void)n;
    if (ovf || n == LZ2_APP_ARGS_OVERFLOW) return LZ_E_DEPTH_EXCEEDED;
    hn = lz2_get(b->a, fn);
    if (hn == NULL) return LZ_E_BAD_REF;

    if (rc_is_family_head(b, fn)) {
        e = rc_family_instance(b, cur, depth, NULL, NULL);
        if (e != LZ_OK) return e;
        *out_rec = 1;
        return LZ_OK;
    }
    /* Another inductive/family is an ordinary non-recursive field.  In the
     * template path such a reference is `Const(other_ind)@levels` (the raw Ind
     * was only the self-family representation in the old concrete path), so
     * a Const whose object is not our own ind_obj is accepted as an ordinary
     * field type.  It is not an IH candidate.
     *
     * A Const naming our own ind_obj but failing rc_is_family_head() is a
     * malformed self reference (wrong level arguments/count); do not silently
     * demote it to an ordinary field. */
    if (hn->tag == (uint8_t)LZ2_T_CONST) {
        if (hn->a == b->ind_obj) return LZ_E_RECURSOR_UNSUPPORTED;
        return LZ_OK;
    }
    return LZ_OK;
}

/* Collect the fields of constructor ci as they appear at depth base.
 * `dom[j]` is the type of field j, valid at base+j.  Recursive fields are
 * listed in rec_idx in their declaration order. */
static lz2_err rc_collect_fields(const rc_build *b, uint32_t ci, uint32_t base,
                                 rc_fields *f)
{
    lz2_term ct = LZ2_TERM_NONE;
    lz2_term inst = LZ2_TERM_NONE;
    uint32_t j;
    lz2_err e;

    memset(f, 0, sizeof *f);
    e = lz2_table_get(b->a, b->ctors, ci, &ct);
    if (e != LZ_OK) return e;

    e = rc_subst_params(b, ct, base, &inst);
    if (e != LZ_OK) return e;

    for (j = 0u; j < (uint32_t)LZ2_MAX_STRUCT_DEPTH; j += 1u) {
        if (!lz2_is_pi(b->a, inst)) break;
        {
            lz2_term idom = LZ2_TERM_NONE, ibod = LZ2_TERM_NONE;
            int rec = 0;

            e = lz2_try_binding_dom(b->a, inst, &idom);
            if (e == LZ_OK) e = lz2_try_binding_bod(b->a, inst, &ibod);
            if (e != LZ_OK) return e;

            e = rc_classify_field(b, idom, base + j, &rec);
            if (e != LZ_OK) return e;
            f->dom[j] = idom;
            if (rec != 0) f->rec_idx[f->nrec++] = j;
            inst = ibod;
        }
    }
    if (lz2_is_pi(b->a, inst)) return LZ_E_DEPTH_EXCEEDED;
    f->nf = j;
    e = rc_family_instance(b, inst, base + f->nf, f->res_idx, &f->nres);
    if (e != LZ_OK) return e;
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
        lz2_term idx[LZ2_MAX_STRUCT_DEPTH];
        uint32_t ni = 0u, delta, i;
        uint32_t l;

        if (outer_depth < fdom_depth) return LZ_E_BAD_DEBRUIJN;
        delta = outer_depth - fdom_depth;
        e = rc_family_instance(b, fdom, fdom_depth, idx, &ni);
        if (e != LZ_OK) return e;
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
        for (i = 0u; i < ni; i += 1u) {
            lz2_term v = LZ2_TERM_NONE;
            lz2_term nxt = LZ2_TERM_NONE;
            e = lz2_lift(b->a, idx[i], delta, &v);
            if (e != LZ_OK) return e;
            e = lz2_app(b->a, mot, v, &nxt);
            if (e != LZ_OK) return e;
            mot = nxt;
        }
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
        lz2_term idx[LZ2_MAX_STRUCT_DEPTH];
        uint32_t ni = 0u, delta, i;
        uint32_t l;

        if (outer_depth < fdom_depth) return LZ_E_BAD_DEBRUIJN;
        delta = outer_depth - fdom_depth;
        e = rc_family_instance(b, fdom, fdom_depth, idx, &ni);
        if (e != LZ_OK) return e;
        e = rc_rec_const(b, &rec);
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
        for (i = 0u; i < ni; i += 1u) {
            lz2_term v = LZ2_TERM_NONE;
            lz2_term nxt = LZ2_TERM_NONE;
            e = lz2_lift(b->a, idx[i], delta, &v);
            if (e != LZ_OK) return e;
            e = lz2_app(b->a, rec, v, &nxt);
            if (e != LZ_OK) return e;
            rec = nxt;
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
    return lz2_construct(b->a, b->ind_ref, ci, t, out);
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
    for (j = 0u; j < f.nres; j += 1u) {
        lz2_term v = LZ2_TERM_NONE;
        lz2_term nxt = LZ2_TERM_NONE;
        e = lz2_lift(b->a, f.res_idx[j], f.nrec, &v);
        if (e != LZ_OK) return e;
        e = lz2_app(b->a, mot, v, &nxt);
        if (e != LZ_OK) return e;
        mot = nxt;
    }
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

/* Selective lift for an index-domain template.
 *
 * `b->idom[k]` was extracted from the arity at depth p+k (p parameters plus
 * k previous indices).  When the recursor type re-wraps it, the new motive
 * and minor binders are inserted before the indices, so parameter variables
 * shift by delta while the k already-bound previous-index variables must keep
 * their de Bruijn slots.  A plain `lz2_lift(..., delta)` shifts both groups and
 * corrupts a later index whose type refers to an earlier index (for example
 * Nat.le.below's second index type `Nat.le n a`: a Var0 `a` would become Var3
 * and point at the recursor motive instead of the first index).
 *
 * Inside the term, at local binder depth d, variables < d are locally bound;
 * variables in [d, d+k) are the k previous indices; all remaining variables
 * are parameters/outer variables and are the only ones shifted. */
typedef struct rc_idxlift_ctx {
    lz2_arena *a;
    uint32_t delta;
    uint32_t skip;
    int failed;
} rc_idxlift_ctx;

static lz2_rewrite_result rc_idxlift_cb(void *vctx, const lz2_arena *a,
                                        lz2_term e, uint32_t depth)
{
    rc_idxlift_ctx *ctx = (rc_idxlift_ctx *)vctx;
    lz2_rewrite_result r;
    const struct lz2_tnode *n = lz2_get(a, e);

    r.has_result = 0;
    r.out = e;
    if (n == NULL) { ctx->failed = 1; return r; }
    if (n->tag != (uint8_t)LZ2_T_VAR) return r;
    {
        uint64_t idx = (uint64_t)n->a;
        uint64_t boundary = (uint64_t)depth + (uint64_t)ctx->skip;
        uint64_t ni;
        lz2_term nv = LZ2_TERM_NONE;

        if (idx < boundary) return r;   /* local binder or previous index */
        ni = idx + (uint64_t)ctx->delta;
        if (ni > (uint64_t)UINT32_MAX) { ctx->failed = 1; return r; }
        if (lz2_var(ctx->a, (uint32_t)ni, &nv) != LZ_OK) {
            ctx->failed = 1;
            return r;
        }
        r.has_result = 1;
        r.out = nv;
        return r;
    }
}

static lz2_err rc_lift_index_domain(lz2_arena *a, lz2_term t, uint32_t skip,
                                    uint32_t delta, lz2_term *out)
{
    rc_idxlift_ctx ctx;
    lz2_err e;

    if (skip == 0u) return lz2_lift(a, t, delta, out);
    ctx.a = a;
    ctx.delta = delta;
    ctx.skip = skip;
    ctx.failed = 0;
    e = lz2_rewrite(a, t, rc_idxlift_cb, &ctx, out);
    if (e != LZ_OK) return e;
    if (ctx.failed != 0) return LZ_E_ARENA_FULL;
    return LZ_OK;
}

/* The whole recursor type at depth 0. */
static lz2_err rc_recursor_type(const rc_build *b, lz2_term *out)
{
    uint64_t total = (uint64_t)b->p + 1u + (uint64_t)b->nctors +
                     (uint64_t)b->nindices + 1u;
    uint32_t idx_base = b->p + 1u + b->nctors;
    lz2_term cur = LZ2_TERM_NONE;
    lz2_term v = LZ2_TERM_NONE;
    lz2_err e;
    uint32_t i, k;

    if (total > (uint64_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    {
        uint32_t d = (uint32_t)total;
        e = rc_var_at(b, d, b->p, &cur);
        if (e != LZ_OK) return e;
        for (i = 0u; i < b->nindices; i += 1u) {
            lz2_term nxt = LZ2_TERM_NONE;
            e = rc_var_at(b, d, idx_base + i, &v);
            if (e != LZ_OK) return e;
            e = lz2_app(b->a, cur, v, &nxt);
            if (e != LZ_OK) return e;
            cur = nxt;
        }
        e = rc_var_at(b, d, idx_base + b->nindices, &v);
        if (e != LZ_OK) return e;
        e = lz2_app(b->a, cur, v, &cur);
        if (e != LZ_OK) return e;
    }
    {
        lz2_term dom = LZ2_TERM_NONE;
        e = rc_ind_app(b, (uint32_t)total - 1u, idx_base, &dom);
        if (e != LZ_OK) return e;
        e = lz2_pi(b->a, dom, cur, 0u, &cur);
        if (e != LZ_OK) return e;
    }
    for (i = b->nindices; i > 0u; i -= 1u) {
        lz2_term dom = LZ2_TERM_NONE;
        uint32_t delta = idx_base - b->p;
        e = rc_lift_index_domain(b->a, b->idom[i - 1u], i - 1u, delta, &dom);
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

static lz2_err rc_spec_build_internal(lz2_arena *a, lz2_term ind, uint32_t ind_obj,
                                      uint32_t rec_obj, uint32_t ind_level_arity,
                                      int allow_p2,
                                      lz2_recursor_rule *rules, uint32_t rule_cap,
                                      lz2_recursor_spec *out)
{
    rc_build b;
    lz2_table params, indices, raw_ctors;
    lz2_term arity = LZ2_TERM_NONE, arity_imp = LZ2_TERM_NONE;
    lz2_term cur;
    lz2_lvl raw_lvl = 0u, chk_lvl = 0u;
    uint32_t p = 0u, n = 0u, nidx = 0u, i;
    int is_prop;
    lz2_lvl_ws ws;
    unsigned char ws_buf[LZ2_LEVEL_WS_BYTES];
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (ind == LZ2_TERM_NONE || rec_obj == 0u) return LZ_E_BAD_REF;
    if (ind_level_arity > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;

    memset(&b, 0, sizeof b);
    b.a = a;
    b.ind = ind;
    b.rec_obj = rec_obj;
    b.ind_obj = ind_obj;
    b.ind_levels = ind_level_arity;
    b.ws = &ws;
    e = lz2_lvl_ws_init(&ws, ws_buf, sizeof ws_buf);
    if (e != LZ_OK) return e;

    if (lz2_try_ind_params(a, ind, &params) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_try_ind_indices(a, ind, &indices) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_try_ind_ctors(a, ind, &raw_ctors) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_table_len_ex(a, indices, &nidx) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_table_len_ex(a, params, &p) != LZ_OK) return LZ_E_BAD_REF;
    if (lz2_table_len_ex(a, raw_ctors, &n) != LZ_OK) return LZ_E_BAD_REF;
    if (p > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    if ((uint64_t)p + 1u + (uint64_t)n + (uint64_t)nidx + 1u >
        (uint64_t)LZ2_MAX_STRUCT_DEPTH)
        return LZ_E_DEPTH_EXCEEDED;
    if (n > 0u && (rules == NULL || rule_cap < n)) return LZ_E_INTERNAL;
    b.p = p;
    b.nctors = n;
    b.nindices = nidx;
    b.ctors = raw_ctors;

    if (lz2_try_ind_arity(a, ind, &arity) != LZ_OK || arity == LZ2_TERM_NONE)
        return LZ_E_RECURSOR_UNSUPPORTED;

    /* Classify the arity before importing: raw param 0 is the inductive's
     * first universe parameter.  Sort 0 is the small-elimination (Prop) case. */
    cur = arity;
    for (i = 0u; i < p; i += 1u) {
        lz2_term bod = LZ2_TERM_NONE;
        if (!lz2_is_pi(a, cur) || lz2_try_binding_bod(a, cur, &bod) != LZ_OK)
            return LZ_E_BAD_REF;
        cur = bod;
    }
    for (i = 0u; i < nidx; i += 1u) {
        lz2_term bod = LZ2_TERM_NONE;
        if (!lz2_is_pi(a, cur) || lz2_try_binding_bod(a, cur, &bod) != LZ_OK)
            return LZ_E_BAD_REF;
        cur = bod;
    }
    if (lz2_try_sort_level(a, cur, &raw_lvl) != LZ_OK) return LZ_E_BAD_REF;
    is_prop = (LZ2_LVL_IS_CONCRETE(raw_lvl) && raw_lvl == 0u) ? 1 : 0;

    if (ind_level_arity == 0u) {
        if (is_prop != 0) {
            if (allow_p2 == 0) return LZ_E_RECURSOR_UNSUPPORTED;
            b.elim = 0u;
        } else if (LZ2_LVL_IS_CONCRETE(raw_lvl) && raw_lvl > 0u) {
            b.elim = raw_lvl;                 /* P1 concrete large elimination */
        } else {
            return LZ_E_RECURSOR_UNSUPPORTED;
        }
        b.rec_levels = 0u;
        b.ind_lvl_off = 0u;
        b.use_const_ind = 0;
    } else {
        if (allow_p2 == 0) return LZ_E_RECURSOR_UNSUPPORTED;
        if (ind_obj == 0u) return LZ_E_BAD_REF;
        if (is_prop != 0) {
            /* Small elimination: no fresh motive universe; recursor levels
             * are exactly the inductive's, so no level shift is needed. */
            b.elim = 0u;
            b.rec_levels = ind_level_arity;
            b.ind_lvl_off = 0u;
        } else {
            /* Large elimination: fresh u is parameter 0, the inductive's
             * level parameters are shifted by one. */
            e = lz2_level_param(a, 0u, &b.elim);
            if (e != LZ_OK) return e;
            b.rec_levels = ind_level_arity + 1u;
            b.ind_lvl_off = 1u;
        }
        b.use_const_ind = 1;
    }

    if (b.ind_levels > 0u) {
        lz2_lvl args[LZ2_MAX_STRUCT_DEPTH];
        lz2_lscope sc;
        for (i = 0u; i < b.ind_levels; i += 1u) {
            e = lz2_level_param(a, i, &args[i]);
            if (e != LZ_OK) return e;
        }
        sc.n_params = b.ind_levels;
        e = lz2_const_lvls(a, sc, ind_obj, args, b.ind_levels, &b.repl_ind);
        if (e != LZ_OK) return e;
    }

    e = rc_import_template(&b, ind, &b.ind_ref);
    if (e != LZ_OK) return e;
    e = rc_import_template(&b, arity, &arity_imp);
    if (e != LZ_OK) return e;

    cur = arity_imp;
    for (i = 0u; i < p; i += 1u) {
        lz2_term dom = LZ2_TERM_NONE, bod = LZ2_TERM_NONE;
        if (!lz2_is_pi(a, cur)) return LZ_E_BAD_REF;
        e = lz2_try_binding_dom(a, cur, &dom);
        if (e == LZ_OK) e = lz2_try_binding_bod(a, cur, &bod);
        if (e != LZ_OK) return LZ_E_BAD_REF;
        b.pdom[i] = dom;
        cur = bod;
    }
    for (i = 0u; i < nidx; i += 1u) {
        lz2_term dom = LZ2_TERM_NONE;
        if (!lz2_is_pi(a, cur)) return LZ_E_BAD_REF;
        e = lz2_try_binding_dom(a, cur, &dom);
        if (e == LZ_OK) b.idom[i] = dom;
        if (e == LZ_OK) e = lz2_try_binding_bod(a, cur, &cur);
        if (e != LZ_OK) return LZ_E_BAD_REF;
    }
    if (lz2_try_sort_level(a, cur, &chk_lvl) != LZ_OK) return LZ_E_BAD_REF;
    if (ind_level_arity == 0u && !lz2_level_equiv(chk_lvl, raw_lvl))
        return LZ_E_BAD_REF;

    if (b.ind_levels > 0u) {
        lz2_table ct_imp;
        e = lz2_table_new(a, &ct_imp);
        if (e != LZ_OK) return e;
        for (i = 0u; i < n; i += 1u) {
            lz2_term ct = LZ2_TERM_NONE, cti = LZ2_TERM_NONE;
            if (lz2_table_get(a, raw_ctors, i, &ct) != LZ_OK) return LZ_E_BAD_REF;
            e = rc_import_template(&b, ct, &cti);
            if (e != LZ_OK) return e;
            if (lz2_fill(a, &ct_imp, (uint32_t)cti) != LZ_OK) return LZ_E_ARENA_FULL;
        }
        b.ctors = ct_imp;
    }

    {
        lz2_recursor_spec spec;
        memset(&spec, 0, sizeof spec);
        e = rc_recursor_type(&b, &spec.type);
        if (e != LZ_OK) return e;
        spec.level_arity = b.rec_levels;
        spec.shape.nparams = p;
        spec.shape.nmotives = 1u;
        spec.shape.nminors = n;
        spec.shape.nindices = nidx;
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
        {
            lz2_lscope sc;
            sc.n_params = b.rec_levels;
            if (lz2_term_level_scope_check(a, sc, spec.type) != LZ_OK)
                return LZ_E_BAD_REF;
            for (i = 0u; i < n; i += 1u) {
                if (lz2_term_level_scope_check(a, sc, rules[i].rhs) != LZ_OK)
                    return LZ_E_BAD_REF;
            }
        }
        *out = spec;
    }
    return LZ_OK;
}

lz2_err lz2_recursor_spec_build(lz2_arena *a, lz2_term ind, uint32_t rec_obj,
                                uint32_t ind_level_arity,
                                lz2_recursor_rule *rules, uint32_t rule_cap,
                                lz2_recursor_spec *out)
{
    return rc_spec_build_internal(a, ind, 0u, rec_obj, ind_level_arity, 0,
                                  rules, rule_cap, out);
}

lz2_err lz2_recursor_spec_build_ex(lz2_arena *a, lz2_term ind, uint32_t ind_obj,
                                   uint32_t rec_obj, uint32_t ind_level_arity,
                                   lz2_recursor_rule *rules, uint32_t rule_cap,
                                   lz2_recursor_spec *out)
{
    return rc_spec_build_internal(a, ind, ind_obj, rec_obj, ind_level_arity, 1,
                                  rules, rule_cap, out);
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

static lz2_err rc_spec_check_internal(lz2_arena *a, lz2_term ind, uint32_t ind_obj,
                                      uint32_t rec_obj, uint32_t ind_level_arity,
                                      int allow_p2,
                                      const lz2_recursor_spec *candidate,
                                      const lz2_recursor_rule *candidate_rules,
                                      uint32_t n_candidate_rules,
                                      lz2_recursor_rule *scratch,
                                      uint32_t scratch_cap)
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
    e = rc_spec_build_internal(a, ind, ind_obj, rec_obj, ind_level_arity,
                               allow_p2, scratch, scratch_cap, &canon);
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

lz2_err lz2_recursor_spec_check(lz2_arena *a, lz2_term ind, uint32_t rec_obj,
                                uint32_t ind_level_arity,
                                const lz2_recursor_spec *candidate,
                                const lz2_recursor_rule *candidate_rules,
                                uint32_t n_candidate_rules,
                                lz2_recursor_rule *scratch, uint32_t scratch_cap)
{
    return rc_spec_check_internal(a, ind, 0u, rec_obj, ind_level_arity, 0,
                                  candidate, candidate_rules, n_candidate_rules,
                                  scratch, scratch_cap);
}

lz2_err lz2_recursor_spec_check_ex(lz2_arena *a, lz2_term ind, uint32_t ind_obj,
                                   uint32_t rec_obj, uint32_t ind_level_arity,
                                   const lz2_recursor_spec *candidate,
                                   const lz2_recursor_rule *candidate_rules,
                                   uint32_t n_candidate_rules,
                                   lz2_recursor_rule *scratch, uint32_t scratch_cap)
{
    return rc_spec_check_internal(a, ind, ind_obj, rec_obj, ind_level_arity, 1,
                                  candidate, candidate_rules, n_candidate_rules,
                                  scratch, scratch_cap);
}
