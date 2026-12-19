/* level.c -- universe levels: values, expressions, normalization, decisions.
 *
 * P1 changed the value to a 64-bit `lz2_lvl` and moved storage into the arena's
 * level regions.  This module owns every level *operation*: construction,
 * concrete arithmetic, the canonical form, equivalence and ordering.  The old
 * concrete-only functions remain as compatibility wrappers and keep their
 * numeric answers for concrete inputs; they do not pretend to normalize a
 * symbolic handle.
 *
 * Canonical form follows Géran / Lean4Lean `Level.lean`:
 *
 *     normalizeAux l path k acc  ->  subsumption  ->  toTree / lexChain / reify
 *
 * and the flat fast path (`flatAux`) is used when the syntax has no imax.  All
 * intermediate data comes from the caller's `lz2_lvl_ws`; no malloc and no
 * global state.  Exhausting the workspace or the traversal stack is a resource
 * result (INC/CUT_RESOURCE at the decision layer), never a negative answer.
 */

#include "level.h"
#include "theta.h"

#include <string.h>

/* ==================================================================== */
/* 0. Value / arena helpers                                             */
/* ==================================================================== */

static int level_valid(const lz2_arena *a, lz2_lvl l)
{
    if (LZ2_LVL_IS_CONCRETE(l)) return 1;
    if (!LZ2_LVL_IS_HANDLE(l)) return 0;
    if (a == NULL || a->levels == NULL) return 0;
    if (LZ2_LVL_HANDLE(l) == 0u || LZ2_LVL_HANDLE(l) > a->nlevels) return 0;
    return 1;
}

/* Scope validation is deliberately separate from normalization: an
 * out-of-scope parameter is a bad term, not an undecidable comparison. */
static lz2_err level_scope_ok(const lz2_arena *a, lz2_lscope sc, lz2_lvl l)
{
    lz2_lvl stk[LZ2_MAX_STRUCT_DEPTH * 2u];
    uint32_t sp = 0u;
    if (!level_valid(a, l)) return LZ_E_BAD_REF;
    if (LZ2_LVL_IS_CONCRETE(l)) return LZ_OK;
    stk[sp++] = l;
    while (sp > 0u) {
        lz2_lvl cur = stk[--sp];
        const struct lz2_lnode *n;
        if (LZ2_LVL_IS_CONCRETE(cur)) continue;
        if (!level_valid(a, cur)) return LZ_E_BAD_REF;
        n = &a->levels[LZ2_LVL_HANDLE(cur) - 1u];
        switch ((lz2_lv_tag)n->tag) {
            case LZ2_LV_PARAM:
                if (n->a > (lz2_lvl)0xFFFFFFFFu ||
                    (uint32_t)n->a >= sc.n_params) return LZ_E_BAD_REF;
                break;
            case LZ2_LV_SUCC:
                if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                break;
            case LZ2_LV_MAX:
            case LZ2_LV_IMAX:
                if (sp + 2u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                break;
            case LZ2_LV_ZERO:
                break;
            case LZ2_LV_TAG_COUNT:
                return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

/* ==================================================================== */
/* 1. Compatibility concrete API                                        */
/* ==================================================================== */

lz2_lvl lz2_dom_lvl(lz2_lvl level_of_domain)
{
    if (!LZ2_LVL_IS_CONCRETE(level_of_domain)) return level_of_domain;
    return (level_of_domain == LZ2_LVL_PROP) ? LZ2_LVL_TYPE0 : level_of_domain;
}

lz2_lvl lz2_level_succ(lz2_lvl l, int *ok)
{
    if (!LZ2_LVL_IS_CONCRETE(l) || l == LZ2_LVL_MAX) {
        if (ok != NULL) *ok = 0;
        return 0u;
    }
    if (ok != NULL) *ok = 1;
    return l + 1u;
}

lz2_lvl lz2_level_of_pi(lz2_lvl dom_sort, lz2_lvl cod_ty_lvl)
{
    /* Only the concrete compatibility path; symbolic Pi goes through
     * `lz2_level_of_pi_ex` (imax). */
    if (!LZ2_LVL_IS_CONCRETE(dom_sort) || !LZ2_LVL_IS_CONCRETE(cod_ty_lvl)) {
        return 0u;
    }
    if (cod_ty_lvl == 0u) return 0u;
    {
        lz2_lvl w = cod_ty_lvl;
        lz2_lvl d = lz2_dom_lvl(dom_sort);
        return (d > w) ? d : w;
    }
}

void lz2_to_offset(lz2_lvl l, lz2_lvl *base, unsigned *k)
{
    if (LZ2_LVL_IS_CONCRETE(l)) {
        if (base != NULL) *base = 0u;
        if (k != NULL) *k = (unsigned)l;
    } else {
        /* A handle's low half is an index, not a successor count.  Express the
         * level as `succ^0 l`, which is truthful and does not read the index. */
        if (base != NULL) *base = l;
        if (k != NULL) *k = 0u;
    }
}

lz2_lvl lz2_level_normalize(lz2_lvl l)
{
    return l;
}

int lz2_level_equiv(lz2_lvl l1, lz2_lvl l2)
{
    if (!LZ2_LVL_IS_CONCRETE(l1) || !LZ2_LVL_IS_CONCRETE(l2)) return 0;
    return l1 == l2;
}

int lz2_level_geq(lz2_lvl l1, lz2_lvl l2)
{
    if (!LZ2_LVL_IS_CONCRETE(l1) || !LZ2_LVL_IS_CONCRETE(l2)) return 0;
    return l1 >= l2;
}

int lz2_level_lt(lz2_lvl l1, lz2_lvl l2)
{
    if (!LZ2_LVL_IS_CONCRETE(l1) || !LZ2_LVL_IS_CONCRETE(l2)) return 0;
    return l1 < l2;
}

lz2_err lz2_level_of_pi_of_types(const lz2_arena *a,
                                 lz2_term A_ty, lz2_term B_ty,
                                 lz2_lvl *out)
{
    lz2_lvl la, lb;
    if (out == NULL) return LZ_E_INTERNAL;
    if (lz2_try_sort_level(a, A_ty, &la) != LZ_OK) return LZ_E_STUCK;
    if (lz2_try_sort_level(a, B_ty, &lb) != LZ_OK) return LZ_E_STUCK;
    if (!LZ2_LVL_IS_CONCRETE(la) || !LZ2_LVL_IS_CONCRETE(lb)) {
        return LZ_E_STUCK;   /* no workspace; concrete wrapper only */
    }
    *out = lz2_level_of_pi(la, lb);
    return LZ_OK;
}

/* ==================================================================== */
/* 2. Expression constructors (P2)                                      */
/* ==================================================================== */

static lz2_err succ_n(lz2_arena *a, lz2_lvl base, uint32_t count, lz2_lvl *out);

lz2_err lz2_level_param(lz2_arena *a, uint32_t idx, lz2_lvl *out)
{
    if (out == NULL || a == NULL) return LZ_E_INTERNAL;
    return lz2_level_node_new(a, LZ2_LV_PARAM, (lz2_lvl)idx, 0u, out);
}

lz2_err lz2_level_succ_ex(lz2_arena *a, lz2_lvl l, lz2_lvl *out)
{
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!level_valid(a, l)) return LZ_E_BAD_REF;
    if (LZ2_LVL_IS_CONCRETE(l)) {
        if (l == LZ2_LVL_MAX) return LZ2_E_LEVEL_OVERFLOW;
        *out = l + 1u;
        return LZ_OK;
    }
    {
        const struct lz2_lnode *n = &a->levels[LZ2_LVL_HANDLE(l) - 1u];
        if (n->tag == (uint8_t)LZ2_LV_SUCC) {
            lz2_lvl base = n->a;
            lz2_lvl cnt = n->b;
            if (!LZ2_LVL_IS_CONCRETE(cnt) || cnt == LZ2_LVL_MAX) {
                return LZ2_E_LEVEL_OVERFLOW;
            }
            if (LZ2_LVL_IS_CONCRETE(base)) {
                if (base > LZ2_LVL_MAX - (cnt + 1u)) {
                    return LZ2_E_LEVEL_OVERFLOW;
                }
                *out = base + cnt + 1u;
                return LZ_OK;
            }
            return lz2_level_node_new(a, LZ2_LV_SUCC, base, cnt + 1u, out);
        }
        return lz2_level_node_new(a, LZ2_LV_SUCC, l, 1u, out);
    }
}

/* `succ^count base`, with the count folded into an existing SUCC node. */
static lz2_err succ_n(lz2_arena *a, lz2_lvl base, uint32_t count, lz2_lvl *out)
{
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!level_valid(a, base)) return LZ_E_BAD_REF;
    if (count == 0u) { *out = base; return LZ_OK; }
    if (LZ2_LVL_IS_CONCRETE(base)) {
        if (base > LZ2_LVL_MAX - (lz2_lvl)count) return LZ2_E_LEVEL_OVERFLOW;
        *out = base + (lz2_lvl)count;
        return LZ_OK;
    }
    {
        const struct lz2_lnode *n = &a->levels[LZ2_LVL_HANDLE(base) - 1u];
        if (n->tag == (uint8_t)LZ2_LV_SUCC) {
            lz2_lvl cnt = n->b;
            lz2_lvl sum;
            if (!LZ2_LVL_IS_CONCRETE(cnt)) return LZ_E_BAD_REF;
            sum = cnt + (lz2_lvl)count;
            if (sum > LZ2_LVL_CONCRETE_MAX) return LZ2_E_LEVEL_OVERFLOW;
            return lz2_level_node_new(a, LZ2_LV_SUCC, n->a, sum, out);
        }
    }
    return lz2_level_node_new(a, LZ2_LV_SUCC, base, (lz2_lvl)count, out);
}

lz2_err lz2_level_max_ex(lz2_arena *a, lz2_lvl u, lz2_lvl v, lz2_lvl *out)
{
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!level_valid(a, u) || !level_valid(a, v)) return LZ_E_BAD_REF;
    if (LZ2_LVL_IS_CONCRETE(u) && LZ2_LVL_IS_CONCRETE(v)) {
        *out = (u > v) ? u : v;
        return LZ_OK;
    }
    if (u == v) { *out = u; return LZ_OK; }
    if (LZ2_LVL_IS_CONCRETE(u) && u == 0u) { *out = v; return LZ_OK; }
    if (LZ2_LVL_IS_CONCRETE(v) && v == 0u) { *out = u; return LZ_OK; }
    return lz2_level_node_new(a, LZ2_LV_MAX, u, v, out);
}

lz2_err lz2_level_imax_ex(lz2_arena *a, lz2_lvl u, lz2_lvl v, lz2_lvl *out)
{
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!level_valid(a, u) || !level_valid(a, v)) return LZ_E_BAD_REF;
    if (LZ2_LVL_IS_CONCRETE(v)) {
        if (v == 0u) { *out = 0u; return LZ_OK; }
        if (LZ2_LVL_IS_CONCRETE(u)) {
            *out = (u > v) ? u : v;
            return LZ_OK;
        }
        /* imax u (succ v) = max u (succ v); a concrete positive second
         * operand is a nonempty successor chain, so the max rule applies. */
        return lz2_level_max_ex(a, u, v, out);
    }
    if (u == v) { *out = u; return LZ_OK; }
    {
        const struct lz2_lnode *n = &a->levels[LZ2_LVL_HANDLE(v) - 1u];
        if (n->tag == (uint8_t)LZ2_LV_SUCC &&
            LZ2_LVL_IS_CONCRETE(n->b) && n->b != 0u) {
            return lz2_level_max_ex(a, u, v, out);
        }
    }
    return lz2_level_node_new(a, LZ2_LV_IMAX, u, v, out);
}

lz2_err lz2_level_of_pi_ex(lz2_arena *a, lz2_lvl_ws *ws,
                           lz2_lvl dom_sort, lz2_lvl cod_sort,
                           lz2_lvl *out)
{
    (void)ws;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!level_valid(a, dom_sort) || !level_valid(a, cod_sort)) {
        return LZ_E_BAD_REF;
    }
    return lz2_level_imax_ex(a, dom_sort, cod_sort, out);
}

/* ==================================================================== */
/* 3. Workspace                                                         */
/* ==================================================================== */

lz2_err lz2_lvl_ws_init(lz2_lvl_ws *ws, void *buf, size_t cap)
{
    if (ws == NULL) return LZ_E_INTERNAL;
    if (buf == NULL && cap != 0u) return LZ_E_INTERNAL;
    ws->mem = (unsigned char *)buf;
    ws->cap = cap;
    ws->used = 0u;
    return LZ_OK;
}

static void *ws_alloc(lz2_lvl_ws *ws, size_t n)
{
    uintptr_t base, p, off;
    if (ws == NULL || ws->mem == NULL) return NULL;
    if (n > ws->cap) return NULL;
    base = (uintptr_t)ws->mem;
    p = base + ws->used;
    if (p < base) return NULL;
    off = p - base;
    if (off > (size_t)-1 - 7u) return NULL;
    off = (off + 7u) & ~(size_t)7u;
    if (off > ws->cap || n > (size_t)ws->cap - off) return NULL;
    ws->used = off + n;
    return (void *)(base + off);
}

typedef struct { uint32_t param, offset; } nm_var;

static lz2_err grow_buf(lz2_lvl_ws *ws, void **p, uint32_t *cap,
                        uint32_t need, size_t esz)
{
    uint32_t ncap;
    void *np;
    if (need <= *cap) return LZ_OK;
    ncap = (*cap == 0u) ? 4u : *cap;
    while (ncap < need) {
        if (ncap > 0x7FFFFFFFu) { ncap = need; break; }
        ncap *= 2u;
    }
    if ((size_t)ncap > (size_t)-1 / esz) return LZ_E_ARENA_FULL;
    np = ws_alloc(ws, (size_t)ncap * esz);
    if (np == NULL) return LZ_E_ARENA_FULL;
    if (*p != NULL && *cap != 0u) {
        memcpy(np, *p, (size_t)(*cap) * esz);
    }
    *p = np;
    *cap = ncap;
    return LZ_OK;
}

/* ==================================================================== */
/* 4. Normal form map and tree types                                    */
/* ==================================================================== */

typedef struct {
    uint32_t *key;      /* sorted parameter indices (condition set) */
    uint32_t key_len;
    uint32_t const_;
    nm_var  *var;       /* sorted by parameter */
    uint32_t var_len;
    uint32_t var_cap;
} nm_entry;

typedef struct {
    nm_entry *e;        /* sorted lexicographically by key */
    uint32_t n, cap;
} nm_map;

typedef struct nm_path {
    uint32_t p;
    struct nm_path *next;
} nm_path;

typedef struct nm_tree nm_tree;
typedef struct {
    uint32_t param;
    nm_tree *t;
} nm_child;

struct nm_tree {
    uint32_t const_;
    nm_var  *var;
    uint32_t var_len;
    nm_child *child;
    uint32_t nchild, child_cap;
};

static int key_cmp(const uint32_t *a, uint32_t la,
                   const uint32_t *b, uint32_t lb)
{
    uint32_t i, n = (la < lb) ? la : lb;
    for (i = 0u; i < n; i += 1u) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    if (la < lb) return -1;
    if (la > lb) return 1;
    return 0;
}

static int key_member(const uint32_t *a, uint32_t la, uint32_t v)
{
    uint32_t i;
    for (i = 0u; i < la; i += 1u) if (a[i] == v) return 1;
    return 0;
}

static int key_subset(const uint32_t *a, uint32_t la,
                      const uint32_t *b, uint32_t lb)
{
    uint32_t i;
    for (i = 0u; i < la; i += 1u) {
        if (!key_member(b, lb, a[i])) return 0;
    }
    return 1;
}

/* `subset (key.erase a) acc` without materializing the erased key. */
static int key_subset_without(const uint32_t *a, uint32_t la, uint32_t drop,
                              const uint32_t *b, uint32_t lb)
{
    uint32_t i;
    for (i = 0u; i < la; i += 1u) {
        if (a[i] == drop) continue;
        if (!key_member(b, lb, a[i])) return 0;
    }
    return 1;
}

static int path_contains(const nm_path *p, uint32_t v)
{
    while (p != NULL) {
        if (p->p == v) return 1;
        if (p->p > v) return 0;
        p = p->next;
    }
    return 0;
}

static uint32_t path_len(const nm_path *p)
{
    uint32_t n = 0u;
    while (p != NULL) { n += 1u; p = p->next; }
    return n;
}

/* Persistent sorted insertion (or report already-present). */
static lz2_err path_insert(lz2_lvl_ws *ws, nm_path *path, uint32_t v,
                           nm_path **out, int *already)
{
    uint32_t len = path_len(path);
    uint32_t *tmp;
    uint32_t i, j, pos;
    nm_path *head = NULL;
    const nm_path *p;

    *already = 0;
    if (path_contains(path, v)) { *out = path; *already = 1; return LZ_OK; }
    tmp = (uint32_t *)ws_alloc(ws, sizeof(uint32_t) * (size_t)(len + 1u));
    if (tmp == NULL) return LZ_E_ARENA_FULL;
    i = 0u; p = path;
    while (p != NULL) { tmp[i++] = p->p; p = p->next; }
    pos = 0u;
    while (pos < len && tmp[pos] < v) pos += 1u;
    for (j = len; j > pos; j -= 1u) tmp[j] = tmp[j - 1u];
    tmp[pos] = v;
    for (i = len + 1u; i > 0u; i -= 1u) {
        nm_path *np = (nm_path *)ws_alloc(ws, sizeof(nm_path));
        if (np == NULL) return LZ_E_ARENA_FULL;
        np->p = tmp[i - 1u];
        np->next = head;
        head = np;
    }
    *out = head;
    return LZ_OK;
}

/* add/max a variable (param,offset) to a sorted var list */
static lz2_err var_add_to(lz2_lvl_ws *ws, nm_var **var, uint32_t *vlen,
                          uint32_t *vcap, uint32_t param, uint32_t offset)
{
    uint32_t i, pos = 0u;
    lz2_err e;
    for (i = 0u; i < *vlen; i += 1u) {
        if ((*var)[i].param == param) {
            if (offset > (*var)[i].offset) (*var)[i].offset = offset;
            return LZ_OK;
        }
        if ((*var)[i].param < param) pos += 1u;
    }
    e = grow_buf(ws, (void **)var, vcap, *vlen + 1u, sizeof(nm_var));
    if (e != LZ_OK) return e;
    for (i = *vlen; i > pos; i -= 1u) (*var)[i] = (*var)[i - 1u];
    (*var)[pos].param = param;
    (*var)[pos].offset = offset;
    *vlen += 1u;
    return LZ_OK;
}

static lz2_err map_grow(lz2_lvl_ws *ws, nm_map *m, uint32_t need)
{
    nm_entry *ne;
    uint32_t ncap;
    if (need <= m->cap) return LZ_OK;
    ncap = (m->cap == 0u) ? 8u : m->cap;
    while (ncap < need) {
        if (ncap > 0x7FFFFFFFu) { ncap = need; break; }
        ncap *= 2u;
    }
    ne = (nm_entry *)ws_alloc(ws, sizeof(nm_entry) * (size_t)ncap);
    if (ne == NULL) return LZ_E_ARENA_FULL;
    if (m->e != NULL && m->n != 0u) {
        memcpy(ne, m->e, sizeof(nm_entry) * (size_t)m->n);
    }
    m->e = ne;
    m->cap = ncap;
    return LZ_OK;
}

/* Find/create an entry for `key`.  Keys stay sorted; entry storage may move,
 * but the key/var arrays themselves are separately allocated and stable. */
static lz2_err map_at(lz2_lvl_ws *ws, nm_map *m,
                      const uint32_t *key, uint32_t klen,
                      int create, nm_entry **out)
{
    uint32_t lo = 0u, hi = m->n, pos;
    lz2_err e;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        int c = key_cmp(m->e[mid].key, m->e[mid].key_len, key, klen);
        if (c == 0) { if (out != NULL) *out = &m->e[mid]; return LZ_OK; }
        if (c < 0) lo = mid + 1u; else hi = mid;
    }
    if (!create) { if (out != NULL) *out = NULL; return LZ_OK; }
    pos = lo;
    e = map_grow(ws, m, m->n + 1u);
    if (e != LZ_OK) return e;
    {
        uint32_t i;
        for (i = m->n; i > pos; i -= 1u) m->e[i] = m->e[i - 1u];
        {
            nm_entry *ne = &m->e[pos];
            uint32_t *nk = (uint32_t *)ws_alloc(ws, sizeof(uint32_t) *
                                               (size_t)(klen ? klen : 1u));
            if (nk == NULL) return LZ_E_ARENA_FULL;
            if (klen != 0u) memcpy(nk, key, sizeof(uint32_t) * (size_t)klen);
            ne->key = nk;
            ne->key_len = klen;
            ne->const_ = 0u;
            ne->var = NULL;
            ne->var_len = 0u;
            ne->var_cap = 0u;
            m->n += 1u;
            if (out != NULL) *out = ne;
        }
    }
    return LZ_OK;
}

static lz2_err map_add_const(lz2_lvl_ws *ws, nm_map *m,
                             const uint32_t *key, uint32_t klen, uint32_t k)
{
    nm_entry *e;
    lz2_err r;
    if (k == 0u) return LZ_OK;
    if (k == 1u && klen != 0u) return LZ_OK;
    r = map_at(ws, m, key, klen, 1, &e);
    if (r != LZ_OK) return r;
    if (k > e->const_) e->const_ = k;
    return LZ_OK;
}

static lz2_err map_add_var(lz2_lvl_ws *ws, nm_map *m,
                           const uint32_t *key, uint32_t klen,
                           uint32_t v, uint32_t k)
{
    nm_entry *e;
    lz2_err r = map_at(ws, m, key, klen, 1, &e);
    if (r != LZ_OK) return r;
    return var_add_to(ws, &e->var, &e->var_len, &e->var_cap, v, k);
}

static lz2_err map_add_node(lz2_lvl_ws *ws, nm_map *m,
                            const uint32_t *key, uint32_t klen,
                            uint32_t v, uint32_t k)
{
    /* `addNode` inserts V(path',v,k) even when k is zero: the condition set
     * itself is load-bearing. */
    return map_add_var(ws, m, key, klen, v, k);
}

static int node_empty(const nm_entry *e)
{
    return e->const_ == 0u && e->var_len == 0u;
}

static uint32_t var_max_offset(const nm_var *v, uint32_t n)
{
    uint32_t i, mx = 0u;
    for (i = 0u; i < n; i += 1u) if (v[i].offset > mx) mx = v[i].offset;
    return mx;
}

/* Remove from xs the variables dominated by ys. */
static lz2_err subsume_vars(lz2_lvl_ws *ws, const nm_var *xs, uint32_t nx,
                            const nm_var *ys, uint32_t ny,
                            nm_var **out, uint32_t *outn)
{
    nm_var *r = (nm_var *)ws_alloc(ws, sizeof(nm_var) * (size_t)(nx ? nx : 1u));
    uint32_t i = 0u, j = 0u, n = 0u;
    if (r == NULL) return LZ_E_ARENA_FULL;
    while (i < nx) {
        while (j < ny && ys[j].param < xs[i].param) j += 1u;
        if (j < ny && ys[j].param == xs[i].param) {
            if (xs[i].offset <= ys[j].offset) {
                i += 1u;
                continue;
            }
        }
        r[n++] = xs[i];
        i += 1u;
    }
    *out = r;
    *outn = n;
    return LZ_OK;
}

/* Node.subsumeBy(same, n1, n2): n1 is the mutable target copy. */
static lz2_err node_subsume_by(lz2_lvl_ws *ws, nm_entry *n1,
                               int same, const nm_entry *n2)
{
    uint64_t maxoff = (uint64_t)var_max_offset(n2->var, n2->var_len);
    if (n1->const_ != 0u) {
        int keep_const = (same || n1->const_ > n2->const_) &&
                         (n2->var_len == 0u ||
                          (uint64_t)n1->const_ > maxoff + 1u);
        if (!keep_const) n1->const_ = 0u;
    }
    if (!same && n2->var_len != 0u) {
        nm_var *nv = NULL;
        uint32_t nn = 0u;
        lz2_err e = subsume_vars(ws, n1->var, n1->var_len,
                                 n2->var, n2->var_len, &nv, &nn);
        if (e != LZ_OK) return e;
        n1->var = nv;
        n1->var_len = nn;
        n1->var_cap = nn;
    }
    return LZ_OK;
}

/* Node.subsume (p1,n1) by (p2,n2).  `same` is |p1|==|p2|. */
static lz2_err node_subsume(lz2_lvl_ws *ws, const uint32_t *p1, uint32_t l1,
                            nm_entry *n1, const uint32_t *p2, uint32_t l2,
                            const nm_entry *n2)
{
    if (!key_subset(p2, l2, p1, l1)) return LZ_OK;
    return node_subsume_by(ws, n1, (l1 == l2), n2);
}

static lz2_err entry_copy_vars(lz2_lvl_ws *ws, const nm_entry *src, nm_entry *dst)
{
    nm_var *nv = NULL;
    if (src->var_len != 0u) {
        nv = (nm_var *)ws_alloc(ws, sizeof(nm_var) * (size_t)src->var_len);
        if (nv == NULL) return LZ_E_ARENA_FULL;
        memcpy(nv, src->var, sizeof(nm_var) * (size_t)src->var_len);
    }
    dst->var = nv;
    dst->var_len = src->var_len;
    dst->var_cap = src->var_len;
    return LZ_OK;
}

/* `acc.foldl (fun acc p1 n1 => ...)` over a snapshot of the original entries. */
static lz2_err map_subsumption(lz2_lvl_ws *ws, nm_map *m)
{
    nm_entry *snap;
    uint32_t sn, si;
    lz2_err e;
    snap = (nm_entry *)ws_alloc(ws, sizeof(nm_entry) *
                                (size_t)(m->n ? m->n : 1u));
    if (snap == NULL) return LZ_E_ARENA_FULL;
    sn = m->n;
    if (sn != 0u) memcpy(snap, m->e, sizeof(nm_entry) * (size_t)sn);

    for (si = 0u; si < sn; si += 1u) {
        nm_entry cur = snap[si];
        nm_entry *fresh;
        uint32_t j;

        /* minimize against the *current* map */
        for (j = 0u; j < m->n; j += 1u) {
            e = node_subsume(ws, snap[si].key, snap[si].key_len, &cur,
                             m->e[j].key, m->e[j].key_len, &m->e[j]);
            if (e != LZ_OK) return e;
        }
        if (node_empty(&cur)) {
            /* erase key p1 */
            uint32_t lo = 0u, hi = m->n;
            while (lo < hi) {
                uint32_t mid = lo + (hi - lo) / 2u;
                int c = key_cmp(m->e[mid].key, m->e[mid].key_len,
                                snap[si].key, snap[si].key_len);
                if (c == 0) {
                    uint32_t k;
                    for (k = mid; k + 1u < m->n; k += 1u) {
                        m->e[k] = m->e[k + 1u];
                    }
                    m->n -= 1u;
                    break;
                }
                if (c < 0) lo = mid + 1u; else hi = mid;
            }
        } else {
            e = map_at(ws, m, snap[si].key, snap[si].key_len, 1, &fresh);
            if (e != LZ_OK) return e;
            fresh->const_ = cur.const_;
            e = entry_copy_vars(ws, &cur, fresh);
            if (e != LZ_OK) return e;
        }
    }
    return LZ_OK;
}

/* ==================================================================== */
/* 5. NormalizeAux with an explicit work stack                          */
/* ==================================================================== */

typedef struct {
    lz2_lvl u, v;       /* pair==0: u is the level; pair==1: imax u v */
    uint32_t k;
    nm_path *path;
    uint8_t pair;
} ntask;

static lz2_err normalize_aux(lz2_lvl_ws *ws, const lz2_arena *a,
                             lz2_lvl l, nm_map *m)
{
    ntask *st = NULL;
    uint32_t sp = 0u, cap = 0u;
    uint64_t steps = 0u;
    uint64_t step_limit;
    lz2_err e;

    if (a == NULL) return LZ_E_INTERNAL;
    step_limit = 16u * ((uint64_t)a->nlevels + 1u) + 4096u;

#define NPUSH(u_, v_, k_, p_, pair_) do {                                    \
        e = grow_buf(ws, (void **)&st, &cap, sp + 1u, sizeof(ntask));         \
        if (e != LZ_OK) return e;                                             \
        st[sp].u = (u_); st[sp].v = (v_); st[sp].k = (k_);                    \
        st[sp].path = (p_); st[sp].pair = (pair_);                            \
        sp += 1u;                                                             \
    } while (0)

    NPUSH(l, 0u, 0u, NULL, 0u);
    while (sp > 0u) {
        ntask t = st[--sp];
        if (++steps > step_limit) return LZ_E_ARENA_FULL;

        if (t.pair != 0u) {
            lz2_lvl u = t.u, v = t.v;
            if (LZ2_LVL_IS_CONCRETE(v)) {
                if (v == 0u) {
                    e = map_add_const(ws, m, (uint32_t *)0, 0u, t.k);
                    if (e != LZ_OK) return e;
                } else {
                    /* imax u n = max u n, and concrete n contributes n to the
                     * accumulated successor offset. */
                    if ((uint64_t)t.k + (uint64_t)v > LZ2_LVL_MAX) {
                        return LZ2_E_LEVEL_OVERFLOW;
                    }
                    NPUSH(v, 0u, t.k, t.path, 0u);
                    NPUSH(u, 0u, t.k, t.path, 0u);
                }
                continue;
            }
            {
                const struct lz2_lnode *vn = &a->levels[LZ2_LVL_HANDLE(v) - 1u];
                switch ((lz2_lv_tag)vn->tag) {
                    case LZ2_LV_ZERO:
                        e = map_add_const(ws, m, (uint32_t *)0, 0u, t.k);
                        if (e != LZ_OK) return e;
                        break;
                    case LZ2_LV_SUCC: {
                        uint64_t kk;
                        if (!LZ2_LVL_IS_CONCRETE(vn->b)) return LZ_E_BAD_REF;
                        kk = (uint64_t)t.k + (uint64_t)vn->b;
                        if (kk > LZ2_LVL_MAX) return LZ2_E_LEVEL_OVERFLOW;
                        NPUSH(vn->a, 0u, (uint32_t)kk, t.path, 0u);
                        NPUSH(u, 0u, t.k, t.path, 0u);
                        break;
                    }
                    case LZ2_LV_MAX:
                        NPUSH(u, vn->b, t.k, t.path, 1u);
                        NPUSH(u, vn->a, t.k, t.path, 1u);
                        break;
                    case LZ2_LV_IMAX:
                        NPUSH(vn->a, vn->b, t.k, t.path, 1u);
                        NPUSH(u, vn->b, t.k, t.path, 1u);
                        break;
                    case LZ2_LV_PARAM: {
                        uint32_t p = (uint32_t)vn->a;
                        int already = 0;
                        if (!path_contains(t.path, p)) {
                            nm_path *np = NULL;
                            e = path_insert(ws, t.path, p, &np, &already);
                            if (e != LZ_OK) return e;
                            e = map_add_const(ws, m, (uint32_t *)0, 0u, t.k);
                            if (e != LZ_OK) return e;
                            e = map_add_node(ws, m, (uint32_t *)&p, 1u, p, t.k);
                            if (e != LZ_OK) return e;
                            NPUSH(u, 0u, t.k, np, 0u);
                        } else {
                            if (t.k != 0u) {
                                e = map_add_var(ws, m, (uint32_t *)&p, 1u,
                                                p, t.k);
                                if (e != LZ_OK) return e;
                            }
                            NPUSH(u, 0u, t.k, t.path, 0u);
                        }
                        break;
                    }
                    case LZ2_LV_TAG_COUNT:
                        return LZ_E_INTERNAL;
                }
            }
            continue;
        }

        /* normal task */
        if (LZ2_LVL_IS_CONCRETE(t.u)) {
            uint64_t kk = (uint64_t)t.k + (uint64_t)t.u;
            if (kk > LZ2_LVL_MAX) return LZ2_E_LEVEL_OVERFLOW;
            e = map_add_const(ws, m, (uint32_t *)0, 0u, (uint32_t)kk);
            if (e != LZ_OK) return e;
            continue;
        }
        {
            const struct lz2_lnode *n = &a->levels[LZ2_LVL_HANDLE(t.u) - 1u];
            switch ((lz2_lv_tag)n->tag) {
                case LZ2_LV_ZERO:
                    e = map_add_const(ws, m, (uint32_t *)0, 0u, t.k);
                    if (e != LZ_OK) return e;
                    break;
                case LZ2_LV_SUCC: {
                    uint64_t kk;
                    if (!LZ2_LVL_IS_CONCRETE(n->b)) return LZ_E_BAD_REF;
                    kk = (uint64_t)t.k + (uint64_t)n->b;
                    if (kk > LZ2_LVL_MAX) return LZ2_E_LEVEL_OVERFLOW;
                    NPUSH(n->a, 0u, (uint32_t)kk, t.path, 0u);
                    break;
                }
                case LZ2_LV_MAX:
                    NPUSH(n->b, 0u, t.k, t.path, 0u);
                    NPUSH(n->a, 0u, t.k, t.path, 0u);
                    break;
                case LZ2_LV_IMAX:
                    NPUSH(n->a, n->b, t.k, t.path, 1u);
                    break;
                case LZ2_LV_PARAM: {
                    uint32_t p = (uint32_t)n->a;
                    int already = 0;
                    if (!path_contains(t.path, p)) {
                        nm_path *np = NULL;
                        e = path_insert(ws, t.path, p, &np, &already);
                        if (e != LZ_OK) return e;
                        e = map_add_const(ws, m, (uint32_t *)0, 0u, t.k);
                        if (e != LZ_OK) return e;
                        e = map_add_node(ws, m, (uint32_t *)&p, 1u, p, t.k);
                        if (e != LZ_OK) return e;
                    } else if (t.k != 0u) {
                        e = map_add_var(ws, m, (uint32_t *)&p, 1u, p, t.k);
                        if (e != LZ_OK) return e;
                    }
                    break;
                }
                case LZ2_LV_TAG_COUNT:
                    return LZ_E_INTERNAL;
            }
        }
    }
#undef NPUSH
    return LZ_OK;
}

/* ==================================================================== */
/* 6. Flat fast path (no imax)                                          */
/* ==================================================================== */

typedef struct { lz2_lvl l; uint32_t k; } ftask;

static lz2_err level_has_imax(const lz2_arena *a, lz2_lvl l, int *has)
{
    lz2_lvl stk[LZ2_MAX_STRUCT_DEPTH * 2u];
    uint32_t sp = 0u;
    *has = 0;
    if (!level_valid(a, l)) return LZ_E_BAD_REF;
    if (LZ2_LVL_IS_CONCRETE(l)) return LZ_OK;
    stk[sp++] = l;
    while (sp > 0u) {
        lz2_lvl cur = stk[--sp];
        const struct lz2_lnode *n;
        if (LZ2_LVL_IS_CONCRETE(cur)) continue;
        if (!level_valid(a, cur)) return LZ_E_BAD_REF;
        n = &a->levels[LZ2_LVL_HANDLE(cur) - 1u];
        switch ((lz2_lv_tag)n->tag) {
            case LZ2_LV_IMAX:
                *has = 1;
                return LZ_OK;
            case LZ2_LV_SUCC:
                if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                break;
            case LZ2_LV_MAX:
                if (sp + 2u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                break;
            case LZ2_LV_PARAM:
            case LZ2_LV_ZERO:
                break;
            case LZ2_LV_TAG_COUNT:
                return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

typedef struct {
    uint32_t const_;
    nm_var *var;
    uint32_t var_len, var_cap;
} flat_form;

static lz2_err flat_normalize(lz2_lvl_ws *ws, const lz2_arena *a,
                              lz2_lvl l, flat_form *out)
{
    ftask *st = NULL;
    uint32_t sp = 0u, cap = 0u;
    uint64_t steps = 0u;
    uint64_t step_limit = 16u * ((uint64_t)a->nlevels + 1u) + 4096u;
    uint32_t c = 0u;
    nm_var *vr = NULL;
    uint32_t vn = 0u, vc = 0u;
    lz2_err e;

    if (out == NULL) return LZ_E_INTERNAL;
#define FPUSH(l_, k_) do {                                                   \
        e = grow_buf(ws, (void **)&st, &cap, sp + 1u, sizeof(ftask));         \
        if (e != LZ_OK) return e;                                             \
        st[sp].l = (l_); st[sp].k = (k_); sp += 1u;                           \
    } while (0)
    FPUSH(l, 0u);
    while (sp > 0u) {
        ftask t = st[--sp];
        if (++steps > step_limit) return LZ_E_ARENA_FULL;
        if (LZ2_LVL_IS_CONCRETE(t.l)) {
            uint64_t kk = (uint64_t)t.k + (uint64_t)t.l;
            if (kk > LZ2_LVL_MAX) return LZ2_E_LEVEL_OVERFLOW;
            if ((uint32_t)kk > c) c = (uint32_t)kk;
            continue;
        }
        {
            const struct lz2_lnode *n = &a->levels[LZ2_LVL_HANDLE(t.l) - 1u];
            switch ((lz2_lv_tag)n->tag) {
                case LZ2_LV_ZERO:
                    if (t.k > c) c = t.k;
                    break;
                case LZ2_LV_SUCC: {
                    uint64_t kk;
                    if (!LZ2_LVL_IS_CONCRETE(n->b)) return LZ_E_BAD_REF;
                    kk = (uint64_t)t.k + (uint64_t)n->b;
                    if (kk > LZ2_LVL_MAX) return LZ2_E_LEVEL_OVERFLOW;
                    FPUSH(n->a, (uint32_t)kk);
                    break;
                }
                case LZ2_LV_MAX:
                    FPUSH(n->b, t.k);
                    FPUSH(n->a, t.k);
                    break;
                case LZ2_LV_PARAM: {
                    uint32_t p = (uint32_t)n->a;
                    if (t.k > c) c = t.k;
                    e = var_add_to(ws, &vr, &vn, &vc, p, t.k);
                    if (e != LZ_OK) return e;
                    break;
                }
                case LZ2_LV_IMAX:
                    return LZ_E_STUCK;   /* caller checked first */
                case LZ2_LV_TAG_COUNT:
                    return LZ_E_INTERNAL;
            }
        }
    }
#undef FPUSH
    out->const_ = c;
    out->var = vr;
    out->var_len = vn;
    out->var_cap = vc;
    return LZ_OK;
}

static lz2_err map_from_flat(lz2_lvl_ws *ws, const flat_form *f, nm_map *m)
{
    lz2_err e;
    uint32_t i;
    if (f->const_ != 0u) {
        e = map_add_const(ws, m, (uint32_t *)0, 0u, f->const_);
        if (e != LZ_OK) return e;
    }
    for (i = 0u; i < f->var_len; i += 1u) {
        uint32_t p = f->var[i].param;
        e = map_add_node(ws, m, &p, 1u, p, f->var[i].offset);
        if (e != LZ_OK) return e;
    }
    return LZ_OK;
}

static int flat_equal(const flat_form *a, const flat_form *b)
{
    uint32_t i;
    if (a->const_ != b->const_) return 0;
    if (a->var_len != b->var_len) return 0;
    for (i = 0u; i < a->var_len; i += 1u) {
        if (a->var[i].param != b->var[i].param) return 0;
        if (a->var[i].offset != b->var[i].offset) return 0;
    }
    return 1;
}

static lz2_err reify_flat(lz2_arena *a, const flat_form *f, lz2_lvl *out)
{
    lz2_lvl r = 0u;
    uint32_t i;
    int have = 0;
    lz2_err e;
    for (i = f->var_len; i > 0u; i -= 1u) {
        lz2_lvl p = 0u, child = 0u;
        e = lz2_level_param(a, f->var[i - 1u].param, &p);
        if (e != LZ_OK) return e;
        e = succ_n(a, p, f->var[i - 1u].offset, &child);
        if (e != LZ_OK) return e;
        if (!have) { r = child; have = 1; }
        else {
            e = lz2_level_max_ex(a, child, r, &r);
            if (e != LZ_OK) return e;
        }
    }
    if (!have) { *out = (lz2_lvl)f->const_; return LZ_OK; }
    if (f->const_ == 0u) { *out = r; return LZ_OK; }
    for (i = 0u; i < f->var_len; i += 1u) {
        if (f->var[i].offset == f->const_) { *out = r; return LZ_OK; }
    }
    return lz2_level_max_ex(a, (lz2_lvl)f->const_, r, out);
}

/* ==================================================================== */
/* 7. le / equiv on canonical maps                                      */
/* ==================================================================== */

static int map_equal(const nm_map *u, const nm_map *v)
{
    uint32_t i, j;
    if (u->n != v->n) return 0;
    for (i = 0u; i < u->n; i += 1u) {
        if (u->e[i].const_ != v->e[i].const_) return 0;
        if (u->e[i].key_len != v->e[i].key_len) return 0;
        if (u->e[i].var_len != v->e[i].var_len) return 0;
        if (key_cmp(u->e[i].key, u->e[i].key_len,
                    v->e[i].key, v->e[i].key_len) != 0) return 0;
        for (j = 0u; j < u->e[i].var_len; j += 1u) {
            if (u->e[i].var[j].param != v->e[i].var[j].param ||
                u->e[i].var[j].offset != v->e[i].var[j].offset) return 0;
        }
    }
    return 1;
}

/* map_le(u,v): every sublevel of u is dominated by some entry of v. */
static lz2_err map_le(lz2_lvl_ws *ws, const nm_map *u, const nm_map *v,
                      int *out)
{
    uint32_t i, j;
    for (i = 0u; i < u->n; i += 1u) {
        nm_entry cur;
        lz2_err e;
        cur = u->e[i];
        e = entry_copy_vars(ws, &cur, &cur);
        if (e != LZ_OK) return e;
        for (j = 0u; j < v->n; j += 1u) {
            if (!key_subset(v->e[j].key, v->e[j].key_len,
                            u->e[i].key, u->e[i].key_len)) continue;
            e = node_subsume_by(ws, &cur, 0, &v->e[j]);
            if (e != LZ_OK) return e;
            if (node_empty(&cur)) break;
        }
        if (!node_empty(&cur)) { *out = 0; return LZ_OK; }
    }
    *out = 1;
    return LZ_OK;
}

/* addable(s, a, acc): some entry has V(param=a, ...) with key\{a} subset acc. */
static int norm_addable(const nm_map *s, uint32_t a,
                        const uint32_t *acc, uint32_t acc_len)
{
    uint32_t i, j;
    for (i = 0u; i < s->n; i += 1u) {
        for (j = 0u; j < s->e[i].var_len; j += 1u) {
            if (s->e[i].var[j].param == a &&
                key_subset_without(s->e[i].key, s->e[i].key_len, a,
                                   acc, acc_len)) {
                return 1;
            }
        }
    }
    return 0;
}

static lz2_err norm_feasible(lz2_lvl_ws *ws, const nm_map *s,
                             const uint32_t *acc0, uint32_t acc0_len,
                             const uint32_t *rem0, uint32_t rem0_len,
                             int *out)
{
    uint32_t *acc = NULL, *rem = NULL;
    uint32_t na = acc0_len, nr = rem0_len;
    uint32_t i, k;
    if (rem0_len == 0u) { *out = 1; return LZ_OK; }
    acc = (uint32_t *)ws_alloc(ws, sizeof(uint32_t) * (size_t)(na + nr + 1u));
    rem = (uint32_t *)ws_alloc(ws, sizeof(uint32_t) * (size_t)(nr + 1u));
    if (acc == NULL || rem == NULL) return LZ_E_ARENA_FULL;
    if (na != 0u) memcpy(acc, acc0, sizeof(uint32_t) * (size_t)na);
    memcpy(rem, rem0, sizeof(uint32_t) * (size_t)nr);
    while (nr > 0u) {
        int found = 0;
        for (i = 0u; i < nr; i += 1u) {
            if (norm_addable(s, rem[i], acc, na)) {
                acc[na++] = rem[i];
                for (k = i; k + 1u < nr; k += 1u) rem[k] = rem[k + 1u];
                nr -= 1u;
                found = 1;
                break;
            }
        }
        if (!found) { *out = 0; return LZ_OK; }
    }
    *out = 1;
    return LZ_OK;
}

/* lexChain: innermost-first admissibly ordered condition set. */
static lz2_err norm_lex_chain(lz2_lvl_ws *ws, const nm_map *s,
                              const uint32_t *key, uint32_t klen,
                              uint32_t **out_chain, uint32_t *out_len)
{
    uint32_t *p = NULL, *chain = NULL, *acc = NULL, *rem = NULL;
    uint32_t plen = klen, clen = 0u;
    lz2_err e;
    p = (uint32_t *)ws_alloc(ws, sizeof(uint32_t) * (size_t)(klen + 1u));
    chain = (uint32_t *)ws_alloc(ws, sizeof(uint32_t) * (size_t)(klen + 1u));
    acc = (uint32_t *)ws_alloc(ws, sizeof(uint32_t) * (size_t)(klen + 1u));
    rem = (uint32_t *)ws_alloc(ws, sizeof(uint32_t) * (size_t)(klen + 1u));
    if (p == NULL || chain == NULL || acc == NULL || rem == NULL) {
        return LZ_E_ARENA_FULL;
    }
    if (klen != 0u) memcpy(p, key, sizeof(uint32_t) * (size_t)klen);
    while (plen > 0u) {
        uint32_t i, t;
        int found = 0;
        for (i = 0u; i < plen; i += 1u) {
            uint32_t a = p[i];
            uint32_t m = 0u, q;
            for (q = 0u; q < plen; q += 1u) if (q != i) rem[m++] = p[q];
            if (!norm_addable(s, a, rem, m)) continue;
            {
                int feas = 0;
                e = norm_feasible(ws, s, acc, 0u, rem, m, &feas);
                if (e != LZ_OK) return e;
                if (!feas) continue;
            }
            chain[clen++] = a;
            for (t = i; t + 1u < plen; t += 1u) p[t] = p[t + 1u];
            plen -= 1u;
            found = 1;
            break;
        }
        if (!found) {
            for (i = 0u; i < plen; i += 1u) chain[clen++] = p[i];
            break;
        }
    }
    *out_chain = chain;
    *out_len = clen;
    return LZ_OK;
}

/* ==================================================================== */
/* 8. toTree / reify                                                    */
/* ==================================================================== */

static lz2_err tree_child_ws(lz2_lvl_ws *ws, nm_tree *t, uint32_t param,
                             nm_tree **out)
{
    uint32_t i, pos = 0u;
    lz2_err e;
    for (i = 0u; i < t->nchild; i += 1u) {
        if (t->child[i].param == param) { *out = t->child[i].t; return LZ_OK; }
        if (t->child[i].param < param) pos += 1u;
    }
    {
        nm_child *nc;
        uint32_t ncap;
        if (t->nchild >= t->child_cap) {
            ncap = (t->child_cap == 0u) ? 4u : t->child_cap * 2u;
            nc = (nm_child *)ws_alloc(ws, sizeof(nm_child) * (size_t)ncap);
            if (nc == NULL) return LZ_E_ARENA_FULL;
            if (t->child != NULL) {
                memcpy(nc, t->child, sizeof(nm_child) * (size_t)t->nchild);
            }
            t->child = nc;
            t->child_cap = ncap;
        }
        for (i = t->nchild; i > pos; i -= 1u) t->child[i] = t->child[i - 1u];
        t->child[pos].param = param;
        t->child[pos].t = NULL;
        t->nchild += 1u;
    }
    {
        nm_tree *nt = (nm_tree *)ws_alloc(ws, sizeof(nm_tree));
        if (nt == NULL) return LZ_E_ARENA_FULL;
        memset(nt, 0, sizeof(*nt));
        t->child[pos].t = nt;
        *out = nt;
    }
    e = LZ_OK;
    return e;
}

static lz2_err tree_modify(lz2_lvl_ws *ws, nm_tree *root,
                           const uint32_t *chain, uint32_t clen,
                           uint32_t cst, const nm_var *var, uint32_t vn,
                           uint32_t drop_param)
{
    nm_tree *t = root;
    uint32_t i;
    lz2_err e;
    for (i = 0u; i < clen; i += 1u) {
        nm_tree *nx = NULL;
        e = tree_child_ws(ws, t, chain[i], &nx);
        if (e != LZ_OK) return e;
        t = nx;
    }
    t->const_ = cst;
    if (vn != 0u) {
        nm_var *nv = (nm_var *)ws_alloc(ws, sizeof(nm_var) * (size_t)vn);
        uint32_t n = 0u, j;
        if (nv == NULL) return LZ_E_ARENA_FULL;
        for (j = 0u; j < vn; j += 1u) {
            /* The edge into this tree node contributes V(chain[0],0), so the
             * explicit zero-offset variable is redundant. */
            if (clen != 0u && var[j].param == drop_param &&
                var[j].offset == 0u) continue;
            nv[n++] = var[j];
        }
        t->var = nv;
        t->var_len = n;
    } else {
        t->var = NULL;
        t->var_len = 0u;
    }
    return LZ_OK;
}

static lz2_err to_tree(lz2_lvl_ws *ws, const nm_map *m, nm_tree **out)
{
    nm_tree *root = (nm_tree *)ws_alloc(ws, sizeof(nm_tree));
    uint32_t i;
    lz2_err e;
    if (root == NULL) return LZ_E_ARENA_FULL;
    memset(root, 0, sizeof(*root));
    for (i = 0u; i < m->n; i += 1u) {
        uint32_t *chain = NULL, clen = 0u;
        e = norm_lex_chain(ws, m, m->e[i].key, m->e[i].key_len,
                           &chain, &clen);
        if (e != LZ_OK) return e;
        e = tree_modify(ws, root, chain, clen, m->e[i].const_,
                        m->e[i].var, m->e[i].var_len,
                        clen != 0u ? chain[0] : 0u);
        if (e != LZ_OK) return e;
    }
    *out = root;
    return LZ_OK;
}

static lz2_err tree_plain_offset(const nm_tree *t, uint32_t param,
                                 int *has, uint32_t *off)
{
    *has = 0;
    if (t->nchild != 0u || t->const_ != 0u) return LZ_OK;
    if (t->var_len == 0u) { *has = 1; *off = 0u; return LZ_OK; }
    if (t->var_len == 1u && t->var[0].param == param) {
        *has = 1; *off = t->var[0].offset;
    }
    return LZ_OK;
}

static lz2_err tree_reify(lz2_arena *a, const nm_tree *t,
                          uint32_t depth, lz2_lvl *out)
{
    lz2_lvl r = 0u;
    int have = 0;
    uint32_t i;
    lz2_err e;

    if (depth > LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    /* Children are sorted by parameter; fold from the end to obtain the same
     * right-nested max as the reference foldr. */
    for (i = t->nchild; i > 0u; i -= 1u) {
        const nm_child *ch = &t->child[i - 1u];
        lz2_lvl p = 0u, term = 0u, sub = 0u;
        int has = 0;
        uint32_t off = 0u;
        e = lz2_level_param(a, ch->param, &p);
        if (e != LZ_OK) return e;
        e = tree_plain_offset(ch->t, ch->param, &has, &off);
        if (e != LZ_OK) return e;
        if (has && off <= t->const_) {
            e = succ_n(a, p, off, &term);
            if (e != LZ_OK) return e;
        } else {
            e = tree_reify(a, ch->t, depth + 1u, &sub);
            if (e != LZ_OK) return e;
            e = lz2_level_imax_ex(a, sub, p, &term);
            if (e != LZ_OK) return e;
        }
        if (!have) { r = term; have = 1; }
        else {
            e = lz2_level_max_ex(a, term, r, &r);
            if (e != LZ_OK) return e;
        }
    }
    for (i = t->var_len; i > 0u; i -= 1u) {
        lz2_lvl p = 0u, term = 0u;
        e = lz2_level_param(a, t->var[i - 1u].param, &p);
        if (e != LZ_OK) return e;
        e = succ_n(a, p, t->var[i - 1u].offset, &term);
        if (e != LZ_OK) return e;
        if (!have) { r = term; have = 1; }
        else {
            e = lz2_level_max_ex(a, term, r, &r);
            if (e != LZ_OK) return e;
        }
    }
    if (!have) { *out = (lz2_lvl)t->const_; return LZ_OK; }
    if (t->const_ == 0u) { *out = r; return LZ_OK; }
    for (i = 0u; i < t->nchild; i += 1u) {
        int has = 0;
        uint32_t off = 0u;
        (void)tree_plain_offset(t->child[i].t, t->child[i].param, &has, &off);
        if (has && off == t->const_) { *out = r; return LZ_OK; }
    }
    return lz2_level_max_ex(a, (lz2_lvl)t->const_, r, out);
}

/* ==================================================================== */
/* 9. Building a map from any level                                     */
/* ==================================================================== */

static lz2_err normalize_to_map(lz2_lvl_ws *ws, const lz2_arena *a,
                                lz2_lvl l, nm_map *m, int *was_flat,
                                flat_form *ff)
{
    int has_imax = 0;
    lz2_err e = level_has_imax(a, l, &has_imax);
    if (e != LZ_OK) return e;
    if (!has_imax) {
        flat_form f;
        memset(&f, 0, sizeof f);
        e = flat_normalize(ws, a, l, &f);
        if (e != LZ_OK) return e;
        e = map_from_flat(ws, &f, m);
        if (e != LZ_OK) return e;
        if (was_flat != NULL) *was_flat = 1;
        if (ff != NULL) *ff = f;
        return LZ_OK;
    }
    e = normalize_aux(ws, a, l, m);
    if (e != LZ_OK) return e;
    e = map_subsumption(ws, m);
    if (e != LZ_OK) return e;
    if (was_flat != NULL) *was_flat = 0;
    return LZ_OK;
}

/* ==================================================================== */
/* 10. Public _ex API                                                   */
/* ==================================================================== */

static void verdict_from_level_error(lz2_err e, lz2_verdict *out)
{
    if (e == LZ2_E_LEVEL_OVERFLOW) {
        *out = lz2_v_inc(LZ2_CUT_LEVEL, LZ2_TERM_NONE);
    } else {
        *out = lz2_v_inc(LZ2_CUT_RESOURCE, LZ2_TERM_NONE);
    }
}

lz2_err lz2_level_normalize_ex(lz2_arena *a, lz2_lvl_ws *ws,
                               lz2_lscope sc, lz2_lvl l, lz2_lvl *out)
{
    lz2_err e;
    size_t saved;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    e = level_scope_ok(a, sc, l);
    if (e != LZ_OK) return e;
    if (LZ2_LVL_IS_CONCRETE(l)) { *out = l; return LZ_OK; }
    if (ws == NULL || ws->mem == NULL) return LZ_E_ARENA_FULL;
    saved = ws->used;
    {
        nm_map m;
        nm_tree *tree = NULL;
        int flat = 0;
        flat_form ff;
        memset(&m, 0, sizeof m);
        memset(&ff, 0, sizeof ff);
        e = level_has_imax(a, l, &flat);
        if (e != LZ_OK) { ws->used = saved; return e; }
        if (!flat) {
            ff.const_ = 0u; ff.var = NULL; ff.var_len = 0u;
            e = flat_normalize(ws, a, l, &ff);
            if (e != LZ_OK) { ws->used = saved; return e; }
            e = reify_flat(a, &ff, out);
        } else {
            memset(&m, 0, sizeof m);
            e = normalize_aux(ws, a, l, &m);
            if (e == LZ_OK) e = map_subsumption(ws, &m);
            if (e == LZ_OK) e = to_tree(ws, &m, &tree);
            if (e == LZ_OK) e = tree_reify(a, tree, 0u, out);
        }
        ws->used = saved;
        return e;
    }
}

static lz2_err equiv_body(const lz2_arena *a, lz2_lvl_ws *ws,
                          lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                          lz2_verdict *out)
{
    lz2_err e;
    size_t saved;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    e = level_scope_ok(a, sc, u);
    if (e != LZ_OK) return e;
    e = level_scope_ok(a, sc, v);
    if (e != LZ_OK) return e;
    if (LZ2_LVL_IS_CONCRETE(u) && LZ2_LVL_IS_CONCRETE(v)) {
        *out = (u == v) ? lz2_v_yes() : lz2_v_no();
        return LZ_OK;
    }
    if (ws == NULL || ws->mem == NULL) {
        *out = lz2_v_inc(LZ2_CUT_RESOURCE, LZ2_TERM_NONE);
        return LZ_OK;
    }
    saved = ws->used;
    {
        int fu = 0, fv = 0;
        flat_form f1, f2;
        nm_map m1, m2;
        memset(&m1, 0, sizeof m1);
        memset(&m2, 0, sizeof m2);
        e = level_has_imax(a, u, &fu);
        if (e != LZ_OK) { ws->used = saved; return e; }
        e = level_has_imax(a, v, &fv);
        if (e != LZ_OK) { ws->used = saved; return e; }
        if (!fu && !fv) {
            memset(&f1, 0, sizeof f1);
            memset(&f2, 0, sizeof f2);
            e = flat_normalize(ws, a, u, &f1);
            if (e == LZ_OK) e = flat_normalize(ws, a, v, &f2);
            if (e == LZ_OK) {
                *out = flat_equal(&f1, &f2) ? lz2_v_yes() : lz2_v_no();
            } else if (e == LZ_E_ARENA_FULL || e == LZ_E_DEPTH_EXCEEDED ||
                       e == LZ2_E_LEVEL_OVERFLOW) {
                verdict_from_level_error(e, out);
                e = LZ_OK;
            }
            ws->used = saved;
            return e;
        }
        e = normalize_to_map(ws, a, u, &m1, NULL, NULL);
        if (e == LZ_OK) e = normalize_to_map(ws, a, v, &m2, NULL, NULL);
        if (e == LZ_OK) {
            *out = map_equal(&m1, &m2) ? lz2_v_yes() : lz2_v_no();
        } else if (e == LZ_E_ARENA_FULL || e == LZ_E_DEPTH_EXCEEDED ||
                   e == LZ2_E_LEVEL_OVERFLOW) {
            verdict_from_level_error(e, out);
            e = LZ_OK;
        }
        ws->used = saved;
        return e;
    }
}

lz2_err lz2_level_equiv_ex(const lz2_arena *a, lz2_lvl_ws *ws,
                           lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                           lz2_verdict *out)
{
    return equiv_body(a, ws, sc, u, v, out);
}

lz2_err lz2_level_leq_ex(const lz2_arena *a, lz2_lvl_ws *ws,
                         lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                         lz2_verdict *out)
{
    lz2_err e;
    size_t saved;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    e = level_scope_ok(a, sc, u);
    if (e != LZ_OK) return e;
    e = level_scope_ok(a, sc, v);
    if (e != LZ_OK) return e;
    if (LZ2_LVL_IS_CONCRETE(u) && LZ2_LVL_IS_CONCRETE(v)) {
        *out = (u <= v) ? lz2_v_yes() : lz2_v_no();
        return LZ_OK;
    }
    if (ws == NULL || ws->mem == NULL) {
        *out = lz2_v_inc(LZ2_CUT_RESOURCE, LZ2_TERM_NONE);
        return LZ_OK;
    }
    saved = ws->used;
    {
        nm_map m1, m2;
        int le = 0;
        memset(&m1, 0, sizeof m1);
        memset(&m2, 0, sizeof m2);
        e = normalize_to_map(ws, a, u, &m1, NULL, NULL);
        if (e == LZ_OK) e = normalize_to_map(ws, a, v, &m2, NULL, NULL);
        if (e == LZ_OK) e = map_le(ws, &m1, &m2, &le);
        if (e == LZ_OK) {
            *out = le ? lz2_v_yes() : lz2_v_no();
        } else if (e == LZ_E_ARENA_FULL || e == LZ_E_DEPTH_EXCEEDED ||
                   e == LZ2_E_LEVEL_OVERFLOW) {
            verdict_from_level_error(e, out);
            e = LZ_OK;
        }
        ws->used = saved;
        return e;
    }
}

/* ==================================================================== */
/* 11. Variable-layer Pi level (P1: accumulate with max_ex)              */
/* ==================================================================== */

lz2_err lz2_level_of_pi_of_var_layer(lz2_arena *a, const lz2_theta *th,
                                     uint32_t layer, uint32_t *scratch,
                                     uint32_t n_scratch, lz2_lvl *out)
{
    uint32_t sp;
    lz2_lvl acc = 0u;
    int got = 0;

    if (a == NULL || th == NULL || out == NULL) return LZ_E_INTERNAL;

    sp = lz2_theta_depth(th);
    if (layer >= sp) return LZ_E_BAD_DEBRUIJN;
    if (scratch == NULL || n_scratch < sp + sp) return LZ_E_ARENA_FULL;

    {
        uint32_t *queue = scratch;
        uint32_t *seen = scratch + sp;
        uint32_t head;
        uint32_t tail = 1u;
        uint32_t i;

        for (i = 0u; i < sp; i += 1u) seen[i] = 0u;
        queue[0] = layer;
        seen[layer] = 1u;

        for (head = 0u; head < tail; head += 1u) {
            uint32_t cur = queue[head];
            lz2_term ty = LZ2_TERM_NONE;
            lz2_lvl lv = 0u;
            lz2_err e;

            e = lz2_theta_lookup_ex(a, th, cur, &ty);
            if (e != LZ_OK) return e;

            if (lz2_is_var(a, ty)) {
                uint32_t j = 0u;
                if (lz2_try_bvar_idx(a, ty, &j) != LZ_OK) {
                    return LZ_E_INTERNAL;
                }
                if (j >= sp) return LZ_E_STUCK;
                if (seen[j] != 0u) return LZ_E_BAD_DEBRUIJN;
                if (tail >= sp) return LZ_E_STUCK;
                seen[j] = 1u;
                queue[tail] = j;
                tail += 1u;
                continue;
            }

            if (lz2_try_sort_level(a, ty, &lv) != LZ_OK) {
                return LZ_E_STUCK;
            }
            if (got == 0) {
                acc = lv;
            } else {
                lz2_lvl m = 0u;
                e = lz2_level_max_ex(a, acc, lv, &m);
                if (e != LZ_OK) return e;
                acc = m;
            }
            got = 1;
        }
    }

    if (got == 0) return LZ_E_STUCK;
    *out = acc;
    return LZ_OK;
}

/* ==================================================================== */
/* 12. P4: parameter occurrence and substitution over level nodes       */
/* ==================================================================== */

lz2_err lz2_level_has_param(const lz2_arena *a, lz2_lvl l, int *has)
{
    lz2_lvl stk[LZ2_MAX_STRUCT_DEPTH * 2u];
    uint32_t sp = 0u;

    if (has == NULL) return LZ_E_INTERNAL;
    *has = 0;
    if (!level_valid(a, l)) return LZ_E_BAD_REF;
    if (LZ2_LVL_IS_CONCRETE(l)) return LZ_OK;
    stk[sp++] = l;
    while (sp > 0u) {
        lz2_lvl cur = stk[--sp];
        const struct lz2_lnode *n;
        if (LZ2_LVL_IS_CONCRETE(cur)) continue;
        if (!level_valid(a, cur)) return LZ_E_BAD_REF;
        n = &a->levels[LZ2_LVL_HANDLE(cur) - 1u];
        switch ((lz2_lv_tag)n->tag) {
            case LZ2_LV_PARAM:
                *has = 1;
                return LZ_OK;
            case LZ2_LV_SUCC:
                if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                break;
            case LZ2_LV_MAX:
            case LZ2_LV_IMAX:
                if (sp + 2u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                break;
            case LZ2_LV_ZERO:
                break;
            case LZ2_LV_TAG_COUNT:
                return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

static lz2_err level_subst_rec(lz2_arena *a, lz2_lvl l,
                               const lz2_lvl *args, uint32_t nargs,
                               uint32_t depth, lz2_lvl *out)
{
    const struct lz2_lnode *n;

    if (depth > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;
    if (!level_valid(a, l)) return LZ_E_BAD_REF;
    if (LZ2_LVL_IS_CONCRETE(l)) { *out = l; return LZ_OK; }
    n = &a->levels[LZ2_LVL_HANDLE(l) - 1u];
    switch ((lz2_lv_tag)n->tag) {
        case LZ2_LV_ZERO:
            *out = l;
            return LZ_OK;
        case LZ2_LV_PARAM: {
            uint32_t idx;
            if (n->a > (lz2_lvl)0xFFFFFFFFu) return LZ_E_BAD_REF;
            idx = (uint32_t)n->a;
            if (idx >= nargs || args == NULL) return LZ_E_BAD_REF;
            if (!level_valid(a, args[idx])) return LZ_E_BAD_REF;
            *out = args[idx];
            return LZ_OK;
        }
        case LZ2_LV_SUCC: {
            lz2_lvl nb = 0u;
            lz2_err e;
            if (!LZ2_LVL_IS_CONCRETE(n->b)) return LZ_E_BAD_REF;
            e = level_subst_rec(a, n->a, args, nargs, depth + 1u, &nb);
            if (e != LZ_OK) return e;
            if (nb == n->a) { *out = l; return LZ_OK; }
            if (n->b > (lz2_lvl)0xFFFFFFFFu) return LZ2_E_LEVEL_OVERFLOW;
            return succ_n(a, nb, (uint32_t)n->b, out);
        }
        case LZ2_LV_MAX:
        case LZ2_LV_IMAX: {
            lz2_lvl na = 0u, nb = 0u;
            lz2_err e;
            e = level_subst_rec(a, n->a, args, nargs, depth + 1u, &na);
            if (e != LZ_OK) return e;
            e = level_subst_rec(a, n->b, args, nargs, depth + 1u, &nb);
            if (e != LZ_OK) return e;
            if (na == n->a && nb == n->b) { *out = l; return LZ_OK; }
            if (n->tag == (uint8_t)LZ2_LV_MAX) {
                return lz2_level_max_ex(a, na, nb, out);
            }
            return lz2_level_imax_ex(a, na, nb, out);
        }
        case LZ2_LV_TAG_COUNT:
            return LZ_E_INTERNAL;
    }
    return LZ_E_INTERNAL;
}

lz2_err lz2_level_subst_params(lz2_arena *a, lz2_lvl l,
                               const lz2_lvl *args, uint32_t nargs,
                               lz2_lvl *out)
{
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (nargs != 0u && args == NULL) return LZ_E_INTERNAL;
    return level_subst_rec(a, l, args, nargs, 0u, out);
}

lz2_err lz2_level_scope_check(const lz2_arena *a, lz2_lscope sc, lz2_lvl l)
{
    if (a == NULL) return LZ_E_INTERNAL;
    return level_scope_ok(a, sc, l);
}
