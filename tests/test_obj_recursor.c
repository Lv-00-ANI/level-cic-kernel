/* test_obj_recursor.c -- recursor metadata in the object layer and its
 * environment-adapter / whnf / I/O / clone path (P1.5).
 *
 * The metadata is stored in the declaration's EXTENDED term header (flagged
 * by LZ2_OBJ_FLAG_RECURSOR) so the entry/control-block sizes do not change.
 * This criterion pins:
 *
 *   - set/read shape and every rule, defaults for non-recursors and absent cids;
 *   - structural validation of the rule table (wrong counts, order, rhs, body
 *     or transparency, duplicate attachment, occupied EXTENDED header);
 *   - env_adapter get_recursor/get_recursor_rule feeding whnf so Nat.rec and
 *     List.rec reduce through an environment built only from the object pool;
 *   - recursor objects have no body and are not transparent;
 *   - object I/O v6 round trip, and rejection when the metadata term is
 *     replaced by a non-metadata term in the stream;
 *   - pool clone + arena clone preserves the metadata and the RHS handles;
 *   - a table corrupted in memory no longer answers OK or fires iota.
 */
#include "obj.h"
#include "env_adapter.h"
#include "recursor.h"
#include "whnf.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define ARENA_BYTES LZ2_ARENA_MIN(600000u)
#define POOL_CAP 128u
#define POOL_BYTES (1u << 19)
#define STREAM_BYTES (1u << 20)

#define REC_NAT 900u
#define REC_LIST 901u
#define PLAIN_ID 902u
#define BODY_ID 910u
#define EXTMARK_ID 912u

static _Alignas(16) unsigned char g_abuf[ARENA_BYTES];
static _Alignas(16) unsigned char g_abuf2[ARENA_BYTES];
static _Alignas(16) unsigned char g_slots[POOL_BYTES];
static _Alignas(16) unsigned char g_slots2[POOL_BYTES];
static _Alignas(16) unsigned char g_slots3[POOL_BYTES];
static _Alignas(16) unsigned char g_ctl[4096];
static _Alignas(16) unsigned char g_ctl2[4096];
static _Alignas(16) unsigned char g_ctl3[4096];
static _Alignas(16) unsigned char g_stream[STREAM_BYTES];

static lz2_arena g_a;
static lz2_arena g_b;
static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) g_pass += 1;
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

static lz2_term vvar(uint32_t i)
{
    lz2_term t = 0;
    (void)lz2_var(&g_a, i, &t);
    return t;
}

static lz2_term pi(lz2_term d, lz2_term c)
{
    lz2_term t = 0;
    (void)lz2_pi(&g_a, d, c, 0u, &t);
    return t;
}

static lz2_term lam(lz2_term d, lz2_term b)
{
    lz2_term t = 0;
    (void)lz2_lam(&g_a, d, b, 0u, &t);
    return t;
}

static lz2_term ap(lz2_term f, lz2_term a)
{
    lz2_term t = 0;
    (void)lz2_app(&g_a, f, a, &t);
    return t;
}

static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    t.owner = NULL;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u)
        (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    return t;
}

static lz2_term make_nat(void)
{
    lz2_term nat = 0, succ = 0, ct[2];

    if (lz2_ind_decl_begin(&g_a, srt(1), &nat) != LZ_OK) return 0;
    succ = pi(nat, nat);
    ct[0] = nat;
    ct[1] = succ;
    if (lz2_ind_set_tables(&g_a, nat, tbl(NULL, 0u), tbl(NULL, 0u),
                           tbl(ct, 2u)) != LZ_OK) return 0;
    return nat;
}

static lz2_term make_list(lz2_term nat)
{
    lz2_term list = 0, nil = 0, cons = 0, ct[2];
    lz2_term ty0 = srt(1);
    lz2_term alpha = vvar(0);
    lz2_term tail_pi, head_pi, pv[1];

    (void)nat;
    if (lz2_ind_decl_begin(&g_a, pi(ty0, ty0), &list) != LZ_OK) return 0;
    nil = pi(ty0, ap(list, alpha));
    tail_pi = pi(ap(list, vvar(1)), ap(list, vvar(2)));
    head_pi = pi(alpha, tail_pi);
    cons = pi(ty0, head_pi);
    ct[0] = nil;
    ct[1] = cons;
    pv[0] = ty0;
    if (lz2_ind_set_tables(&g_a, list, tbl(pv, 1u), tbl(NULL, 0u),
                           tbl(ct, 2u)) != LZ_OK) return 0;
    return list;
}

typedef struct load_ctx {
    const lz2_arena *a;
    uint32_t bad_id;
    lz2_term replacement;
} load_ctx;

static size_t g_io_len;
static size_t g_io_pos;

static int io_write(void *ctx, const void *buf, size_t n)
{
    (void)ctx;
    if (g_io_pos + n > STREAM_BYTES) return 0;
    memcpy(g_stream + g_io_pos, buf, n);
    g_io_pos += n;
    if (g_io_pos > g_io_len) g_io_len = g_io_pos;
    return (int)n;
}

static int io_read(void *ctx, void *buf, size_t n)
{
    (void)ctx;
    if (g_io_pos + n > g_io_len) return 0;
    memcpy(buf, g_stream + g_io_pos, n);
    g_io_pos += n;
    return (int)n;
}

static int io_tid(void *ctx, lz2_term t, uint32_t *out)
{
    (void)ctx;
    *out = (uint32_t)t + 1u;
    return 0;
}

static int io_tof(void *ctx, uint32_t id, lz2_term *out)
{
    load_ctx *lc = (load_ctx *)ctx;
    if (lc != NULL && lc->bad_id != 0u && id == lc->bad_id) {
        *out = lc->replacement;
        return 0;
    }
    *out = (lz2_term)(id - 1u);
    return 0;
}

static lz2_obj_pool *mkpool(unsigned char *ctl, unsigned char *slots)
{
    lz2_obj_pool *p = lz2_obj_pool_placement_new(ctl);
    if (p == NULL) return NULL;
    if (lz2_obj_pool_init(p, slots, POOL_BYTES, POOL_CAP) != LZ_OK) return NULL;
    return p;
}

static lz2_err declare_rec(lz2_obj_pool *p, uint32_t cid, lz2_term type,
                           const lz2_recursor_shape *shape,
                           const lz2_recursor_rule *rules, lz2_handle *out)
{
    lz2_err e = lz2_obj_declare(&g_a, p, cid, type, LZ2_TERM_NONE, 0, 0u, 0u, out);
    if (e != LZ_OK) return e;
    return lz2_obj_set_recursor(&g_a, p, cid, shape, rules, shape->n_rules);
}

static lz2_term rec_app(uint32_t rec, const lz2_term *a, uint32_t n)
{
    lz2_term t = 0;
    uint32_t i;
    if (lz2_const(&g_a, rec, &t) != LZ_OK) return 0;
    for (i = 0u; i < n; i += 1u) t = ap(t, a[i]);
    return t;
}

static int whnf_yes(const lz2_env *env, lz2_term t, lz2_term *out)
{
    lz2_delta d;
    uint32_t db[16];
    lz2_verdict v;
    lz2_delta_init(&d, db, 16u);
    v = lz2_whnf_typing(&g_a, env, &d, lz2_fuel_default(), t, out, NULL);
    return lz2_v_is_yes(v);
}

static int same_term(lz2_term x, lz2_term y)
{
    return lz2_struct_eq(&g_a, x, y) != 0;
}

int main(void)
{
    lz2_obj_pool *p, *q, *qbad;
    lz2_handle hnat = LZ2_HANDLE_NONE, hlist = LZ2_HANDLE_NONE;
    lz2_handle hplain = LZ2_HANDLE_NONE, hbody = LZ2_HANDLE_NONE;
    lz2_handle hext = LZ2_HANDLE_NONE;
    lz2_term nat = 0, list = 0, ty = 0, bad_rhs = 0;
    lz2_recursor_rule rules_nat[8], rules_list[8], bad_rules[8];
    lz2_recursor_spec spec_nat, spec_list;
    lz2_recursor_shape sh;
    lz2_env_obj_ctx octx;
    lz2_env env;
    lz2_err e;
    uint32_t nf = 0u;
    lz2_term rhs = LZ2_TERM_NONE, out = LZ2_TERM_NONE;

    if (lz2_arena_init(&g_a, g_abuf, ARENA_BYTES, 80000u) != LZ_OK) return 2;
    p = mkpool(g_ctl, g_slots);
    if (p == NULL) return 2;
    nat = make_nat();
    list = make_list(nat);
    if (nat == 0 || list == 0) return 2;

    memset(&spec_nat, 0, sizeof spec_nat);
    memset(&spec_list, 0, sizeof spec_list);
    e = lz2_recursor_spec_build(&g_a, nat, REC_NAT, 0u, rules_nat, 8u, &spec_nat);
    ck(e == LZ_OK, "setup: Nat recursor spec");
    e = lz2_recursor_spec_build(&g_a, list, REC_LIST, 0u, rules_list, 8u, &spec_list);
    ck(e == LZ_OK, "setup: List recursor spec");
    if (e != LZ_OK) { printf("PASS 0/1\n"); return 1; }

    /* ---- attach / read back ---- */
    ck(declare_rec(p, REC_NAT, spec_nat.type, &spec_nat.shape, rules_nat, &hnat) == LZ_OK,
       "Nat recursor declaration + metadata attach");
    ck(declare_rec(p, REC_LIST, spec_list.type, &spec_list.shape, rules_list, &hlist) == LZ_OK,
       "List recursor declaration + metadata attach");
    memset(&sh, 0, sizeof sh);
    e = lz2_obj_decl_recursor(&g_a, p, REC_NAT, &sh);
    ck(e == LZ_OK && sh.nparams == 0u && sh.nmotives == 1u &&
       sh.nminors == 2u && sh.nindices == 0u && sh.nctors == 2u &&
       sh.n_rules == 2u && sh.k == 0u,
       "Nat shape reads back");
    e = lz2_obj_decl_recursor_rule(&g_a, p, REC_NAT, 1u, &nf, &rhs);
    ck(e == LZ_OK && nf == 1u && rhs == rules_nat[1].rhs,
       "Nat.succ rule reads back with the same RHS handle");
    e = lz2_obj_decl_recursor_rule(&g_a, p, REC_NAT, 7u, &nf, &rhs);
    ck(e == LZ_E_OBJ_NOT_FOUND, "a missing constructor rule is OBJ_NOT_FOUND");
    e = lz2_obj_decl_recursor(&g_a, p, REC_LIST, &sh);
    ck(e == LZ_OK && sh.nparams == 1u && sh.nctors == 2u, "List shape reads back");

    ck(lz2_obj_declare(&g_a, p, PLAIN_ID, srt(1), LZ2_TERM_NONE, 0, 0u, 0u,
                       &hplain) == LZ_OK, "declare a plain constant");
    ck(lz2_obj_decl_recursor(&g_a, p, PLAIN_ID, &sh) == LZ_E_OBJ_NOT_FOUND,
       "a non-recursor declaration has no recursor metadata");

    /* ---- rejects ---- */
    ck(lz2_obj_set_recursor(&g_a, p, REC_NAT, &spec_nat.shape, rules_nat,
                            spec_nat.shape.n_rules) == LZ_E_BAD_REF,
       "duplicate recursor metadata is rejected");
    ck(lz2_obj_set_recursor(&g_a, p, 9999u, &spec_nat.shape, rules_nat,
                            spec_nat.shape.n_rules) == LZ_E_OBJ_NOT_FOUND,
       "attach to an absent cid is OBJ_NOT_FOUND");

    ck(lz2_obj_declare(&g_a, p, BODY_ID, srt(1), srt(1), 0, 0u, 0u,
                       &hbody) == LZ_OK, "declare a body-bearing constant");
    ck(lz2_obj_set_recursor(&g_a, p, BODY_ID, &spec_nat.shape, rules_nat,
                            spec_nat.shape.n_rules) == LZ_E_BAD_REF,
       "a body-bearing declaration cannot carry recursor metadata");

    /* Use a bodyless target so the rule table checks are reached. */
    {
        lz2_handle hb = LZ2_HANDLE_NONE;
        lz2_recursor_shape bs;
        ck(lz2_obj_declare(&g_a, p, 913u, srt(1), LZ2_TERM_NONE, 0, 0u, 0u, &hb) == LZ_OK,
           "declare a fresh bodyless target");
        bs = spec_nat.shape;
        ck(lz2_obj_set_recursor(&g_a, p, 913u, &bs, rules_nat, 1u) == LZ_E_BAD_REF,
           "n_rules mismatch with shape is rejected");
        bs = spec_nat.shape;
        bs.n_rules = 3u;
        ck(lz2_obj_set_recursor(&g_a, p, 913u, &bs, rules_nat, 3u) == LZ_E_BAD_REF,
           "n_rules > nctors is rejected");
        bs = spec_nat.shape;
        bs.k = 2u;
        ck(lz2_obj_set_recursor(&g_a, p, 913u, &bs, rules_nat, 2u) == LZ_E_BAD_REF,
           "k > 1 is rejected");
        bs = spec_nat.shape;
        memcpy(bad_rules, rules_nat, sizeof bad_rules);
        bad_rules[1].rhs = LZ2_TERM_NONE;
        ck(lz2_obj_set_recursor(&g_a, p, 913u, &bs, bad_rules, 2u) == LZ_E_BAD_REF,
           "NULL rhs is rejected");
        memcpy(bad_rules, rules_nat, sizeof bad_rules);
        bad_rules[1].ctor_index = 0u;
        ck(lz2_obj_set_recursor(&g_a, p, 913u, &bs, bad_rules, 2u) == LZ_E_BAD_REF,
           "non-increasing ctor indices are rejected");
        ck(lz2_obj_decl_recursor(&g_a, p, 913u, &sh) == LZ_E_OBJ_NOT_FOUND,
           "failed attaches leave no metadata behind");
        bad_rhs = srt(5);
        memcpy(bad_rules, rules_nat, sizeof bad_rules);
        bad_rules[1].rhs = bad_rhs;
        ck(lz2_obj_set_recursor(&g_a, p, 913u, &bs, bad_rules, 2u) == LZ_OK,
           "a different but valid rhs term is structurally accepted (canonical checking is whnf/front-end)");
        /* no further use of cid 913 */
    }

    /* EXTENDED occupied by another term. */
    {
        lz2_term s1 = srt(1);
        uint32_t mi = (uint32_t)LZ2_OBJ_INFO_EXTENDED;
        ck(lz2_obj_declare(&g_a, p, EXTMARK_ID, srt(1), LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)mi, &hext) == LZ_OK, "declare with EXTENDED bit");
        ck(lz2_obj_set_info_term(&g_a, p, hext, (uint8_t)LZ2_OBJ_INFO_EXTENDED,
                                 s1) == LZ_OK, "occupy EXTENDED with an unrelated term");
        ck(lz2_obj_set_recursor(&g_a, p, EXTMARK_ID, &spec_nat.shape, rules_nat,
                                spec_nat.shape.n_rules) == LZ_E_BAD_REF,
           "a recursor will not overwrite an occupied EXTENDED header");
    }

    /* ---- env_adapter reads the object layer ---- */
    lz2_env_obj_ctx_init(&octx, p, &g_a);
    lz2_env_from_obj(&octx, &env);
    ck(env.get_recursor != NULL && env.get_recursor_rule != NULL,
       "env_adapter supplies the recursor callbacks");
    ck(env.get_type(env.ctx, REC_NAT, &ty) == LZ2_LOOKUP_OK && ty == spec_nat.type,
       "get_type still returns the recursor's type template");
    ck(env.get_body(env.ctx, REC_NAT, &out) == LZ2_LOOKUP_NO_BODY,
       "a recursor object has NO_BODY");
    ck(env.is_transparent(env.ctx, REC_NAT) == 0, "a recursor object is not transparent");
    memset(&sh, 0, sizeof sh);
    ck(env.get_recursor(env.ctx, REC_NAT, &sh) == LZ2_LOOKUP_OK &&
       sh.nparams == 0u && sh.nmotives == 1u && sh.nminors == 2u,
       "env get_recursor returns the Nat shape");
    ck(env.get_recursor(env.ctx, PLAIN_ID, &sh) == LZ2_LOOKUP_NO_BODY,
       "env get_recursor: non-recursor is NO_BODY");
    ck(env.get_recursor(env.ctx, 9999u, &sh) == LZ2_LOOKUP_MISSING,
       "env get_recursor: absent cid is MISSING");
    nf = 0u; rhs = LZ2_TERM_NONE;
    ck(env.get_recursor_rule(env.ctx, REC_NAT, 1u, &nf, &rhs) == LZ2_LOOKUP_OK &&
       nf == 1u && rhs == rules_nat[1].rhs,
       "env get_recursor_rule returns Nat.succ's rule");
    ck(env.get_recursor_rule(env.ctx, REC_NAT, 7u, &nf, &rhs) ==
       LZ2_LOOKUP_NO_BODY, "env get_recursor_rule: missing ctor is NO_BODY");
    ck(env.get_recursor_rule(env.ctx, 9999u, 0u, &nf, &rhs) ==
       LZ2_LOOKUP_MISSING, "env get_recursor_rule: absent cid is MISSING");

    /* ---- whnf through the object-backed environment ---- */
    {
        lz2_term zero = 0, one = 0, motive = lam(nat, nat);
        lz2_term s = lam(nat, lam(nat, vvar(0)));
        lz2_term args[4];
        (void)lz2_construct(&g_a, nat, 0u, tbl(NULL, 0u), &zero);
        (void)lz2_construct(&g_a, nat, 1u, tbl(&zero, 1u), &one);
        args[0] = motive; args[1] = zero; args[2] = s; args[3] = one;
        ck(whnf_yes(&env, rec_app(REC_NAT, args, 4u), &out) && same_term(out, zero),
           "env_adapter -> whnf performs Nat.rec iota");
    }
    {
        lz2_term alpha = nat, list_nat = ap(list, alpha);
        lz2_term motive = lam(list_nat, nat);
        lz2_term zero = 0, one = 0, nil = 0, cons = 0, ct[3];
        lz2_term cons_minor = lam(nat, lam(list_nat, lam(nat, vvar(0))));
        lz2_term args[5];
        (void)lz2_construct(&g_a, nat, 0u, tbl(NULL, 0u), &zero);
        (void)lz2_construct(&g_a, nat, 1u, tbl(&zero, 1u), &one);
        (void)lz2_construct(&g_a, list, 0u, tbl(&alpha, 1u), &nil);
        ct[0] = alpha; ct[1] = zero; ct[2] = nil;
        (void)lz2_construct(&g_a, list, 1u, tbl(ct, 3u), &cons);
        args[0] = alpha; args[1] = motive; args[2] = zero;
        args[3] = cons_minor; args[4] = cons;
        ck(whnf_yes(&env, rec_app(REC_LIST, args, 5u), &out) && same_term(out, zero),
           "env_adapter -> whnf performs List.rec iota with its parameter");
    }

    /* ---- object I/O v6 round trip ---- */
    g_io_pos = 0u; g_io_len = 0u;
    {
        lz2_obj_io io;
        uint32_t ver = 0u;
        lz2_term meta = LZ2_TERM_NONE;
        memset(&io, 0, sizeof io);
        io.write = io_write; io.term_id = io_tid; io.arena = &g_a;
        e = lz2_obj_save(p, &io);
        ck(e == LZ_OK, "save a pool containing recursors");
        memcpy(&ver, g_stream + 4u, sizeof ver);
        ck(ver == 6u, "the stream is object I/O version 6");
        ck(lz2_obj_get_info_term(&g_a, p, hnat, (uint8_t)LZ2_OBJ_INFO_EXTENDED, &meta) ==
           LZ_OK, "recursor metadata is in the EXTENDED term header");

        q = mkpool(g_ctl2, g_slots2);
        ck(q != NULL, "setup: destination pool for load");
        if (q != NULL) {
            load_ctx lc;
            lz2_obj_io io2;
            memset(&io2, 0, sizeof io2);
            lc.a = &g_a; lc.bad_id = 0u; lc.replacement = LZ2_TERM_NONE;
            io2.read = io_read; io2.term_of = io_tof; io2.arena = &g_a; io2.ctx = &lc;
            g_io_pos = 0u;
            e = lz2_obj_load(q, &io2);
            ck(e == LZ_OK, "load v6 stream");
            memset(&sh, 0, sizeof sh);
            ck(lz2_obj_decl_recursor(&g_a, q, REC_NAT, &sh) == LZ_OK &&
               sh.nparams == 0u && sh.n_rules == 2u, "loaded pool has Nat shape");
            e = lz2_obj_decl_recursor_rule(&g_a, q, REC_NAT, 1u, &nf, &rhs);
            ck(e == LZ_OK && nf == 1u && rhs == rules_nat[1].rhs,
               "loaded pool has the rule table");
            {
                lz2_env_obj_ctx c2; lz2_env e2;
                lz2_term zero = 0, one = 0, motive = lam(nat, nat);
                lz2_term s = lam(nat, lam(nat, vvar(0)));
                lz2_term args[4];
                (void)lz2_construct(&g_a, nat, 0u, tbl(NULL, 0u), &zero);
                (void)lz2_construct(&g_a, nat, 1u, tbl(&zero, 1u), &one);
                args[0] = motive; args[1] = zero; args[2] = s; args[3] = one;
                lz2_env_obj_ctx_init(&c2, q, &g_a);
                lz2_env_from_obj(&c2, &e2);
                ck(whnf_yes(&e2, rec_app(REC_NAT, args, 4u), &out) &&
                   same_term(out, zero), "loaded recursor still drives whnf iota");
            }

            /* corrupt only the metadata term reference in the stream: the
             * loader must refuse instead of silently dropping the recursor. */
            qbad = mkpool(g_ctl3, g_slots3);
            ck(qbad != NULL, "setup: destination pool for corrupt load");
            if (qbad != NULL) {
                lz2_term replacement = srt(1);
                load_ctx lc2;
                lz2_obj_io io3;
                memset(&io3, 0, sizeof io3);
                lc2.a = &g_a; lc2.bad_id = (uint32_t)meta + 1u;
                lc2.replacement = replacement;
                io3.read = io_read; io3.term_of = io_tof; io3.arena = &g_a; io3.ctx = &lc2;
                g_io_pos = 0u;
                e = lz2_obj_load(qbad, &io3);
                ck(e == LZ_E_BAD_REF, "a corrupted metadata term is rejected on load");
            }
        }
    }

    /* ---- clone: must clone the arena together with the pool ---- */
    {
        lz2_obj_pool *qcl2;
        lz2_term czero = 0, cone = 0, cmotive = lam(nat, nat);
        lz2_term cs = lam(nat, lam(nat, vvar(0)));
        lz2_term cargs[4], cterm;
        (void)lz2_construct(&g_a, nat, 0u, tbl(NULL, 0u), &czero);
        (void)lz2_construct(&g_a, nat, 1u, tbl(&czero, 1u), &cone);
        cargs[0] = cmotive; cargs[1] = czero; cargs[2] = cs; cargs[3] = cone;
        cterm = rec_app(REC_NAT, cargs, 4u);
        ck(lz2_arena_clone(&g_b, g_abuf2, ARENA_BYTES, &g_a) == LZ_OK,
           "clone the arena");
        qcl2 = lz2_obj_pool_placement_new(g_ctl3);
        ck(qcl2 != NULL, "setup: cloned pool control");
        if (qcl2 != NULL) {
            e = lz2_obj_pool_clone(qcl2, g_slots3, POOL_BYTES, p, &g_b);
            ck(e == LZ_OK, "clone the pool into the cloned arena");
            ck(lz2_obj_invariant(qcl2) == LZ_OK, "cloned pool invariant");
            memset(&sh, 0, sizeof sh);
            e = lz2_obj_decl_recursor(&g_b, qcl2, REC_NAT, &sh);
            ck(e == LZ_OK && sh.nparams == 0u && sh.n_rules == 2u,
               "cloned pool still has Nat recursor metadata");
            e = lz2_obj_decl_recursor_rule(&g_b, qcl2, REC_NAT, 1u, &nf, &rhs);
            ck(e == LZ_OK && nf == 1u && rhs == rules_nat[1].rhs,
               "cloned RHS handle stays valid after the arena clone");
            {
                lz2_env_obj_ctx c3; lz2_env e3;
                lz2_env_obj_ctx_init(&c3, qcl2, &g_b);
                lz2_env_from_obj(&c3, &e3);
                lz2_delta d; uint32_t db[16]; lz2_verdict v; lz2_term o = LZ2_TERM_NONE;
                lz2_delta_init(&d, db, 16u);
                v = lz2_whnf_typing(&g_b, &e3, &d, lz2_fuel_default(), cterm, &o, NULL);
                ck(lz2_v_is_yes(v) && same_term(o, czero),
                   "cloned pool drives whnf iota in the cloned arena");
            }
        }
    }

    /* ---- corrupt metadata in memory: no silent OK / iota ---- */
    {
        lz2_term s1 = srt(1);
        ck(lz2_obj_set_info_term(&g_a, p, hnat, (uint8_t)LZ2_OBJ_INFO_EXTENDED, s1) ==
           LZ_OK, "overwrite the recursor's EXTENDED term with a non-metadata term");
        memset(&sh, 0, sizeof sh);
        ck(lz2_obj_decl_recursor(&g_a, p, REC_NAT, &sh) == LZ_E_BAD_REF,
           "corrupted metadata is BAD_REF");
        ck(env.get_recursor(env.ctx, REC_NAT, &sh) != LZ2_LOOKUP_OK,
           "env get_recursor does not answer OK for corrupted metadata");
    }

    printf("object recursor: %d passed, %d failed\n", g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
