/* test_recursor_infer.c -- inferring freshly generated recursor types must
 * terminate and return the correct verdict.
 *
 * Regression for P1.5: `lz2_recursor_spec_build` for an inductive whose
 * constructor field is another recursive inductive (Point.mk : Nat -> Point,
 * or two Nat fields) produced a valid recursor type on which infer looped.
 * The loop was in rewrite.c's mentions search: looking for Point inside a
 * table entry of type Nat re-entered Nat's self-referential tables once per
 * branch (the depth bound made each path finite but the tree exponential).
 *
 * This criterion pins the verdict, not merely termination:
 *   - Point.rec type (1 and 2 Nat fields) infers YES and its type is Sort 2;
 *   - Nat, List and Unit recursor types continue to infer YES / Sort 2.
 */
#include "infer.h"
#include "recursor.h"
#include "theta.h"
#include "whnf.h"

#include <stdio.h>
#include <string.h>

#define BUFSZ LZ2_ARENA_MIN(700000u)

static _Alignas(16) unsigned char g_buf[BUFSZ];
static _Alignas(8) unsigned char g_th_buf[8192];
static lz2_term g_th_types[64];
static lz2_term g_th_names[64];
static lz2_arena g_a;
static lz2_theta *g_th;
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

static lz2_term make_unit(void)
{
    lz2_term u = 0, ct[1];

    if (lz2_ind_decl_begin(&g_a, srt(1), &u) != LZ_OK) return 0;
    ct[0] = u;
    if (lz2_ind_set_tables(&g_a, u, tbl(NULL, 0u), tbl(NULL, 0u),
                           tbl(ct, 1u)) != LZ_OK) return 0;
    return u;
}

/* Point with `nf` Nat fields (nf is 1 or 2). */
static lz2_term make_point(lz2_term nat, uint32_t nf)
{
    lz2_term pt = 0, mk = 0;

    if (lz2_ind_decl_begin(&g_a, srt(1), &pt) != LZ_OK) return 0;
    mk = (nf == 2u) ? pi(nat, pi(nat, pt)) : pi(nat, pt);
    if (lz2_ind_set_tables(&g_a, pt, tbl(NULL, 0u), tbl(NULL, 0u),
                           tbl(&mk, 1u)) != LZ_OK) return 0;
    return pt;
}

static lz2_term make_list(void)
{
    lz2_term list = 0, nil = 0, cons = 0, ct[2];
    lz2_term ty0 = srt(1);
    lz2_term alpha = vvar(0);
    lz2_term tail_pi, head_pi, pv[1];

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

/* Check that infer(type) is YES and that its own type is Sort 1.  The exact
 * verdict and the sort are the semantic result, not merely a completed call. */
static void infer_type_is_sort2(lz2_term type, const char *what)
{
    lz2_delta d;
    uint32_t db[16];
    lz2_verdict v;
    lz2_term out = LZ2_TERM_NONE;
    lz2_lvl lv = 0u;
    int ok;

    lz2_delta_init(&d, db, 16u);
    v = lz2_infer(&g_a, NULL, g_th, &d, lz2_fuel_default(), type, &out, NULL);
    ok = lz2_v_is_yes(v) && !lz2_v_has_err(v) &&
         out != LZ2_TERM_NONE &&
         lz2_try_sort_level(&g_a, out, &lv) == LZ_OK && lv == 2u;
    if (!ok) {
        printf("      %s: kind=%u err=%s out=%u lv=%u\n", what,
               (unsigned)v.kind, lz2_v_has_err(v) ? lz2_err_name(v.err) : "-",
               (unsigned)out, (unsigned)lv);
    }
    ck(ok, what);
}

static lz2_term build_and_infer(lz2_term ind, uint32_t cid, const char *label)
{
    lz2_recursor_rule rules[8];
    lz2_recursor_spec sp;
    lz2_err e;
    char msg[128];

    memset(&sp, 0, sizeof sp);
    memset(rules, 0, sizeof rules);
    e = lz2_recursor_spec_build(&g_a, ind, cid, 0u, rules, 8u, &sp);
    if (e != LZ_OK) {
        printf("      %s: spec_build err=%s\n", label, lz2_err_name(e));
        ck(e == LZ_OK, label);
        return LZ2_TERM_NONE;
    }
    snprintf(msg, sizeof msg, "%s recursor type infers YES / Sort 2", label);
    infer_type_is_sort2(sp.type, msg);
    return sp.type;
}

int main(void)
{
    lz2_term nat = 0, unit = 0, p1 = 0, p2 = 0, list = 0;

    if (lz2_arena_init(&g_a, g_buf, BUFSZ, 80000u) != LZ_OK) return 2;
    g_th = lz2_theta_placement_new(g_th_buf);
    if (g_th == NULL) return 2;
    if (lz2_theta_init(g_th, g_th_types, g_th_names, 64u) != LZ_OK) return 2;

    nat = make_nat();
    unit = make_unit();
    list = make_list();
    p1 = make_point(nat, 1u);
    p2 = make_point(nat, 2u);
    ck(nat != 0 && unit != 0 && list != 0 && p1 != 0 && p2 != 0,
       "setup: Nat, Unit, List, Point(1 field), Point(2 fields)");
    if (nat == 0 || unit == 0 || list == 0 || p1 == 0 || p2 == 0) {
        printf("PASS 0/1\n");
        return 1;
    }

    (void)build_and_infer(nat, 900u, "Nat");
    (void)build_and_infer(list, 901u, "List");
    (void)build_and_infer(unit, 902u, "Unit");
    (void)build_and_infer(p1, 903u, "Point(1 Nat field)");
    (void)build_and_infer(p2, 904u, "Point(2 Nat fields)");

    printf("recursor infer: %d passed, %d failed\n", g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
