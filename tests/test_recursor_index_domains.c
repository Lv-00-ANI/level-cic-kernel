/* test_recursor_index_domains.c -- recursor index domains must keep the
 * de Bruijn slots of earlier indices when motive/minor binders are inserted.
 *
 * Fixture mirrors Lean's Nat.le.below (2 parameters n, motive; 2 indices a,
 * h : Nat.le n a; a constructor returning at n and Nat.le.refl n).  The
 * second index domain is generated at final depth 6 and must be
 * `Nat.le n a` with n = Var5 and a = Var0.  The pre-fix code uniformly lifted
 * the native template by 1+nctors=3, producing `Nat.le Var5 Var3` (Var3 is
 * the recursor motive, not the first index) and inference ended in STUCK.
 */
#define main test_recursor_p2_original_main
#include "test_recursor_p2.c"
#undef main

static lz2_term make_below(lz2_term nat, lz2_term le)
{
    lz2_term below = 0;
    lz2_term mt, hty, r2, refl;
    lz2_term ptab[2], itab[2], ct[1];

    /* motive : (a : Nat) -> Nat.le n a -> Prop, in context [n]. */
    mt = pi(nat, pi(ap(ap(le, vvar(1)), vvar(0)), srt(0)));
    /* h : Nat.le n a, in context [n, motive, a]. */
    hty = ap(ap(le, vvar(2)), vvar(0));
    if (lz2_ind_decl_begin(&g_a,
            pi(nat, pi(mt, pi(nat, pi(hty, srt(0))))), &below) != LZ_OK)
        return 0;

    ptab[0] = nat; ptab[1] = mt;
    itab[0] = nat; itab[1] = hty;

    /* refl-like: after params [n, motive], return below n motive n
     * (Nat.le.refl n). */
    r2 = apn(below, (lz2_term[]){
        vvar(1), vvar(0), vvar(1),
        con(le, 0u, (lz2_term[]){vvar(1)}, 1u)}, 4u);
    refl = pi(nat, pi(mt, r2));

    ct[0] = refl;
    if (lz2_ind_set_tables(&g_a, below, tbl(ptab, 2u), tbl(itab, 2u),
                           tbl(ct, 1u)) != LZ_OK) {
        return 0;
    }
    return below;
}

static lz2_term nth_pi_domain(lz2_term t, uint32_t n)
{
    uint32_t i;
    for (i = 0u; i < n; i += 1u) {
        const struct lz2_tnode *nd = lz2_get(&g_a, t);
        if (nd == NULL || nd->tag != (uint8_t)LZ2_T_PI) return 0;
        t = (lz2_term)nd->b;
    }
    {
        const struct lz2_tnode *nd = lz2_get(&g_a, t);
        if (nd == NULL || nd->tag != (uint8_t)LZ2_T_PI) return 0;
        return (lz2_term)nd->a;
    }
}

int main(void)
{
    lz2_term nat, le, below = 0;
    lz2_term d0 = 0, d1 = 0, want = 0;
    lz2_recursor_spec spec;
    lz2_recursor_rule rules[8];
    lz2_err e;

    if (lz2_arena_init_ex(&g_a, g_buf, BUFSZ, 80000u, 4096u, 128u) != LZ_OK)
        return 2;
    g_th = lz2_theta_placement_new(g_thbuf);
    if (g_th == NULL || lz2_theta_init(g_th, g_thtypes, g_thnames, 64u) != LZ_OK)
        return 2;

    nat = make_nat();
    le = make_le(nat);
    ck(nat != 0 && le != 0, "Nat and Nat.le fixtures build");
    below = make_below(nat, le);
    ck(below != 0, "Nat.le.below-shaped inductive builds");

    memset(&spec, 0, sizeof spec);
    memset(rules, 0, sizeof rules);
    e = lz2_recursor_spec_build_ex(&g_a, below, 9101u, 9102u, 0u, rules, 8u,
                                   &spec);
    ck(e == LZ_OK, "Nat.le.below-shaped recursor spec builds");
    ck(e == LZ_OK && spec.shape.nparams == 2u && spec.shape.nindices == 2u &&
       spec.shape.nctors == 1u, "shape is (p=2,i=2,c=1)");
    ck(e == LZ_OK && infer_yes(NULL, NULL, (lz2_lscope){0u}, spec.type) == 1,
       "Nat.le.below-shaped recursor type infers YES at scope 0");

    /* With one minor, binders are: n, param motive, rec motive, minor0,
     * index a, index h, major.  The first index domain is Nat; the second
     * (domain of binder 5) must be Nat.le n a with n=Var4, a=Var0. */
    d0 = nth_pi_domain(spec.type, 4u);
    d1 = nth_pi_domain(spec.type, 5u);
    ck(d0 != 0 && lz2_struct_eq(&g_a, d0, nat),
       "first index domain is Nat");
    want = ap(ap(le, vvar(4)), vvar(0));
    ck(d1 != 0 && lz2_struct_eq(&g_a, d1, want),
       "second index domain is Nat.le Var4 Var0 (not Var4 Var2)");

    printf("recursor index domain lift: %d passed, %d failed\n",
           g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
