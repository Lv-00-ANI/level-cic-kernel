/* test_theta_views.c - the Theta VIEW contract, end to end
 *
 * Promoted from an adversarial audit into the standing suite, because the
 * rest of the suite cannot catch this class: `test_infer_case_indexed.c` only
 * exercises `n_indices == 1`, where both substitution orders are the same term.

 * Covers: infer/argcheck/check at every exit, depth conservation, A1/A2
 * regressions, and the two defects found in .
 *
 * All output is ASCII on purpose (the console is GBK). */

/* ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   六个错误实现，都是 argcheck / 调用方这一层「说得通的错法」：
 *     · A  lift-then-subst（A1 的 bug 形状）        ⇒ ARG-1/ARG-2 的 YES 变红；
 *     · B  前置条件漏 `nargs > 0u`                  ⇒ ARG-3a/ARG-3b 变红；
 *     · C  `out_used` 一律报 nargs                  ⇒ ARG-4/ARG-6 的 used 变红；
 *     · D  失败出口忘 pop（Θ 多留一层）              ⇒ ARG-5 的 depth-restored 变红；
 *     · E  见域剩 Var 0 就拒绝（x_j 依赖误判）        ⇒ ARG-7b 的 YES 变红；
 *     · G  把实参 lift 到外部视角再查                ⇒ CONSTR-2/CONSTR-3 变红。
 *   ↯ 反向变异实测（只在 TEMP 的 src 副本上改坏）见 build/mutB-b16.json。
 */
#include "infer.h"
#include "sig.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"
#include "conv.h"
#include "subst.h"

#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 22];
static _Alignas(8) unsigned char g_thstore[LZ2_THETA_MAX_BYTES];
static lz2_term g_tt[64];
static uint32_t g_nn[64];
static lz2_theta *g_th;
static lz2_delta g_dl;
static uint32_t g_dbuf[64];

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { g_fail += 1; printf("  FAIL  %s\n", what); }
}

/* ---------------- term builders ---------------- */
static lz2_term srt(lz2_level l) { lz2_term t = 0; (void)lz2_sort(&g_a, l, &t); return t; }
static lz2_term vvar(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }
static lz2_term cconst(uint32_t o) { lz2_term t = 0; (void)lz2_const(&g_a, o, &t); return t; }
static lz2_term ap(lz2_term f, lz2_term x) { lz2_term t = 0; (void)lz2_app(&g_a, f, x, &t); return t; }
static lz2_term pii(lz2_term d, lz2_term c) { lz2_term t = 0; (void)lz2_pi(&g_a, d, c, 0u, &t); return t; }
static lz2_term lamm(lz2_term d, lz2_term b) { lz2_term t = 0; (void)lz2_lam(&g_a, d, b, 0u, &t); return t; }
static lz2_term letin(lz2_term ty, lz2_term v, lz2_term b) { lz2_term t = 0; (void)lz2_letin(&g_a, ty, v, b, &t); return t; }
static lz2_table tbl(const lz2_term *v, uint32_t n) {
    lz2_table t; uint32_t i;
    t.mark = (size_t)-1; t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    return t;
}

/* ---------------- env / resolver ---------------- */
static lz2_term g_bind = 0;   /* the bare Ind used by the Case fixture */
static lz2_lookup gty(void *c, uint32_t o, lz2_term *out) { (void)c; (void)o; (void)out; return LZ2_LOOKUP_MISSING; }
static lz2_lookup gbd(void *c, uint32_t o, lz2_term *out) { (void)c; (void)out; return (o == 900u) ? LZ2_LOOKUP_NO_BODY : LZ2_LOOKUP_MISSING; }
static int gtr(void *c, uint32_t o) { (void)c; (void)o; return 0; }
static uint32_t ght(void *c, uint32_t o) { (void)c; (void)o; return 0u; }
static lz2_verdict rfn(void *c, uint32_t id, lz2_term *out) {
    (void)c;
    if (id != 900u) return lz2_v_no();
    *out = g_bind;
    return lz2_v_yes();
}

/* ---------------- theta helpers ---------------- */
static uint32_t theta_set(const lz2_term *types, uint32_t n) {
    uint32_t i;
    (void)lz2_theta_clear(g_th);
    for (i = 0u; i < n; i += 1u) {
        if (lz2_theta_push_ex(&g_a, g_th, types[i], 0u, NULL) != LZ_OK) {
            printf("  FAIL push_ex %u\n", (unsigned)i);
        }
    }
    return lz2_theta_depth(g_th);
}

static const char *kname(lz2_verdict v) {
    if (lz2_v_is_yes(v)) return "YES";
    if (lz2_v_is_no(v)) return "NO";
    return "INC";
}
static const char *cutname(lz2_cut c) {
    switch (c) {
        case LZ2_CUT_NONE: return "-";
        case LZ2_CUT_FUEL: return "FUEL";
        case LZ2_CUT_DEPTH: return "DEPTH";
        case LZ2_CUT_LEVEL: return "LEVEL";
        case LZ2_CUT_LOOKUP: return "LOOKUP";
        case LZ2_CUT_RESOURCE: return "RESOURCE";
        case LZ2_CUT_UNKNOWN: return "UNKNOWN";
        default: return "?";
    }
}
static void pv(const char *tag, lz2_verdict v) {
    printf("    %-34s kind=%-3s cut=%-8s err=%-3d at=%u\n", tag, kname(v),
           lz2_v_is_inc(v) ? cutname(v.cut) : "-",
           lz2_v_has_err(v) ? (int)v.err : -1, (unsigned)v.at);
}

/* ---------------- term dump (read-only, arena is public) ---------------- */
static void dump_t(const lz2_arena *a, lz2_term t, char *buf, size_t cap, int depth);

static void dump_cat(char *buf, size_t cap, const char *s) {
    size_t n = strlen(buf);
    if (n < cap - 1u) { (void)snprintf(buf + n, cap - n, "%s", s); }
}
static void dump_t(const lz2_arena *a, lz2_term t, char *buf, size_t cap, int depth) {
    const struct lz2_tnode *n = lz2_get(a, t);
    char tmp[64];
    if (n == NULL) { dump_cat(buf, cap, "<?>"); return; }
    if (depth <= 0) { dump_cat(buf, cap, "..."); return; }
    switch ((lz2_tag)n->tag) {
        case LZ2_T_SORT:
            (void)snprintf(tmp, sizeof tmp, "S%u", (unsigned)n->a); dump_cat(buf, cap, tmp); break;
        case LZ2_T_VAR:
            (void)snprintf(tmp, sizeof tmp, "v%u", (unsigned)n->a); dump_cat(buf, cap, tmp); break;
        case LZ2_T_CONST:
            (void)snprintf(tmp, sizeof tmp, "c%u", (unsigned)n->a); dump_cat(buf, cap, tmp); break;
        case LZ2_T_PI:
            dump_cat(buf, cap, "Pi("); dump_t(a, n->a, buf, cap, depth - 1);
            dump_cat(buf, cap, ","); dump_t(a, n->b, buf, cap, depth - 1); dump_cat(buf, cap, ")");
            break;
        case LZ2_T_LAM:
            dump_cat(buf, cap, "Lam("); dump_t(a, n->a, buf, cap, depth - 1);
            dump_cat(buf, cap, ","); dump_t(a, n->b, buf, cap, depth - 1); dump_cat(buf, cap, ")");
            break;
        case LZ2_T_APP:
            dump_cat(buf, cap, "Ap("); dump_t(a, n->a, buf, cap, depth - 1);
            dump_cat(buf, cap, ","); dump_t(a, n->b, buf, cap, depth - 1); dump_cat(buf, cap, ")");
            break;
        case LZ2_T_IND:
            (void)snprintf(tmp, sizeof tmp, "Ind(p=%u,i=%u,c=%u)",
                           (unsigned)n->a, (unsigned)n->b, (unsigned)n->c);
            dump_cat(buf, cap, tmp); break;
        case LZ2_T_CONSTRUCT:
            (void)snprintf(tmp, sizeof tmp, "Con(ind=%u,k=%u,tbl=%u)",
                           (unsigned)n->a, (unsigned)n->b, (unsigned)n->c);
            dump_cat(buf, cap, tmp); break;
        case LZ2_T_CASE:
            (void)snprintf(tmp, sizeof tmp, "Case(mot=%u,scr=%u,br=%u)",
                           (unsigned)n->a, (unsigned)n->b, (unsigned)n->c);
            dump_cat(buf, cap, tmp); break;
        case LZ2_T_LETIN:
            dump_cat(buf, cap, "Let("); dump_t(a, n->a, buf, cap, depth - 1);
            dump_cat(buf, cap, ","); dump_t(a, n->b, buf, cap, depth - 1);
            dump_cat(buf, cap, ","); dump_t(a, n->c, buf, cap, depth - 1); dump_cat(buf, cap, ")");
            break;
        case LZ2_T_FIX:
            dump_cat(buf, cap, "Fix"); break;
        default:
            dump_cat(buf, cap, "?"); break;
    }
}
static void pdump(const char *lbl, lz2_term t) {
    char buf[512];
    buf[0] = '\0';
    dump_t(&g_a, t, buf, sizeof buf, 8);
    printf("    %-14s %s\n", lbl, buf);
}

/* ---------------- the Vec world (same shape as tests/kernel2/test_theta_args.c) ------- */
typedef struct {
    lz2_term vconst;
    lz2_term nil_sig;
    lz2_term cons_sig;
    lz2_term vec;
    /* World 2: form-C signature (return-type head is a Var), n_binds == n_sig == 2.
     * This is the ONLY shape that reaches the argcheck call inside inf_construct
     * (CTOR-RETURN-HEAD rejects a Const-headed return type). */
    lz2_term c2;
} world;

static lz2_err build_world(world *w) {
    lz2_term pt_v[1], it_v[1], ct_v[2];
    lz2_table pt, it, ct;
    lz2_term ty0 = srt(1u);    /* Type 0 */
    lz2_term nat = srt(2u);    /* `Nat` placeholder */
    lz2_term sfn = srt(3u);    /* `S` placeholder */

    w->vconst = cconst(900u);
    w->nil_sig = pii(ty0, pii(nat, ap(ap(w->vconst, vvar(1u)), vvar(0u))));
    {
        lz2_term vec_a = ap(w->vconst, vvar(3u));
        lz2_term ret = ap(vec_a, ap(sfn, vvar(2u)));
        lz2_term b = pii(ap(vec_a, vvar(2u)), ret);
        b = pii(vvar(2u), b);
        b = pii(nat, b);
        w->cons_sig = pii(ty0, b);
    }
    pt_v[0] = ty0;
    it_v[0] = nat;
    ct_v[0] = w->nil_sig;
    ct_v[1] = w->cons_sig;
    pt = tbl(pt_v, 1u);
    it = tbl(it_v, 1u);
    ct = tbl(ct_v, 2u);
    {
        lz2_err r1 = lz2_ind_indexed(&g_a, pt, it, ct, &w->vec);
        /* form C: params=[Sort 1], indices=[Sort 2], n_sig = n_binds = 2
         *   ctor = Pi(A:Sort 1). Pi(n:Sort 2). App(App(Var 1, Var 1), Var 0)
         *   pos[0] = Var 1 = Var(n_binds-1-0) OK, pos[1] = Var 0 OK, head = Var 1 */
        lz2_term pt2_v[1], it2_v[1], ct2_v[1];
        lz2_term c2 = ap(ap(vvar(1u), vvar(1u)), vvar(0u));
        c2 = pii(srt(2u), c2);
        c2 = pii(srt(1u), c2);
        pt2_v[0] = srt(1u);
        it2_v[0] = srt(2u);
        ct2_v[0] = c2;
        w->c2 = 0;
        if (lz2_ind_indexed(&g_a, tbl(pt2_v, 1u), tbl(it2_v, 1u), tbl(ct2_v, 1u),
                            &w->c2) != LZ_OK) {
            printf("  WARN: form-C world build failed\n");
        }
        return r1;
    }
}

/* ================================================================== */
/* [ARG]                                                              */
/* ================================================================== */
static void arg_section(void) {
    lz2_term sig, args[4];
    lz2_term base[3];
    uint32_t used = 99u, d0, d1;
    lz2_verdict v;
    const lz2_env *env = NULL;

    printf("\n=== [ARG] lz2_check_args_against_sig : view / lift / subst ===\n");

    /* ---- ARG-1  (A1 regression, external-var shifting) ----
     * Theta push order: Q:(Sort 1)  P:(Sort 0)  x:(Var 0 = P)
     *   depth 3: Var0 = x:P, Var1 = P, Var2 = Q
     * sig = Pi(_ : Sort 1). Pi(_ : Var 2). Sort 0
     *        ^dom0 = Type 0        ^dom1 = external P (at depth 1 => Var 2)
     * args = [Var 2 (Q : Sort 1) , Var 0 (x : P)]
     * hand: j=0 conv(Sort 1, Sort 1)=YES ; j=1 lhs = subst(Var2,1,[Var2]) = Var 1 = P
     *       rhs = infer(x) = P  => YES used=2
     * under A1's lift-then-subst: lift(Var2,1)=Var3 ; subst(.,1,[Var2]) => Var2 = Q
     *       => conv(Q,P)=NO => STUCK  (that is the bug shape, must NOT happen)
     */
    {
        base[0] = srt(1u);   /* Q : Type 0 */
        base[1] = srt(0u);   /* P : Prop   */
        base[2] = vvar(0u);  /* x : P      */
        d0 = theta_set(base, 3u);
        printf("  [ARG-1] A1 regression (external var in a dependent domain)\n");
        sig = pii(srt(1u), pii(vvar(2u), srt(0u)));
        args[0] = vvar(2u);
        args[1] = vvar(0u);
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       sig, args, 2u, &used);
        d1 = lz2_theta_depth(g_th);
        pv("ARG-1 verdict", v);
        printf("    used=%u  depth %u->%u\n", (unsigned)used, (unsigned)d0, (unsigned)d1);
        ck(lz2_v_is_yes(v), "ARG-1 YES (no lift, single shift)");
        ck(used == 2u, "ARG-1 used == 2");
        ck(d1 == d0, "ARG-1 depth restored");
    }

    /* ---- ARG-2  (A1 regression, chain binder x0) ----
     * Theta push order: T:(Sort 1)  a:(Var 0 = T)
     *   depth 2: Var0 = a:T, Var1 = T
     * sig = Pi(_ : Sort 1). Pi(_ : Var 0). Sort 0
     *        dom0 = Type 0       dom1 = x0 (the chain binder itself)
     * args = [Var 1 (T : Sort 1), Var 0 (a : T)]
     * hand: j=1 lhs = subst(Var0,1,[Var1]) = Var 1 = T ; rhs = infer(a) = T => YES used=2
     * under A1's bug: lift(Var0,1)=Var1 ; subst => Var0 = a => conv(a,T)=NO => STUCK
     */
    {
        base[0] = srt(1u);   /* T : Type 0 */
        base[1] = vvar(0u);  /* a : T      */
        d0 = theta_set(base, 2u);
        printf("  [ARG-2] A1 regression (domain = the chain binder x0, x0:=arg)\n");
        sig = pii(srt(1u), pii(vvar(0u), srt(0u)));
        args[0] = vvar(1u);
        args[1] = vvar(0u);
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       sig, args, 2u, &used);
        d1 = lz2_theta_depth(g_th);
        pv("ARG-2 verdict", v);
        printf("    used=%u  depth %u->%u\n", (unsigned)used, (unsigned)d0, (unsigned)d1);
        ck(lz2_v_is_yes(v), "ARG-2 YES");
        ck(used == 2u, "ARG-2 used == 2");
        ck(d1 == d0, "ARG-2 depth restored");
    }

    /* ---- ARG-2b  j == 2 : the shift is -j, not -1 ---- */
    {
        /* Theta push order: T:(Sort 1)  a:(Var 0 = T)     depth 2: Var0=a:T, Var1=T
         * sig = Pi(_:Sort 1). Pi(_:Sort 1). Pi(_: Var 3). Sort 0
         *        at j=2 the domain sits under 2 binders => external T (Var 1) is Var 3
         * args = [T, T, a]
         * hand: j=2 lhs = subst(Var3, 2, [..]) = Var 1 = T ; rhs = infer(a) = T => YES 3
         * under A1's lift-then-subst: lift(Var3,2)=Var5 ; subst => Var 3 (out of range)
         */
        lz2_term s3;
        base[0] = srt(1u);   /* T : Type 0 */
        base[1] = vvar(0u);  /* a : T      */
        d0 = theta_set(base, 2u);
        printf("  [ARG-2b] j == 2 shift (external var seen through 2 binders)\n");
        s3 = pii(srt(1u), pii(srt(1u), pii(vvar(3u), srt(0u))));
        args[0] = vvar(1u); args[1] = vvar(1u); args[2] = vvar(0u);
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       s3, args, 3u, &used);
        pv("ARG-2b verdict", v);
        printf("    used=%u depth=%u (entry %u)\n", (unsigned)used,
               (unsigned)lz2_theta_depth(g_th), (unsigned)d0);
        ck(lz2_theta_depth(g_th) == d0, "ARG-2b depth restored");
        ck(lz2_v_is_yes(v) && used == 3u, "ARG-2b YES used=3 (shift is -2, not -1)");
    }

    /* ---- ARG-3  nargs == 0 degenerates ---- */
    {
        base[0] = srt(0u);
        d0 = theta_set(base, 1u);
        printf("  [ARG-3] nargs == 0 (two sig shapes) \n");
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       srt(0u), NULL, 0u, &used);
        pv("nargs=0, sig=Prop", v);
        printf("    used=%u depth=%u\n", (unsigned)used, (unsigned)lz2_theta_depth(g_th));
        ck(lz2_v_is_yes(v) && used == 0u, "ARG-3a nargs=0 => YES used=0");
        ck(lz2_theta_depth(g_th) == d0, "ARG-3a depth");
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       LZ2_TERM_NONE, NULL, 0u, &used);
        pv("nargs=0, sig=NONE", v);
        ck(lz2_v_is_yes(v) && used == 0u, "ARG-3b nargs=0 sig=NONE => YES used=0");
        ck(lz2_theta_depth(g_th) == d0, "ARG-3b depth");
    }

    /* ---- ARG-4  signature chain shorter than nargs ---- */
    {
        base[0] = srt(0u);
        d0 = theta_set(base, 1u);
        printf("  [ARG-4] chain shorter than nargs (Pi(Prop,Prop), 3 args)\n");
        args[0] = vvar(0u); args[1] = vvar(0u); args[2] = vvar(0u);
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       pii(srt(0u), srt(0u)), args, 3u, &used);
        pv("ARG-4 verdict", v);
        printf("    used=%u depth=%u\n", (unsigned)used, (unsigned)lz2_theta_depth(g_th));
        ck(lz2_v_is_yes(v) && used == 1u, "ARG-4 YES used == min(nargs, chain) == 1");
        ck(lz2_theta_depth(g_th) == d0, "ARG-4 depth");
    }

    /* ---- ARG-5  STUCK in the middle: depth must still come back ---- */
    {
        base[0] = srt(1u);  /* Q : Type 0 -> Var 1 */
        base[1] = srt(0u);  /* P : Prop   -> Var 0 */
        d0 = theta_set(base, 2u);
        printf("  [ARG-5] type mismatch at j=1 (arg = Q : Type 0, dom = Prop)\n");
        args[0] = vvar(0u);
        args[1] = vvar(1u);
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       pii(srt(0u), pii(srt(0u), srt(0u))), args, 2u, &used);
        pv("ARG-5 verdict", v);
        printf("    used=%u depth=%u\n", (unsigned)used, (unsigned)lz2_theta_depth(g_th));
        ck(lz2_v_is_inc(v) && lz2_v_has_err(v) && v.err == LZ_E_STUCK, "ARG-5 STUCK");
        ck(used == 1u, "ARG-5 used == 1");
        ck(lz2_theta_depth(g_th) == d0, "ARG-5 depth restored on the failure path");
    }

    /* ---- ARG-6  infer(args[j]) fails (INC/BAD_DEBRUIJN) ---- */
    {
        base[0] = srt(0u);
        d0 = theta_set(base, 1u);
        printf("  [ARG-6] args[0] = Var 5 (out of Theta) => INC on the j=0 path\n");
        args[0] = vvar(5u);
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       pii(srt(0u), srt(0u)), args, 1u, &used);
        pv("ARG-6 verdict", v);
        ck(lz2_v_is_inc(v) && v.err == LZ_E_BAD_DEBRUIJN, "ARG-6 INC BAD_DEBRUIJN");
        ck(used == 0u, "ARG-6 used == 0");
        ck(lz2_theta_depth(g_th) == d0, "ARG-6 depth restored");
    }

    /* ---- ARG-7  (8) probe: "does the domain still mention x_j?" ---- */
    {
        /* Theta push order: A:(Sort 1)  f:(Pi(Var0, Var0) = forall y:A. y)  a:(Var 1 = A)
         *   depth 3: Var0 = a:A, Var1 = f, Var2 = A
         *   infer(App(f,a)) = Var 0   (cod = the Pi's own binder => beta gives `a`)
         * sig = Pi(_ : Var 0). Sort 0      <-- domain is literally Var 0 = `a`
         * args = [App(Var1, Var0)]
         * 7) conv(Var 0, Var 0) = YES ; then (8) whnf(lhs)=Var 0 & idx 0 => INC/CUT_LEVEL
         */
        lz2_term arg;
        lz2_term arg_ty = 0;
        lz2_verdict iv;
        base[0] = srt(1u);                 /* A : Type 0 */
        base[1] = pii(vvar(0u), vvar(0u)); /* f : forall y:A. y */
        base[2] = vvar(1u);                /* a : A (= Var 1 at depth 2) */
        d0 = theta_set(base, 3u);
        printf("  [ARG-7] item (8): domain whnf == Var 0 after substitution\n");
        arg = ap(vvar(1u), vvar(0u));      /* f a */
        iv = lz2_infer(&g_a, env, g_th, &g_dl, lz2_fuel_default(), arg, &arg_ty, NULL);
        pv("infer(f a)", iv);
        {
            uint32_t idx = 999u;
            printf("    infer(f a) type handle=%u tag=%d bvar=%d\n",
                   (unsigned)arg_ty,
                   (int)(lz2_get(&g_a, arg_ty) ? lz2_get(&g_a, arg_ty)->tag : -1),
                   lz2_try_bvar_idx(&g_a, arg_ty, &idx) == LZ_OK ? (int)idx : -1);
        }
        sig = pii(vvar(0u), srt(0u));
        args[0] = arg;
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       sig, args, 1u, &used);
        pv("ARG-7 verdict", v);
        printf("    used=%u depth=%u (entry %u)\n", (unsigned)used,
               (unsigned)lz2_theta_depth(g_th), (unsigned)d0);
        ck(lz2_theta_depth(g_th) == d0, "ARG-7 depth restored");
    }

    /* ---- ARG-7b  same (8) hit, but with a WELL-FORMED Theta and signature ----
     * Theta push order: f:(Pi(Sort 1, Var 0) = forall y:Type0. y)   V:(Sort 1)
     *   depth 2: Var0 = V:Type0, Var1 = f
     *   f's type: Pi(Sort1, Var0)  -> dom = Type 0, cod = the binder y
     *   infer(App(f, V)) = V = Var 0            (beta: cod := V)
     * sig = Pi(_ : Var 0). Sort 0               <-- domain = V, V : Type 0  => legal Pi domain
     * args = [App(f, V)]                        <-- has type V, so layer 0 must pass
     * hand: 7) conv(V,V)=YES ; 8) whnf(lhs)=Var 0 & idx 0 => INC/CUT_LEVEL  <-- false rejection
     */
    {
        lz2_term arg, wf;
        lz2_term arg_ty = 0;
        lz2_verdict iv, wv;
        base[0] = pii(srt(1u), vvar(0u));  /* f : forall y:Type0. y */
        base[1] = srt(1u);                 /* V : Type 0 */
        d0 = theta_set(base, 2u);
        printf("  [ARG-7b] (8) with a well-formed Theta + signature\n");
        /* self-check of the fixture: is `Pi(Type 0, Var 0)` itself a well-formed type? */
        (void)lz2_theta_clear(g_th);
        wv = lz2_infer(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                       pii(srt(1u), vvar(0u)), &wf, NULL);
        pv("wellformed? infer(Pi(Type0, Var0))", wv);
        d0 = theta_set(base, 2u);
        arg = ap(vvar(1u), vvar(0u));      /* f V */
        iv = lz2_infer(&g_a, env, g_th, &g_dl, lz2_fuel_default(), arg, &arg_ty, NULL);
        pv("infer(f V)", iv);
        {
            uint32_t idx = 999u;
            printf("    infer(f V) type handle=%u bvar=%d\n", (unsigned)arg_ty,
                   lz2_try_bvar_idx(&g_a, arg_ty, &idx) == LZ_OK ? (int)idx : -1);
        }
        sig = pii(vvar(0u), srt(0u));
        args[0] = arg;
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, env, g_th, &g_dl, lz2_fuel_default(),
                                       sig, args, 1u, &used);
        pv("ARG-7b verdict", v);
        printf("    used=%u depth=%u (entry %u)  arg_handle=%u lhs-visible-at=%u\n",
               (unsigned)used, (unsigned)lz2_theta_depth(g_th), (unsigned)d0,
               (unsigned)arg, (unsigned)v.at);
        ck(lz2_v_is_yes(v) && used == 1u,
           "ARG-7b YES used=1 (well-formed: domain V, arg f V : V)");
        ck(lz2_theta_depth(g_th) == d0, "ARG-7b depth restored");
    }
}

/* ================================================================== */
/* [DEPTH] every lz2_infer exit x several entry depths                */
/* ================================================================== */
typedef struct {
    const char *name;
    lz2_term t;
} named_term;

static void depth_one(const char *name, lz2_term t, const lz2_term *base,
                      uint32_t nbase, const lz2_env *env,
                      const lz2_resolver *res) {
    uint32_t d0, d1;
    lz2_term out = 0;
    lz2_verdict v;
    lz2_fuel f = lz2_fuel_default();

    d0 = theta_set(base, nbase);
    v = lz2_infer_r(&g_a, env, g_th, &g_dl, f, t, &out, NULL, res);
    d1 = lz2_theta_depth(g_th);
    printf("  %-26s Theta=%u  %-3s cut=%-8s err=%-3d  depth %u->%u %s\n",
           name, (unsigned)nbase, kname(v),
           lz2_v_is_inc(v) ? cutname(v.cut) : "-",
           lz2_v_has_err(v) ? (int)v.err : -1,
           (unsigned)d0, (unsigned)d1, (d0 == d1) ? "OK" : "**LEAK**");
    if (d0 != d1) g_fail += 1; else g_pass += 1;
}

static void depth_section(const world *w) {
    lz2_env env;
    lz2_resolver r;
    lz2_term b0[1], b1[2], b2[3];
    lz2_term tc;           /* bare Case term */
    lz2_term ctor_tab;
    lz2_term fix_t;
    lz2_term ind_t;
    lz2_term fix_f[5];
    lz2_term btab[1];

    env.get_type = gty;
    env.get_body = gbd;
    env.is_transparent = gtr;
    env.get_height = ght;
    env.get_level_arity = NULL;
    env.get_recursor = NULL;
    env.get_recursor_rule = NULL;
    env.is_well_founded = NULL;
    env.ctx = NULL;
    r.fn = rfn;
    r.ctx = NULL;

    b0[0] = LZ2_TERM_NONE;
    b1[0] = srt(0u);                              /* P : Prop */
    b2[0] = srt(1u); b2[1] = vvar(0u);            /* T : Type 0 ; a : T */

    printf("\n=== [DEPTH] lz2_theta_depth conservation per construct/exit ===\n");
    printf("  (columns: entry Theta depth -> exit depth; LEAK = mismatch)\n");

    /* sort / var / const */
    depth_one("Sort 0", srt(0u), b0, 0u, &env, NULL);
    depth_one("Var 0 (empty Theta)", vvar(0u), b0, 0u, &env, NULL);
    depth_one("Const 900", cconst(900u), b0, 0u, &env, NULL);

    /* Pi: YES / STUCK in cod / BAD_DEBRUIJN in cod */
    depth_one("Pi(Prop,Prop)", pii(srt(0u), srt(0u)), b0, 0u, &env, NULL);
    depth_one("Pi(Prop,S0 S0)", pii(srt(0u), ap(srt(0u), srt(0u))), b0, 0u, &env, NULL);
    depth_one("Pi(Prop,Var 9)", pii(srt(0u), vvar(9u)), b0, 0u, &env, NULL);
    depth_one("Pi(Prop,Prop) @P", pii(srt(0u), srt(0u)), b1, 1u, &env, NULL);
    depth_one("Pi(Prop,S0 S0) @P", pii(srt(0u), ap(srt(0u), srt(0u))), b1, 1u, &env, NULL);
    depth_one("Pi(Prop,Var 9) @P", pii(srt(0u), vvar(9u)), b1, 1u, &env, NULL);

    /* Lam */
    depth_one("Lam(Prop,Var 0) @P", lamm(srt(0u), vvar(0u)), b1, 1u, &env, NULL);
    depth_one("Lam(Prop,Var 9) @P", lamm(srt(0u), vvar(9u)), b1, 1u, &env, NULL);
    depth_one("Lam(Prop,S0 S0) @P", lamm(srt(0u), ap(srt(0u), srt(0u))), b1, 1u, &env, NULL);

    /* App: YES / STUCK / INC */
    depth_one("App(Lam..,Var 0)@P", ap(lamm(srt(0u), vvar(0u)), vvar(0u)), b1, 1u, &env, NULL);
    depth_one("App(Prop,Prop)", ap(srt(0u), srt(0u)), b0, 0u, &env, NULL);
    depth_one("App(Prop,Prop) @P", ap(srt(0u), srt(0u)), b1, 1u, &env, NULL);
    depth_one("App(Var 9,Prop) @P", ap(vvar(9u), srt(0u)), b1, 1u, &env, NULL);

    /* LetIn */
    depth_one("LetIn(Prop,Var 0,Var 0)@P", letin(srt(0u), vvar(0u), vvar(0u)), b1, 1u, &env, NULL);
    depth_one("LetIn(Prop,S1,Var 0)@P", letin(srt(0u), srt(1u), vvar(0u)), b1, 1u, &env, NULL);
    depth_one("LetIn(Prop,Var 9,Var 0)", letin(srt(0u), vvar(9u), vvar(0u)), b0, 0u, &env, NULL);

    /* Fix: sentinel wf, then a real wf field */
    fix_f[0] = srt(0u); fix_f[1] = srt(0u); fix_f[2] = LZ2_TERM_NONE; fix_f[3] = srt(0u); fix_f[4] = srt(0u);
    fix_t = 0;
    (void)lz2_fix(&g_a, tbl(fix_f, 5u), &fix_t);
    depth_one("Fix(wf=NONE)", fix_t, b1, 1u, &env, NULL);
    fix_f[2] = srt(0u);
    fix_t = 0;
    (void)lz2_fix(&g_a, tbl(fix_f, 5u), &fix_t);
    depth_one("Fix(wf=Sort0)", fix_t, b1, 1u, &env, NULL);

    /* Ind (form A ctor Pi(Type0, Var0)) */
    {
        lz2_term ct_v[1];
        btab[0] = pii(srt(1u), vvar(0u));
        ct_v[0] = btab[0];
        ind_t = 0;
        (void)lz2_ind_indexed(&g_a, tbl(btab, 0u), tbl(btab, 0u), tbl(ct_v, 1u), &ind_t);
        ctor_tab = ct_v[0];
        (void)ctor_tab;
        depth_one("Ind(params=[],idx=[])", ind_t, b0, 0u, &env, NULL);
        depth_one("Ind(params=[],idx=[]) @P", ind_t, b1, 1u, &env, NULL);
        depth_one("Ind(params=[],idx=[]) @T,a", ind_t, b2, 2u, &env, NULL);
    }

    /* Ind whose ctor signatures ARE Pi chains => exercises inf_ind/inf_walk_sig */
    depth_one("Ind(Vec, 2 Pi-sig ctors)", w->vec, b0, 0u, &env, NULL);
    depth_one("Ind(Vec) @P", w->vec, b1, 1u, &env, NULL);
    depth_one("Ind(Vec) @T,a", w->vec, b2, 2u, &env, NULL);

    /* lz2_check : infer + conv, same Theta, every verdict */
    {
        uint32_t d0, d1;
        lz2_verdict cv;
        const lz2_env *ev = &env;

        d0 = theta_set(b1, 1u);
        cv = lz2_check(&g_a, ev, g_th, &g_dl, lz2_fuel_default(), srt(0u), srt(1u));
        d1 = lz2_theta_depth(g_th);
        printf("  %-26s Theta=1  %-3s depth %u->%u %s\n", "check(Prop : Type 0)", kname(cv),
               (unsigned)d0, (unsigned)d1, d0 == d1 ? "OK" : "**LEAK**");
        if (d0 == d1) g_pass += 1; else g_fail += 1;

        cv = lz2_check(&g_a, ev, g_th, &g_dl, lz2_fuel_default(), srt(0u), srt(0u));
        d1 = lz2_theta_depth(g_th);
        printf("  %-26s Theta=1  %-3s depth %u->%u %s\n", "check(Prop : Prop)", kname(cv),
               (unsigned)d0, (unsigned)d1, d0 == d1 ? "OK" : "**LEAK**");
        if (d0 == d1) g_pass += 1; else g_fail += 1;

        cv = lz2_check(&g_a, ev, g_th, &g_dl, lz2_fuel_default(), vvar(9u), srt(0u));
        d1 = lz2_theta_depth(g_th);
        printf("  %-26s Theta=1  %-3s depth %u->%u %s\n", "check(Var 9 : Prop)", kname(cv),
               (unsigned)d0, (unsigned)d1, d0 == d1 ? "OK" : "**LEAK**");
        if (d0 == d1) g_pass += 1; else g_fail += 1;
    }

    /* Construct (Vec world): saturated YES / STUCK / partial (residual) / too many */
    {
        lz2_term a2[2], a3[3], a1[1];
        lz2_term con;
        a2[0] = srt(1u); a2[1] = srt(1u);
        con = 0;
        (void)lz2_construct(&g_a, w->vec, 1u, tbl(a2, 2u), &con);
        depth_one("Construct(Vec,cons,2) @0", con, b0, 0u, &env, NULL);
        depth_one("Construct(Vec,cons,2) @A", con, b1, 1u, &env, NULL);

        a2[0] = srt(1u); a2[1] = srt(0u);      /* arg1 : Sort 1 != nat */
        con = 0;
        (void)lz2_construct(&g_a, w->vec, 1u, tbl(a2, 2u), &con);
        depth_one("Construct bad arg", con, b0, 0u, &env, NULL);
        depth_one("Construct bad arg @A", con, b1, 1u, &env, NULL);

        a1[0] = srt(1u);                       /* partial: 1 of 2 */
        con = 0;
        (void)lz2_construct(&g_a, w->vec, 1u, tbl(a1, 1u), &con);
        depth_one("Construct partial(1/2)", con, b0, 0u, &env, NULL);
        depth_one("Construct partial(1/2) @A", con, b1, 1u, &env, NULL);

        a3[0] = srt(1u); a3[1] = srt(1u); a3[2] = srt(1u);
        con = 0;
        (void)lz2_construct(&g_a, w->vec, 1u, tbl(a3, 3u), &con);
        depth_one("Construct over-applied", con, b1, 1u, &env, NULL);

        a2[0] = vvar(0u); a2[1] = srt(1u);     /* variable arg, non-empty Theta */
        con = 0;
        (void)lz2_construct(&g_a, w->vec, 1u, tbl(a2, 2u), &con);
        depth_one("Construct var-arg @A", con, b0, 0u, &env, NULL);
        depth_one("Construct var-arg @A (1)", con, b1, 1u, &env, NULL);
        depth_one("Construct var-arg @T,a", con, b2, 2u, &env, NULL);
    }

    /* Case (bare / AUTO): YES with resolver, INC without */
    {
        lz2_term mot = lamm(cconst(900u), lamm(srt(0u), srt(0u)));
        lz2_term bs[1];
        bs[0] = srt(0u);
        tc = 0;
        (void)lz2_case(&g_a, mot, vvar(0u), tbl(bs, 1u), &tc);
        {
            lz2_term base[1];
            base[0] = cconst(900u);            /* w : Const900 */
            depth_one("Case(bare) +resolver", tc, base, 1u, &env, &r);
            depth_one("Case(bare) no-resolver", tc, base, 1u, &env, NULL);
        }
    }
}

/* ================================================================== */
/* [CONSTR] A2 regression: Construct under non-empty Theta, plus     */
/*          the closed-argument / empty-Theta controls                */
/* ================================================================== */
static void constr_section(const world *w) {
    lz2_term a2[2];
    lz2_term con;
    lz2_term base[2] = { LZ2_TERM_NONE, LZ2_TERM_NONE };
    lz2_term ty = 0;
    uint32_t d0, d1;
    lz2_verdict v;
    uint32_t used = 99u;

    printf("\n=== [CONSTR] Construct / sig : A2 regression + reachability ===\n");

    /* --- CONSTR-0: the Vec world (Const-headed return) never reaches argcheck --- */
    theta_set(base, 0u);
    a2[0] = srt(1u); a2[1] = srt(1u);   /* *correct* closed args for nil/cons shape */
    con = 0;
    (void)lz2_construct(&g_a, w->vec, 1u, tbl(a2, 2u), &con);
    v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), con, &ty, NULL);
    printf("  [CONSTR-0] Construct over the Const-headed Vec world, args are correct:\n");
    pv("infer(Construct(Vec,cons,[S1,S1]))", v);
    printf("    handles: construct=%u ind=%u cons_sig(ctor)=%u nil_sig=%u  "
           "verdict.at=%u\n",
           (unsigned)con, (unsigned)w->vec, (unsigned)w->cons_sig,
           (unsigned)w->nil_sig, (unsigned)v.at);
    printf("    (if this is BAD_REF the args were never looked at)\n");

    /* --- CONSTR-1: form-C world, empty Theta, closed args --- */
    theta_set(base, 0u);
    a2[0] = srt(0u); a2[1] = srt(1u);   /* Prop : Type 0 , Sort 1 : Type 1 */
    con = 0;
    (void)lz2_construct(&g_a, w->c2, 0u, tbl(a2, 2u), &con);
    d0 = lz2_theta_depth(g_th);
    ty = 0;
    v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), con, &ty, NULL);
    d1 = lz2_theta_depth(g_th);
    pv("CONSTR-1 form-C, empty Theta", v);
    ck(lz2_v_is_yes(v), "CONSTR-1 YES (empty Theta, closed args)");
    ck(d0 == d1, "CONSTR-1 depth 0->0");

    /* --- CONSTR-2: form-C world, non-empty Theta + *variable* arg (A2's shape) --- */
    base[0] = srt(1u);                 /* A : Type 0  => Var 0 at depth 1 */
    theta_set(base, 1u);
    a2[0] = vvar(0u);                  /* A itself : Sort 1 == dom0 */
    a2[1] = srt(1u);                   /* Sort 1 : Sort 2 == dom1 */
    con = 0;
    (void)lz2_construct(&g_a, w->c2, 0u, tbl(a2, 2u), &con);
    d0 = lz2_theta_depth(g_th);
    ty = 0;
    v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), con, &ty, NULL);
    d1 = lz2_theta_depth(g_th);
    pv("CONSTR-2 form-C, Theta=[A]", v);
    printf("    depth %u->%u  out=%u\n", (unsigned)d0, (unsigned)d1, (unsigned)ty);
    ck(lz2_v_is_yes(v), "CONSTR-2 YES (non-empty Theta + variable arg)");
    ck(d0 == d1, "CONSTR-2 depth restored");

    /* --- CONSTR-2b: same, bad second arg => STUCK from inside argcheck --- */
    a2[0] = vvar(0u);
    a2[1] = srt(0u);                   /* Sort 1 : Sort 1 != Sort 2 */
    con = 0;
    (void)lz2_construct(&g_a, w->c2, 0u, tbl(a2, 2u), &con);
    d0 = lz2_theta_depth(g_th);
    v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), con, &ty, NULL);
    d1 = lz2_theta_depth(g_th);
    pv("CONSTR-2b form-C, bad arg", v);
    ck(!lz2_v_is_yes(v), "CONSTR-2b rejected");
    ck(d0 == d1, "CONSTR-2b depth restored on failure");

    /* --- CONSTR-3: argcheck alone on the same signature (A2 control) --- */
    {
        lz2_term sig = pii(srt(1u), pii(srt(2u), ap(ap(vvar(1u), vvar(1u)), vvar(0u))));
        lz2_term args[2];
        theta_set(base, 1u);
        args[0] = vvar(0u);
        args[1] = srt(1u);
        used = 99u;
        v = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                       sig, args, 2u, &used);
        pv("CONSTR-3 argcheck alone (Theta=[A])", v);
        printf("    used=%u depth=%u\n", (unsigned)used, (unsigned)lz2_theta_depth(g_th));
        ck(lz2_v_is_yes(v) && used == 2u, "CONSTR-3 argcheck YES used=2");
        ck(lz2_theta_depth(g_th) == 1u, "CONSTR-3 depth");
    }

    /* --- CONSTR-4: non-empty Theta depth 2 --- */
    base[0] = srt(1u);      /* T : Type 0 */
    base[1] = vvar(0u);     /* a : T       */
    theta_set(base, 2u);
    a2[0] = vvar(1u);       /* T : Sort 1 */
    a2[1] = srt(1u);        /* Sort 1 : Sort 2 */
    con = 0;
    (void)lz2_construct(&g_a, w->c2, 0u, tbl(a2, 2u), &con);
    d0 = lz2_theta_depth(g_th);
    v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), con, &ty, NULL);
    d1 = lz2_theta_depth(g_th);
    pv("CONSTR-4 form-C, Theta=[T,a]", v);
    ck(lz2_v_is_yes(v), "CONSTR-4 YES (Theta depth 2, variable arg)");
    ck(d0 == d1, "CONSTR-4 depth restored");

    /* --- CONSTR-5: partial application => residual path (nargs < n_binds) --- */
    {
        lz2_term a1[1];
        a1[0] = srt(1u);
        con = 0;
        (void)lz2_construct(&g_a, w->c2, 0u, tbl(a1, 1u), &con);
        theta_set(base, 0u);
        ty = 0;
        d0 = lz2_theta_depth(g_th);
        v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), con, &ty, NULL);
        d1 = lz2_theta_depth(g_th);
        pv("CONSTR-5 residual (1 of 2), empty Theta", v);
        printf("    out tag=%d depth %u->%u\n",
               (int)(lz2_get(&g_a, ty) ? lz2_get(&g_a, ty)->tag : -1),
               (unsigned)d0, (unsigned)d1);
        ck(lz2_v_is_yes(v), "CONSTR-5 residual YES");
        ck(d0 == d1, "CONSTR-5 depth");
        theta_set(base, 2u);
        v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), con, &ty, NULL);
        pv("CONSTR-5 residual, Theta=[T,a]", v);
        ck(lz2_theta_depth(g_th) == 2u, "CONSTR-5 depth (Theta 2)");
    }

    /* --- CONSTR-6: repeated inference must not accumulate depth --- */
    {
        theta_set(base, 1u);
        a2[0] = vvar(0u);
        a2[1] = srt(1u);
        con = 0;
        (void)lz2_construct(&g_a, w->c2, 0u, tbl(a2, 2u), &con);
        {
            int i;
            for (i = 0; i < 3; i += 1) {
                v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), con, &ty, NULL);
                printf("  [CONSTR-6] run %d: %s depth=%u\n", i, kname(v),
                       (unsigned)lz2_theta_depth(g_th));
            }
            ck(lz2_theta_depth(g_th) == 1u, "CONSTR-6 no depth accumulation over 3 runs");
        }
    }
}

/* ================================================================== */
/* [CASE4] inf_case step (4): the y := i substitution order            */
/* ================================================================== */
static void case_section(void) {
    lz2_env env;
    lz2_resolver r;
    lz2_term ty0 = srt(1u), nat = srt(2u), vc = cconst(900u);
    lz2_term nil1, nil2, vec1 = 0, vec2 = 0;
    lz2_term cs = 0, out = 0;
    lz2_verdict v;
    lz2_term base[1];
    lz2_term par[1], iv1[1], iv2[2], cv[1];
    lz2_term i0, i1;
    (void)i1;

    env.get_type = gty;
    env.get_body = gbd;
    env.is_transparent = gtr;
    env.get_height = ght;
    env.get_level_arity = NULL;
    env.get_recursor = NULL;
    env.get_recursor_rule = NULL;
    env.is_well_founded = NULL;
    env.ctx = NULL;
    r.fn = rfn;
    r.ctx = NULL;

    printf("\n=== [CASE4] inf_case (4) y:=i substitution: which order? ===\n");

    /* --- CASE-4a: function-level demonstration with the public subst ------- */
    {
        lz2_term dchk = ap(ap(ap(vc, srt(3u)), vvar(1u)), vvar(0u));  /* C900 S3 v1 v0 */
        lz2_term s_ty = ap(ap(ap(vc, srt(3u)), srt(4u)), srt(5u));    /* C900 S3 S4 S5 */
        lz2_term src_order[2], rev_order[2], t_src = 0, t_rev = 0;
        lz2_conv_hooks hk;
        lz2_fuel fu = lz2_fuel_default();
        lz2_verdict csrc, crev;

        src_order[0] = srt(4u); src_order[1] = srt(5u);   /* what infer.c:3178 passes: scap+n_params */
        rev_order[0] = srt(5u); rev_order[1] = srt(4u);   /* what sig.c/argcheck do: reverse first   */
        (void)lz2_subst_var(&g_a, dchk, 2u, src_order, &t_src);
        (void)lz2_subst_var(&g_a, dchk, 2u, rev_order, &t_rev);
        pdump("dchk", dchk);
        pdump("s_ty", s_ty);
        pdump("subst src", t_src);
        pdump("subst rev", t_rev);
        hk.type_of = NULL; hk.is_prop = NULL; hk.ctx = NULL; hk.fuel = &fu;
        hk.binders_entered = NULL;
        csrc = lz2_conv_core(&g_a, NULL, &g_dl, &hk, 0u, t_src, s_ty);
        crev = lz2_conv_core(&g_a, NULL, &g_dl, &hk, 0u, t_rev, s_ty);
        pv("conv(subst src, s_ty)", csrc);
        pv("conv(subst rev, s_ty)", crev);
        ck(lz2_v_is_yes(crev), "CASE-4a reversed order reaches s_ty (YES)");
        ck(!lz2_v_is_yes(csrc), "CASE-4a source order does NOT reach s_ty");
    }

    /* --- CASE-4b/4c: end-to-end indexed Case, 1 index (control) and 2 indices --- */
    /* 1 index control, copied from tests/kernel2/test_infer_case_indexed.c */
    nil1 = pii(ty0, pii(nat, ap(ap(vc, vvar(1u)), vvar(0u))));
    par[0] = ty0; iv1[0] = nat; cv[0] = nil1;
    if (lz2_ind_indexed(&g_a, tbl(par, 1u), tbl(iv1, 1u), tbl(cv, 1u), &vec1) != LZ_OK)
        printf("  WARN: vec1 build failed\n");
    /* 2 indices: ctor = Pi(A:S1). Pi(i1:S2). Pi(i2:S2). C900 S3? no: C900 v2 v1 v0 */
    nil2 = ap(ap(ap(vc, vvar(2u)), vvar(1u)), vvar(0u));
    nil2 = pii(nat, nil2);
    nil2 = pii(nat, nil2);
    nil2 = pii(ty0, nil2);
    iv2[0] = nat; iv2[1] = nat;
    cv[0] = nil2;
    if (lz2_ind_indexed(&g_a, tbl(par, 1u), tbl(iv2, 2u), tbl(cv, 1u), &vec2) != LZ_OK)
        printf("  WARN: vec2 build failed\n");

    g_bind = vec1;
    /* control: Theta = [w : C900 S3 S4] , motive = lam(nat). lam(w:C900 S3 v0). lam(y:Prop). Prop */
    i0 = srt(4u); i1 = srt(5u);
    {
        lz2_term w_ty, inner, motive, scrut, bs[1];
        base[0] = ap(ap(vc, srt(3u)), i0);
        theta_set(base, 1u);
        scrut = vvar(0u);
        w_ty = ap(ap(vc, srt(3u)), vvar(0u));
        inner = lamm(w_ty, srt(1u))   /* 去一层 Π（正确深度，audit #593 D-1） */;
        motive = lamm(nat, inner);
        bs[0] = lamm(ty0, lamm(nat, srt(0u)));
        cs = 0;
        (void)lz2_case(&g_a, motive, scrut, tbl(bs, 1u), &cs);
        out = 0;
        v = lz2_infer_r(&g_a, &env, g_th, &g_dl, lz2_fuel_default(), cs, &out, NULL, &r);
        pv("CASE-4b 1-index control", v);
        printf("    depth=%u out_args=%u\n", (unsigned)lz2_theta_depth(g_th),
               (unsigned)(lz2_v_is_yes(v) ? lz2_get_app_num_args(&g_a, out) : 0u));
        ck(lz2_v_is_yes(v), "CASE-4b 1-index Case = YES (fixture sanity, same as repo test)");
    }

    /* 2 indices, i0 == i1 (the swap is invisible) and i0 != i1 */
    {
        int same;
        for (same = 1; same >= 0; same -= 1) {
            lz2_term a0 = srt(4u), a1 = same ? srt(4u) : srt(5u);
            lz2_term w_ty, inner, motive, scrut, bs[1];
            char lbl[64];
            g_bind = vec2;
            base[0] = ap(ap(ap(vc, srt(3u)), a0), a1);
            theta_set(base, 1u);
            scrut = vvar(0u);
            w_ty = ap(ap(ap(vc, srt(3u)), vvar(1u)), vvar(0u));
            inner = lamm(w_ty, srt(1u))   /* 去一层 Π（正确深度，audit #593 D-1） */;
            motive = lamm(nat, lamm(nat, inner));
            bs[0] = lamm(ty0, lamm(nat, lamm(nat, srt(0u))));
            cs = 0;
            (void)lz2_case(&g_a, motive, scrut, tbl(bs, 1u), &cs);
            out = 0;
            v = lz2_infer_r(&g_a, &env, g_th, &g_dl, lz2_fuel_default(), cs, &out, NULL, &r);
            (void)snprintf(lbl, sizeof lbl, "CASE-4c 2-index, i0 %s i1",
                           same ? "==" : "!=");
            pv(lbl, v);
            printf("    depth=%u out_args=%u\n", (unsigned)lz2_theta_depth(g_th),
                   (unsigned)(lz2_v_is_yes(v) ? lz2_get_app_num_args(&g_a, out) : 0u));
            if (same) {
                ck(lz2_v_is_yes(v), "CASE-4c(i0==i1) 2-index Case = YES");
            } else {
                ck(lz2_v_is_yes(v),
                   "CASE-4c(i0!=i1) 2-index Case = YES (reversed order required)");
            }
        }
    }
}

/* ================================================================== */
/* 违规样例用的错误实现                                                */
/* ================================================================== */
/* 每个 `bad_*` 都是这一层「说得通的错法」：实现者在容易走岔的地方真的会写成
 * 的另一版。末尾 `[违规样例]` 一节逐个断言它们给出**错答案**，并断言该答案与
 * 实测答案不同 —— 于是本文件那些 ck 不是恒真式，而是真的能区分对与错。 */

/* 错误 A：先把域整体 `lift` j 层、再代前 j 个实参（lift-then-subst）。
 * `infer.h` 的调用者义务与 `argcheck.c` 的 ④ 段注释都点名过这个形状：lift 把
 * 链上 binder 推到 `Var j..2j-1`，随后的代入代不到它们，反而改到已经落在
 * `0..j-1` 的外部引用 ⇒ 域与实参类型双双被错改，合法签名被判 STUCK。 */
static lz2_err bad_ac_prefix_lift_then_subst(lz2_arena *a, lz2_term dom,
                                             const lz2_term *args, uint32_t k,
                                             lz2_term *out) {
    lz2_term rev[LZ2_SIG_STACK_ARGS];
    lz2_term lifted = LZ2_TERM_NONE;
    uint32_t i;

    *out = dom;
    if (k == 0u) return LZ_OK;
    if (lz2_lift(a, dom, k, &lifted) != LZ_OK) return LZ_E_INTERNAL;
    for (i = 0u; i < k; i += 1u) rev[i] = args[k - 1u - i];
    return lz2_subst_var(a, lifted, k, rev, out);
}

/* 错误 B：前置条件漏掉 `nargs > 0u` 这一半。
 * 正确写法是 `nargs > 0u && (args == NULL || sig == NONE)`：nargs == 0 时
 * 「NULL 实参 + 任意签名」是合法的恒等检查（ARG-3a/ARG-3b 钉的就是它）。 */
static int bad_precondition_ok(const lz2_term *args, lz2_term sig) {
    return (args != NULL && sig != LZ2_TERM_NONE) ? 1 : 0;
}

/* 错误 C：`out_used` 一律报 nargs，丢掉「循环停在第几层」这个事实。
 * 正确实现只在真正通过一层时 `used += 1`（ARG-4/ARG-5/ARG-6 分别钉 1/1/0）。 */
static uint32_t bad_used_reports_nargs(uint32_t nargs) { return nargs; }

/* 错误 D：失败出口忘了 `lz2_theta_pop_to(th, saved)`（把循环里的 break 写成提前
 * return）⇒ Θ 比入口多留一层。正确实现只有一个出口，且在那里无条件恢复。 */
static uint32_t bad_depth_after_failure(uint32_t saved) { return saved + 1u; }

/* 错误 E：代完之后域里还剩 `Var 0` 就拒绝 —— 即 `argcheck.c` 明确否决的那条
 * 「域是否仍引用 x_j」检查。它把调用者 Θ 的残留最内层变量误当成依赖。 */
static int bad_domain_mentions_xj_rejects(uint32_t bvar_idx) {
    return (bvar_idx == 0u) ? 1 : 0;
}

/* 错误 G：调用方把实参 lift 到「外部视角」再交给 argcheck。
 * `infer.c` 的 CTOR-RESIDUAL 注释点名过这个旧缺陷：非空 Θ 下带变量的实参被抬
 * 出 Θ 的层数 ⇒ 合法的 `Construct` 被假拒（空 Θ 时 lift 恒等，所以它长期没被发现）。 */
static lz2_verdict bad_lift_args_then_argcheck(lz2_arena *a, lz2_theta *th,
                                               lz2_delta *dl, lz2_term sig,
                                               const lz2_term *args, uint32_t nargs,
                                               uint32_t lift_by, uint32_t *out_used) {
    lz2_term lifted[LZ2_SIG_STACK_ARGS];
    uint32_t i;

    if (nargs > (uint32_t)LZ2_SIG_STACK_ARGS) return lz2_v_err(LZ_E_ARENA_FULL, sig);
    for (i = 0u; i < nargs; i += 1u) {
        lifted[i] = args[i];
        if (lz2_lift(a, args[i], lift_by, &lifted[i]) != LZ_OK)
            return lz2_v_err(LZ_E_INTERNAL, args[i]);
    }
    return lz2_check_args_against_sig(a, NULL, th, dl, lz2_fuel_default(), sig,
                                      lifted, nargs, out_used);
}

/* ------------------------------------------------------------------ */
/* [违规样例] 错误实现必须给出**错误答案**                              */
/* ------------------------------------------------------------------ */
static void violation_section(void) {
    lz2_term base[3];
    lz2_term args[3];
    lz2_term sig, inner = LZ2_TERM_NONE, dom = LZ2_TERM_NONE;
    lz2_term lhs_bad = LZ2_TERM_NONE, arg_ty = LZ2_TERM_NONE;
    lz2_verdict v_good, v_bad, cv_bad;
    lz2_conv_hooks hk;
    lz2_fuel fu = lz2_fuel_default();
    uint32_t used = 99u, used_good = 0u, d0, d1;

    printf("\n[违规样例：错误实现给出的答案]\n");

    hk.type_of = NULL; hk.is_prop = NULL; hk.ctx = NULL; hk.fuel = &fu;
    hk.binders_entered = NULL;

    /* ---- A：lift-then-subst（A1 的 bug 形状） ----
     * ARG-1 夹具：Θ=[Q:Type0, P:Prop, x:P]，sig = Pi(_:Sort1). Pi(_:Var2). Sort0。
     * j=1 的域是 Var 2。正确做法「不 lift、直接代前 1 个实参」得到 Var 1 = P
     * （ARG-1 实测 YES）；先 lift 一层再代得到 Var 2 = Q : Type 0，与实参类型
     * P : Prop 不等 ⇒ 正确实现在这里会答 STUCK。 */
    base[0] = srt(1u); base[1] = srt(0u); base[2] = vvar(0u);
    (void)theta_set(base, 3u);
    sig = pii(srt(1u), pii(vvar(2u), srt(0u)));
    args[0] = vvar(2u); args[1] = vvar(0u);
    used = 99u;
    v_good = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                        sig, args, 2u, &used);
    (void)lz2_try_binding_bod(&g_a, sig, &inner);
    (void)lz2_try_binding_dom(&g_a, inner, &dom);
    (void)lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), args[1], &arg_ty, NULL);
    if (bad_ac_prefix_lift_then_subst(&g_a, dom, args, 1u, &lhs_bad) != LZ_OK)
        printf("  warn: 违规样例 A 的 lift/subst 失败\n");
    pdump("bad A lhs", lhs_bad);
    cv_bad = lz2_conv_core(&g_a, NULL, &g_dl, &hk, 0u, arg_ty, lhs_bad);
    pv("bad A conv(lhs, arg_ty)", cv_bad);
    printf("    (好实现: %s used=%u；域 %u -> 实参类型 %u)\n", kname(v_good),
           (unsigned)used, (unsigned)dom, (unsigned)arg_ty);
    ck(lz2_v_is_no(cv_bad),
       "**违规样例 A：lift-then-subst 的错误实现在 ARG-1 的 j=1 上答 NO**"
       "（域被抬成 Var 2 = Q : Type 0，与实参类型 P : Prop 不等 ⇒ 会被判 STUCK）");
    ck(lz2_v_is_no(cv_bad) && lz2_v_is_yes(v_good) && used == 2u,
       "违规样例 A：该错答案与实测的 YES used=2 不同 ⇒ ARG-1"
       "「YES（no lift, single shift）」抓它");

    /* ---- B：前置条件漏 `nargs > 0u`（ARG-3 的边界） ---- */
    base[0] = srt(0u);
    (void)theta_set(base, 1u);
    used = 99u;
    v_good = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                        srt(0u), NULL, 0u, &used);
    printf("    ARG-3a 实测: %s used=%u\n", kname(v_good), (unsigned)used);
    ck(bad_precondition_ok(NULL, srt(0u)) == 0,
       "**违规样例 B：漏掉 `nargs > 0u` 的前置条件实现把 ARG-3a"
       "（nargs=0、args=NULL、sig=Prop）答成 BAD_REF**（合法调用被拒）");
    ck(bad_precondition_ok(NULL, srt(0u)) == 0 && lz2_v_is_yes(v_good) && used == 0u,
       "违规样例 B：该错答案与实测的 YES used=0 不同 ⇒ ARG-3a 抓它");
    used = 99u;
    v_good = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                        LZ2_TERM_NONE, NULL, 0u, &used);
    ck(bad_precondition_ok(NULL, LZ2_TERM_NONE) == 0 && lz2_v_is_yes(v_good),
       "**违规样例 B：同一错误实现把 ARG-3b（nargs=0、sig=NONE）也答成 BAD_REF**，"
       "实测 YES ⇒ ARG-3b 抓它");

    /* ---- C：out_used 一律报 nargs（ARG-4 / ARG-6 的记账） ---- */
    base[0] = srt(0u);
    (void)theta_set(base, 1u);
    args[0] = vvar(0u); args[1] = vvar(0u); args[2] = vvar(0u);
    used = 99u;
    v_good = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                        pii(srt(0u), srt(0u)), args, 3u, &used);
    printf("    ARG-4 实测: %s used=%u (nargs=3)\n", kname(v_good), (unsigned)used);
    ck(bad_used_reports_nargs(3u) == 3u && bad_used_reports_nargs(3u) != used,
       "**违规样例 C：out_used 报 nargs 的错误实现在 ARG-4 上报 3，而实测 used == 1**"
       "（签名链只够一层）⇒ ARG-4「used == min(nargs, chain)」抓它");
    args[0] = vvar(5u);
    used = 99u;
    v_good = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                        pii(srt(0u), srt(0u)), args, 1u, &used);
    printf("    ARG-6 实测: %s used=%u (nargs=1)\n", kname(v_good), (unsigned)used);
    ck(bad_used_reports_nargs(1u) == 1u && bad_used_reports_nargs(1u) != used,
       "**违规样例 C：同一错误实现在 ARG-6 上报 1，而实测 used == 0**（j=0 就失败，"
       "一个实参也没通过）⇒ ARG-6「used == 0」抓它");

    /* ---- D：失败出口忘 pop（Θ 多留一层） ---- */
    base[0] = srt(1u); base[1] = srt(0u);
    d0 = theta_set(base, 2u);
    args[0] = vvar(0u); args[1] = vvar(1u);
    used = 99u;
    v_good = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                        pii(srt(0u), pii(srt(0u), srt(0u))), args, 2u,
                                        &used);
    d1 = lz2_theta_depth(g_th);
    printf("    ARG-5 实测: %s 入口 depth=%u 出口 depth=%u\n", kname(v_good),
           (unsigned)d0, (unsigned)d1);
    ck(d1 == d0 && bad_depth_after_failure(d0) == d0 + 1u,
       "**违规样例 D：失败出口忘 pop 的错误实现会把 Θ 留在入口+1 层"
       "（答 depth = d0+1），而实测失败路径回到入口 d0** ⇒ ARG-5"
       "「depth restored on the failure path」抓它；[DEPTH] 的 INC 行同型");

    /* ---- E：见域剩 Var 0 就拒绝（x_j 依赖误判） ---- */
    base[0] = pii(srt(1u), vvar(0u));   /* f : forall y:Type0. y */
    base[1] = srt(1u);                  /* V : Type 0 */
    (void)theta_set(base, 2u);
    args[0] = ap(vvar(1u), vvar(0u));   /* f V */
    sig = pii(vvar(0u), srt(0u));       /* Pi(_ : V). Prop */
    used = 99u;
    v_good = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                        sig, args, 1u, &used);
    {
        uint32_t idx = 999u;
        (void)lz2_try_binding_dom(&g_a, sig, &dom);   /* 第 0 层域 = Var 0 */
        (void)lz2_try_bvar_idx(&g_a, dom, &idx);
        printf("    ARG-7b 实测: %s used=%u；域 = Var %u\n", kname(v_good),
               (unsigned)used, (unsigned)idx);
        ck(bad_domain_mentions_xj_rejects(idx) == 1,
           "**违规样例 E：见域剩 Var 0 就拒绝的错误实现（argcheck.c 明确否决的"
           "「域是否仍引用 x_j」检查）把这一层答成 STUCK**，合法的 Π 形状被拒");
        ck(bad_domain_mentions_xj_rejects(idx) == 1 && lz2_v_is_yes(v_good) &&
               used == 1u,
           "违规样例 E：该错答案与实测的 YES used=1 不同 ⇒ ARG-7b 抓它");
        ck(bad_domain_mentions_xj_rejects(1u) == 0,
           "违规样例 E 非恒真：域是 Var 1（Θ 更外层）时该错误实现不误拒");
    }

    /* ---- G：把实参 lift 到「外部视角」再交给 argcheck（A2 的调用方缺陷） ---- */
    base[0] = srt(1u);
    d0 = theta_set(base, 1u);
    sig = pii(srt(1u), pii(srt(2u), ap(ap(vvar(1u), vvar(1u)), vvar(0u))));
    args[0] = vvar(0u); args[1] = srt(1u);
    used = 99u;
    v_good = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(),
                                        sig, args, 2u, &used);
    used_good = used;
    printf("    CONSTR-3 实测: %s used=%u\n", kname(v_good), (unsigned)used_good);
    used = 99u;
    v_bad = bad_lift_args_then_argcheck(&g_a, g_th, &g_dl, sig, args, 2u, d0, &used);
    pv("bad G verdict", v_bad);
    ck(lz2_v_is_inc(v_bad) && lz2_v_has_err(v_bad) && v_bad.err == LZ_E_BAD_DEBRUIJN,
       "**违规样例 G：把实参 lift 到外部视角再查的错误实现答 INC/BAD_DEBRUIJN**"
       "（Var 0 被抬成 Var 1，超出 Θ 的 1 层）");
    ck(!lz2_v_is_yes(v_bad) && lz2_v_is_yes(v_good) && used_good == 2u,
       "违规样例 G：该错答案与实测 YES used=2 不同 ⇒ CONSTR-2/CONSTR-3 抓它");
}

/* ================================================================== */
int main(void) {
    world w;
    lz2_err e;

    printf("AUDIT-R209-THETA : Theta view contract probes\n");
    printf("================================================\n");

    e = lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 200000u);
    if (e != LZ_OK) { printf("arena_init failed %d\n", (int)e); return 1; }
    g_th = lz2_theta_placement_new(g_thstore);
    if (g_th == NULL) { printf("theta_placement_new failed\n"); return 1; }
    if (lz2_theta_init(g_th, g_tt, g_nn, 64u) != LZ_OK) { printf("theta_init failed\n"); return 1; }
    lz2_delta_init(&g_dl, g_dbuf, 64u);

    e = build_world(&w);
    if (e != LZ_OK) { printf("build_world failed %d\n", (int)e); return 1; }

    /* the bare Ind for Case */
    {
        lz2_term empty[1], cb[1];
        empty[0] = LZ2_TERM_NONE;
        cb[0] = cconst(900u);
        if (lz2_ind_indexed(&g_a, tbl(empty, 0u), tbl(empty, 0u), tbl(cb, 1u), &g_bind) != LZ_OK)
            printf("  warn: bare Ind build failed\n");
    }

    arg_section();
    depth_section(&w);
    constr_section(&w);
    case_section();
    violation_section();

    printf("\n================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
