/* test_ind_arity.c -- the inductive's arity (`Ind.d`) as a first-class declaration
 *
 * ## Why this exists
 *
 * A standard CIC inductive declaration has five parts: name, parameters, indices,
 * **arity** (a term whose codomain is a `Sort`) and constructors. The `Ind` node used to
 * carry only the last three tables, so:
 *
 *   · `zero : Nat` has a bare `Ind` as its type, and inferring `Nat`'s universe had to be
 *     derived from ctor domains -- from nothing, for a nullary family;
 *   · a zero-constructor inductive (`Empty : Type :=`) was not representable at all;
 *   · an eliminator's type could not be written, because there was no arity to refer to.
 *
 * `Ind.d` is that arity. `lz2_ind_decl` writes it; `lz2_ind` leaves it `LZ2_TERM_NONE`
 * (byte-for-byte the old behaviour).
 *
 * ## What is pinned
 *
 *   1  `Nat` declared with `arity = Sort 1`: `infer` says YES and the type is `Sort 1`
 *   2  a zero-ctor inductive: declared -- constructible, wellformed, `infer` YES at the
 *      declared level; undeclared -- constructible, `infer` INC/CUT_LEVEL (NOT a vacuous
 *      `Sort 0`), and not wellformed (it is indistinguishable from a half-built node)
 *   3  two inds with different arity are not structurally equal; same arity + different
 *      nodes ARE equal (arity is compared as a term, not by handle)
 *   4  `d == NONE` keeps the old behaviour (`Bool`-shaped `Ind` infers `Sort 0`), and every
 *      non-`Ind` tag writes `d == 0`
 *   5  `lz2_arena_invariant` rejects a bad `d`: a non-`Ind` tag with `d != 0`, and an `Ind`
 *      whose `d` is its own handle or out of range
 *   6  rebuilding (`lift`, i.e. `rewrite`) carries `d` through unchanged
 *
 * ## Deliberately NOT pinned here
 *
 *   The eliminator's type rule. Arity is what it will be derived from, but deriving it is
 *   the front-end/recursor work described in the report; this criterion pins only that the
 *   declaration now HAS an arity and that inference uses it.
 */
#include "infer.h"
#include "subst.h"
#include "term.h"

#include <stdio.h>

#define BUFSZ LZ2_ARENA_MIN(60000u)

static _Alignas(16) unsigned char g_buf[BUFSZ];
static _Alignas(16) unsigned char g_bbuf[LZ2_ARENA_MIN(256u)];
static _Alignas(8) unsigned char g_th_buf[8192];
static lz2_term g_th_types[64];
static lz2_term g_th_names[64];
static lz2_arena g_a;
static lz2_arena g_b;
static lz2_theta *g_th;
static lz2_term g_out;

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

static lz2_verdict inf(lz2_term t)
{
    lz2_delta d;
    uint32_t db[16];

    lz2_delta_init(&d, db, 16u);
    return lz2_infer(&g_a, NULL, g_th, &d, lz2_fuel_default(), t, &g_out, NULL);
}

/* 一张表（`n == 0` ⇒ 空表）。表属于 `g_a`。 */
static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    t.owner = NULL;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    }
    return t;
}

int main(void)
{
    lz2_term s0 = 0, s1 = 0, s2 = 0;
    lz2_term ph = 0, nat = 0;
    lz2_term v[2];
    lz2_err e = LZ_OK;
    lz2_verdict vd;
    uint32_t lv = 0u;

    if (lz2_arena_init(&g_a, g_buf, BUFSZ, 60000u) != LZ_OK) return 2;
    g_th = lz2_theta_placement_new(g_th_buf);
    if (g_th == NULL) return 2;
    if (lz2_theta_init(g_th, g_th_types, g_th_names, 64u) != LZ_OK) return 2;

    ck(lz2_sort(&g_a, 0u, &s0) == LZ_OK, "setup: Sort 0");
    ck(lz2_sort(&g_a, 1u, &s1) == LZ_OK, "setup: Sort 1");
    ck(lz2_sort(&g_a, 2u, &s2) == LZ_OK, "setup: Sort 2");

    /* ================================================================ *
     * 1: `Nat` with a declared arity
     * ================================================================ *
     *
     * The ctor table entry has to be an `Ind` node, and it must exist BEFORE the node it
     * is a constructor of. A true self-reference needs the backfill API, which cannot
     * declare an arity (see the report); the shape that matters for inference is "the
     * signature tail is a bare `Ind`". So: a placeholder family `ph` whose tail is
     * `Sort 0`, then `Nat_decl` whose ctor tail is `ph`.
     */
    {
        v[0] = s0;
        e = lz2_ind(&g_a, tbl(NULL, 0u), tbl(NULL, 0u), tbl(v, 1u), &ph);
        ck(e == LZ_OK && ph != 0, "setup: 占位归纳 Ind(ctors=[Sort 0]) 可建");

        v[0] = ph;
        e = lz2_ind_decl(&g_a, s1, tbl(NULL, 0u), tbl(NULL, 0u), tbl(v, 1u), &nat);
        ck(e == LZ_OK && nat != 0, "setup: Ind_decl(arity=Sort 1, ctors=[ph]) 可建");
    }
    {
        lz2_term ar = LZ2_TERM_NONE;

        ck(lz2_try_ind_arity(&g_a, nat, &ar) == LZ_OK && ar == s1,
           "1: lz2_try_ind_arity 读回写入的 arity");
        ck(lz2_ind_wellformed(&g_a, nat) == LZ_OK, "1: 声明型 Nat 形状合法");

        vd = inf(nat);
        ck(vd.kind == LZ2_V_YES && !lz2_v_has_err(vd),
           "**1: 带 arity 的 Nat 被 infer 判 YES**");
        ck(lz2_try_sort_level(&g_a, g_out, &lv) == LZ_OK && lv == 1u,
           "**1: 推断出的类型是 Sort 1（不是 Sort 0）**");
    }

    /* ================================================================ *
     * 2a: zero constructors WITH arity -- `Empty : Type :=`
     * ================================================================ */
    {
        lz2_term empty_decl = 0;
        lz2_term ar = LZ2_TERM_NONE;

        e = lz2_ind_decl(&g_a, s1, tbl(NULL, 0u), tbl(NULL, 0u),
                         tbl(NULL, 0u), &empty_decl);
        ck(e == LZ_OK && empty_decl != 0, "**2a: 零构造子（带 arity）可构造**");
        ck(lz2_try_ind_arity(&g_a, empty_decl, &ar) == LZ_OK && ar == s1,
           "2a: arity 读回");
        ck(lz2_ind_wellformed(&g_a, empty_decl) == LZ_OK,
           "**2a: 声明型 Empty 形状合法**（未声明的空表才是不完整）");
        vd = inf(empty_decl);
        ck(vd.kind == LZ2_V_YES && !lz2_v_has_err(vd),
           "**2a: 声明型 Empty 的 infer = YES**");
        ck(lz2_try_sort_level(&g_a, g_out, &lv) == LZ_OK && lv == 1u,
           "**2a: 宇宙来自 arity 的共域（Sort 1），不是空 join 的 Sort 0**");

        e = lz2_ind_decl(&g_a, s2, tbl(NULL, 0u), tbl(NULL, 0u),
                         tbl(NULL, 0u), &empty_decl);
        ck(e == LZ_OK && empty_decl != 0, "2a: 同一形状、arity = Sort 2 也可建");
        vd = inf(empty_decl);
        ck(vd.kind == LZ2_V_YES &&
           lz2_try_sort_level(&g_a, g_out, &lv) == LZ_OK && lv == 2u,
           "2a: arity 换成 Sort 2 ⇒ 宇宙跟着变（arity 是权威，不是估计）");
    }

    /* ================================================================ *
     * 2b: zero constructors WITHOUT arity -- constructible, NOT inferable
     * ================================================================ */
    {
        lz2_term empty_u = 0;

        e = lz2_ind(&g_a, tbl(NULL, 0u), tbl(NULL, 0u), tbl(NULL, 0u), &empty_u);
        ck(e == LZ_OK && empty_u != 0,
           "**2b: 未声明 arity 的零构造子也可以构造**（构造器只判形状）");
        vd = inf(empty_u);
        ck(vd.kind == LZ2_V_INC && vd.cut == LZ2_CUT_LEVEL,
           "**2b: 未声明 arity ⇒ infer 给 INC/CUT_LEVEL**（空 join 不是 Prop 的证据）");
        ck(lz2_ind_wellformed(&g_a, empty_u) == LZ_E_BAD_REF,
           "2b: 它与半成品同形 ⇒ wellformed 判 BAD_REF");
        /*  `empty_u` 留在 arena 里 ⇒ 下面不能再对整个 g_a 做 invariant
         *  （它会（正确地）报 INTERNAL）。不变量测试在独立的 g_b 里做。 */
    }

    /* ================================================================ *
     * 3: arity participates in structural equality
     * ================================================================ */
    {
        lz2_term a1 = 0, a2 = 0, a3 = 0, s1b = 0;

        ck(lz2_sort(&g_a, 1u, &s1b) == LZ_OK, "setup: 第二个 Sort 1（不同句柄）");
        e = lz2_ind_decl(&g_a, s1, tbl(NULL, 0u), tbl(NULL, 0u), tbl(NULL, 0u), &a1);
        ck(e == LZ_OK, "setup: a1 (arity=Sort 1)");
        e = lz2_ind_decl(&g_a, s2, tbl(NULL, 0u), tbl(NULL, 0u), tbl(NULL, 0u), &a2);
        ck(e == LZ_OK, "setup: a2 (arity=Sort 2)");
        e = lz2_ind_decl(&g_a, s1b, tbl(NULL, 0u), tbl(NULL, 0u), tbl(NULL, 0u), &a3);
        ck(e == LZ_OK, "setup: a3 (arity=另一个 Sort 1 节点)");

        ck(lz2_struct_eq(&g_a, a1, a2) == 0,
           "**3: arity 不同 ⇒ 不结构相等**（同样三张空表也一样）");
        ck(lz2_struct_eq(&g_a, a1, a3) == 1,
           "**3: arity 结构相同但句柄不同 ⇒ 结构相等**（按项比，不按句柄）");
        {
            lz2_term u = 0;

            e = lz2_ind(&g_a, tbl(NULL, 0u), tbl(NULL, 0u), tbl(NULL, 0u), &u);
            ck(e == LZ_OK, "setup: 未声明 arity 的同形 Ind");
            ck(lz2_struct_eq(&g_a, a1, u) == 0,
               "**3: d == NONE 与 d == Sort 1 不结构相等**");
        }
    }

    /* ================================================================ *
     * 4: `d == NONE` keeps the old behaviour; other tags write `d == 0`
     * ================================================================ */
    {
        lz2_term old = 0;
        lz2_term ar = s0;   /* 非 NONE 的哨兵：读回 NONE 才能证明"未声明" */

        v[0] = ph;
        v[1] = ph;
        e = lz2_ind(&g_a, tbl(NULL, 0u), tbl(NULL, 0u), tbl(v, 2u), &old);
        ck(e == LZ_OK && old != 0, "setup: 旧形态 Ind(ctors=[ph,ph])");
        ck(lz2_try_ind_arity(&g_a, old, &ar) == LZ_OK && ar == LZ2_TERM_NONE,
           "**4: lz2_ind 写的是 d = NONE**");
        vd = inf(old);
        ck(vd.kind == LZ2_V_YES && lz2_try_sort_level(&g_a, g_out, &lv) == LZ_OK &&
           lv == 0u,
           "**4: 旧形态行为不变**（构造子全是裸 Ind ⇒ 旧路径的 Sort 0）");

        /* 其他 tag 的 d 恒 0：直接读节点字段（`struct lz2_tnode` 是公开的）。 */
        {
            lz2_term va = 0, pi = 0, lam = 0, app = 0, let = 0, cs = 0;
            lz2_term fix = 0;
            lz2_term refs[5];
            lz2_term obj = 0;

            ck(lz2_var(&g_a, 0u, &va) == LZ_OK, "setup: Var");
            ck(lz2_pi(&g_a, s0, s0, 0u, &pi) == LZ_OK, "setup: Pi");
            ck(lz2_lam(&g_a, s0, s0, 0u, &lam) == LZ_OK, "setup: Lam");
            ck(lz2_app(&g_a, pi, s0, &app) == LZ_OK, "setup: App");
            ck(lz2_letin(&g_a, s0, s0, s0, &let) == LZ_OK, "setup: LetIn");
            ck(lz2_const(&g_a, 1u, &obj) == LZ_OK, "setup: Const");
            refs[0] = s0; refs[1] = LZ2_TERM_NONE; refs[2] = LZ2_TERM_NONE;
            refs[3] = s0; refs[4] = s0;
            ck(lz2_fix(&g_a, tbl(refs, 5u), &fix) == LZ_OK, "setup: Fix");
            ck(lz2_case(&g_a, s0, ph, tbl(NULL, 0u), &cs) == LZ_OK, "setup: Case");

            ck(lz2_get(&g_a, s0) != NULL && lz2_get(&g_a, s0)->d == 0u, "4: Sort.d == 0");
            ck(lz2_get(&g_a, va) != NULL && lz2_get(&g_a, va)->d == 0u, "4: Var.d == 0");
            ck(lz2_get(&g_a, obj) != NULL && lz2_get(&g_a, obj)->d == 0u, "4: Const.d == 0");
            ck(lz2_get(&g_a, pi) != NULL && lz2_get(&g_a, pi)->d == 0u, "4: Pi.d == 0");
            ck(lz2_get(&g_a, lam) != NULL && lz2_get(&g_a, lam)->d == 0u, "4: Lam.d == 0");
            ck(lz2_get(&g_a, app) != NULL && lz2_get(&g_a, app)->d == 0u, "4: App.d == 0");
            ck(lz2_get(&g_a, let) != NULL && lz2_get(&g_a, let)->d == 0u, "4: LetIn.d == 0");
            ck(lz2_get(&g_a, cs) != NULL && lz2_get(&g_a, cs)->d == 0u, "4: Case.d == 0");
            ck(lz2_get(&g_a, fix) != NULL && lz2_get(&g_a, fix)->d == 0u, "4: Fix.d == 0");
        }
    }

    /* ================================================================ *
     * 2c: recursive `Nat` (ctor domain = self, ctor codomain = self)
     * ================================================================ *
     *
     * This is the case that used to fail at `infer(Ind)` self-recursion: the domain of
     * `S : Nat -> Nat` is `Nat`, so inferring the domain type re-entered `infer(Nat)` until
     * the depth budget ran out (INC/CUT_DEPTH). With an arity the domain's type is already
     * known (`Nat : Sort 1`) and must NOT be re-inferred.
     *
     * The construction needs the backfill API: `S`'s `Pi` node must exist after `Nat` and
     * the ctor table must contain `Nat` itself, so `lz2_ind_decl` (entries must precede the
     * node) cannot express it -- `lz2_ind_decl_begin` is the arity-carrying begin.
     */
    {
        lz2_term rnat = 0, suc = 0, ar = LZ2_TERM_NONE;

        ck(lz2_ind_decl_begin(&g_a, s1, &rnat) == LZ_OK && rnat != 0,
           "setup: 递归 Nat 的 decl_begin");
        ck(lz2_try_ind_arity(&g_a, rnat, &ar) == LZ_OK && ar == s1,
           "setup: decl_begin 写入了 arity");
        ck(lz2_pi(&g_a, rnat, rnat, 0u, &suc) == LZ_OK,
           "setup: S : Pi(Nat, Nat)（域与共域都是本节点）");
        v[0] = rnat;          /* O : Nat —— 尾是裸 Ind */
        v[1] = suc;           /* S : Nat -> Nat */
        e = lz2_ind_set_tables(&g_a, rnat, tbl(NULL, 0u), tbl(NULL, 0u),
                               tbl(v, 2u));
        ck(e == LZ_OK, "setup: 递归 Nat 的 set_tables");
        ck(lz2_ind_wellformed(&g_a, rnat) == LZ_OK, "2c: 递归 Nat wellformed");

        vd = inf(rnat);
        ck(vd.kind == LZ2_V_YES && !lz2_v_has_err(vd),
           "**2c: 递归 Nat 现在 YES**（域是自身时直接读 arity，不重新推断自己）");
        ck(lz2_try_sort_level(&g_a, g_out, &lv) == LZ_OK && lv == 1u,
           "**2c: 递归 Nat 的类型是 Sort 1**（不是 INC/CUT_DEPTH、也不是 Sort 0）");
    }

    /* ================================================================ *
     * 4b: the nullary-ctor path that must NOT regress (lead's second item)
     * ================================================================ *
     *
     * `Bool`'s ctor type is the bare `Ind` itself (self-reference via backfill), so
     * `infer(Bool)` = `Sort 0` and `Construct(Bool,0,[])` = YES. Both are old behaviour and
     * have nothing to do with arity; this pins that the arity work left them alone.
     */
    {
        lz2_term bl = 0, c0 = 0, ar = s1;

        ck(lz2_ind_begin(&g_a, &bl) == LZ_OK && bl != 0, "setup: Bool begin（未声明 arity）");
        v[0] = bl;
        e = lz2_ind_set_tables(&g_a, bl, tbl(NULL, 0u), tbl(NULL, 0u), tbl(v, 1u));
        ck(e == LZ_OK, "setup: Bool set_tables(ctors=[Bool])");
        ck(lz2_try_ind_arity(&g_a, bl, &ar) == LZ_OK && ar == LZ2_TERM_NONE,
           "4b: 回填路径的 d = NONE");
        vd = inf(bl);
        ck(vd.kind == LZ2_V_YES && lz2_try_sort_level(&g_a, g_out, &lv) == LZ_OK &&
           lv == 0u,
           "**4b: infer(Bool) 仍是 YES/Sort 0**（没有 arity 就不该变成 INC）");

        e = lz2_construct(&g_a, bl, 0u, tbl(NULL, 0u), &c0);
        ck(e == LZ_OK && c0 != 0, "setup: Construct(Bool,0,[])");
        vd = inf(c0);
        ck(vd.kind == LZ2_V_YES && g_out == bl,
           "**4b: Construct(Bool,0,[]) 仍是 YES，类型 = Bool**");
    }

    /* ================================================================ *
     * 2d: a parameterised family -- the arity is AUTHORITATIVE
     * ================================================================ *
     *
     * `List : Pi(A : Sort 1). Sort 1`, ctor `nil : Pi(A : Sort 1). List A`.
     * `infer(List)` must reproduce the arity. It must NOT become
     * `Pi(A). Sort 2` -- which is what happens if the per-ctor "whole signature" level
     * is joined into the codomain level (they are different quantities: the ctor `nil`'s
     * signature lives one level above the family's result universe).
     */
    {
        lz2_term lst = 0, ar = 0, ap = 0, cpi = 0, v0 = 0;

        ck(lz2_pi(&g_a, s1, s1, 0u, &ar) == LZ_OK,
           "setup: arity = Pi(Sort 1). Sort 1");
        ck(lz2_ind_decl_begin(&g_a, ar, &lst) == LZ_OK && lst != 0,
           "setup: 参数化归纳 decl_begin");
        ck(lz2_var(&g_a, 0u, &v0) == LZ_OK, "setup: Var 0");
        ck(lz2_app(&g_a, lst, v0, &ap) == LZ_OK, "setup: List A");
        ck(lz2_pi(&g_a, s1, ap, 0u, &cpi) == LZ_OK,
           "setup: nil : Pi(A : Sort 1). List A");
        v[0] = cpi;
        ck(lz2_ind_set_tables(&g_a, lst, tbl(&s1, 1u), tbl(NULL, 0u),
                              tbl(v, 1u)) == LZ_OK,
           "setup: set_tables(params=[Sort 1], ctors=[nil])");
        ck(lz2_ind_wellformed(&g_a, lst) == LZ_OK, "2d: 参数化归纳 wellformed");
        vd = inf(lst);
        ck(vd.kind == LZ2_V_YES && !lz2_v_has_err(vd), "**2d: 参数化归纳 YES**");
        ck(lz2_struct_eq(&g_a, g_out, ar) == 1,
           "**2d: infer(List) 逐结构等于声明的 arity**（不是 Pi(A). Sort 2）");
    }

    /* ================================================================ *
     * 6: rebuilding carries `d` (lift -> rewrite -> rw_ind -> ind_decl)
     * ================================================================ */
    {
        lz2_term vr = 0, with_arity = 0, lifted = 0;
        lz2_term ar = LZ2_TERM_NONE;

        ck(lz2_var(&g_a, 0u, &vr) == LZ_OK, "setup: Var 0（参数域里会被 lift）");
        v[0] = vr;
        e = lz2_ind_decl(&g_a, s1, tbl(v, 1u), tbl(NULL, 0u), tbl(NULL, 0u),
                         &with_arity);
        ck(e == LZ_OK && with_arity != 0, "setup: Ind_decl(params=[Var 0], arity=Sort 1)");
        e = lz2_lift(&g_a, with_arity, 1u, &lifted);
        ck(e == LZ_OK && lifted != 0 && lifted != with_arity,
           "6: 参数表真的被重建（lift 产生新句柄）");
        ck(lz2_try_ind_arity(&g_a, lifted, &ar) == LZ_OK && ar == s1,
           "**6: 重建后的 Ind 仍带同一个 arity**");
        ck(lz2_struct_eq(&g_a, with_arity, lifted) == 0,
           "6: 参数被 lift ⇒ 与原件不结构相等（证明重建路径真的走过）");
    }

    /* ================================================================ *
     * 5: the invariant rejects bad `d` (independent arena)
     * ================================================================ */
    {
        lz2_term ct = 0, ind = 0;
        struct lz2_tnode *raw = NULL;
        lz2_table ep, ei, ec;

        if (lz2_arena_init(&g_b, g_bbuf, sizeof g_bbuf, 256u) != LZ_OK) {
            printf("  FAIL  setup: 独立 arena 初始化\n");
            g_fail += 1;
        } else {
            ep.mark = 0u; ep.head = 0u; ep.owner = &g_b;
            ei.mark = 0u; ei.head = 0u; ei.owner = &g_b;
            ec.mark = 0u; ec.head = 0u; ec.owner = &g_b;
            (void)lz2_table_new(&g_b, &ep);
            (void)lz2_table_new(&g_b, &ei);
            (void)lz2_table_new(&g_b, &ec);

            ck(lz2_sort(&g_b, 0u, &ct) == LZ_OK, "setup: 独立 arena 的 Sort 0");
            (void)lz2_fill(&g_b, &ec, (uint32_t)ct);
            e = lz2_ind_decl(&g_b, ct, ep, ei, ec, &ind);
            ck(e == LZ_OK && ind != 0, "setup: 独立 arena 的 Ind（arity = Sort 0）");
            ck(lz2_arena_invariant(&g_b) == LZ_OK, "5: 干净 arena 的 invariant OK");

            /* 违规 A：非 Ind 的 tag 写了 d */
            raw = &g_b.terms[ct - 1u];
            ck(raw->tag == (uint8_t)LZ2_T_SORT && raw->d == 0u, "5: Sort.d 初始为 0");
            raw->d = 1u;
            ck(lz2_arena_invariant(&g_b) == LZ_E_INTERNAL,
               "**5: 非 Ind 的 d != 0 ⇒ invariant 判 INTERNAL**");
            raw->d = 0u;
            ck(lz2_arena_invariant(&g_b) == LZ_OK, "5: 恢复后 invariant 又 OK");

            /* 违规 B：Ind 的 d 指向自己（不严格小于本节点） */
            raw = &g_b.terms[ind - 1u];
            ck(raw->d == (uint32_t)ct, "5: Ind.d 记录的是 arity 句柄");
            raw->d = (uint32_t)ind;
            ck(lz2_arena_invariant(&g_b) == LZ_E_INTERNAL,
               "**5: Ind.d == 自己 ⇒ invariant 判 INTERNAL**");
            raw->d = 999999u;
            ck(lz2_arena_invariant(&g_b) == LZ_E_INTERNAL,
               "**5: Ind.d 越界 ⇒ invariant 判 INTERNAL**");
            raw->d = (uint32_t)ct;
            ck(lz2_arena_invariant(&g_b) == LZ_OK, "5: 恢复 arity 后 invariant OK");
        }
    }

    /* ================================================================ *
     * 7: `lz2_ind_decl` 的前置条件（坏 arity 不进 arena）
     * ================================================================ */
    {
        lz2_term bad = 0;

        e = lz2_ind_decl(&g_a, 999999u, tbl(NULL, 0u), tbl(NULL, 0u),
                         tbl(NULL, 0u), &bad);
        ck(e == LZ_E_BAD_REF && bad == 0,
           "**7: arity 句柄越界 ⇒ BAD_REF**（前向/自引用与表元同一条）");
        e = lz2_ind_decl(&g_a, LZ2_TERM_NONE, tbl(NULL, 0u), tbl(NULL, 0u),
                         tbl(NULL, 0u), &bad);
        ck(e == LZ_OK && bad != 0,
           "7: arity = NONE 合法，等价于 lz2_ind（未声明）");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
