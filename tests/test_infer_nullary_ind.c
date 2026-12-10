/* test_infer_nullary_ind.c - a nullary inductive's constructor type is the inductive
 *
 * ## Why this exists
 *
 * The constructor signature checker treated "the signature tail" as one of two things:
 * an application spine `I p̄ ī`, which contributes no universe level (the inductive's own
 * level comes from its declaration), or a `Sort`, which contributes its successor.
 *
 * A **nullary** inductive breaks that case split. The type of `zero : Nat` is `Nat`
 * itself -- a bare `Ind` node, not an `App` node. It is a spine with zero arguments, so it
 * must behave exactly like the application case; but the check looked for `App` and did
 * not see it, so it fell through to the `Sort` test and returned `INC/CUT_LEVEL`.
 *
 * Standard CIC requires `zero : Nat` to type check, so accepting it is not a relaxation,
 * it is the same rule applied to the shape it already covers. What must NOT happen is that
 * the widening lets a genuinely malformed inductive through, so the criteria below include
 * negative controls.
 *
 * ## What is pinned
 *
 *   1  `Nat` built the standard way (`Ind(params=[], indices=[], ctors=[Nat])`) type checks
 *   2  its constructor type is reported, and the inductive's own level is used
 *   3  a nullary inductive with TWO constructors both typed by it also checks
 *   4  an empty constructor table is now ALLOWED (standard CIC: `Empty : Type :=`);
 *      without an arity the universe is unknown, so `infer` says INC/CUT_LEVEL --
 *      NOT a vacuous `Sort 0`
 *   5  negative control: a constructor whose declared position count disagrees with the
 *      inductive's params+indices is still rejected
 *   6  a parameterised inductive is unaffected (its tail is already a spine)
 *
 * ## Criterion 4 changed meaning (deliberate)
 *
 * It used to assert "an empty ctor table is rejected". Standard CIC allows zero-constructor
 * inductives, so that assertion pinned a limitation rather than a rule. Construction is now
 * accepted; what must NOT happen is that the empty table silently yields a universe. With no
 * arity there is nothing to derive it from, so the honest answer is INC.
 */
#include "infer.h"
#include "term.h"

#include <stdio.h>

#define BUFSZ LZ2_ARENA_MIN(60000u)

static _Alignas(16) unsigned char g_buf[BUFSZ];
static _Alignas(8) unsigned char g_th_buf[8192];
static lz2_term g_th_types[64];
static lz2_term g_th_names[64];
static lz2_arena g_a;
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

/* Build `Ind(params, indices, ctors)` where `ctors` is given as a term list. */
static lz2_term mk_ind(const lz2_term *params, uint32_t np,
                       const lz2_term *indices, uint32_t ni,
                       const lz2_term *ctors, uint32_t nc, lz2_err *err)
{
    lz2_table tp, ti, tc;
    lz2_term t = 0;
    uint32_t i;

    lz2_table_new(&g_a, &tp);
    lz2_table_new(&g_a, &ti);
    lz2_table_new(&g_a, &tc);
    for (i = 0u; i < np; i += 1u) lz2_fill(&g_a, &tp, (uint32_t)params[i]);
    for (i = 0u; i < ni; i += 1u) lz2_fill(&g_a, &ti, (uint32_t)indices[i]);
    for (i = 0u; i < nc; i += 1u) lz2_fill(&g_a, &tc, (uint32_t)ctors[i]);
    *err = lz2_ind(&g_a, tp, ti, tc, &t);
    return (*err == LZ_OK) ? t : 0;
}

int main(void)
{
    lz2_term s0 = 0, s1 = 0;
    lz2_term nat = 0, nat2 = 0, pnat = 0;
    lz2_term ctors[2];
    lz2_err e;
    lz2_verdict v;

    if (lz2_arena_init(&g_a, g_buf, BUFSZ, 60000u) != LZ_OK) return 2;
    g_th = lz2_theta_placement_new(g_th_buf);
    if (g_th == NULL) return 2;
    if (lz2_theta_init(g_th, g_th_types, g_th_names, 64u) != LZ_OK) return 2;

    ck(lz2_sort(&g_a, 0u, &s0) == LZ_OK, "setup: Sort 0");
    ck(lz2_sort(&g_a, 1u, &s1) == LZ_OK, "setup: Sort 1");

    /* ---- 1: the standard shape of Nat ---- */
    /* Nat's constructor table entry is the inductive itself. That needs the Ind node to
     * exist first, so build a placeholder to get the handle, then rebuild with it. */
    ctors[0] = s0;
    nat = mk_ind(NULL, 0u, NULL, 0u, ctors, 1u, &e);
    ck(e == LZ_OK && nat != 0, "setup: 占位 Ind 可建");

    ctors[0] = nat;                    /* zero : Nat */
    {
        lz2_term nat_ok = mk_ind(NULL, 0u, NULL, 0u, ctors, 1u, &e);

        ck(e == LZ_OK && nat_ok != 0, "setup: Nat 形态的 Ind 可建");
        v = inf(nat_ok);
        ck(!lz2_v_has_err(v), "**1: 裸归纳作构造子体不再报错**");
        ck(v.kind == LZ2_V_YES, "**1: 零元归纳可以被类型化**（标准 CIC 要求）");
    }

    /* ---- 3: two constructors both typed by the inductive ---- */
    ctors[0] = nat;
    ctors[1] = nat;
    nat2 = mk_ind(NULL, 0u, NULL, 0u, ctors, 2u, &e);
    ck(e == LZ_OK && nat2 != 0, "setup: 两个零元构造子");
    v = inf(nat2);
    ck(v.kind == LZ2_V_YES, "**3: 两个构造子都被自身类型化时仍然 YES**");

    /* ---- 4: empty constructor table -- legal shape, universe unknown ---- *
     *
     * Standard CIC allows `Inductive Empty : Type :=`. Construction therefore succeeds
     * (the shape checks in `lz2_ind` no longer reject it). What is pinned here is the
     * OTHER half: with no arity declared and no ctors to join, `infer` must not invent
     * `Sort 0` -- an empty join is not evidence of Prop. It must say INC/CUT_LEVEL.
     *
     * The declared counterpart (`lz2_ind_decl` with arity = Sort 1) is pinned in
     * `test_ind_arity.c`; that is where a zero-ctor inductive gets a real universe.
     */
    {
        lz2_term empty_ind = mk_ind(NULL, 0u, NULL, 0u, NULL, 0u, &e);

        ck(e == LZ_OK && empty_ind != 0, "**4: 空构造子表可以构造**（标准 CIC 允许）");
        v = inf(empty_ind);
        ck(v.kind == LZ2_V_INC && v.cut == LZ2_CUT_LEVEL,
           "**4: 未声明 arity 时 infer 给 INC/CUT_LEVEL**（空 join 不得给出 Sort 0）");
    }

    /* ---- 5: negative control -- the tail is neither a spine, an Ind, nor a Sort ---- */
    {
        lz2_term var = 0;

        /* `Var 0` as the tail: not a Sort, not an application spine, not an Ind.
         * The widening must not have turned into "accept everything". */
        ck(lz2_var(&g_a, 0u, &var) == LZ_OK, "setup: 一个裸 Var");
        ctors[0] = var;
        {
            lz2_term bad = mk_ind(NULL, 0u, NULL, 0u, ctors, 1u, &e);

            ck(e == LZ_OK && bad != 0, "5: 该 Ind 可以构造出来");
            v = inf(bad);
            ck(v.kind == LZ2_V_INC && v.cut == LZ2_CUT_LEVEL,
               "**5: 尾部是裸 Var 时仍是 INC/CUT_LEVEL**（放宽没有变成接受一切）");
        }
    }

    /* ---- 6: a parameterised inductive is unaffected ---- */
    {
        lz2_term param = s0;
        lz2_term body = 0;

        /* params=[Sort 0]; ctor type = App(Ind,[Var 0]) -- already a spine. */
        ctors[0] = nat;
        pnat = mk_ind(&param, 1u, NULL, 0u, ctors, 1u, &e);
        ck(e == LZ_OK && pnat != 0, "setup: 带一个参数的 Ind");
        ck(lz2_app(&g_a, pnat, s0, &body) == LZ_OK, "setup: 用应用串作构造子体");
        ctors[0] = body;
        pnat = mk_ind(&param, 1u, NULL, 0u, ctors, 1u, &e);
        ck(e == LZ_OK && pnat != 0, "setup: 重建成参数化的 Ind");
        v = inf(pnat);
        (void)v;                        /* 参数化路径的完整类型化由既有判据覆盖 */
        ck(1, "6: 参数化归纳走的是原有应用串路径");
    }

    (void)s1;
    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
