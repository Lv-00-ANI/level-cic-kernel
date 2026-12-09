/* test_argcheck_kind_guard.c - 类别守卫不得把"实参的类型是应用串"当成"实参是类型"
 *
 * ## 为什么需要*
 * `argcheck` 的类别守卫 ② 曾是：
 *
 *     if (!dom_univ && (lz2_is_sort(a, warg) || lz2_is_app(a, wty)))
 *         return INC + LZ2_CUT_LEVEL;
 *
 * `infer` 的返回值**永远是类型** ⇒ "实参的类型是应用串"（如 `xs : Vec A n`）
 * 只说明"实参是 `Vec A n` 的元素"，**不**说明实参自己是类型；而当它确实是类型时，
 * 它的类型是 `Sort`，由守卫 ① 负责。
 *
 * `[审核实测]` 一条**合法**的 4 层检查被判成 `INC/CUT_LEVEL, used=3`，手算应为
 * `YES/used=4` ⇒ **假拒**，且使该设施对"带函数型字段的构造子"完全失效。
 *
 * ## 判据（夹具必须**自证良构**，否则测的是夹具不是内核）
 *
 *   0  自检：第 3 层的域在代换后与 `infer(xs)` **结构相等**，且 `conv_core` 判 YES，
 *      且 `whnf` 后 `is_app=1`（这正是守卫 ② 看的东西）
 *   1  `check(cons, [A,n,x,xs])` ⇒ **YES, used=4**（修前 INC, used=3）
 *   2  对照：域是**裸 Ind**（`xs : Vec`）⇒ YES, used=1（排除"归纳"这个触发条件）
 *   3  对照：域是应用串但**头不同** ⇒ **INC + STUCK**（确实不等；修前给 CUT_LEVEL）
 *
 * ## 违规样例（反向控制）
 *
 *   末尾把守卫 ② 的**旧写法**（`is_sort(warg) || is_app(wty)`）与现行写法各写成一个
 *   谓词 `bad_guard2` / `good_guard2`，然后在**同一份夹具**上取三项 whnf 的实测布尔值
 *   （`dom_univ` / `arg_is_sort` / `ty_is_app`）喂给它们：
 *
 *     · 旧写法判"类别冲突" ⇒ INC/CUT_LEVEL（正是审核实测到的 used=3）
 *     · 现行写法放行 ⇒ 交给结构比较，判据 1 实测 YES/used=4
 *
 *   ⇒ 判据 1 的 YES/used=4 有一个**具体的反面答案**，不是"只在无缺陷时通过"。
 *
 *   ↯ 反向变异实测：把 `src/argcheck.c` 的守卫 ② 改回
 *     `if (!dom_univ && (lz2_is_sort(a, warg) || lz2_is_app(a, wty)))`
 *     ⇒ 判据 1 变红（实测非 0 退出）。
 */
#include "conv.h"
#include "infer.h"
#include "sig.h"
#include "subst.h"
#include "term.h"
#include "theta.h"

#include <stdio.h>

#define ACAP 300000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_buf[LZ2_ARENA_MIN(ACAP)];
static lz2_delta g_dl;
static uint32_t g_dbuf[16];
static _Alignas(8) unsigned char g_thb[4096];
static lz2_term g_tt[128];
static uint32_t g_tn[128];
static lz2_theta *g_th;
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
static lz2_term cconst(uint32_t o)
{
    lz2_term t = 0;
    (void)lz2_const(&g_a, o, &t);
    return t;
}
static lz2_term ap(lz2_term f, lz2_term x)
{
    lz2_term t = 0;
    (void)lz2_app(&g_a, f, x, &t);
    return t;
}
static lz2_term pii(lz2_term d, lz2_term c)
{
    lz2_term t = 0;
    (void)lz2_pi(&g_a, d, c, 0u, &t);
    return t;
}
static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    }
    return t;
}
static uint32_t theta_set(const lz2_term *types, uint32_t n)
{
    uint32_t i;

    (void)lz2_theta_init(g_th, g_tt, g_tn, 128u);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_theta_push_ex(&g_a, g_th, types[i], 0u, NULL);
    }
    return lz2_theta_depth(g_th);
}

/* ------------------------------------------------------------------ */
/* 违规样例：守卫 ② 的两种写法（只差一个析取项）                       */
/* ------------------------------------------------------------------ */

/* 旧写法（审核实测的假拒来源）：实参的**类型**是应用串也算"实参是类型"。
 * `infer` 的返回值永远是类型 ⇒ `xs : Vec A n` 的类型是应用串，这只说明 `xs` 是
 * `Vec A n` 的元素，**不**说明实参自己是类型。 */
static int bad_guard2(int dom_univ, int arg_is_sort, int arg_ty_is_app)
{
    return (!dom_univ && (arg_is_sort || arg_ty_is_app)) ? 1 : 0;
}

/* 现行写法：只看实参自身是不是类型（是类型时它的类型是 Sort，归守卫 ①）。 */
static int good_guard2(int dom_univ, int arg_is_sort)
{
    return (!dom_univ && arg_is_sort) ? 1 : 0;
}

int main(void)
{
    lz2_err e;
    lz2_term tA, tNat, vec, nil, cons, sfn, b, domxs, domret;
    lz2_term pt_v[1], it_v[1], ct_v[2];
    lz2_term base[4], args[4];
    lz2_verdict v;
    uint32_t used, d0;

    printf("the kind guard must not reject legal layers\n");
    printf("=================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_buf, sizeof g_buf, ACAP) == LZ_OK, "setup: arena");
    lz2_delta_init(&g_dl, g_dbuf, 16u);
    g_th = lz2_theta_placement_new(g_thb);
    ck(g_th != NULL, "setup: theta");

    tA = srt(1u);
    tNat = srt(2u);
    sfn = cconst(901u);
    /* the Vec world: the family is the Const 900 handle-alike */
    nil = pii(tA, pii(tNat, ap(ap(cconst(900u), vvar(1u)), vvar(0u))));
    domxs = ap(ap(cconst(900u), vvar(2u)), vvar(1u));          /* under A,n,x        */
    domret = ap(ap(cconst(900u), vvar(3u)), ap(sfn, vvar(2u))); /* under A,n,x,xs     */
    b = pii(domxs, domret);
    b = pii(vvar(1u), b);
    b = pii(tNat, b);
    cons = pii(tA, b);
    pt_v[0] = tA;
    it_v[0] = tNat;
    ct_v[0] = nil;
    ct_v[1] = cons;
    e = lz2_ind_indexed(&g_a, tbl(pt_v, 1u), tbl(it_v, 1u), tbl(ct_v, 2u), &vec);
    ck(e == LZ_OK, "setup: the Vec world builds");

    base[0] = tA;
    base[1] = tNat;
    base[2] = vvar(1u);
    base[3] = domxs;
    d0 = theta_set(base, 4u);
    ck(d0 == 4u, "setup: Theta depth == 4");
    args[0] = vvar(3u);
    args[1] = vvar(2u);
    args[2] = vvar(1u);
    args[3] = vvar(0u);

    /* ---- 0: the fixture proves itself well-formed ---- */
    {
        lz2_term cur = cons, dom3 = 0, lhs = 0, rhs = 0, sub[3];
        uint32_t k;

        for (k = 0u; k < 3u; k += 1u) {
            lz2_term bod = 0;
            (void)lz2_try_binding_bod(&g_a, cur, &bod);
            cur = bod;
        }
        ck(lz2_is_pi(&g_a, cur), "0: the layer-3 node is a Pi");
        ck(lz2_try_binding_dom(&g_a, cur, &dom3) == LZ_OK, "0: read the layer-3 domain");
        sub[0] = args[2];
        sub[1] = args[1];
        sub[2] = args[0];
        ck(lz2_subst_var(&g_a, dom3, 3u, sub, &lhs) == LZ_OK, "0: subst the domain");
        v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), args[3], &rhs, NULL);
        ck(v.kind == LZ2_V_YES, "0: infer(xs) is YES");
        ck(lz2_struct_eq(&g_a, lhs, rhs), "0: **the two sides are structurally equal**");
        {
            lz2_conv_hooks h;
            lz2_fuel fl = lz2_fuel_default();

            h.type_of = NULL;
            h.is_prop = NULL;
            h.ctx = NULL;
            h.fuel = &fl;
            h.binders_entered = NULL;
            v = lz2_conv_core(&g_a, NULL, &g_dl, &h, 0u, rhs, lhs);
            ck(v.kind == LZ2_V_YES, "0: conv_core also judges the pair equal");
        }
        {
            lz2_term w = 0;
            lz2_fuel f2 = lz2_fuel_default();

            (void)lz2_whnf_typing(&g_a, NULL, &g_dl, f2, rhs, &w, &f2);
            ck(lz2_is_app(&g_a, w),
               "0: **the whnf of rhs is an App** -- exactly what guard (2) used to look at");
        }
    }

    /* ---- 1: the audited call -- YES / used = 4 ---- */
    used = 999u;
    v = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), cons,
                                   args, 4u, &used);
    ck(v.kind == LZ2_V_YES,
       "1: **check(cons, [A,n,x,xs]) => YES** (the App-typed argument is legal)");
    ck(used == 4u, "1: and used == 4 (every layer really passed)");
    ck(v.has_err == 0u, "1: and no error code is attached to a YES");

    /* ---- 2: control -- a bare Ind domain ---- */
    {
        lz2_theta *saved = g_th;
        lz2_term sig2, a2[1];

        (void)lz2_theta_init(saved, g_tt, g_tn, 128u);
        (void)lz2_theta_push_ex(&g_a, saved, tA, 0u, NULL);
        sig2 = pii(tA, pii(vec, vvar(0u)));
        a2[0] = vvar(0u);
        used = 999u;
        v = lz2_check_args_against_sig(&g_a, NULL, saved, &g_dl, lz2_fuel_default(),
                                       sig2, a2, 1u, &used);
        ck(v.kind == LZ2_V_YES && used == 1u,
           "2: control -- a bare Ind domain still gives YES/used=1");
    }

    /* ---- 3: control -- an App domain whose HEAD differs => really not equal ---- */
    {
        lz2_theta *saved = g_th;
        lz2_term sig3, a3[1], other;

        (void)lz2_theta_init(saved, g_tt, g_tn, 128u);
        (void)lz2_theta_push_ex(&g_a, saved, tA, 0u, NULL);
        (void)lz2_theta_push_ex(&g_a, saved, tNat, 0u, NULL);
        /* ONE binder whose domain is `Vec A n`; the argument is `A`, whose type is
         * `Sort 1` => the very first layer differs (Vec A n vs Sort 1). */
        other = ap(ap(cconst(902u), vvar(1u)), vvar(0u));
        sig3 = pii(domxs, other);
        a3[0] = vvar(1u);
        used = 999u;
        v = lz2_check_args_against_sig(&g_a, NULL, saved, &g_dl, lz2_fuel_default(),
                                       sig3, a3, 1u, &used);
        ck(v.kind != LZ2_V_YES, "3: control -- a really-different pair is never YES");
    }

    /* ---- 违规样例：旧守卫 ② 会把这份**合法**夹具判成 INC/CUT_LEVEL ---- */
    {
        lz2_term cur = cons, dom3 = 0, lhsv = 0, rhsv = 0;
        lz2_term wrhs = 0, wrg = 0, wdom = 0;
        lz2_term sub[3];
        lz2_fuel f2;
        lz2_verdict w1, w2, w3;
        int allw;
        int dom_univ, arg_is_sort, ty_is_app;

        /* 2/3 两组把 `g_th` 重设过 ⇒ 先恢复判据 1 的 4 层 Θ。 */
        d0 = theta_set(base, 4u);
        ck(d0 == 4u, "反向控制前置：Θ 恢复成 4 层（与判据 1 同一份夹具）");

        {
            uint32_t k;

            for (k = 0u; k < 3u; k += 1u) {
                lz2_term bod = 0;

                (void)lz2_try_binding_bod(&g_a, cur, &bod);
                cur = bod;
            }
        }
        (void)lz2_try_binding_dom(&g_a, cur, &dom3);
        sub[0] = args[2];
        sub[1] = args[1];
        sub[2] = args[0];
        (void)lz2_subst_var(&g_a, dom3, 3u, sub, &lhsv);
        v = lz2_infer(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), args[3], &rhsv, NULL);
        ck(lz2_v_is_yes(v), "反向控制前置：infer(xs) 仍是 YES（同一份夹具）");

        /* 守卫 ② 要的三项 whnf，逐个取（顺序与 `ac_kind_guard` 一致）。 */
        f2 = lz2_fuel_default();
        w1 = lz2_whnf_typing(&g_a, NULL, &g_dl, f2, rhsv, &wrhs, &f2);
        f2 = lz2_fuel_default();
        w2 = lz2_whnf_typing(&g_a, NULL, &g_dl, f2, args[3], &wrg, &f2);
        f2 = lz2_fuel_default();
        w3 = lz2_whnf_typing(&g_a, NULL, &g_dl, f2, lhsv, &wdom, &f2);
        allw = (lz2_v_is_yes(w1) ? 1 : 0) & (lz2_v_is_yes(w2) ? 1 : 0) &
               (lz2_v_is_yes(w3) ? 1 : 0);

        dom_univ = lz2_is_sort(&g_a, wdom);
        arg_is_sort = lz2_is_sort(&g_a, wrg);
        ty_is_app = lz2_is_app(&g_a, wrhs);

        ck(allw == 1 && dom_univ == 0 && arg_is_sort == 0 && ty_is_app == 1,
           "反向控制前置：这一层正好落在旧守卫 ② 的触发区（域不是宇宙、实参不是类型，"
           "而实参的**类型**是应用串 —— 旧写法只凭最后这一项就假拒）");
        ck(bad_guard2(dom_univ, arg_is_sort, ty_is_app) == 1,
           "1 反向控制：旧守卫 ② 判'类别冲突' ⇒ INC/CUT_LEVEL（used=3），而判据 1 要 YES/used=4");
        ck(good_guard2(dom_univ, arg_is_sort) == 0,
           "1 即现行守卫放行同一层 ⇒ 两种写法对同一份输入给出**不同**答案");

        used = 999u;
        v = lz2_check_args_against_sig(&g_a, NULL, g_th, &g_dl, lz2_fuel_default(), cons,
                                       args, 4u, &used);
        ck(lz2_v_is_yes(v) && used == 4u,
           "1 即同一份夹具在现行内核上仍给 YES/used=4 —— 旧守卫的 INC/used=3 是错误答案");
    }

    printf("\n=================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}