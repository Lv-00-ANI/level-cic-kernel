/* test_nat_case.c — 递归归纳的 Case 能过类型检查（）
 *
 * `Nat := O | S Nat`（形态 B），`Case` 带两个分支：
 *
 *     motive   = lam(n : nat). lam(y : Prop). Prop
 *                => m_w = Pi(n:nat). Pi(y:Prop). Sort1
 *                => n_indices = 0 => body = Sort1 => T_k = Sort1 => want = Sort1
 *     O-branch = Sort 0                （n_binds = 0 ⇒ 裸项）
 *     S-branch = lam(k : nat). Sort 0  （n_binds = 1 ⇒ 一个 binder 的 λ）
 *
 * 期望：`infer(Case) = YES`，且 `out` 有 **1** 个应用参数
 *       （`App(motive, scrut)` —— `n_indices = 0`，见 KERNEL.md 的分支约定）。
 */
#include "conv.h"
#include "infer.h"
#include "posjudge.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 21];
static _Alignas(8) unsigned char g_thstore[LZ2_THETA_MAX_BYTES];
static lz2_term g_tt[64];
static uint32_t g_nn[64];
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

static lz2_term lam(lz2_term d, lz2_term b)
{
    lz2_term t = 0;
    (void)lz2_lam(&g_a, d, b, 0u, &t);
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

/* ------------------------------------------------------------------ */
/* 违规样例：**只认 `CONSTRUCT`** 的 iota（修前行为）                  */
/* ------------------------------------------------------------------ */
/* 修前 `whnf.c` 的 iota 只看 scrutinee 节点的 tag：
 *     `O   = Construct(nat,0,[])`        tag CONSTRUCT ⇒ 归约
 *     `S O = App(Construct(nat,1,[]),O)` tag APP       ⇒ `break`（卡在 Case）
 *
 * 本节按 §3.2 把那条判断写出来（`bad_iota_reduct`）：语义与 `whnf.c` 的 iota
 * 入口同构，唯一区别是不把 APP 头剥成构造子。它给出的是判据**不允许**的答案：
 * "对已应用的构造子不给 reduct"。
 *
 * ↯ 反向变异实测：`src/whnf.c` 的 iota 把 APP 剥离那段（`if (pn->tag == LZ2_T_APP)`
 *   的剥头）停掉 ⇒ ⑤ 的 `whnf(Case over S O) ⇒ Sort 0` 与 ⑥ 的 conv 断言红（见报告）。 */
static int bad_iota_reduct(const lz2_arena *a, lz2_term scrut, lz2_term branch,
                           lz2_term *out)
{
    const struct lz2_tnode *n = lz2_get(a, scrut);

    if (n == NULL) return 0;
    if (n->tag != (uint8_t)LZ2_T_CONSTRUCT) {
        /* 错误就在这里：APP 形态的已应用构造子被当成"不可归约"。 */
        return 0;
    }
    *out = branch;
    return 1;
}

/* 错误实现的"答案"：能归约就给分支，否则**停在 `Case` 上**（修前的 whnf 结果）。 */
static lz2_term bad_iota_apply(const lz2_arena *a, lz2_term case_term,
                               lz2_term scrut, lz2_term branch)
{
    lz2_term rd = LZ2_TERM_NONE;

    if (bad_iota_reduct(a, scrut, branch, &rd) != 0) return rd;
    return case_term;
}

int main(void)
{
    lz2_term none[1], ct[2], br[2];
    lz2_term nat = 0, spi = 0, mot = 0, cs = 0, out = 0;
    lz2_table emp;
    lz2_theta *th;
    lz2_delta dl;
    uint32_t dbuf[64];
    lz2_env env;
    lz2_verdict v;
    uint32_t d = 0u;

    printf("递归归纳的 Case\n");
    printf("===================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u);
    th = lz2_theta_placement_new(g_thstore);
    ck(th != NULL, "Θ placement_new");
    if (th == NULL) { printf("PASS 0/1\n"); return 1; }
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    lz2_delta_init(&dl, dbuf, 64u);
    env.get_type = NULL;
    env.get_body = NULL;
    env.is_transparent = NULL;
    env.get_height = NULL;
    env.get_level_arity = NULL;
    env.get_recursor = NULL;
    env.get_recursor_rule = NULL;
    env.is_well_founded = NULL;
    env.ctx = NULL;
    none[0] = LZ2_TERM_NONE;
    emp = tbl(none, 0u);

    /* Nat := O | S Nat（形态 B） */
    ck(lz2_ind_begin(&g_a, &nat) == LZ_OK, "A: begin Nat");
    (void)lz2_pi(&g_a, nat, nat, 0u, &spi);
    ct[0] = nat;
    ct[1] = spi;
    ck(lz2_ind_set_tables(&g_a, nat, emp, emp, tbl(ct, 2u)) == LZ_OK,
       "A: set_tables([O, S])");
    ck(lz2_ind_wellformed(&g_a, nat) == LZ_OK, "A: wellformed");
    ck(lz2_check_positivity_backfilled(&g_a, nat) == LZ2_POS_OK,
       "A: Nat 严格正（R137）");

    /* Θ = [x : nat] */
    ck(lz2_theta_push_ex(&g_a, th, nat, 0u, &d) == LZ_OK, "A: Θ = [x : nat]");

    /* motive = lam(n : nat). lam(y : Prop). Prop */
    mot = lam(nat, srt(1u))   /* 去一层 Π（正确深度，audit #593 D-1） */;

    /* 两个分支：O 裸项（n_binds=0）；S 一个 binder 的 λ（n_binds=1） */
    br[0] = srt(0u);
    br[1] = lam(nat, srt(0u));

    ck(lz2_case(&g_a, mot, vvar(0u), tbl(br, 2u), &cs) == LZ_OK, "A: 建 Case");

    v = lz2_infer(&g_a, &env, th, &dl, lz2_fuel_default(), cs, &out, NULL);
    ck(lz2_v_is_yes(v),
       "**infer(Case over 递归 Ind) = YES**（这是「递归归纳可用」的最后一块）");
    if (lz2_v_is_yes(v)) {
        ck(lz2_get_app_num_args(&g_a, out) == 1u,
           "out 有 1 个应用参数（n_indices=0 ⇒ App(motive, scrut)）");
    } else {
        printf("  verdict: kind=%d", (int)v.kind);
        if (lz2_v_has_err(v)) printf("  err=%s", lz2_err_name(v.err));
        if (lz2_v_is_inc(v)) printf("  cut=%d", (int)v.cut);
        printf("\n");
    }

    /* ---- ⑤ **计算层**：`Case` 对**已应用**的构造子必须归约（）----
     *
     * `` 修前：`whnf(Case over S O)` = **Case**（卡住）。
     * 根因：`whnf.c` 的 iota 要求 scrutinee 节点的 tag 是 `CONSTRUCT`，
     * 而 `S O` 的 tag 是 **`APP`** ⇒ `break`。而字段本来就在 App 节点里
     * （约定 (b)：ctor 的表只存 params+indices）。
     *
     * 修后：两个都得 `Sort 0`。零元那条是**回归**（它一直对）。
     */
    {
        lz2_term nn = 0, sp = 0, tt = 0, ss = 0, app = 0;
        lz2_term nnone[1];
        lz2_table eemp;
        lz2_term mot2 = 0, cc1 = 0, cc2 = 0, ww1 = 0, ww2 = 0;
        lz2_term brs[2];
        lz2_verdict vv;
        lz2_fuel f2;

        nnone[0] = LZ2_TERM_NONE;
        eemp = tbl(nnone, 0u);
        ck(lz2_ind_begin(&g_a, &nn) == LZ_OK, "R: begin");
        (void)lz2_pi(&g_a, nn, nn, 0u, &sp);
        ct[0] = nn;
        ct[1] = sp;
        ck(lz2_ind_set_tables(&g_a, nn, eemp, eemp, tbl(ct, 2u)) == LZ_OK,
           "R: set_tables");
        ck(lz2_construct(&g_a, nn, 0u, eemp, &tt) == LZ_OK, "R: O");
        ck(lz2_construct(&g_a, nn, 1u, eemp, &ss) == LZ_OK, "R: S");
        ck(lz2_app(&g_a, ss, tt, &app) == LZ_OK, "R: S O");

        mot2 = lam(nn, lam(srt(0u), srt(0u)));
        brs[0] = srt(0u);
        brs[1] = lam(nn, srt(0u));

        /* 零元（回归） */
        ck(lz2_case(&g_a, mot2, tt, tbl(brs, 2u), &cc1) == LZ_OK, "R: case(O)");
        f2 = lz2_fuel_default();
        vv = lz2_whnf_typing(&g_a, &env, &dl, lz2_fuel_default(), cc1, &ww1, &f2);
        ck(lz2_v_is_yes(vv) && ww1 != 0 && lz2_struct_eq(&g_a, ww1, srt(0u)),
           "\u2464 whnf(Case over O) \u21d2 Sort 0\uff08\u56de\u5f52\uff09");

        /* 已应用（本轮修复） */
        ck(lz2_case(&g_a, mot2, app, tbl(brs, 2u), &cc2) == LZ_OK, "R: case(S O)");
        f2 = lz2_fuel_default();
        vv = lz2_whnf_typing(&g_a, &env, &dl, lz2_fuel_default(), cc2, &ww2, &f2);
        ck(lz2_v_is_yes(vv) && ww2 != 0 && lz2_struct_eq(&g_a, ww2, srt(0u)),
           "\u2464 **whnf(Case over S O) \u21d2 Sort 0**\uff08\u4fee\u524d\u5361\u5728 Case）");
    }

    /* ---- ⑥ **转换检查看得见 iota**（）----
     *
     * `whnf` 能归约不等于**消费者看得见**。真正的消费者是 `lz2_conv`
     * （类型检查用它）。本块验证 R153 的归约**穿过**转换检查。
     *
     * ③ `conv(Sort 0, Sort 1) = NO` 是**对照** —— 证明下面两条 YES
     *   不是因为转换检查“什么都说 YES”。
     */
    {
        lz2_term nn = 0, sp = 0, tt = 0, ss = 0, app = 0;
        lz2_term nnone[1];
        lz2_table eemp;
        lz2_term mot3 = 0, cx1 = 0, cx2 = 0, z0 = 0, z1 = 0;
        lz2_term brs3[2];
        lz2_fuel f3;
        lz2_conv_hooks hk;
        lz2_delta dl3;
        uint32_t db3[64];

        nnone[0] = LZ2_TERM_NONE;
        eemp = tbl(nnone, 0u);
        lz2_delta_init(&dl3, db3, 64u);
        ck(lz2_ind_begin(&g_a, &nn) == LZ_OK, "C: begin");
        (void)lz2_pi(&g_a, nn, nn, 0u, &sp);
        ct[0] = nn;
        ct[1] = sp;
        ck(lz2_ind_set_tables(&g_a, nn, eemp, eemp, tbl(ct, 2u)) == LZ_OK,
           "C: set_tables");
        ck(lz2_construct(&g_a, nn, 0u, eemp, &tt) == LZ_OK, "C: O");
        ck(lz2_construct(&g_a, nn, 1u, eemp, &ss) == LZ_OK, "C: S");
        ck(lz2_app(&g_a, ss, tt, &app) == LZ_OK, "C: S O");

        mot3 = lam(nn, lam(srt(0u), srt(0u)));
        brs3[0] = srt(0u);
        brs3[1] = lam(nn, srt(0u));
        ck(lz2_case(&g_a, mot3, tt, tbl(brs3, 2u), &cx1) == LZ_OK, "C: case(O)");
        ck(lz2_case(&g_a, mot3, app, tbl(brs3, 2u), &cx2) == LZ_OK, "C: case(S O)");
        z0 = srt(0u);
        z1 = srt(1u);

        f3 = lz2_fuel_default();
        hk.fuel = &f3; hk.type_of = NULL; hk.ctx = NULL;
        ck(lz2_v_is_yes(lz2_conv(&g_a, &env, &dl3, &hk, cx1, z0)),
           "\u2465 conv(Case over O, Sort 0) \u21d2 YES");

        f3 = lz2_fuel_default();
        hk.fuel = &f3; hk.type_of = NULL; hk.ctx = NULL;
        ck(lz2_v_is_yes(lz2_conv(&g_a, &env, &dl3, &hk, cx2, z0)),
           "\u2465 **conv(Case over S O, Sort 0) \u21d2 YES**\uff08iota \u7a7f过\u8f6c\u6362\u68c0\u67e5）");

        f3 = lz2_fuel_default();
        hk.fuel = &f3; hk.type_of = NULL; hk.ctx = NULL;
        ck(lz2_v_is_no(lz2_conv(&g_a, &env, &dl3, &hk, z0, z1)),
           "\u2465 conv(Sort 0, Sort 1) \u21d2 **NO**\uff08\u5bf9\u7167\uff1a\u4e0d\u662f\u4ec0\u4e48\u90fd YES）");
    }

    /* ---- 违规样例：只认 `CONSTRUCT` 的 iota 必须给出**不同**的答案 ----
     *
     * 判据 ⑤ 要求 `whnf(Case over S O) ⇒ Sort 0`。错误实现对 `S O` 不给 reduct，
     * 于是同一项停在 `Case` 上 —— 那正是修前那次失效。 */
    printf("\n[违规样例：只认 CONSTRUCT 的 iota]\n");
    {
        lz2_term nn = 0, sp = 0, tt = 0, ss = 0, app = 0;
        lz2_term nnone[1];
        lz2_table eemp;
        lz2_term m2 = 0, cc1 = 0, cc2 = 0, wrong = 0, rd = 0;
        lz2_term brs[2];

        nnone[0] = LZ2_TERM_NONE;
        eemp = tbl(nnone, 0u);
        (void)lz2_ind_begin(&g_a, &nn);
        (void)lz2_pi(&g_a, nn, nn, 0u, &sp);
        ct[0] = nn;
        ct[1] = sp;
        (void)lz2_ind_set_tables(&g_a, nn, eemp, eemp, tbl(ct, 2u));
        (void)lz2_construct(&g_a, nn, 0u, eemp, &tt);
        (void)lz2_construct(&g_a, nn, 1u, eemp, &ss);
        (void)lz2_app(&g_a, ss, tt, &app);
        m2 = lam(nn, lam(srt(0u), srt(0u)));
        brs[0] = srt(0u);
        brs[1] = lam(nn, srt(0u));
        (void)lz2_case(&g_a, m2, tt, tbl(brs, 2u), &cc1);
        (void)lz2_case(&g_a, m2, app, tbl(brs, 2u), &cc2);
        ck(tt != 0 && app != 0 && cc1 != 0 && cc2 != 0,
           "setup: 违规样例的 Nat / 两个 Case 夹具");

        /* 错误实现的判定：零元可归约，已应用不可归约 —— 这个**不一致**就是缺陷。 */
        ck(bad_iota_reduct(&g_a, tt, brs[0], &rd) == 1,
           "违规样例：零元构造子（tag CONSTRUCT）对错误实现仍可归约");
        ck(bad_iota_reduct(&g_a, app, brs[1], &rd) == 0,
           "**违规样例：已应用构造子（tag APP）对错误实现不可归约**（修前卡在 Case）");

        /* 错误实现给出的**答案**：停在 `Case` 上（不归约就是它的答案）。 */
        wrong = bad_iota_apply(&g_a, cc2, app, brs[1]);
        ck(lz2_struct_eq(&g_a, wrong, cc2) == 1,
           "违规样例：错误实现的 whnf(Case over S O) 结果就是 Case 本身");
        ck(lz2_struct_eq(&g_a, wrong, srt(0u)) == 0,
           "⇒ 该错误答案 ≠ 判据要求的 Sort 0（结构不等）⇒ ⑤ 与 ⑥ 都能抓出它");
        /* 定向性：同一错误实现对零元构造子仍产出判据要求的值。 */
        ck(lz2_struct_eq(&g_a, bad_iota_apply(&g_a, cc1, tt, brs[0]), srt(0u)) == 1,
           "定向性：零元那条上错误实现仍给 Sort 0（回归不受影响）");
    }

    printf("\n===================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
