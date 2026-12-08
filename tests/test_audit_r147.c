/* test_audit_r147.c — 第六次审核（R147/R148/R149）修复的回归判据
 *
 * 这五条修复原先只有 `work/audit-r147/` 里的**探针**验证，不在 `run_all_c` 里
 * ⇒ **不受回归保护**。本文件把它们钉住。
 *
 *   ① D2  `ctors=[Pi(Sort1,Var5)]`（n_binds=1，p=5 **越界**）
 *          ⇒ **BAD_REF**。修前：`YES`，out 含自由 Var5 ⇒ 捕获风险。
 *   ② D5  `ctors=[App(w,w)]`（n_sig=0 却有索引）
 *          ⇒ **BAD_REF**。修前：`YES out=w`。
 *   ③ D4  `W := wrap : Nat -> W`（合法嵌套归纳）
 *          ⇒ `check_positivity_backfilled` = **POS_OK**。
 *          修前：**0xC00000FD 栈溢出**（W 不是问题，Nat 的递归 ctor 绕回来了）。
 *   ④ D2' 合法 form C 对照：`ctors=[Pi(Sort1,Var0)]`（p=0 < n_binds=1）
 *          ⇒ **YES**（证明②的拒绝不是"一律拒绝 Var"）。
 *   ⑤ 越界与合法**成对**：同一个 Var 写法，p=0 放行、p=5 拒绝。
 */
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

int main(void)
{
    lz2_term none[1], ct[2];
    lz2_table emp;
    lz2_theta *th;
    lz2_delta dl;
    uint32_t dbuf[64];
    lz2_env env;
    lz2_verdict v;
    lz2_term out = 0;

    printf("LevelZero 内核 v2 · 审核 R147 修复回归\n");
    printf("=====================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u);
    th = lz2_theta_placement_new(g_thstore);
    ck(th != NULL, "setup: Θ");
    if (th == NULL) { printf("PASS 0/1\n"); return 1; }
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    lz2_delta_init(&dl, dbuf, 64u);
    env.get_type = NULL;
    env.get_body = NULL;
    env.is_transparent = NULL;
    env.get_height = NULL;
    env.ctx = NULL;
    none[0] = LZ2_TERM_NONE;
    emp = tbl(none, 0u);

    /* ---- ① D2：Var 越界 ⇒ BAD_REF ---- */
    {
        lz2_term I = 0, ty = 0, cs = 0;

        ck(lz2_ind_begin(&g_a, &I) == LZ_OK, "D2: begin I");
        ty = pi(srt(1u), vvar(5u));       /* n_binds = 1, p = 5 越界 */
        ct[0] = ty;
        ck(lz2_ind_set_tables(&g_a, I, emp, emp, tbl(ct, 1u)) == LZ_OK,
           "D2: set_tables([Pi(S1,Var5)])");
        ck(lz2_construct(&g_a, I, 0u, emp, &cs) == LZ_OK, "D2: construct");

        out = 0;
        v = lz2_infer(&g_a, &env, th, &dl, lz2_fuel_default(), cs, &out, NULL);
        ck(!lz2_v_is_yes(v),
           "\u2460 **\u8d85\u754c Var5 \u21d2 \u4e0d\u5f97 YES**\uff08\u4fee\u524d YES \u4e14 out \u542b\u81ea\u7531 Var5\uff09");
        ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
           "\u2460 \u4e14\u662f **BAD_REF**\uff08\u6355\u83b7\u98ce\u9669\u88ab\u5835\u4f4f\uff09");
    }

    /* ---- ② D5：App(w,w) 且 n_sig=0 ⇒ BAD_REF ---- */
    {
        lz2_term w = 0, ap = 0, cs = 0;

        ck(lz2_ind_begin(&g_a, &w) == LZ_OK, "D5: begin w");
        ck(lz2_app(&g_a, w, w, &ap) == LZ_OK, "D5: App(w,w)");
        ct[0] = ap;
        ck(lz2_ind_set_tables(&g_a, w, emp, emp, tbl(ct, 1u)) == LZ_OK,
           "D5: set_tables([App(w,w)])");
        ck(lz2_construct(&g_a, w, 0u, emp, &cs) == LZ_OK, "D5: construct");

        out = 0;
        v = lz2_infer(&g_a, &env, th, &dl, lz2_fuel_default(), cs, &out, NULL);
        ck(!lz2_v_is_yes(v),
           "\u2461 **App(w,w) \u4e14 n_sig=0 \u21d2 \u4e0d\u5f97 YES**\uff08\u4fee\u524d YES out=w\uff09");
        ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
           "\u2461 \u4e14\u662f **BAD_REF**");
    }

    /* ---- ③ D4：嵌套归纳的正性不得崩 ---- */
    {
        lz2_term nat = 0, spi = 0, W = 0, wty = 0;

        ck(lz2_ind_begin(&g_a, &nat) == LZ_OK, "D4: begin Nat");
        (void)lz2_pi(&g_a, nat, nat, 0u, &spi);
        ct[0] = nat;
        ct[1] = spi;
        ck(lz2_ind_set_tables(&g_a, nat, emp, emp, tbl(ct, 2u)) == LZ_OK,
           "D4: Nat := O | S Nat");
        ck(lz2_check_positivity_backfilled(&g_a, nat) == LZ2_POS_OK,
           "D4: Nat \u4e25\u683c\u6b63");

        ck(lz2_ind_begin(&g_a, &W) == LZ_OK, "D4: begin W");
        wty = pi(nat, W);                 /* wrap : Nat -> W */
        ct[0] = wty;
        ck(lz2_ind_set_tables(&g_a, W, emp, emp, tbl(ct, 1u)) == LZ_OK,
           "D4: W := wrap : Nat -> W");
        ck(lz2_check_positivity_backfilled(&g_a, W) == LZ2_POS_OK,
           "\u2462 **W := Nat -> W \u21d2 POS_OK**\uff08\u4fee\u524d **0xC00000FD \u6808\u6ea2\u51fa**\uff09");
    }

    /* ---- ④ D2' 合法 form C 对照：p = 0 < n_binds = 1 ⇒ YES ---- */
    {
        lz2_term J = 0, ty = 0, cs = 0;

        ck(lz2_ind_begin(&g_a, &J) == LZ_OK, "D2b: begin J");
        ty = pi(srt(1u), vvar(0u));       /* n_binds = 1, p = 0 合法 */
        ct[0] = ty;
        ck(lz2_ind_set_tables(&g_a, J, emp, emp, tbl(ct, 1u)) == LZ_OK,
           "D2b: set_tables([Pi(S1,Var0)])");
        ck(lz2_construct(&g_a, J, 0u, emp, &cs) == LZ_OK, "D2b: construct");

        out = 0;
        v = lz2_infer(&g_a, &env, th, &dl, lz2_fuel_default(), cs, &out, NULL);
        ck(lz2_v_is_yes(v),
           "\u2463 **\u5408\u6cd5 Var0\uff08p=0 < n_binds=1\uff09\u21d2 YES**"
           "\uff08\u8bc1\u660e\u2460\u7684\u62d2\u7edd\u4e0d\u662f\u201c\u4e00\u5f8b\u62d2\u7edd Var\u201d\uff09");
    }

    printf("\n=====================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
