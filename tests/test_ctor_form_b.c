/* test_ctor_form_b.c — `infer(Construct)` 的**第一个**判据（Round 117）
 *
 * ## 背景
 *
 * `test_infer_cic.c` L646 明写：
 *
 *     ⚠ 这一段的判据：本文件里 `Construct` 的断言数为 0。
 *       若将来补上夹具，这个"0"必须变成实际数字 —— 它是缺口计数器。
 *
 * 本文件就是那个"实际数字"的**第一笔**。
 *
 * ## 根因（Round 115 定位）
 *
 * `inf_construct` 里有一条：
 *
 *     if (n_binds == 0u && n_pos == 0u) return lz2_v_inc(LZ2_CUT_LEVEL, ctor);
 *
 * 它把"平签名"当成"不带返回类型 ⇒ 推不出来"。但**两种"平"是不一样的**：
 *
 *     形态 A：`ctors[0] = Sort1`  ⇒ 确实不带返回类型 ⇒ 推不出来（正确）
 *     形态 B：`ctors[0] = Bool`   ⇒ **返回类型就是 Ind 自己** ⇒ 答案在签名里
 *
 * ⇒ Round 117 加了一条 `if (ctor == ind) { *out = ind; return YES; }`。
 *
 * ## 判据（成对）
 *
 *   ① 形态 B 的零元构造子 ⇒ **YES + out == ind**（修前是 INC/CUT_LEVEL）
 *   ② 形态 A 的平签名     ⇒ **仍是 INC/CUT_LEVEL**（证明修复没有"什么都给 YES"）
 */
#include "infer.h"
#include "posjudge.h"
#include "subst.h"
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
    for (i = 0u; i < n; i += 1u) (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    return t;
}

static lz2_verdict inf(lz2_theta *th, lz2_delta *dl, lz2_term t, lz2_term *out)
{
    lz2_env env;
    env.get_type = NULL;
    env.get_body = NULL;
    env.is_transparent = NULL;
    env.get_height = NULL;
    env.ctx = NULL;
    return lz2_infer(&g_a, &env, th, dl, lz2_fuel_default(), t, out, NULL);
}

int main(void)
{
    lz2_theta *th;
    lz2_delta dl;
    uint32_t dbuf[64];
    lz2_term none[1], ct[2], s1 = 0;
    lz2_table emp;
    lz2_term b = 0, a = 0, c0 = 0, out = 0;
    lz2_verdict v;

    printf("LevelZero 内核 v2 · infer(Construct)：形态 B 的零元构造子\n");
    printf("========================================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u);
    th = lz2_theta_placement_new(g_thstore);
    ck(th != NULL, "Θ placement_new");
    if (th == NULL) { printf("PASS 0/1\n"); return 1; }
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    lz2_delta_init(&dl, dbuf, 64u);
    none[0] = LZ2_TERM_NONE;
    emp = tbl(none, 0u);
    (void)lz2_sort(&g_a, 1u, &s1);

    /* ---- ① 形态 B：`ctors = [Ind(b), Ind(b)]`，即 `tt : Bool` ---- */
    ck(lz2_ind_begin(&g_a, &b) == LZ_OK, "B: begin");
    ct[0] = b;
    ct[1] = b;
    ck(lz2_ind_set_tables(&g_a, b, emp, emp, tbl(ct, 2u)) == LZ_OK,
       "B: set_tables(\u5f62\u6001 B) \u21d2 OK");
    ck(lz2_ind_wellformed(&g_a, b) == LZ_OK, "B: wellformed OK");

    ck(lz2_construct(&g_a, b, 0u, emp, &c0) == LZ_OK, "B: \u5efa Construct(b,0,[])");
    out = 0;
    v = inf(th, &dl, c0, &out);
    ck(lz2_v_is_yes(v),
       "\u2460 **\u5f62\u6001 B \u7684\u96f6\u5143\u6784\u9020\u5b50 \u21d2 YES**\uff08\u4fee\u524d\u662f INC/CUT_LEVEL\uff09");
    if (lz2_v_is_yes(v)) {
        ck(out == b, "\u2460 \u4e14 out **\u5c31\u662f Ind \u81ea\u5df1**");
    } else {
        printf("  verdict: kind=%d", (int)v.kind);
        if (lz2_v_is_inc(v)) printf("  cut=%d", (int)v.cut);
        if (lz2_v_has_err(v)) printf("  err=%s", lz2_err_name(v.err));
        printf("\n");
    }

    /* ---- ② 形态 A：`ctors = [Sort1, Sort1]`（平签名，不带返回类型） ---- */
    ct[0] = s1;
    ct[1] = s1;
    ck(lz2_ind(&g_a, emp, emp, tbl(ct, 2u), &a) == LZ_OK, "A: \u5efa\u5f62\u6001 A \u7684 Ind");
    {
        lz2_term ca = 0;
        ck(lz2_construct(&g_a, a, 0u, emp, &ca) == LZ_OK, "A: \u5efa Construct(a,0,[])");
        out = 0;
        v = inf(th, &dl, ca, &out);
        ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_LEVEL,
           "\u2461 **\u5f62\u6001 A \u7684\u5e73\u7b7e\u540d \u21d2 \u4ecd\u7136 INC/CUT_LEVEL**"
           "\uff08\u8bc1\u660e\u4fee\u590d\u6ca1\u6709\u300c\u4ec0\u4e48\u90fd\u7ed9 YES\u300d\uff09");
        ck(!lz2_v_is_yes(v), "\u2461 \u4e14**\u4e0d\u5f97** YES");
    }

    /* ---- ③ \u5e26\u5b57\u6bb5\u7684\u9012\u5f52\u6784\u9020\u5b50\uff1a**\u4e0d\u5f97\u5d29**\uff08Round 126\uff09 ----
     *
     * `S : Pi(Nat, Nat)`\uff0c\u800c `ctors` \u91cc\u7684\u90a3\u4e2a `Pi` \u53c8\u5f15\u7528 `Nat`
     * \u21d2 **\u95f4\u63a5\u73af** `Ind \u2192 Pi \u2192 Ind`\u3002
     *
     * `[R122/123]` \u4fee\u524d\uff1a`lift` \u91cd\u5165 `lz2_rewrite` \u21d2 **\u6808\u6ea2\u51fa 0xC00000FD**\u3002
     * `[R126]` \u73b0\u5728\uff1a`lz2_rewrite_d` \u5e26 `depth`\uff0c\u8d85\u9650 \u21d2 **\u5177\u540d\u9519\u8bef**\u3002
     *
     * \u26a0 \u672c\u6761\u65ad\u8a00\u9489\u7684\u662f**\u5f53\u524d**\u884c\u4e3a\uff08\u5b83**\u8fd8\u4e0d\u662f** YES\uff09\u3002
     *   \u5f53\u5c06\u6765\u8ba9\u5b83\u6210\u4e3a YES \u65f6\uff0c\u672c\u6761**\u5fc5\u987b\u6539\u6210** `ck(lz2_v_is_yes(v), ...)`\u3002
     *   \u4e0d\u5f97\u5220\u9664 \u2014\u2014 \u5b83\u662f"\u4e0d\u5f97\u5d29"\u8fd9\u6761\u5e95\u7ebf\u7684\u552f\u4e00\u5224\u636e\u3002 */
    {
        lz2_term nat = 0, spi = 0, cs = 0;
        lz2_verdict vc;

        ck(lz2_ind_begin(&g_a, &nat) == LZ_OK, "C: begin");
        (void)lz2_pi(&g_a, nat, nat, 0u, &spi);
        ct[0] = nat;
        ct[1] = spi;
        ck(lz2_ind_set_tables(&g_a, nat, emp, emp, tbl(ct, 2u)) == LZ_OK,
           "C: set_tables([O, S]) \u21d2 OK");
        ck(lz2_construct(&g_a, nat, 1u, emp, &cs) == LZ_OK, "C: \u5efa Construct(nat,1,[])");

        out = 0;
        vc = inf(th, &dl, cs, &out);
        ck(lz2_v_is_yes(vc),
           "\u2462 \u5e26\u5b57\u6bb5\u7684\u9012\u5f52\u6784\u9020\u5b50 \u21d2 **YES**"
           "\uff08R126 \u4e4b\u524d\u662f\u6808\u6ea2\u51fa\u5d29\u6e83\uff1bR126-130 \u662f\u5177\u540d\u62d2\u7edd\uff09");
        ck(out != 0 && lz2_is_pi(&g_a, out),
           "\u2462 \u4e14 out **\u662f Pi**\uff08\u5143\u6570\u88ab\u4fdd\u7559 \u21d2 \u53ef\u4ee5\u5e94\u7528\u5b57\u6bb5\uff09");
    }

    /* ---- \u2463 `lift` \u5bf9\u9012\u5f52 `Ind` \u7684\u884c\u4e3a\uff08Round 129\uff09 ----
     *
     * `\u2462` \u95f4\u63a5\u8986\u76d6\u4e86\u5b83\uff08`Construct` \u63a8\u65ad\u4f1a\u8d70 `theta_push_ex \u2192 lift`\uff09\u3002
     * \u4f46\u90a3\u6761\u8def\u5f84\u4e0a\u8fd8\u53e0\u4e86 `inf_construct_residual`\u3002
     * \u672c\u6761**\u76f4\u63a5**\u8c03 `lz2_lift`\uff0c\u628a\u5c42\u6b21\u5206\u5f00\u3002
     *
     * `[R128]` \u63d2\u6869\u5b9e\u6d4b\uff1a`lz2_rewrite_d` \u53ea\u8c03\u4e00\u6b21\u3001\u6df1\u5ea6\u6052 0
     * \u21d2 `DEPTH_EXCEEDED` \u6765\u81ea `push_frame` \u7684**\u5e27\u6808\u4e0a\u754c**\uff08\u5faa\u73af\u538b\u5e27\uff09\u3002
     *
     * \u26a0 \u672c\u6761\u9489\u7684\u662f**\u5f53\u524d**\u884c\u4e3a\uff08\u5b83\u8fd8\u4e0d\u662f OK\uff09\u3002
     *   \u5c06\u6765\u5e27\u6808\u88c5\u4e0a visited \u96c6\u4e4b\u540e\uff0c\u672c\u6761**\u5fc5\u987b\u6539\u6210** `ck(e == LZ_OK, ...)`\u3002
     *   \u4e0d\u5f97\u5220\u9664 \u2014\u2014 \u5b83\u662f"\u4e0d\u5f97\u5d29"\u5728 **lift \u5c42\u9762**\u7684\u552f\u4e00\u5224\u636e\u3002 */
    {
        lz2_term nat2 = 0, spi2 = 0, lifted = 0;
        lz2_err e2;

        ck(lz2_ind_begin(&g_a, &nat2) == LZ_OK, "L: begin");
        (void)lz2_pi(&g_a, nat2, nat2, 0u, &spi2);
        ct[0] = nat2;
        ct[1] = spi2;
        ck(lz2_ind_set_tables(&g_a, nat2, emp, emp, tbl(ct, 2u)) == LZ_OK,
           "L: set_tables \u21d2 OK\uff08\u9012\u5f52 Ind\u3001\u5e26\u5b57\u6bb5\uff09");

        e2 = lz2_lift(&g_a, spi2, 1u, &lifted);
        ck(e2 == LZ_OK,
           "\u2463 lift(\u542b\u81ea\u5f15\u7528\u7684 Pi) \u21d2 **OK**"
           "\uff08R131 \u4fee\u590d\uff1bR126 \u4e4b\u524d\u662f\u6808\u6ea2\u51fa\uff09");
        ck(lifted != LZ2_TERM_NONE,
           "\u2463 \u4e14\u4ea7\u51fa\u4e86\u4e00\u4e2a**\u6709\u6548**\u53e5\u67c4");
    }

    /* ---- ⑤ **完整应用**：`S O : Nat`（Round 132） ----
     *
     * `[R132 实测]`：
     *     infer(O)   = YES  out = nat
     *     infer(S)   = YES  out = Pi(nat,nat)
     *     infer(S O) = **YES  out = nat**
     *
     * ⇒ 递归归纳 `Nat := O | S Nat` **完整可用**。
     */
    {
        lz2_term nn = 0, sp = 0, tt = 0, ss = 0, app = 0;
        lz2_term nnone[1];
        lz2_table eemp;

        nnone[0] = LZ2_TERM_NONE;
        eemp = tbl(nnone, 0u);
        ck(lz2_ind_begin(&g_a, &nn) == LZ_OK, "A: begin");
        (void)lz2_pi(&g_a, nn, nn, 0u, &sp);
        ct[0] = nn;
        ct[1] = sp;
        ck(lz2_ind_set_tables(&g_a, nn, eemp, eemp, tbl(ct, 2u)) == LZ_OK,
           "A: set_tables([O,S]) ⇒ OK");

        ck(lz2_construct(&g_a, nn, 0u, eemp, &tt) == LZ_OK, "A: O");
        out = 0;
        ck(lz2_v_is_yes(inf(th, &dl, tt, &out)) && out == nn,
           "\u2464 infer(O) \u21d2 YES && out == nat");

        ck(lz2_construct(&g_a, nn, 1u, eemp, &ss) == LZ_OK, "A: S");
        out = 0;
        ck(lz2_v_is_yes(inf(th, &dl, ss, &out)) && lz2_is_pi(&g_a, out),
           "\u2464 infer(S) \u21d2 YES && out \u662f Pi");

        ck(lz2_app(&g_a, ss, tt, &app) == LZ_OK, "A: App(S,O)");
        out = 0;
        ck(lz2_v_is_yes(inf(th, &dl, app, &out)) && out == nn,
           "\u2464 **infer(S O) \u21d2 YES && out == nat**\uff08\u9012\u5f52\u5f52\u7eb3\u5b8c\u6574\u53ef\u7528\uff09");
    }

    printf("\n========================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
