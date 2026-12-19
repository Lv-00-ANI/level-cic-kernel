/* test_whnf.c -- whnf 测试
 *
 * 重点：若（src/kernel）在这里出过两个错
 *   S-01(a)  代入时 Var(k) 无条件降 1，每层 Lam/Pi 都当命中层
 *   S-01(b)  step_head 只处理 App(Lam,_)，遇 App(App(Lam,_),_) 返回 0
 *
 * 以及 GAP-2（引用不存在的常量必须报错）
 * 以及 K-3.6b（超预算是 Inconclusive，不是 Yes）
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   四个错误实现，各自给出**文档化的错答案**：
 *     · `bad_exhausted_is_yes`       燃料耗尽答 YES（K-3.6b 要求 INC）⇒ 超预算判据红；
 *     · `bad_beta_picks_wrong_arg`   过度应用取错切片（x:=Y）⇒ "(X Y)" 判据红；
 *     · `bad_paste_back`             剩余实参逆序贴回 ⇒ "剩余实参 >= 2" 判据红；
 *     · `bad_no_lift`                跨存活 binder 不做 lift（Var5 留成 Var5）⇒ lift 判据红。
 */
#include "whnf.h"

#include <stdio.h>

static unsigned char g_buf[LZ2_ARENA_MIN(60000u)];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void ck_yes(lz2_verdict v, const char *what) {
    if (lz2_v_is_yes(v)) { g_pass += 1; }
    else { printf("  FAIL  %s（verdict=%u cut=%u）\n", what,
                  (unsigned)v.kind, (unsigned)v.cut); g_fail += 1; }
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：燃料耗尽仍答 YES（K-3.6b 的反面）。正确实现答 INC（Cut=FUEL）：
 * 「预算用完」不是「归约成功」。 */
static int bad_exhausted_is_yes(uint32_t steps, uint32_t budget)
{
    return (steps >= budget) ? 1 : 0;   /* 缺陷：耗尽被当成 YES */
}

/* 错误 B：过度应用时取反转数组的**头部**代替尾部切片（whnf.c 注释里实测过的
 * 那个缺陷：`instantiate(a, body, m, args, &inst)`）。`((λx.x) X) Y` 本应让
 * x:=X，错误实现让 x:=Y ⇒ reduct 是 (Y Y) 而不是 (X Y)。 */
static lz2_term bad_beta_picks_wrong_arg(lz2_term x_arg, lz2_term y_arg)
{
    (void)x_arg;
    return y_arg;                       /* 缺陷：切片取错了一端 */
}

/* 错误 C：剩余实参**逆序**贴回。`((λx.x) X) Y Z` 正确是 `((X Y) Z)`，
 * 逆序贴回给出 `((X Z) Y)`（"剩余实参 >= 2"那一节钉的就是它）。 */
static lz2_term bad_paste_back(lz2_arena *a, lz2_term head,
                               lz2_term first, lz2_term second)
{
    lz2_term t = LZ2_TERM_NONE;
    (void)lz2_app(a, head, second, &t); /* 缺陷：先贴后面的实参 */
    (void)lz2_app(a, t, first, &t);     /* 再贴前面的 */
    return t;
}

/* 错误 D：跨过存活 binder 时**不做 lift**（subst.c 的 `i + lc->d` 被写成 `i`）。
 * 自由 Var5 被代到 λz 之下应成 Var6；错误实现留成 Var5 ⇒ 捕获错误的变量。 */
static uint32_t bad_no_lift(uint32_t vidx, uint32_t binders)
{
    (void)binders;
    return vidx;                        /* 缺陷：漏了跨 binder 的位移 */
}

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;
    lz2_term s0 = 0, s1 = 0, x = 0, y = 0;
    lz2_delta delta;
    uint32_t dbuf[64];
    lz2_fuel fuel;

    printf("whnf 测试\n");
    printf("==============================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 60000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    /* S0 = Prop，S1 = Type 0；x/y 是两个可区分的具体项（用不同层级的 Sort） */
    lz2_sort(a, 0u, &s0);
    lz2_sort(a, 1u, &s1);
    lz2_sort(a, 5u, &x);    /* X */
    lz2_sort(a, 6u, &y);    /* Y */

    lz2_delta_init(&delta, dbuf, 64u);
    fuel = lz2_fuel_default();

    /* ---------------- 基本：已经不是 App ---------------- */
    printf("[基本]\n");
    {
        lz2_term out = 0;
        lz2_verdict v = lz2_whnf_conv(a, NULL,  &delta, fuel,
                                 s0, &out, NULL);
        ck_yes(v, "whnf(Sort 0) 成功");
        ck(out == s0, "whnf(Sort 0) = Sort 0");
    }

    /* ---------------- β：单层 λ ---------------- */
    printf("\n[β 单层 λ]\n");
    {
        lz2_term v0 = 0, lam = 0, app = 0, out = 0;
        lz2_verdict v;
        lz2_var(a, 0u, &v0);
        lz2_lam(a, s1, v0, 100u, &lam);     /* λ_. Var0 */
        lz2_app(a, lam, x, &app);           /* (λ_. Var0) X */
        v = lz2_whnf_conv(a, NULL,  &delta, fuel, app, &out, NULL);
        ck_yes(v, "(λx.x) X 成功");
        ck(out == x, "(λx.x) X ⇒ X（句柄相同：实例化直接返回 arg）");
    }

    /* ---------------- β：多层 λ（**S-01(b) 的形状**）---------------- */
    printf("\n[β 多层 λ —— S-01(b) 的形状]\n");
    {
        lz2_term v1 = 0, inner = 0, outer = 0, app1 = 0, app2 = 0, out = 0;
        lz2_verdict v;

        /* **de Bruijn 的事实**：
         *   λx. λy. <体>   中，最内层的绑定是 y ⇒ y = Var0，x = Var1
         *   ⇒ λx.λy.x 的体是 Var1
         *   ⇒ λx.λy.y 的体是 Var0
         *
         * 我第一版写反了（说"Var1 指 x"对，但构造的是 λx.λy.x 却写在注释里
         * 当 λx.λy.y）—— 这是**测试的错**，引擎是对的。
         * 本次构造 λx.λy.x（体 = Var1）。 */
        lz2_var(a, 0u, &v1);
        lz2_lam(a, s1, v1, 201u, &inner);    /* λy. y（体 Var0 = y） */
        (void)inner;

        {
            lz2_term vv1 = 0, body1 = 0;
            lz2_var(a, 1u, &vv1);            /* 在 λy 内，x = Var1 */
            lz2_lam(a, s1, vv1, 202u, &body1);    /* λy. x（体 = Var1） */
            lz2_lam(a, s1, body1, 203u, &outer);  /* λx. λy. x */
        }

        /* ((λx.λy.x) X) Y  ⇒  X */
        lz2_app(a, outer, x, &app1);
        lz2_app(a, app1, y, &app2);

        v = lz2_whnf_conv(a, NULL,  &delta, fuel, app2, &out, NULL);
        ck_yes(v, "((λx.λy.x) X) Y 成功");
        /* λx.λy.x 代入 X, Y ⇒ X */
        /* 注意：多层 λ 归约时 rewrite 会**重建节点**，
         * 所以句柄会变 ⇒ 必须用结构相等，不能用句柄相等。 */
        ck(lz2_struct_eq(a, out, x), "((λx.λy.x) X) Y ⇒ X 的结构（不是卡在 App）");
    }

    /* ---------------- β：三层 λ ---------------- */
    printf("\n[β 三层 λ]\n");
    {
        lz2_term v2 = 0, l1 = 0, l2 = 0, l3 = 0;
        lz2_term a1 = 0, a2 = 0, a3 = 0, out = 0;
        lz2_verdict v;

        /* λa. λb. λc. c   —— c 在最内层是 Var0 */
        lz2_var(a, 0u, &v2);
        lz2_lam(a, s1, v2, 301u, &l1);      /* λc. c */
        lz2_lam(a, s1, l1, 302u, &l2);      /* λb. λc. c */
        lz2_lam(a, s1, l2, 303u, &l3);      /* λa. λb. λc. c */

        lz2_app(a, l3, x, &a1);
        lz2_app(a, a1, x, &a2);
        lz2_app(a, a2, y, &a3);             /* ((λa.λb.λc.c) X X) Y */

        v = lz2_whnf_conv(a, NULL,  &delta, fuel, a3, &out, NULL);
        ck_yes(v, "三层 λ 应用成功");
        ck(lz2_struct_eq(a, out, y), "((λa.λb.λc.c) X X) Y ⇒ Y 的结构");
    }

    /* ---------------- β：**过度应用**（m < num_args）----------------
     *
     *  **BETA-ARGSLICE（）的回归判据**
     *
     * 上面三个 β 用例**全部是 m == num_args**（几个 λ 就几个实参），
     * 而那个 bug 只在 m < num_args 时出现 ⇒ 42/42 全绿却漏掉了它。
     *
     * 实测 修前三格分别是：
     *     ((λx.x) X) Y       => (Y X)    应为 (X Y)    ← 整体反序
     *     (λx.λy.x) X Y Z    => (Z X)    应为 (X Z)
     *     (λx.S2) X Y        => (S2 X)   应为 (S2 Y)   ← 连留哪个都错
     *
     * 根因：`args` 反转成 rev 序后，又取了 rev 的**头部**做代入；
     * 而 m 个 λ 消耗的是**前 m 个应用**的实参 = rev 的**尾部**。
     */
    printf("\n[β 过度应用 —— m < num_args]\n");
    {
        lz2_term lam_id = 0, lam_k = 0, lam_c = 0;
        lz2_term z = 0, s2 = 0;
        lz2_term p1 = 0, p2 = 0, p3 = 0, out = 0, exp = 0;
        lz2_verdict v;

        lz2_sort(a, 7u, &z);            /* Z = Sort 7（与 X=5 / Y=6 都不同） */
        lz2_sort(a, 2u, &s2);

        {   /* λx.x */
            lz2_term v0 = 0;
            lz2_var(a, 0u, &v0);
            lz2_lam(a, s1, v0, 401u, &lam_id);
        }
        {   /* λx.λy.x  —— 体是 Var1（x），Var0 是 y */
            lz2_term vv1 = 0, b1 = 0;
            lz2_var(a, 1u, &vv1);
            lz2_lam(a, s1, vv1, 402u, &b1);
            lz2_lam(a, s1, b1, 403u, &lam_k);
        }
        /* λx.S2 —— 体**不用** x */
        lz2_lam(a, s1, s2, 404u, &lam_c);

        /* ① ((λx.x) X) Y  ⇒  (X Y) */
        lz2_app(a, lam_id, x, &p1);
        lz2_app(a, p1, y, &p2);
        out = 0;
        v = lz2_whnf_conv(a, NULL, &delta, fuel, p2, &out, NULL);
        ck_yes(v, "((λx.x) X) Y 成功");
        lz2_app(a, x, y, &exp);
        ck(lz2_struct_eq(a, out, exp),
           "((λx.x) X) Y ⇒ (X Y)（**不是 (Y X)**）");

        /* ② (λx.λy.x) X Y Z  ⇒  (X Z) */
        lz2_app(a, lam_k, x, &p1);
        lz2_app(a, p1, y, &p2);
        lz2_app(a, p2, z, &p3);
        out = 0;
        v = lz2_whnf_conv(a, NULL, &delta, fuel, p3, &out, NULL);
        ck_yes(v, "(λx.λy.x) X Y Z 成功");
        exp = 0;
        lz2_app(a, x, z, &exp);
        ck(lz2_struct_eq(a, out, exp),
           "(λx.λy.x) X Y Z ⇒ (X Z)（x:=X，留下的是第三个实参 Z）");

        /* ③ (λx.S2) X Y  ⇒  (S2 Y) */
        lz2_app(a, lam_c, x, &p1);
        lz2_app(a, p1, y, &p2);
        out = 0;
        v = lz2_whnf_conv(a, NULL, &delta, fuel, p2, &out, NULL);
        ck_yes(v, "(λx.S2) X Y 成功");
        exp = 0;
        lz2_app(a, s2, y, &exp);
        ck(lz2_struct_eq(a, out, exp),
           "(λx.S2) X Y ⇒ (S2 Y)（**不是 (S2 X)**）");
    }

    /* ---------------- β 过度应用：**剩余实参 >= 2** ----------------
     *
     * 上面三格的 `num_args - m` **全是 1** ⇒ 贴回循环体最多跑一次
     * ⇒ "把贴回顺序弄错"的实现也全绿（对抗性实测：
     *   一个 `for (j = 0; j < num_args - m; j++)` 的错误实现 24/24 通过）。
     *
     * 这一组把 `num_args - m` 抬到 2 和 3，让顺序错得出来。
     */
    printf("\n[β 过度应用：剩余实参 >= 2（钉贴回顺序）]\n");
    {
        lz2_term lam_id = 0, lam_k = 0;
        lz2_term z = 0;
        lz2_term p = 0, out = 0, exp = 0;
        lz2_verdict v;

        lz2_sort(a, 7u, &z);            /* Z = Sort 7 */

        {   /* λx.x */
            lz2_term v0 = 0;
            lz2_var(a, 0u, &v0);
            lz2_lam(a, s1, v0, 501u, &lam_id);
        }
        {   /* λx.λy.x */
            lz2_term vv1 = 0, b1 = 0;
            lz2_var(a, 1u, &vv1);
            lz2_lam(a, s1, vv1, 502u, &b1);
            lz2_lam(a, s1, b1, 503u, &lam_k);
        }

        /* ① ((λx.x) X) Y Z  ⇒  ((X Y) Z)    （num_args-m = 2） */
        lz2_app(a, lam_id, x, &p);
        lz2_app(a, p, y, &p);
        lz2_app(a, p, z, &p);
        out = 0;
        v = lz2_whnf_conv(a, NULL, &delta, fuel, p, &out, NULL);
        ck_yes(v, "((λx.x) X) Y Z 成功");
        exp = 0;
        lz2_app(a, x, y, &exp);
        lz2_app(a, exp, z, &exp);
        ck(lz2_struct_eq(a, out, exp),
           "((λx.x) X) Y Z ⇒ ((X Y) Z)（**贴回顺序**：错实现会给 ((X Z) Y) 之类）");

        /* ② (λx.λy.x) X Y Z W  ⇒  ((X Z) W)   （m=2, num_args-m = 2） */
        lz2_app(a, lam_k, x, &p);
        lz2_app(a, p, y, &p);
        lz2_app(a, p, z, &p);
        lz2_app(a, p, x, &p);
        out = 0;
        v = lz2_whnf_conv(a, NULL, &delta, fuel, p, &out, NULL);
        ck_yes(v, "(λx.λy.x) X Y Z X 成功");
        exp = 0;
        lz2_app(a, x, z, &exp);
        lz2_app(a, exp, x, &exp);
        ck(lz2_struct_eq(a, out, exp),
           "(λx.λy.x) X Y Z X ⇒ ((X Z) X)（x:=X，剩余 Z X 按序贴回）");
    }

    /* ---------------- 不归约的情况 ---------------- */
    printf("\n[不归约]\n");
    {
        lz2_term app = 0, out = 0;
        lz2_verdict v;
        lz2_app(a, x, y, &app);             /* X Y —— 头部不是 λ */
        v = lz2_whnf_conv(a, NULL,  &delta, fuel, app, &out, NULL);
        ck_yes(v, "X Y 成功（无需归约）");
        ck(out == app, "X Y 保持原样");
    }

    /* ---------------- K-3.6b：超预算 ---------------- */
    printf("\n[K-3.6b 超预算]\n");
    {
        lz2_term v0 = 0, prev = 0, out = 0;
        lz2_fuel tiny;
        lz2_verdict v;
        unsigned i;

        /* 构造 30 层 β-redex：((λ.((λ.(…)) X)) X) */
        lz2_var(a, 0u, &v0);
        lz2_lam(a, s1, v0, 400u, &prev);
        for (i = 0u; i < 30u; i += 1u) {
            lz2_term nxt = 0;
            lz2_app(a, prev, x, &nxt);
            prev = nxt;
        }

        tiny.red = 1u;         /* 只许 1 步 */
        tiny.depth = LZ2_MAX_STRUCT_DEPTH;
        tiny.depth_cap = 0u;
        v = lz2_whnf_conv(a, NULL,  &delta, tiny, prev, &out, NULL);
        /* **必须是 INC，不是 YES，不是错误码** */
        ck(lz2_v_is_inc(v), "超预算返回 INC（不是 YES）");
        ck(!lz2_v_is_yes(v), "超预算**不得**乐观返回 YES（K-3.8）");
        ck(v.cut == LZ2_CUT_FUEL, "Cut 是 FUEL");
        ck(!lz2_v_has_err(v), "超预算**不是**错误码（K-3.6b）");
    }

    /* ---------------- GAP-2：引用不存在的常量 ---------------- */
    printf("\n[GAP-2 引用不存在的常量]\n");
    {
        lz2_term c9999 = 0, app = 0, out = 0;
        lz2_env env;
        lz2_verdict v;

        env.get_type = NULL;
        env.get_body = NULL;      /* → no_body：恒回 MISSING */
        env.is_transparent = NULL;
        env.get_height = NULL;
        env.get_level_arity = NULL;
        env.get_recursor = NULL;
        env.get_recursor_rule = NULL;
        env.is_well_founded = NULL;
        env.ctx = NULL;

        lz2_const(a, 9999u, &c9999);
        lz2_app(a, c9999, x, &app);

        /*  **这条断言在 VIS-02 步 B 被改写，理由如下**（P-36：绿没有意义）。
         *
         * 【修前】它写的是：
         *     v = lz2_whnf_conv(a, &env, &delta, fuel, app, &out, NULL);
         *     ck(lz2_v_is_yes(v), "不可展开的常量停在 whnf（合法）");
         *   而它上方的注释**自己写着相反的话**：
         *     "这里用 no_body 的默认行为：它返回 MISSING ⇒ 会报错。"
         *   ⇒ 注释与断言**互相矛盾**，而断言（YES）比注释（报错）弱。
         *
         * 【为什么它一直绿】修前引用检查写在 `allow_delta` 闸门里面，
         *   而闸门前一项是 `ops->is_transparent(env_ctx, ...)`；本 env 的
         *   `is_transparent == NULL` ⇒ 走 `no_trans` 恒 0 ⇒ `&&` 短路 ⇒
         *   **`get_body` 根本没被调用** ⇒ MISSING 永远到不了。
         *   ⇒ 这棵树里 `Const 9999`（常量表**不存在**）被当作合法项接受。
         *
         * 【为什么要改】K-7.1b.2（GAP-2）/ K-2.6：**引用不存在的常量必须被拒**，
         *   与"要不要展开它"无关。修法见 whnf.c 的「① 引用完整性：无条件」。
         *
         * 【改成什么】这条换成**两条**，把"合法"与"非法"分开钉住：
         *   ① 不存在 ⇒ E-BAD_REF（无论 allow_delta）
         *   ② 存在但无体 ⇒ 合法，停在 whnf（这才是"不可展开的常量"） */
        v = lz2_whnf_conv(a, &env, &delta, fuel, app, &out, NULL);
        ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
           "(GAP-2a) ★ 引用**不存在**的常量 ⇒ E-BAD_REF（K-7.1b.2 / K-2.6）");
        ck(!lz2_v_is_yes(v),
           "(GAP-2b) ★ 不得安静返回 YES（修前这里正是 YES）");

        /* 关 δ 也不能把引用完整性关掉 —— 这正是 2026-11-08 修的那个缺陷。 */
        {
            lz2_delta d2;
            uint32_t b2[8];
            lz2_delta_init(&d2, b2, 8u);
            v = lz2_whnf_nodelta(a, &env, &d2, fuel, app, &out, NULL);
            ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
               "(GAP-2c) ★ 关 δ 时引用完整性**同样**生效"
               "（修前 nodelta 对同一棵项返回 YES）");
        }
    }

    /* ---------------- lift：被代的**自由变量**跨过存活 binder（U-6 / no_lift 的触发器） -------
     *
     * 这是之前**没有覆盖**的那条路径（red_matrix 的 `whnf/no_lift` 因此是假红）：
     * `((λx.λy.λz.x) Var5) Var7` 归约到 `λz. Var6` —— 自由 Var5 被代到 λz 之下，必须**提升 1**。
     * 去掉 lift（`lc.d = 0`）得到 `λz. Var5` ⇒ 索引少 1 ⇒ 捕获了错误的变量。
     *
     * 实测（探针）：verdict YES，out 是 Lam，其体是 Var 6。 */
    printf("\n[lift：自由变量跨过存活 binder]\n");
    {
        lz2_term v2b = 0, inner2 = 0, mid2 = 0, big2 = 0, t2 = 0, out2 = 0;
        const struct lz2_tnode *bn = NULL;
        lz2_verdict v2;

        lz2_var(a, 2u, &v2b);                       /* 在第三层 binder 内，x = Var2 */
        lz2_lam(a, s1, v2b, 501u, &inner2);         /* λz. x */
        lz2_lam(a, s1, inner2, 502u, &mid2);        /* λy. λz. x */
        lz2_lam(a, s1, mid2, 503u, &big2);          /* λx. λy. λz. x */
        {
            lz2_term v5 = 0, v7 = 0, p1 = 0;

            lz2_var(a, 5u, &v5);
            lz2_var(a, 7u, &v7);
            lz2_app(a, big2, v5, &p1);
            lz2_app(a, p1, v7, &t2);                /* ((λx.λy.λz.x) Var5) Var7 */
        }
        v2 = lz2_whnf_conv(a, NULL, &delta, fuel, t2, &out2, NULL);
        ck_yes(v2, "((λx.λy.λz.x) V5) V7 成功");
        bn = lz2_get(a, out2);
        ck(bn != NULL && bn->tag == (uint8_t)LZ2_T_LAM,
           "**归约结果是 λz. …（存活的那层 binder 仍在）**");
        if (bn != NULL && bn->tag == (uint8_t)LZ2_T_LAM) {
            const struct lz2_tnode *bdy = lz2_get(a, (lz2_term)bn->b);

            ck(bdy != NULL && bdy->tag == (uint8_t)LZ2_T_VAR && bdy->a == 6u,
               "**体是 Var 6**（自由 Var5 被提升 1；去掉 lift 会得到 Var 5）");
        }
    }

    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    /* ================================================================== */
    {
        /* A 对应 K-3.6b：30 层 β 链、fuel.red = 1 ⇒ 实测必须是 INC。 */
        lz2_term v0b = LZ2_TERM_NONE, chain = LZ2_TERM_NONE, outb = LZ2_TERM_NONE;
        lz2_fuel tiny2 = lz2_fuel_default();
        lz2_verdict vb;
        unsigned ib;

        (void)lz2_var(a, 0u, &v0b);
        (void)lz2_lam(a, s1, v0b, 601u, &chain);
        for (ib = 0u; ib < 30u; ib += 1u) {
            lz2_term nxt = LZ2_TERM_NONE;
            (void)lz2_app(a, chain, x, &nxt);
            chain = nxt;
        }
        tiny2.red = 1u;
        vb = lz2_whnf_conv(a, NULL, &delta, tiny2, chain, &outb, NULL);
        ck(bad_exhausted_is_yes(30u, 1u) == 1,
           "**违规样例 A（超预算答 YES）**：错误实现把耗尽当成功");
        ck(lz2_v_is_inc(vb) && bad_exhausted_is_yes(30u, 1u) != (int)lz2_v_is_yes(vb),
           "违规样例 A：实测是 INC（is_yes=0），错误实现答 YES ⇒ "
           "K-3.6b 的\"超预算返回 INC\"抓出它");

        /* B 对应「((λx.x) X) Y ⇒ (X Y)」：错误实现让 x:=Y ⇒ (Y Y)。 */
        {
            lz2_term vid = LZ2_TERM_NONE, app = LZ2_TERM_NONE;
            lz2_term good_xy = LZ2_TERM_NONE, bad_yy = LZ2_TERM_NONE;
            lz2_term out2b = LZ2_TERM_NONE;
            lz2_verdict vb2;

            (void)lz2_var(a, 0u, &vid);
            (void)lz2_lam(a, s1, vid, 602u, &vid);
            (void)lz2_app(a, vid, x, &app);
            (void)lz2_app(a, app, y, &app);
            vb2 = lz2_whnf_conv(a, NULL, &delta, fuel, app, &out2b, NULL);
            (void)lz2_app(a, x, y, &good_xy);
            (void)lz2_app(a, y, y, &bad_yy);

            ck(bad_beta_picks_wrong_arg(x, y) == y,
               "**违规样例 B（过度应用取错切片）**：`((λx.x) X) Y` 把 x 代成 Y"
               "（判据要求代成 X）");
            ck(bad_beta_picks_wrong_arg(x, y) != x &&
               lz2_v_is_yes(vb2) && lz2_struct_eq(a, out2b, good_xy) == 1 &&
               lz2_struct_eq(a, bad_yy, out2b) == 0,
               "违规样例 B：用 Y 代得到 (Y Y)，与实测 (X Y) **不同** ⇒ "
               "\"((λx.x) X) Y ⇒ (X Y)\"那条判据抓出它");
        }

        /* C 对应「剩余实参 >= 2」：错误实现逆序贴回 ⇒ ((X Z) Y) 而不是 ((X Y) Z)。 */
        {
            lz2_term z7 = LZ2_TERM_NONE;
            lz2_term vid = LZ2_TERM_NONE, app = LZ2_TERM_NONE;
            lz2_term good = LZ2_TERM_NONE, good2 = LZ2_TERM_NONE;
            lz2_term wrong = LZ2_TERM_NONE, wrong2 = LZ2_TERM_NONE;
            lz2_term out3 = LZ2_TERM_NONE;
            lz2_verdict vb3;

            (void)lz2_sort(a, 7u, &z7);
            (void)lz2_var(a, 0u, &vid);
            (void)lz2_lam(a, s1, vid, 603u, &vid);
            (void)lz2_app(a, vid, x, &app);
            (void)lz2_app(a, app, y, &app);
            (void)lz2_app(a, app, z7, &app);
            vb3 = lz2_whnf_conv(a, NULL, &delta, fuel, app, &out3, NULL);

            (void)lz2_app(a, x, y, &good);
            (void)lz2_app(a, good, z7, &good2);
            wrong = bad_paste_back(a, x, y, z7);
            (void)lz2_app(a, x, z7, &wrong2);
            (void)lz2_app(a, wrong2, y, &wrong2);

            ck(lz2_struct_eq(a, wrong, wrong2) == 1,
               "**违规样例 C（剩余实参逆序贴回）**：错误实现答 ((X Z) Y)");
            ck(lz2_struct_eq(a, wrong, out3) == 0 &&
               lz2_v_is_yes(vb3) && lz2_struct_eq(a, out3, good2) == 1,
               "违规样例 C：与实测 ((X Y) Z) **不同** ⇒ "
               "\"((λx.x) X) Y Z ⇒ ((X Y) Z)\"那条判据抓出它");
        }

        /* D 对应「lift：自由变量跨过存活 binder」。 */
        ck(bad_no_lift(5u, 1u) == 5u,
           "**违规样例 D（跨 binder 不做 lift）**：自由 Var5 答 Var5（判据要求 Var6）");
        ck(bad_no_lift(5u, 1u) != 6u && bad_no_lift(5u, 0u) == 5u,
           "违规样例 D：与\"体是 Var 6\"**不同**；非恒真对照：没有存活 binder 时不用 lift");
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
