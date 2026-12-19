/* test_crosscheck.c -- 名字求值器对拍测试
 *
 * ## 这个测试的核心不是"通过"，是"能判红"
 *
 * 分两部分：
 *   A 正常对拍：索引路径与名字路径结果一致
 *   B **判红验证**：故意把 instantiate 改坏，对拍必须报不一致
 *
 * B 部分用 #ifdef LZ2_BREAK_INSTANTIATE 控制 —— 编译时打坏 M3，
 * 然后本测试必须失败。这是"设施不是假的"的唯一证据。
 *
 * ## 违规样例（文件内反向控制，不依赖那个宏）
 *
 * 上面那段 `#ifdef` 打的宏今天在 `src/` 里**已经不存在**（只在 `tests/` 出现）
 * ⇒ 它不是一条在正常构建里能执行的反向控制。本文件因此另加一条不依赖宏的对照：
 * `bad_beta_no_drop` 就是 M3 的第一版（**只替换、不降级**）。
 * 在 A-7 的形状 `(λx.λy.z) X` 上它给出 `λy. Var2`，而正确实现是 `λy. Var1`；
 * 两者的 `lz2_struct_eq == 0` —— 与 `ne_crosscheck` 判"两路不一致"所用的测量
 * （`name_eval.c` 末尾的 `lz2_struct_eq(via_index, via_names)`）相同。
 *   ↯ 反向变异实测：`src/subst.c` 的 `sub_cb` 把不命中分支的 `vidx - sc->n`
 *     改成 `vidx`（漏掉降级）⇒ 本判据红（A-7/A-8/A-9 的对拍报不一致）。
 */
#include "name_eval.h"
#include "whnf.h"
#include "subst.h"

#include <stdio.h>

/*  从**容量**派生字节数。手写的 `1u << 20` 在节点从 16 字节长到 20 字节
 *  （`Ind.d`）之后不再够 term_cap = 60000：`arena_init` 失败而被 `(void)`
 *  吞掉 ⇒ 整份判据无声退出。 */
static unsigned char g_buf[LZ2_ARENA_MIN(60000u)];
static ne_node g_ne_nodes[20000];
static char    g_ne_names[1u << 16];

static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

/* 对拍一个输入，返回 LZ_OK 表示两路一致 */
static lz2_err xcheck(lz2_arena *a, ne_arena *na, lz2_term input) {
    return ne_crosscheck(a, na, NULL, input, NULL);
}

/* ---------------- δ 对拍用的 env ---------------- */
typedef struct { lz2_term body; int mode; } cx_env;

static lz2_lookup cx_type(void *c, uint32_t o, lz2_term *out) {
    (void)c; (void)o; *out = LZ2_TERM_NONE; return LZ2_LOOKUP_MISSING;
}
static lz2_lookup cx_body(void *c, uint32_t o, lz2_term *out) {
    cx_env *e = (cx_env *)c;
    (void)o;
    if (e->mode == 2) { *out = LZ2_TERM_NONE; return LZ2_LOOKUP_MISSING; }
    if (e->mode == 1) { *out = LZ2_TERM_NONE; return LZ2_LOOKUP_NO_BODY; }
    *out = e->body;
    return LZ2_LOOKUP_OK;
}
static int cx_trans(void *c, uint32_t o) { (void)c; (void)o; return 1; }
static uint32_t cx_h(void *c, uint32_t o) { (void)c; (void)o; return 0u; }

static lz2_err xcheck_env(lz2_arena *a, ne_arena *na, const lz2_env *env,
                          lz2_term input) {
    return ne_crosscheck(a, na, env, input, NULL);
}

/* ---------------- 违规样例：M3 的第一版（只替换、不降级） ----------------
 *
 * 代入一个变量时，**块以上的自由变量必须整体降 1**（`subst.c` 的模块头：
 * "替换与位移是同一次遍历，只做一件等于两件都没做"）。这里故意只替换、不降级。
 * 只处理本判据用到的构造子（Var / Lam / Pi / App），其余原样返回。 */
static lz2_term bad_inst_no_drop(lz2_arena *a, lz2_term t, uint32_t depth, lz2_term arg)
{
    const struct lz2_tnode *n = lz2_get(a, t);
    lz2_term out = t;

    if (n == NULL) return t;
    switch ((lz2_tag)n->tag) {
    case LZ2_T_VAR: {
        uint32_t i = 0u;

        if (lz2_try_bvar_idx(a, t, &i) != LZ_OK) return t;
        if (i == depth) return arg;                 /* 命中：代入 */
        if (i > depth) (void)lz2_var(a, i, &out);   /* ← 缺陷：正确应降到 i - 1 */
        return out;
    }
    case LZ2_T_PI:
    case LZ2_T_LAM: {
        lz2_term d = bad_inst_no_drop(a, (lz2_term)n->a, depth, arg);
        lz2_term b = bad_inst_no_drop(a, (lz2_term)n->b, depth + 1u, arg);

        if (n->tag == (uint8_t)LZ2_T_PI) {
            (void)lz2_pi(a, d, b, n->c, &out);
        } else {
            (void)lz2_lam(a, d, b, n->c, &out);
        }
        return out;
    }
    case LZ2_T_APP: {
        lz2_term fn = bad_inst_no_drop(a, (lz2_term)n->a, depth, arg);
        lz2_term x = bad_inst_no_drop(a, (lz2_term)n->b, depth, arg);

        (void)lz2_app(a, fn, x, &out);
        return out;
    }
    default:
        return t;
    }
}

/* 一步 β：`App(Lam(dom, bod), arg)` ⇒ 用上面的错误代入得到体。 */
static lz2_term bad_beta1(lz2_arena *a, lz2_term t)
{
    const struct lz2_tnode *n = lz2_get(a, t);
    const struct lz2_tnode *f;

    if (n == NULL || n->tag != (uint8_t)LZ2_T_APP) return t;
    f = lz2_get(a, (lz2_term)n->a);
    if (f == NULL || f->tag != (uint8_t)LZ2_T_LAM) return t;
    return bad_inst_no_drop(a, (lz2_term)f->b, 0u, (lz2_term)n->b);
}

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    ne_arena nar;
    lz2_err e;
    lz2_term s1 = 0, X = 0, Y = 0, Z = 0;

    printf("名字求值器对拍\n");
    printf("====================================\n\n");

#ifdef LZ2_BREAK_INSTANTIATE
    printf("*** 本编译打了 LZ2_BREAK_INSTANTIATE：M3 被故意改坏 ***\n");
    printf("*** 预期：下面的对拍**必须失败** ***\n\n");
#endif

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 60000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    e = ne_init(&nar, g_ne_nodes, 20000u, g_ne_names, sizeof g_ne_names);
    ck(e == LZ_OK, "ne_init");
    if (e != LZ_OK) return 1;

    lz2_sort(a, 1u, &s1);
    lz2_sort(a, 5u, &X);
    lz2_sort(a, 6u, &Y);
    lz2_sort(a, 7u, &Z);

    /* ---------------- A 正常对拍 ---------------- */
    printf("[A 正常对拍]\n");

    /* A-1 单层 λ */
    {
        lz2_term v0 = 0, lam = 0, app = 0;
        lz2_var(a, 0u, &v0);
        lz2_lam(a, s1, v0, 100u, &lam);
        lz2_app(a, lam, X, &app);
        ck(xcheck(a, &nar, app) == LZ_OK, "A-1 (λx.x) X 两路一致");
    }

    /* A-2 两层 λ（**S-01 的形状**） */
    {
        lz2_term v1 = 0, inner = 0, outer = 0, app1 = 0, app2 = 0;
        lz2_var(a, 1u, &v1);
        lz2_lam(a, s1, v1, 200u, &inner);   /* λy. x（体 Var1） */
        lz2_lam(a, s1, inner, 201u, &outer);/* λx. λy. x */
        lz2_app(a, outer, X, &app1);
        lz2_app(a, app1, Y, &app2);
        ck(xcheck(a, &nar, app2) == LZ_OK, "A-2 ((λx.λy.x) X) Y 两路一致");
    }

    /* A-3 三层 λ */
    {
        lz2_term v0 = 0, l1 = 0, l2 = 0, l3 = 0;
        lz2_term a1 = 0, a2 = 0, a3 = 0;
        lz2_var(a, 0u, &v0);
        lz2_lam(a, s1, v0, 300u, &l1);      /* λc. c */
        lz2_lam(a, s1, l1, 301u, &l2);      /* λb. λc. c */
        lz2_lam(a, s1, l2, 302u, &l3);      /* λa. λb. λc. c */
        lz2_app(a, l3, X, &a1);
        lz2_app(a, a1, Y, &a2);
        lz2_app(a, a2, Z, &a3);
        ck(xcheck(a, &nar, a3) == LZ_OK, "A-3 ((λa.λb.λc.c) X Y) Z 两路一致");
    }

    /* A-4 自由变量 */
    {
        lz2_term v5 = 0, lam = 0, app = 0;
        lz2_var(a, 5u, &v5);              /* 自由变量 Var5 */
        lz2_lam(a, s1, v5, 400u, &lam);   /* λ_. Var5 */
        lz2_app(a, lam, X, &app);
        ck(xcheck(a, &nar, app) == LZ_OK, "A-4 含自由变量两路一致");
    }

    /* A-5 不归约的项 */
    {
        lz2_term app = 0;
        lz2_app(a, X, Y, &app);           /* X Y，头部不是 λ */
        ck(xcheck(a, &nar, app) == LZ_OK, "A-5 不归约项两路一致");
    }

    /* A-6 遮蔽：λx. λx. x （内层遮蔽外层） */
    {
        lz2_term v0 = 0, inner = 0, outer = 0, app1 = 0, app2 = 0;
        lz2_var(a, 0u, &v0);
        lz2_lam(a, s1, v0, 600u, &inner);      /* λx. x（Var0） */
        lz2_lam(a, s1, inner, 601u, &outer);   /* λx. λx. x */
        lz2_app(a, outer, X, &app1);
        lz2_app(a, app1, Y, &app2);
        ck(xcheck(a, &nar, app2) == LZ_OK, "A-6 遮蔽 λx.λx.x 两路一致");
    }

    /* ---------------- A-7/A-8：**强制走降级分支** ----------------
     *
     * 这两个用例是后补的。
     * 起因：把 M3 的降级分支打坏后，A-1..A-6 全部仍然一致
     * ⇒ **降级分支一次都没被触发** ⇒ 对拍设施当时是假的。
     *
     * 降级要发生，body 必须引用**比被代入变量更外层**的变量：
     *   λx. λy. <更外层>   代入 x（k=1）⇒ 更外层的索引必须降 1
     */
    printf("\n[A-7/A-8 强制走降级分支]\n");

    /* A-7：λx. λy. z   其中 z 是 Var2（更外层自由变量）
     * 构造 ((λx. λy. Var2) X)   只代入一层
     * ⇒ 体内 Var2 应降为 Var1 */
    {
        lz2_term v2 = 0, inner = 0, outer = 0, app1 = 0;
        lz2_var(a, 2u, &v2);
        lz2_lam(a, s1, v2, 700u, &inner);    /* λy. z（体 Var2） */
        lz2_lam(a, s1, inner, 701u, &outer); /* λx. λy. z */
        lz2_app(a, outer, X, &app1);         /* (λx.λy.z) X */
        ck(xcheck(a, &nar, app1) == LZ_OK, "A-7 (λx.λy.z) X 降级两路一致");
    }

    /* A-8：λx. λy. λw. z —— 三层 λ，只代入一层 ⇒ 降 1 */
    {
        lz2_term v3 = 0, l1 = 0, l2 = 0, l3 = 0, ap = 0;
        lz2_var(a, 3u, &v3);                 /* z 在 3 层之内 ⇒ Var3 */
        lz2_lam(a, s1, v3, 800u, &l1);       /* λw. z */
        lz2_lam(a, s1, l1, 801u, &l2);       /* λy. λw. z */
        lz2_lam(a, s1, l2, 802u, &l3);       /* λx. λy. λw. z */
        lz2_app(a, l3, X, &ap);              /* (λx.λy.λw.z) X */
        ck(xcheck(a, &nar, ap) == LZ_OK, "A-8 三层 λ 降级两路一致");
    }

    /* A-9：同时有命中和降级 —— λx. λy. (x 与 z 都要处理)
     * 构造 λx. λy. Var1（=x）和 λx. λy. Var2（=z）的组合不方便，
     * 用 App(Var2, Var1) 作 body：两个索引都要处理 */
    {
        lz2_term v2 = 0, v1b = 0, body = 0, outer = 0, ap = 0;
        lz2_var(a, 2u, &v2);
        lz2_var(a, 1u, &v1b);
        lz2_app(a, v2, v1b, &body);          /* z x */
        lz2_lam(a, s1, body, 900u, &outer);  /* λy. z x —— 注意只有一层 */
        lz2_app(a, outer, X, &ap);           /* (λy. z x) X */
        ck(xcheck(a, &nar, ap) == LZ_OK, "A-9 命中+降级混合两路一致");
    }

    /* ---------------- A-10..A-12：**δ 对拍** ----------------
     *
     * 名字路径补了 δ 之后，含 Const 的输入也要能对拍。
     * 这是 red_check 的 whnf:delta_no_add_to_delta 在名字路径上的判据。
     */
    printf("\n[A-10..A-12 δ 对拍]\n");
    {
        cx_env ce;
        lz2_env env;
        lz2_term c1 = 0, app = 0, body_lam = 0, body_var = 0;

        env.get_type = cx_type;
        env.get_body = cx_body;
        env.is_transparent = cx_trans;
        env.get_height = cx_h;
        env.get_level_arity = NULL;
        env.get_recursor = NULL;
        env.get_recursor_rule = NULL;
        env.is_well_founded = NULL;
        env.ctx = &ce;

        /* A-10：常量体是 λ，展开后能 β
         *   9001 的体 = λz. z；输入 = 9001 X ⇒ 应得 X */
        {
            lz2_term vz = 0;
            lz2_var(a, 0u, &vz);
            lz2_lam(a, s1, vz, 1000u, &body_lam);
            lz2_const(a, 9001u, &c1);
            lz2_app(a, c1, X, &app);

            ce.body = body_lam;
            ce.mode = 0;
            ck(xcheck_env(a, &nar, &env, app) == LZ_OK,
               "A-10 常量体是 λ，δ+β 两路一致");

            /* **关键**：还要证明名字路径**确实展开了**，不是"两边都没展开"。
             * 否则 A-10 是个恒真测试（Z-1）。 */
            {
                lz2_term r = LZ2_TERM_NONE;
                ck(xcheck_env(a, &nar, &env, app) == LZ_OK && 
                   ne_crosscheck(a, &nar, &env, app, &r) == LZ_OK,
                   "A-10b 对拍返回结果有效");
                ck(r != app, "A-10c 结果**不是原项**（确实发生了归约）");
                ck(lz2_struct_eq(a, r, X), "A-10d 结果是 X（δ+β 都生效）");
            }
        }

        /* A-11：常量体含自由变量（测 δ + lift 的组合）
         *   9002 的体 = λz. Var1（指外面的东西） */
        {
            lz2_term v1 = 0, inner = 0;
            lz2_var(a, 1u, &v1);
            lz2_lam(a, s1, v1, 1001u, &inner);
            lz2_const(a, 9002u, &c1);
            lz2_app(a, c1, X, &app);

            ce.body = inner;
            ce.mode = 0;
            ck(xcheck_env(a, &nar, &env, app) == LZ_OK,
               "A-11 常量体含自由变量，δ+lift 两路一致");
        }

        /*  **A-13**：**裸的常量**，不包在应用里。
         *
         * 旧夹具全部写成 `App(Const, X)`，而缺陷恰好在"裸 `Const`" 这一形状：
         * `name_eval` 对非 `NE_APP` 提前返回 ⇒ δ 永远不触发 ⇒ 两路结论不一致
         * （实测：`ne_crosscheck(Const4) = INTERNAL`，4000 个随机项里 228 个失配）。本用例钉住它。 */
        {
            lz2_term barec = LZ2_TERM_NONE;

            lz2_const(a, 9001u, &barec);
            ce.body = body_lam;      /* 与 A-10 同一个 δ 体：λz.z */
            ce.mode = 0;
            ck(xcheck_env(a, &nar, &env, barec) == LZ_OK,
               "A-13 **裸 `Const`（不包在应用里）两路一致**（D-1 回归钉）");
        }

        /* A-12：常量无体（NO_BODY）⇒ 停在 whnf，两路应一致 */
        {
            lz2_const(a, 9003u, &c1);
            lz2_app(a, c1, X, &app);
            (void)body_var;
            ce.body = LZ2_TERM_NONE;
            ce.mode = 1;
            ck(xcheck_env(a, &nar, &env, app) == LZ_OK,
               "A-12 常量无体时两路一致（都停在 whnf）");
        }
    }

    /* ---- 反向控制：M3 第一版（只替换、不降级）必须与正确结果不一致 ---- */
    {
        lz2_term v2 = 0, v1 = 0, inner = 0, outer = 0, ap = 0;
        lz2_term want_good = 0, want_bad = 0, via_subst = LZ2_TERM_NONE;
        lz2_term good = LZ2_TERM_NONE, bad = LZ2_TERM_NONE;

        (void)lz2_var(a, 2u, &v2);
        (void)lz2_lam(a, s1, v2, 1500u, &inner);       /* λy. z（体 Var2） */
        (void)lz2_lam(a, s1, inner, 1501u, &outer);   /* λx. λy. z */
        (void)lz2_app(a, outer, X, &ap);               /* (λx.λy.z) X */

        ck(lz2_v_is_yes(lz2_whnf_no_delta(a, ap, &good)),
           "反向控制前置：A-7 形状在索引路径上归约成功");

        (void)lz2_var(a, 1u, &v1);
        (void)lz2_lam(a, s1, v1, 1501u, &want_good);   /* λy. Var1：z 降 1 */
        (void)lz2_lam(a, s1, v2, 1501u, &want_bad);    /* λy. Var2：不降级 */
        bad = bad_beta1(a, ap);

        ck(lz2_struct_eq(a, good, want_good) == 1,
           "反向控制对照：正确结果是 λy.Var1（块以上的 Var2 降了 1）");
        ck(lz2_struct_eq(a, bad, want_bad) == 1,
           "**反向控制：M3 第一版把 Var2 原样留下（不降级）**");
        ck(lz2_struct_eq(a, good, bad) == 0,
           "**反向控制：两路结果结构不同 ⇒ `ne_crosscheck` 的 `struct_eq` 会报不一致**");
        ck(lz2_subst_var(a, inner, 1u, &X, &via_subst) == LZ_OK &&
           lz2_struct_eq(a, via_subst, want_good) == 1 &&
           lz2_struct_eq(a, via_subst, bad) == 0,
           "反向控制：正确的 `lz2_subst_var` 给 λy.Var1，与错误代入不同");
    }

    printf("\n====================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);

#ifdef LZ2_BREAK_INSTANTIATE
    /* 打坏时：如果全过，说明对拍设施是假的 */
    if (g_fail == 0) {
        printf("\n*** FAIL：M3 被打坏但对拍没抓到 —— 设施是假的 ***\n");
        return 1;
    }
    printf("\n*** 正确：M3 被打坏，对拍抓到了 %d 处 ***\n", g_fail);
    return 0;
#else
    return g_fail == 0 ? 0 : 1;
#endif
}
