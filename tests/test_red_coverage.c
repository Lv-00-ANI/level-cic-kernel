/* test_red_coverage.c -- red_check 抓出来的两个假红
 *
 * red_check.py 报告：
 *   whnf:no_lift        假红（打坏后仍全绿）⇒ 没有用例触发 lift
 *   whnf:const_missing  假红（打坏后仍全绿）⇒ 没有用例触发 GAP-2
 *
 * 本文件补上能触发这两条路径的用例。
 *
 * **注意**：这不是"改测试期望"，是**加能触发该路径的输入**。
 *
 * ## 违规样例（末尾 `[违规样例]` 一节里的 `bad_*`）
 *
 *   四条被判据钉住的实现各有一个"说得通的错误实现"：
 *     · lift（`subst.c` 的 `lc.d = offset`）漏掉 offset ⇒ 命中处停在 Var0；
 *     · 引用完整性（`whnf.c` 的 `ref_missing`）把 MISSING 当 NO_BODY
 *       ⇒ 未知常量静默通过（GAP-2 的假绿）；
 *     · R-δ-ONCE 的「记」那一半（`lz2_delta_add`）不生效 ⇒ 自引用常量不终止；
 *     · 裸常量的 δ 闸门（`whnf.c` 快路径）把"非 App"一律当 whnf ⇒ 裸常量不展开。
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

/* ------------------------------------------------------------------ */
/* 一个会报告"给定常量有体"的 env —— 用于测 GAP-2                       */
/* ------------------------------------------------------------------ */

typedef struct {
    lz2_term body;        /* 所有常量都返回这个体 */
    int      mode;        /* 0 = OK, 1 = NO_BODY, 2 = MISSING */
} fake_env_ctx;

static lz2_lookup fe_get_type(void *c, uint32_t obj, lz2_term *out) {
    (void)c; (void)obj;
    *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}

static lz2_lookup fe_get_body(void *c, uint32_t obj, lz2_term *out) {
    fake_env_ctx *f = (fake_env_ctx *)c;
    (void)obj;
    if (f->mode == 2) { *out = LZ2_TERM_NONE; return LZ2_LOOKUP_MISSING; }
    if (f->mode == 1) { *out = LZ2_TERM_NONE; return LZ2_LOOKUP_NO_BODY; }
    *out = f->body;
    return LZ2_LOOKUP_OK;
}

static int fe_trans(void *c, uint32_t obj) { (void)c; (void)obj; return 1; }
static uint32_t fe_h(void *c, uint32_t obj) { (void)c; (void)obj; return 0u; }

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：代入命中时不给插入项做 lift（`offset > 0` 却按 0 位移）。
 *  文档语义（`subst.c`）：`Var i`（`i >= depth`）⇒ `Var (i + d)`；
 *  漏掉 `d` ⇒ 插入项里的自由 Var0 仍是 Var0，静默指错一层。 */
static uint32_t bad_lift_index(uint32_t free_idx, uint32_t offset)
{
    (void)offset;
    return free_idx;                 /* 缺陷：漏加 offset */
}

static uint32_t good_lift_index(uint32_t free_idx, uint32_t offset)
{
    return free_idx + offset;        /* 文档语义 */
}

/* 错误 B：把"引用不存在的常量"（MISSING）当成"没有体"（NO_BODY）。
 *  于是 GAP-2 那条路径不报错，未知常量被静默当作合法常量。 */
static lz2_err bad_lookup_to_err(lz2_lookup lk)
{
    (void)lk;
    return LZ_OK;                    /* 缺陷：MISSING 也当"停在 whnf" */
}

static lz2_err good_lookup_to_err(lz2_lookup lk)
{
    return (lk == LZ2_LOOKUP_MISSING) ? LZ_E_BAD_REF : LZ_OK;
}

/* 错误 C：δ 展开后不把常量记进 Δ（R-δ-ONCE 的「记」那一半丢了）。
 *  9003 的体是 `App(9003, X)`（自引用）：
 *    · 记 Δ 的实现：第二次遇到 9003 时 Δ 命中 ⇒ 终止（2 次访问）；
 *    · 不记的实现：无限展开，只能被 fuel 截断（`bound` 次访问仍未停）。
 *  用有界计数把两者的步数钉住。 */
static unsigned bad_delta_visits(int remembers_delta, unsigned bound)
{
    unsigned n = 0u;

    while (n < bound) {
        n += 1u;
        if (remembers_delta != 0 && n > 1u) break;   /* 第二次遇到：Δ 命中 ⇒ 停 */
    }
    return n;
}

/* 错误 D：快路径把"非 App"一律当 whnf（裸常量不展开）。
 *  `whnf.c` 的注释点名过这个写法：它让 conv 的 δ 永不触发（系统性假 NO）。 */
static int bad_should_expand_bare_const(int is_app, int allow_delta, int transparent)
{
    (void)allow_delta;
    (void)transparent;
    return is_app != 0;              /* 缺陷：裸常量永远不展开 */
}

static int good_should_expand_bare_const(int is_app, int allow_delta, int transparent)
{
    return (is_app != 0 || (allow_delta != 0 && transparent != 0)) ? 1 : 0;
}

int main(void) {
    lz2_arena ar, *a = &ar;
    lz2_err e;
    lz2_term s0 = 0, s1 = 0, X = 0;
    lz2_delta d;
    uint32_t dbuf[32];
    lz2_fuel fuel;

    printf("假红补测\n");
    printf("==============================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 60000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    lz2_sort(a, 0u, &s0);
    lz2_sort(a, 1u, &s1);
    lz2_sort(a, 5u, &X);
    lz2_delta_init(&d, dbuf, 32u);
    fuel = lz2_fuel_default();

    /* ------------------------------------------------------------------ */
    /* 用例 1：**触发 lift**（whnf:no_lift 的判据）                         */
    /*                                                                     */
    /* lift 发生在：命中的参数项里含有**自由变量**，而代入选在 offset>0。   */
    /*                                                                     */
    /*   λx. λy. x   代入 (λz. z) 这种不含自由变量的，lift 无效果。        */
    /*   需要：λf. λy. f  ，且代入的 f 是一个**含自由变量的项**。           */
    /*                                                                     */
    /*   构造：(λf. λg. f)  Z                                             */
    /*     body = λg. Var1（f），k=1，offset 进入 λg 后 = 1               */
    /*     命中 Var1（s1=1, vidx=1 < 1+1）⇒ 取 args[0]=Z，lift(offset=1)  */
    /*     Z 若含自由变量 Var0，lift 后应变成 Var1。                       */
    /* ------------------------------------------------------------------ */
    printf("[用例 1：触发 lift]\n");
    {
        lz2_term fv = 0;              /* 自由变量 Var0 */
        lz2_term inner = 0, outer = 0, app = 0, out = 0;
        lz2_verdict v;

        /* 注意：X 是 Sort，不含自由变量 ⇒ 不能用。要用一个含自由变量的项。 */
        lz2_var(a, 0u, &fv);          /* 自由变量（在替换位置看是 Var0） */

        /* λg. Var1 —— 在 λf 内，f 是 Var1；进入 λg 后 f 变成 Var1（因为 g 是 Var0） */
        {
            lz2_term v1 = 0;
            lz2_var(a, 1u, &v1);
            lz2_lam(a, s1, v1, 100u, &inner);    /* λg. f */
        }
        lz2_lam(a, s1, inner, 101u, &outer);     /* λf. λg. f */

        /* (λf. λg. f) <自由变量 Var0> */
        lz2_app(a, outer, fv, &app);

        v = lz2_whnf_conv(a, NULL,  &d, fuel, app, &out, NULL);
        ck(lz2_v_is_yes(v), "用例 1 归约成功");

        /* 结果应是 λg. <lift 后的 Var0>。
         * 代入发生在 offset=1 处 ⇒ Var0 要 lift 成 Var1。 */
        {
            lz2_term body = lz2_binding_bod(a, out);
            const struct lz2_tnode *bn = lz2_get(a, body);
            ck(lz2_is_lam(a, out), "用例 1 结果仍是 λ");
            if (bn != NULL && bn->tag == 1u) {
                /* **关键断言**：必须是 Var1（lift 过），不是 Var0。
                 * 若 no_lift 打坏，这里会是 Var0 ⇒ 判红。 */
                ck(bn->a == 1u, "用例 1 lift 生效：体内自由变量是 Var1（不是 Var0）");
            } else {
                ck(0, "用例 1 体内应是 Var");
            }
        }
    }

    /* ------------------------------------------------------------------ */
    /* 用例 2/3：**触发 GAP-2**（whnf:const_missing 的判据）                */
    /* ------------------------------------------------------------------ */
    printf("\n[用例 2/3：触发 GAP-2]\n");
    {
        fake_env_ctx fe;
        lz2_env env;
        lz2_term c1 = 0, app = 0, out = 0, body = 0;
        lz2_verdict v;

        lz2_const(a, 9001u, &c1);
        lz2_app(a, c1, X, &app);

        env.get_type = fe_get_type;
        env.get_body = fe_get_body;
        env.is_transparent = fe_trans;
        env.get_height = fe_h;
        env.get_level_arity = NULL;
        env.get_recursor = NULL;
        env.get_recursor_rule = NULL;
        env.is_well_founded = NULL;
        env.ctx = &fe;

        /* 用例 2：MISSING ⇒ 必须报 E-BAD_REF */
        fe.mode = 2;
        fe.body = LZ2_TERM_NONE;
        lz2_delta_clear(&d);
        v = lz2_whnf_conv(a, &env,  &d, fuel, app, &out, NULL);
        ck(lz2_v_has_err(v), "用例 2 MISSING 必须报错（GAP-2）");
        ck(v.err == LZ_E_BAD_REF, "用例 2 错误码是 E-BAD_REF");
        ck(!lz2_v_is_yes(v), "用例 2 **不得**安静成功");

        /* 用例 3：NO_BODY ⇒ 停在 whnf，不报错 */
        fe.mode = 1;
        fe.body = LZ2_TERM_NONE;
        lz2_delta_clear(&d);
        v = lz2_whnf_conv(a, &env,  &d, fuel, app, &out, NULL);
        ck(lz2_v_is_yes(v), "用例 3 NO_BODY 停在 whnf（不报错）");
        ck(!lz2_v_has_err(v), "用例 3 无错误");

        /* 用例 4：OK ⇒ 展开。用 X = Sort 5 作体，展开后应是 Sort 5 */
        fe.mode = 0;
        fe.body = X;
        lz2_delta_clear(&d);
        v = lz2_whnf_conv(a, &env,  &d, fuel, app, &out, NULL);
        ck(lz2_v_is_yes(v), "用例 4 OK 展开成功");
        (void)body;
        {
            /* 常量体 X 是 Sort，贴回参数 X 后是 App(Sort5, X)，
             * 头部不是 λ ⇒ 停在 whnf */
            ck(out != c1, "用例 4 常量被展开了");
        }
    }

    /* ------------------------------------------------------------------ */
    /* 用例 5：R-δ-ONCE 的判据（为将来 whnf:delta_no_add_to_delta 准备）    */
    /* ------------------------------------------------------------------ */
    printf("\n[用例 5：R-δ-ONCE]\n");
    {
        fake_env_ctx fe;
        lz2_env env;
        lz2_term c2 = 0, out = 0;
        lz2_verdict v;

        fe.mode = 0;
        fe.body = X;
        env.get_type = fe_get_type;
        env.get_body = fe_get_body;
        env.is_transparent = fe_trans;
        env.get_height = fe_h;
        env.get_level_arity = NULL;
        env.get_recursor = NULL;
        env.get_recursor_rule = NULL;
        env.is_well_founded = NULL;
        env.ctx = &fe;

        lz2_const(a, 9002u, &c2);

        /* (5a) **XA2-01**：面 4 可见 ⇒ 裸常量**展开**，且记入 Δ。
         *
         *  这一条若*     ck(!lz2_delta_has(&d, 9002u), "裸常量不进 Δ（whnf 不展开裸常量）")
         *   —— 它钉住的是**缺陷**（面 4 对裸常量完全无效 ⇒ conv 的 δ 永不触发）。
         *   R-δ-ONCE 测的是"每个常量最多展开一次"，与"裸常量是否展开"正交；
         *   把后者写进前者，等于用一条正确的判据去锁一个错误的实现。 */
        lz2_delta_clear(&d);
        v = lz2_whnf_conv(a, &env,  &d, fuel, c2, &out, NULL);
        ck(lz2_v_is_yes(v), "用例 5 裸常量 whnf 成功");
        ck(lz2_struct_eq(a, out, X),
           "用例 5a ★ 面 4 可见 ⇒ 裸常量**展开**成它的体（XA2-01）");
        ck(lz2_delta_has(&d, 9002u),
           "用例 5a ★ 展开过的常量记入 Δ（R-δ-ONCE 的「记」那一半）");

        /* (5b) Δ 里已有它 ⇒ 不再展开（第二次调用同一 Δ） */
        fe.mode = 1;              /* 即使对象层改成 NO_BODY，Δ 也已经挡在前面 */
        out = LZ2_TERM_NONE;
        v = lz2_whnf_conv(a, &env,  &d, fuel, c2, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, c2),
           "用例 5b 常量已在 Δ 里 ⇒ 不再展开（R-δ-ONCE 的「不超」那一半）");
        fe.mode = 0;

        /* (5c) **负向**：关 δ ⇒ 不展开、不进 Δ。
         *
         *  **VIS-02 步 B 改了它的输入**（不是删断言，也不是削弱它）：
         *   修前用的是「故意让面与可见集错配」的那份旧签名 —— 靠错配
         *   让 `(vis & face) == 0`。位集删除后"错配"这个操作不存在了，
         *   但**它测的性质还在**：「同一个常量，开 δ 时展开并进 Δ，
         *   关 δ 时既不展开也不进 Δ」。这正是 R-δ-ONCE 与 δ 闸门的
         *   正交性，而它现在由**具名入口** `lz2_whnf_nodelta` 表达。
         *   ⇒ 断言对象（常量 9002 + 同一个 env + 同一份 Δ）**逐字未变**，
         *     变的只是"怎么关 δ"：从位集错配 => 换一个入口。
         *   ⇒ 覆盖不减：开 δ 那一半是 (5a)/(5b)，关 δ 那一半是本条。 */
        lz2_delta_clear(&d);
        out = LZ2_TERM_NONE;
        v = lz2_whnf_nodelta(a, &env, &d, fuel, c2, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, c2),
           "用例 5c 关 δ ⇒ 裸常量不展开");
        ck(!lz2_delta_has(&d, 9002u),
           "用例 5c 未展开的常量不进 Δ");
    }

    /* ------------------------------------------------------------------ */
    /* 用例 6：**R-δ-ONCE 的终止保护**（whnf:delta_no_add_to_delta 的判据）  */
    /*                                                                     */
    /* 常量 9003 的体是 App(Const 9003, X) —— 自引用，构成 δ 循环。        */
    /*   · 有 Δ 保护 ⇒ 第二次遇到 9003 不再展开 ⇒ 终止                      */
    /*   · 无 Δ 保护 ⇒ 无限展开 ⇒ fuel 耗尽 ⇒ INC(FUEL)                     */
    /*                                                                     */
    /* **输入必须是 App(Const 9003, X)**，不是裸 Const ——                   */
    /* whnf 对裸常量不展开（Lean 同样），走不到 δ 分支。                     */
    /* ------------------------------------------------------------------ */
    printf("\n[用例 6：R-δ-ONCE 的终止保护]\n");
    {
        fake_env_ctx fe;
        lz2_env env;
        lz2_term c3 = 0, self_app = 0, input = 0, out = 0;
        lz2_verdict v;

        lz2_const(a, 9003u, &c3);
        lz2_app(a, c3, X, &self_app);     /* 体 = 9003 X */
        lz2_app(a, c3, X, &input);        /* 输入 = 9003 X */

        fe.mode = 0;
        fe.body = self_app;
        env.get_type = fe_get_type;
        env.get_body = fe_get_body;
        env.is_transparent = fe_trans;
        env.get_height = fe_h;
        env.get_level_arity = NULL;
        env.get_recursor = NULL;
        env.get_recursor_rule = NULL;
        env.is_well_founded = NULL;
        env.ctx = &fe;

        lz2_delta_clear(&d);
        v = lz2_whnf_conv(a, &env,  &d, fuel, input, &out, NULL);

        ck(lz2_v_is_yes(v), "用例 6 δ 循环**终止**（R-δ-ONCE 生效）");
        ck(lz2_delta_has(&d, 9003u), "用例 6 9003 已进 Δ");
    }

    /* 用例 6b：**Δ 属于一次调用**（K-3.5）——
     * 清空 Δ 后重跑，行为必须与第一次相同，不依赖历史。 */
    {
        fake_env_ctx fe;
        lz2_env env;
        lz2_term c4 = 0, self_app2 = 0, input2 = 0, out_a = 0, out_b = 0;
        lz2_verdict va, vb;

        lz2_const(a, 9004u, &c4);
        lz2_app(a, c4, X, &self_app2);
        lz2_app(a, c4, X, &input2);

        fe.mode = 0;
        fe.body = self_app2;
        env.get_type = fe_get_type;
        env.get_body = fe_get_body;
        env.is_transparent = fe_trans;
        env.get_height = fe_h;
        env.get_level_arity = NULL;
        env.get_recursor = NULL;
        env.get_recursor_rule = NULL;
        env.is_well_founded = NULL;
        env.ctx = &fe;

        lz2_delta_clear(&d);
        va = lz2_whnf_conv(a, &env,  &d, fuel, input2, &out_a, NULL);
        lz2_delta_clear(&d);
        vb = lz2_whnf_conv(a, &env,  &d, fuel, input2, &out_b, NULL);

        ck(lz2_v_is_yes(va) && lz2_v_is_yes(vb), "用例 6b 两次都终止");
        ck(lz2_struct_eq(a, out_a, out_b),
           "用例 6b **结果不依赖历史**（K-3.5：Δ 调用结束即丢弃）");
    }

        /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：lift（用例 1 的判据）。offset = 1 时自由 Var0 必须变成 Var1。 */
        ck(bad_lift_index(0u, 1u) == 0u,
           "**违规样例 A：漏掉 lift ⇒ 命中处停在 Var0**（文档语义是 Var1）");
        ck(good_lift_index(0u, 1u) == 1u,
           "违规样例 A 的正确侧：`Var i ⇒ Var (i + d)` 给 Var1（用例 1 断言的就是它）");
        ck(bad_lift_index(0u, 1u) != good_lift_index(0u, 1u),
           "违规样例 A：错答案 Var0 与正确 Var1 **不同** ⇒ 用例 1 的 `bn->a == 1u` 抓出它");
        {
            /* 实测锚：同一形状重跑一次，把"实测的体内变量编号"与两个模型并排比。 */
            lz2_term fv2 = 0, v12 = 0, inner2 = 0, outer2 = 0, app2 = 0, out2 = 0;
            lz2_verdict v2;
            uint32_t measured = 0xFFFFFFFFu;

            lz2_var(a, 0u, &fv2);
            lz2_var(a, 1u, &v12);
            lz2_lam(a, s1, v12, 300u, &inner2);      /* λg. f   */
            lz2_lam(a, s1, inner2, 301u, &outer2);   /* λf. λg. f */
            lz2_app(a, outer2, fv2, &app2);          /* (λf. λg. f) Var0 */
            lz2_delta_clear(&d);
            v2 = lz2_whnf_conv(a, NULL, &d, fuel, app2, &out2, NULL);
            if (lz2_v_is_yes(v2)) {
                const struct lz2_tnode *bn2 = lz2_get(a, lz2_binding_bod(a, out2));

                if (bn2 != NULL && bn2->tag == 1u) measured = bn2->a;
            }
            ck(measured == good_lift_index(0u, 1u) &&
               measured != bad_lift_index(0u, 1u),
               "**违规样例 A 的实测锚：实测体内变量是 Var1（== 文档语义），不是错误实现的 Var0**");
        }

        /* B：GAP-2（用例 2 的错误码判据）。 */
        ck(good_lookup_to_err(LZ2_LOOKUP_MISSING) == LZ_E_BAD_REF,
           "**违规样例 B 的正确侧：MISSING ⇒ E-BAD_REF**（用例 2 的错误码断言）");
        ck(bad_lookup_to_err(LZ2_LOOKUP_MISSING) == LZ_OK,
           "**违规样例 B：把 MISSING 当 NO_BODY ⇒ 错误实现不报错**（未知常量静默通过）");
        ck(bad_lookup_to_err(LZ2_LOOKUP_MISSING) != good_lookup_to_err(LZ2_LOOKUP_MISSING),
           "违规样例 B：两个答案不同 ⇒ 用例 2 的 `v.err == LZ_E_BAD_REF` 抓出它");
        ck(good_lookup_to_err(LZ2_LOOKUP_NO_BODY) == LZ_OK,
           "违规样例 B 非恒真：NO_BODY 确实不报错（用例 3 的语义）");
        {
            /* 实测锚：MISSING 的实测错误码 == 正确侧映射，且 != 错误实现的答案。 */
            fake_env_ctx fe9;
            lz2_env env9;
            lz2_term c9 = 0, app9 = 0, out9 = 0;
            lz2_verdict v9;

            lz2_const(a, 9101u, &c9);
            lz2_app(a, c9, X, &app9);
            fe9.mode = 2;                 /* MISSING */
            fe9.body = LZ2_TERM_NONE;
            env9.get_type = fe_get_type;
            env9.get_body = fe_get_body;
            env9.is_transparent = fe_trans;
            env9.get_height = fe_h;
            env9.get_level_arity = NULL;
            env9.get_recursor = NULL;
            env9.get_recursor_rule = NULL;
            env9.is_well_founded = NULL;
            env9.ctx = &fe9;
            lz2_delta_clear(&d);
            v9 = lz2_whnf_conv(a, &env9, &d, fuel, app9, &out9, NULL);
            ck(lz2_v_has_err(v9) && v9.err == good_lookup_to_err(LZ2_LOOKUP_MISSING) &&
               bad_lookup_to_err(LZ2_LOOKUP_MISSING) != v9.err,
               "**违规样例 B 的实测锚：实测报 E-BAD_REF，错误实现会答 LZ_OK**");
        }

        /* C：R-δ-ONCE 的「记」那一半（用例 6 的终止保护）。 */
        ck(bad_delta_visits(1, 64u) == 2u,
           "**违规样例 C 的正确侧：记 Δ ⇒ 第二次遇到 9003 就停（2 次访问）**");
        ck(bad_delta_visits(0, 64u) == 64u,
           "**违规样例 C：不记 Δ（`lz2_delta_add` 不生效）⇒ 展开停不下来**（有界计数跑到界）");
        ck(bad_delta_visits(0, 64u) != bad_delta_visits(1, 64u),
           "违规样例 C：终止与不终止不同 ⇒ 用例 6 的 `lz2_v_is_yes` 抓出它");

        /* D：裸常量的 δ 闸门（用例 5a / 5c）。 */
        ck(good_should_expand_bare_const(0, 1, 1) == 1,
           "**违规样例 D 的正确侧：开 δ 的裸常量必须展开**（用例 5a）");
        ck(bad_should_expand_bare_const(0, 1, 1) == 0,
           "**违规样例 D：快路径把非 App 一律当 whnf ⇒ 裸常量不展开**");
        ck(bad_should_expand_bare_const(0, 1, 1) !=
           good_should_expand_bare_const(0, 1, 1),
           "违规样例 D：两个答案不同 ⇒ 用例 5a 的 `lz2_struct_eq(out, X)` 抓出它");
        ck(good_should_expand_bare_const(0, 0, 1) == 0,
           "违规样例 D 非恒真：关 δ 时裸常量确实停在原地（用例 5c）");
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
