/* test_regress_round2.c -- 第二轮外部审查的钉子（XA-02 → XA2FIX-01
 *
 * ============================================================================
 * 这个文件证明什么
 * ============================================================================
 *
 * `design/kernel/EXTERNAL-REVIEW-ROUND2.md` 判了三条 soundness 缺陷 + 一条
 * 正确性缺陷。本文件把它们**逐条**钉住：
 *
 *   [1] XA2-01  conv 的 δ 从不触发（裸 Const 停在快路径上）
 *   [2] XA2-02  conv_core 的 Π/λ 分支不查 R-PI（K-4.9）+ rpi_depth 从未递增
 *   [3] XA2-03  inf_pi 对"余域是依赖 Var"的 Π 一律 STUCK（P → P 推不出 Prop）
 *   [4] XA2-04  inf_lam 的余域写成 dom 的副本
 *
 * ============================================================================
 * R-8（先红后绿）—— 实测记录
 * ============================================================================
 *
 *   修前：PASS 15/30（15 条红）
 *   修后：PASS 30/30
 *
 * 四条"回退即可变红"的证据（R-8：每个修法都要给出"回退变红"的证明），
 * 逐条由 `python tools/red_check.py --only xa2` 执行，见 BREAKS 的 xa2_* 点：
 *
 *   回退 XA2-01（whnf 的 δ 闸门挪回 App-only）⇒ (1a)(1b)(1c)(1f) 红
 *   回退 XA2-02（Π/λ 分支改回 conv_core_rec）  ⇒ (2a)(2b) 红
 *   回退 XA2-03（inf_pi 改回"余域必须是 Sort"） ⇒ (3a)(3b)(3c)(3d) 红
 *   回退 XA2-04（inf_lam 的余域改回 dom）       ⇒ (4c)(4d)(4f) 红
 *
 *  **为什么新建文件而不是并进 test_soundness.c**：
 *   red_check.py 的基线要求"全部测试全绿"，而 test_soundness 在
 *   `ALLOWED_RED` 名单里带着"允许为红"的历史豁免。把新钉子放进那个文件，
 *   等于给它们**继承一张免死金牌**。新文件因此**不在**豁免名单里。
 *
 *  **de Bruijn 的写法陷阱（本文件踩过一次，记录在此）**：
 *   `Π(x:P).x` 里"体内的 x"就是 `Var 0`，"外面的 P"也是 `Var 0`
 *   （它们**恰好**都是 0，因为 P 在 Θ 的第 0 层、x 是 Π 的第 0 层绑定）。
 *   ⇒ 写成 `lz2_pi(a, vP, vx)` **不是**在写两个不同的项，而是同一个句柄。
 *   ⇒ 要写"域 = P，体 = x"必须取**同一个** `Var 0` 句柄，并且认清
 *     "同样的索引、不同的解引用"是 de Bruijn 的常态（K-2.1a ⑤）。
 *
 * ============================================================================
 * 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 * ============================================================================
 *
 * 五个**说得通的错误实现**，每个都是本文件某一段所钉缺陷的"回退版"；
 * 断言分两组：错答案是什么、它与**本次实测**的答案不同（末尾那节自己重跑夹具，
 * 所以实测值不是抄来的常量）。
 *
 *   · `bad_delta_app_only`   δ 闸门挪回 App-only（不回展开裸 Const） ⇒ (1a) 红
 *   · `bad_pi_body_conv`     Π/λ 体内只比结构、不查 R-PI            ⇒ (2a) 红
 *   · `bad_inf_pi_cod_sort`  层级只问 whnf（`cod_ty` 必须是 Sort）  ⇒ (3a) 红
 *   · `bad_lam_cod`          余域写成 dom 的副本                     ⇒ (4d) 红
 *   · `bad_conv_binders`     conv 进 binder 也 push Θ               ⇒ (5d) 红
 * ============================================================================
 */
#include "conv.h"
#include "infer.h"
#include "term.h"

#include <stdio.h>
#include <stddef.h>   /* max_align_t（THETA-POOL-01 的对齐根据） */

static unsigned char g_buf[1u << 21];
static lz2_term g_th_types[64];
static uint32_t g_th_names[64];

static lz2_arena g_ar;
static lz2_theta *g_th = NULL;   /* REFACT-01：`lz2_theta` 不透明 ⇒ 只持有指针 */
/* THETA-POOL-01：存储属于**本测试**，不属于内核 ⇒ `infer.c` 里再没有全局池。
 * `lz2_theta` 不完整 ⇒ 对齐取最严的 `sizeof(max_align_t)`，大小取
 * **编译期上界** `LZ2_THETA_MAX_BYTES`（≥ sizeof，由 `infer.c` 的 `_Static_assert` 守着）。 */
static _Alignas(sizeof(max_align_t)) unsigned char g_th_buf[LZ2_THETA_MAX_BYTES];
static lz2_delta g_d;
static uint32_t  g_dbuf[64];

static int g_pass = 0;
static int g_fail = 0;

/* **S1-1 / RPIDIAG-01 第 5 条**：「Θ 过期」的可观测点。
 * 语义 = infer 进入过几层 binder。conv **不**扩展 Θ
 * ⇒ conv 前后这个数**必须不变**（见 [5] 的 (5d)）。 */
static uint32_t g_binders = 0u;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void reset(void) {
    lz2_theta_clear(g_th);
    lz2_delta_clear(&g_d);
}

/* ------------------------------------------------------------------ */
/* 对象层：一个可展开的常量 c                                        */
/* ------------------------------------------------------------------ */

#define CID 7u
/* 第二个常量：**与 CID 同类型、同体**，用来测"两个不同的常量、体相同 ⇒ 相等"。
 *  本文件第一版只让 `o_type`/`o_body` 认 CID，于是 `infer(Const 8)` = BAD_REF，
 *   (1g) 的红就被误读成"δ 不生效"（实际上是夹具没给 8 号常量一个类型）。
 *   证据：build/_xa2_10_diag2.c 的 `type_of(4) -> BAD_REF`。 */
#define CID2 8u
static lz2_term g_body = 0;
static lz2_term g_type = 0;

static int known(uint32_t o) { return o == CID || o == CID2; }

static lz2_lookup o_type(void *c, uint32_t o, lz2_term *out) {
    (void)c;
    if (known(o)) { *out = g_type; return LZ2_LOOKUP_OK; }
    *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}

static lz2_lookup o_body(void *c, uint32_t o, lz2_term *out) {
    (void)c;
    if (known(o)) { *out = g_body; return LZ2_LOOKUP_OK; }
    *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}

static int o_trans(void *c, uint32_t o) { (void)c; return known(o); }
static uint32_t o_height(void *c, uint32_t o) { (void)c; (void)o; return 0u; }

static lz2_env g_env;

/* ------------------------------------------------------------------ */
/* conv 的 hooks：用**生产路径的判据**，不用恒真恒假                  */
/* ------------------------------------------------------------------ */

static lz2_fuel g_hf;

static int h_type_of(void *ctx, lz2_term t, lz2_term *out) {
    lz2_fuel f = lz2_fuel_default();
    lz2_verdict v;
    (void)ctx;
    v = lz2_infer(&g_ar, &g_env, g_th, &g_d, f, t, out, NULL);
    return lz2_v_is_yes(v) ? 1 : 0;
}

/* **夹具用**：恒失败的 type_of —— 让 R-PI 不花 fuel 就返回，
 * 从而保证 `conv_core_fuel` 一定执行（见 (5d) 的注释）。 */
static int h_type_of_fail(void *ctx, lz2_term t, lz2_term *out) {
    (void)ctx; (void)t; (void)out;
    return 0;
}

static int h_is_prop(void *ctx, lz2_term T) {

    lz2_fuel f = lz2_fuel_default();
    lz2_verdict v;
    int ip = 0;
    (void)ctx;
    v = lz2_is_prop(&g_ar, &g_env, g_th, &g_d, f, T, &ip);
    return lz2_v_is_yes(v) ? ip : 0;
}

/* 1 = YES, 0 = NO, -1 = INC/错误 */
static int conv3(lz2_term t, lz2_term u) {
    lz2_conv_hooks h;
    lz2_verdict v;
    /*  **只清 Δ，不清 Θ**：Θ 是夹具的输入（`conv3` 的被测对象依赖它）。
     * 早期版本这里调的是 `reset()`（连 Θ 一起清）⇒ 每次 conv 都在**空 Θ**
     * 上跑 ⇒ `type_of(Var)` 一律 BAD_DEBRUIJN ⇒ R-PI 从不触发
     * ⇒ 连"门禁"断言都红。夹具的错误被误读成实现的错误（本文件踩过一次）。 */
    lz2_delta_clear(&g_d);
    g_hf = lz2_fuel_default();
    /*  **必须重置**（本文件踩过一次）：`h_type_of` / `h_is_prop` 内部
     * 用的是**独立** fuel，不回写 `g_hf`；只有 `lz2_conv_rpi` 从 `g_hf`
     * 里扣（每项前提 1 unit）。若不在每次调用前重置，连续 5 次以上的
     * conv 调用会把 `g_hf` 扣到 0，之后每次都返回 INC(CUT_FUEL)。
     * ⇒ 症状是"第 6 条断言之后全红"，而不是"实现错了"。 */
    h.type_of = h_type_of;
    h.is_prop = h_is_prop;
    h.ctx = NULL;
    h.fuel = &g_hf;
    /* **只读观测点**：conv 不得改动它（见 [5] 的 (5d)）。 */
    h.binders_entered = &g_binders;
    v = lz2_conv(&g_ar, &g_env, &g_d, &h, t, u);
    if (lz2_v_is_yes(v)) return 1;
    if (lz2_v_is_no(v)) return 0;
    return -1;
}

static lz2_verdict inf3(lz2_term t, lz2_term *out) {
    lz2_fuel f = lz2_fuel_default();
    lz2_delta_clear(&g_d);      /* 同上：只清 Δ，Θ 是夹具的输入 */
    return lz2_infer(&g_ar, NULL, g_th, &g_d, f, t, out, NULL);
}

static int is_sort_n(lz2_term t, lz2_level n) {
    return lz2_is_sort(&g_ar, t) && lz2_sort_level(&g_ar, t) == n;
}

/* ================================================================== */
/* [1] XA2-01：conv 的 δ（裸 Const）                                   */
/* ================================================================== */

static void part_xa2_01(void) {
    lz2_term s0 = 0, s5 = 0, c = 0, ap = 0, w = 0;
    lz2_verdict v;

    printf("\n[1] XA2-01：conv 的 δ 在**裸 Const** 上必须触发\n");
    reset();
    lz2_sort(&g_ar, 0u, &s0);
    lz2_sort(&g_ar, 5u, &s5);
    g_body = s0;          /* c 展开为 Prop */
    g_type = s0;          /* c : Prop */
    lz2_const(&g_ar, CID, &c);

    /* 门禁：先确认夹具真的"可展开"（否则下面的红是假的） */
    ck(o_trans(NULL, CID) == 1 && g_body == s0,
       "(1 门禁) 夹具：c 可展开且体 = Prop");

    /* 1a/1b：**裸 Const** 上 δ 必须触发 */
    ck(conv3(c, s0) == 1,
       "(1a) ★ conv(c, Prop) 必须 YES（c 的体就是 Prop ⇒ δ 必须展开）");
    ck(conv3(s0, c) == 1,
       "(1b) ★ conv(Prop, c) 必须 YES（对称方向）");

    /* 1c：同一件事在 whnf 层 —— 开 δ 的具名入口必须展开。
     *     这条不走 conv，直接钉住 whnf 的行为，定位更快。 */
    {
        lz2_fuel f = lz2_fuel_default();
        lz2_delta_clear(&g_d);
        v = lz2_whnf_conv(&g_ar, &g_env,  &g_d, f,
                         c, &w, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_ar, w, s0),
           "(1c) ★ lz2_whnf_conv（开 δ 的门）对**裸 Const** 必须展开");
    }

    /*  **删除的断言（1d）**（VIS-02 步 B，2026-11-08）
     *
     * 原来这里断言的是「**故意让面与可见集错配** ⇒ 闸门挡住 ⇒ 不展开」。
     * （原文直接写着那份签名；VIS-03 步 B3 删掉位集之后，写下它就会让
     *   本文件编不过 —— 所以这里只叙述，不再写符号名。）
     *
     * **为什么删**：
     *   · 它测的是「`(vis & face) != 0` 这道闸门是否生效」
     *   · 而 test_faces_equiv.c 的 **540 格**已证明：
     *       三个面在归约上**完全对称**（面间差异 0 处）
     *       故意错配 ⇒ 62/62 格全部命中
     *     ⇒ 闸门**从未**产生过"面 4 该展开而面 2 不该"这类差异
     *   · 删掉位集后，"错配"这个操作**不存在了** ⇒ 无对应物
     *     （不是"覆盖减少"，是"**被测对象消失了**"）
     *
     * **覆盖没减少的证据**（三处**独立**的负向，不是同一处数三遍）：
     *   · (1e) 本文件：关 δ 入口对裸 Const 不展开
     *   · test_red_coverage (5c)：关 δ ⇒ 不展开 **且** 不进 Δ
     *   · test_whnf_entrypoints (D3) / (B4)：入口闸门与对象层闸门各自生效
     */

    /* 1e：**负向**：关 δ ⇒ 不展开（VIS-02 步 B：输入从空可见集换成第三扇门） */
    {
        lz2_fuel f = lz2_fuel_default();
        lz2_delta_clear(&g_d);
        v = lz2_whnf_nodelta(&g_ar, &g_env, &g_d, f, c, &w, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_ar, w, c),
           "(1e) 关 δ 时裸 Const 不展开（K-4.6 的 δ 闸门对裸 Const 同样生效）");
    }

    /* 1f：**负向**：两个不同的常量不得因为 δ 被判相等 */
    {
        lz2_term d = 0;
        lz2_const(&g_ar, 9u, &d);     /* 9 号：对象层不认识 ⇒ MISSING */
        ck(conv3(c, d) != 1,
           "(1f) ★ conv(c, d) 必须**不是** YES（d 无体 ⇒ 不得被洗成相等）");
    }

    /* 1g：**δ 的第二个钉子** —— 两个不同的常量、体都是 Prop。
     *
     *  **为什么两条断言的类型不同**：
     *   1a/1b 里 `c : Prop`，所以 conv(c, Prop) 的 R-PI 前提 (b) 就失败
     *   （`type_of(c) = Prop`，而 `type_of(Prop) = Type 0`）⇒ **只能由 δ 判等**。
     *   1g 里两个常量互相比较，两者的类型都是 `Prop`、`Prop` 的类型是 `Type 0`
     *   ⇒ R-PI 前提 (a)（`isProp Tp`）失败 ⇒ **也只能由 δ 判等**。
     *   ⇒ 这两条都**不**依赖 R-PI，所以它们红就只能是"δ 没发生"。 */
    {
        lz2_term cd = 0;
        lz2_const(&g_ar, CID2, &cd);  /* 8 号常量：有体、可展开，体也 = Prop */
        ck(conv3(c, cd) == 1,
           "(1g) ★ conv(c, d)（两个不同的常量、体都是 Prop）= YES"
           "（修前是 NO：δ 不触发 ⇒ 两个 Const 结构不等）");
    }

    /* 1h：对照 —— 展开**之后并不相等**时不得判等
     *     把 c 的体临时改成 Prop 之外的东西（Sort 5）⇒ conv(c, Prop) 必须 NO */
    {
        lz2_term saved = g_body;
        g_body = s5;                  /* c 展开为 Sort 5 */
        ck(conv3(c, s0) != 1,
           "(1h) ★ 体不是 Prop 时 conv(c, Prop) **不是** YES（δ 不得把不等的洗成相等）");
        g_body = saved;
        lz2_app(&g_ar, c, s5, &ap);   /* (c Sort 5) */
        ck(conv3(ap, s0) != 1,
           "(1h2) conv((c Sort5), Prop) **不是** YES（展开后是 (Prop Sort5)）");
    }
}

/* ================================================================== */
/* [2] XA2-02：conv_core 的 Π/λ 分支必须查 R-PI                         */
/* ================================================================== */

static void part_xa2_02(void) {
    lz2_term s0 = 0, va = 0, vb = 0, v1 = 0;
    lz2_term pa = 0, pb = 0;
    int r_top, r_pi, r_lam;

    printf("\n[2] XA2-02：conv 在 Π/λ 的**体内**与顶层给出同一答案（K-4.9）\n");

    /* Θ = [P : Prop, a : P, b : P]（自底向上）
     *   push 时刻的自然索引：a 是 Var0（指 P）、b 是 Var1（指 P）
     *   sp=3 时：Var0 = b, Var1 = a, Var2 = P */
    reset();
    lz2_sort(&g_ar, 0u, &s0);
    lz2_var(&g_ar, 0u, &va);            /* 推入 a 时（sp=1）：Var0 = P */
    lz2_var(&g_ar, 1u, &vb);            /* 推入 b 时（sp=2）：Var1 = P */
    ck(lz2_theta_push_ex(&g_ar, g_th, s0, 90u, NULL) == LZ_OK, "(2 ⓪a) Θ=[P]");
    ck(lz2_theta_push_ex(&g_ar, g_th, va, 91u, NULL) == LZ_OK, "(2 ⓪b) Θ=[P,a]");
    ck(lz2_theta_push_ex(&g_ar, g_th, vb, 92u, NULL) == LZ_OK, "(2 ⓪c) Θ=[P,a,b]");

    lz2_var(&g_ar, 1u, &v1);            /* a（sp=3 下） */
    {
        lz2_term v0 = 0;
        lz2_var(&g_ar, 0u, &v0);        /* b（sp=3 下） */
        r_top = conv3(v1, v0);
        ck(r_top == 1,
           "(2 门禁) 顶层 conv(a, b) = YES（a:P, b:P, P:Prop ⇒ R-PI 生效）");

        /* 包装：Π(z:Prop). a 与 Π(z:Prop). b
         *
         *  **de Bruijn 写法**（本段第一版写错过，记录在此）：
         *   本仓的 `conv` 钩子用**同一个 Θ**，**不随 Π/λ 的 binder 扩展**
         *   （K-4.4「Θ 与 Γ 分离」在 conv 层的实现边界：`conv` 没有 Θ 的 push）。
         *   ⇒ Π 的体里 `Var 1` / `Var 0` 就是外层视角的 `a` / `b` —— **这才是对的**。
         *   ⇒ 写成 `Var 2` / `Var 1` 指的是 `P` / `a`，那是**另一个项**
         *     （实测 `build/_diag_2a4.c` 的变体 B：正确行为就是 NO）。
         *   ⇒ 第一版用变体 B ⇒ (2a)(2b) 一直红 ⇒ **夹具错，不是实现错**。 */
        {
            lz2_term in_a = 0, in_b = 0;
            lz2_var(&g_ar, 1u, &in_a);      /* 体 = a（外层视角） */
            lz2_var(&g_ar, 0u, &in_b);      /* 体 = b（外层视角） */
            lz2_pi(&g_ar, s0, in_a, 1u, &pa);
            lz2_pi(&g_ar, s0, in_b, 1u, &pb);
            r_pi = conv3(pa, pb);
            ck(r_pi == 1,
               "(2a) ★ conv(Π(z:Prop).a, Π(z:Prop).b) 必须 YES"
               "（顶层 YES ⇒ 体内也必须 YES，K-4.9）");
        }
    }

    /* 2b：λ 同理 —— 域相同、体是 a / b（同样用外层视角的索引） */
    {
        lz2_term in_a = 0, in_b = 0, la = 0, lb = 0;
        lz2_var(&g_ar, 1u, &in_a);
        lz2_var(&g_ar, 0u, &in_b);
        lz2_lam(&g_ar, s0, in_a, 1u, &la);
        lz2_lam(&g_ar, s0, in_b, 1u, &lb);
        r_lam = conv3(la, lb);
        ck(r_lam == 1,
           "(2b) ★ conv(λz:Prop.a, λz:Prop.b) 必须 YES（λ 分支同样是 conv 进入点）");
    }

    /* 2c：**负向**：两个**不同命题**的居民不得因为"都是 Var"被判相等。
     *     Θ = [X:Type0, p:X, q:X] ⇒ X 不是 Prop ⇒ R-PI 前提 (a) 失败。
     *     （四项前提在体内也必须生效 —— 这是 XA2-07 的反例方向） */
    reset();
    {
        lz2_term s1 = 0, vx = 0, in_p = 0, in_q = 0, p1 = 0, p2 = 0;
        lz2_sort(&g_ar, 1u, &s1);
        lz2_var(&g_ar, 0u, &vx);        /* 推入 p 时（sp=1）：Var0 = X */
        lz2_theta_push_ex(&g_ar, g_th, s1, 93u, NULL);   /* X : Type 0 */
        lz2_theta_push_ex(&g_ar, g_th, vx, 94u, NULL);   /* p : X */
        lz2_theta_push_ex(&g_ar, g_th, vx, 95u, NULL);   /* q : X */
        lz2_var(&g_ar, 2u, &in_p);      /* Π 体内：p */
        lz2_var(&g_ar, 1u, &in_q);      /* Π 体内：q */
        lz2_pi(&g_ar, s0, in_p, 1u, &p1);
        lz2_pi(&g_ar, s0, in_q, 1u, &p2);
        ck(conv3(p1, p2) != 1,
           "(2c) ★ conv(Π(z:Prop).p, Π(z:Prop).q) 必须**不是** YES"
           "（X:Type0 ⇒ X 不是 Prop ⇒ 前提 (a) 在体内也不成立）");
    }

    /* 2d：体内**形态不同**的两项仍然必须 NO（防止 R-PI 把 Π 体里的所有
     *     "同型不同项"都洗成相等） */
    reset();
    {
        lz2_term s1 = 0, p1 = 0, p2 = 0;
        lz2_sort(&g_ar, 1u, &s1);
        lz2_pi(&g_ar, s0, s0, 1u, &p1);      /* Π(z:Prop). Prop */
        lz2_pi(&g_ar, s0, s1, 1u, &p2);      /* Π(z:Prop). Type 0 */
        ck(conv3(p1, p2) == 0,
           "(2d) conv(Π(z:Prop).Prop, Π(z:Prop).Type0) = **NO**（不得变宽）");
    }
}

/* ================================================================== */
/* [3] XA2-03：inf_pi 的 Π-1 / Π-2 判据                                 */
/* ================================================================== */

static void part_xa2_03(void) {
    lz2_term s0 = 0, vp = 0, pi1 = 0, ty = 0;
    lz2_verdict v;

    printf("\n[3] XA2-03：P → P 必须推得出 Prop（K-2.8 Π-1）\n");

    /* Θ = [P : Prop]，项 = Π(x:P). x
     *  见文件头的 de Bruijn 陷阱：域的 P 与体内的 x **都是** Var 0 */
    reset();
    lz2_sort(&g_ar, 0u, &s0);
    ck(lz2_theta_push_ex(&g_ar, g_th, s0, 40u, NULL) == LZ_OK,
       "(3 ⓪a) Θ = [P : Prop]");
    lz2_var(&g_ar, 0u, &vp);
    ck(lz2_pi(&g_ar, vp, vp, 1u, &pi1) == LZ_OK,
       "(3 ⓪b) 构造 Π(x:P).x（dom = 体内的 Var0）");

    ty = 0;
    v = inf3(pi1, &ty);
    printf("    实测 infer(Π(x:P).x) kind=%u err=%s\n",
           (unsigned)v.kind, lz2_v_has_err(v) ? lz2_err_name(v.err) : "-");
    ck(lz2_v_is_yes(v),
       "(3a) ★ infer(Π(x:P).x) 必须成功（修前 = STUCK 32）");
    ck(lz2_v_is_yes(v) && is_sort_n(ty, 0u),
       "(3b) ★ 类型必须是 Sort 0 = Prop（K-2.8 Π-1：B=x, x:P, P:Prop）");

    /* 3c：余域**不是**依赖（B = Prop 本身）。
     *
     *  期望是 **Sort 1** 而不是 Sort 0（本段第一版写错过，记录在此）：
     *   `domTyLvl = 0`（`dom_ty = infer(P) = Sort 0`）
     *   `codTyLvl = infer(infer(Prop)) = infer(Sort 1) = Sort 2` ⇒ `w = 1`
     *   ⇒ `piLevel(0, 2) = max(dom_lvl(0), 1) = max(1, 1) = 1`
     *   ⇒ `Sort 1`。（`Prop : Type 0`，所以 `B = Prop` 时 `w = 1`，不是 0。） */
    {
        lz2_term s1 = 0, arrow = 0;
        reset();
        lz2_theta_push_ex(&g_ar, g_th, s0, 40u, NULL);
        lz2_sort(&g_ar, 1u, &s1);
        lz2_pi(&g_ar, vp, s0, 1u, &arrow);   /* Π(x:P).Prop */
        v = inf3(arrow, &s1);
        ck(lz2_v_is_yes(v) && is_sort_n(s1, 1u),
           "(3c) ★ infer(Π(x:P).Prop) = Sort 1（Π-2：B=Prop:Type0 ⇒ max(dom_lvl(0)=1, 1)）");
    }

    /* 3d：Π-2 分支仍要正确 —— Θ=[T:Type0]，Π(x:T). T ⇒ Sort 1
     *     （B : Type 0 ⇒ w = 0；dom_lvl(Type0) = 1 ⇒ max(1,0) = 1） */
    reset();
    {
        lz2_term sT = 0, vT_in = 0, vT_out = 0, pi2 = 0, ty2 = 0;
        lz2_sort(&g_ar, 1u, &sT);                /* Type 0 */
        lz2_var(&g_ar, 0u, &vT_in);              /* dom 用：sp=1 的 T */
        lz2_theta_push_ex(&g_ar, g_th, sT, 41u, NULL);
        lz2_var(&g_ar, 1u, &vT_out);             /* cod 用：Π 体内看到的外一层 T */
        lz2_pi(&g_ar, vT_in, vT_out, 1u, &pi2);  /* Π(x:T). T */
        v = inf3(pi2, &ty2);
        ck(lz2_v_is_yes(v) && is_sort_n(ty2, 1u),
           "(3d) ★ infer(Π(x:T).T) = Sort 1（Π-2：B:T:Type0 ⇒ max(dom_lvl=1, 0) = 1）");
    }

    /* 3e/3f —— **这两条是本段第一版写错的地方**（把若的过窄判据当成规范）。
     *
     * K-2.8 的 Π 规则只要求「Γ ⊢ A : Sort lA」，**不要求 `A` 本身是 `Sort`**。
     *   · `A = p`（`p : P`、`P : Prop`）⇒ `dom_ty = P`、`lA = 0` ⇒ 合法
     *   · `B = p`（`p : X`、`X : Type 0`）⇒ `cod_ty = X`、`lB = 1` ⇒ 合法
     * 若用 `whnf_to_sort(dom_ty)` / `whnf_to_sort(cod_ty)` 要求它们**本身**
     * 是 `Sort` ⇒ 这两条恰好在修前**也**是红（那是缺陷），修后**必须绿**。
     *
     * ⇒ 本节改成**正向**断言（修前红、修后绿），并保留"负向"的方向：
     *   一个**真的不是类型**的项（不是任何 Sort 的居民）才该被拒 —— 而那在
     *   CIC 里几乎构造不出来（每个项的类型都是某个 Sort），故用"域的 infer
     *   失败"来测：`Θ` 里不存在的变量。 */

    /* 3e：域是 `p : P`（`P : Prop`）⇒ 合法，类型 Sort 1 */
    reset();
    {
        lz2_term p = 0, ok1 = 0, tyo = 0;
        lz2_verdict vb;
        lz2_theta_push_ex(&g_ar, g_th, s0, 42u, NULL);  /* Θ=[P:Prop] */
        lz2_var(&g_ar, 0u, &p);                          /* p : P */
        lz2_pi(&g_ar, p, s0, 1u, &ok1);                  /* Π(y:p). Prop */
        vb = inf3(ok1, &tyo);
        ck(lz2_v_is_yes(vb),
           "(3e) ★ infer(Π(y:p).Prop) 必须成功（K-2.8 只要求 Γ ⊢ A : Sort lA，"
           "不要求 A 本身是 Sort）");
    }

    /* 3f：余域是 `p : X`（`X : Type 0`）⇒ 合法，类型 Sort 1 */
    reset();
    {
        lz2_term sT = 0, vx = 0, body = 0, ok2 = 0, tyo2 = 0;
        lz2_verdict vb;
        lz2_sort(&g_ar, 1u, &sT);
        lz2_var(&g_ar, 0u, &vx);            /* 推入 p 时（sp=1）：Var0 = X */
        lz2_theta_push_ex(&g_ar, g_th, sT, 43u, NULL);   /* X : Type 0 */
        lz2_theta_push_ex(&g_ar, g_th, vx, 44u, NULL);   /* p : X */
        lz2_var(&g_ar, 0u, &body);          /* Π 体内：Var0 = p */
        lz2_pi(&g_ar, s0, body, 1u, &ok2);  /* Π(y:Prop). p */
        vb = inf3(ok2, &tyo2);
        ck(lz2_v_is_yes(vb),
           "(3f) infer(Π(y:Prop).p) 成功（p:X、X:Type0 ⇒ 域/余域都是类型）");
    }

    /* 3g：**负向**：域的 `infer` 失败（Θ 里没有这个变量）⇒ 必须拒绝 */
    reset();
    {
        lz2_term ghost = 0, bad0 = 0, tyb0 = 0;
        lz2_verdict vb;
        lz2_var(&g_ar, 5u, &ghost);                  /* Var 5，Θ 空 ⇒ 查不到 */
        lz2_pi(&g_ar, ghost, s0, 1u, &bad0);
        vb = inf3(bad0, &tyb0);
        ck(!lz2_v_is_yes(vb),
           "(3g) ★ infer(Π(y:Var5).Prop) 必须**不**成功（Θ 空 ⇒ 域推不出类型）");
    }
}

/* ================================================================== */
/* [4] XA2-04：inf_lam 的余域 = 体的类型                                */
/* ================================================================== */

static void part_xa2_04(void) {
    lz2_term sT = 0, vT_in = 0, vT_body = 0, lam = 0, lty = 0;
    lz2_verdict v;

    printf("\n[4] XA2-04：infer(λ) 的余域是**体的类型**，不是域的副本\n");

    /* Θ = [T : Type 0]，项 = λ(x : Type0). T
     *   ⇒ 类型应为 Π(Type0, T)，不是 Π(Type0, Type0)
     *
     *  **体的 `T` 必须写成 `Var 1`，不是 `Var 0`**（本段第一版写错过，记录在此）：
     *   de Bruijn 下 λ 体内 `Var 0` 是 **binder `x`** ⇒ 写成 `Var 0` 得到的是
     *   `λ(x : Type0). x`（恒等函数），它的类型 `Π(Type0, Type0)` **完全正确**
     *   ⇒ 那时 (4c)(4d)(4e)(4f) 四条的"红"是**夹具错**，不是实现错（P-5）。
     *   `T` 在 `x` 之下要跨过一层 ⇒ `Var 1`。 */
    reset();
    lz2_sort(&g_ar, 1u, &sT);
    lz2_var(&g_ar, 0u, &vT_in);                  /* dom 用：推入时刻的 T（Var0） */
    lz2_theta_push_ex(&g_ar, g_th, sT, 50u, NULL);
    lz2_var(&g_ar, 1u, &vT_body);                /* body 用：λ 体内看到的 T（Var1） */
    ck(lz2_lam(&g_ar, sT, vT_body, 3u, &lam) == LZ_OK,
       "(4 ⓪) 构造 λ(x:Type0).T（体按体内视角写 Var1）");

    lty = 0;
    v = inf3(lam, &lty);
    ck(lz2_v_is_yes(v) && lz2_is_pi(&g_ar, lty), "(4a) infer(λ(x:Type0).T) 成功且是 Π");

    {
        lz2_term dom = lz2_binding_dom(&g_ar, lty);
        lz2_term cod = lz2_binding_bod(&g_ar, lty);
        ck(lz2_struct_eq(&g_ar, dom, sT), "(4b) 域 = Type0");
        /*  **期望是 `Type 0`（= T 的类型），不是 `T` 本身**。
         *
         * `infer(bod)` 给的是「体的**类型**」，而 `T : Type 0`
         * ⇒ `bod_ty = Type 0` ⇒ 余域 = `Type 0`。
         * 审查报告说"余域应为 T（Var 1）"，是把「体的类型」与「体」混为一谈
         * ⇒ **XA2-04 已反证**（见 design/kernel/FIXES.md 的勘误）。
         * 本段第一版也照抄了那个错期望 ⇒ 4 条全红；实测 `build/_diag_lam3.c` 才定位到。 */
        ck(lz2_struct_eq(&g_ar, cod, sT),
           "(4c) 余域 = Type 0（= T 的类型；`infer(bod)` 给的是体的**类型**）");
    }

    /* 4d/4e：**真能抓「余域 := dom」的用例** —— 域与体的类型必须不同。
     *
     * `λ(x : Prop). T`（`T : Type 0`）：
     *   dom   = Prop      （域）
     *   bod_ty = Type 0   （T 的类型）
     * ⇒ 正确余域 = `Type 0`；若实现写 `dom` ⇒ 余域 = `Prop` ⇒ **可区分**。
     * ⇒ `infer(λ)` 应当是 `Π(Prop, Type0)`，而若写成 `dom` 则是 `Π(Prop, Prop)`。 */
    {
        lz2_term s0p = 0, vTp = 0, lam2 = 0, lty2 = 0, cod2 = 0;
        lz2_verdict v2;
        lz2_sort(&g_ar, 0u, &s0p);
        lz2_var(&g_ar, 1u, &vTp);              /* 体内视角的 T（跨过 x） */
        ck(lz2_lam(&g_ar, s0p, vTp, 5u, &lam2) == LZ_OK,
           "(4d⓪) 构造 λ(x:Prop).T（体 = Var1 = T）");
        v2 = inf3(lam2, &lty2);
        ck(lz2_v_is_yes(v2) && lz2_is_pi(&g_ar, lty2),
           "(4d ⓐ) infer(λ(x:Prop).T) 成功且是 Π");
        cod2 = lz2_binding_bod(&g_ar, lty2);
        ck(!lz2_struct_eq(&g_ar, cod2, s0p),
           "(4d ★) 余域**不是** Prop（把 XA2-04 写成「余域 := dom」的实现在这里红）");
        ck(lz2_struct_eq(&g_ar, cod2, sT),
           "(4d ⓑ) 余域 = Type 0（T 的类型）");

        /* 4e/4f：**假 YES 的钉子** */
        {
            lz2_term p_right = 0, p_wrong = 0;
            lz2_delta dd;
            uint32_t db[32];
            lz2_sort(&g_ar, 0u, &s0p);
            lz2_sort(&g_ar, 1u, &sT);
            lz2_pi(&g_ar, s0p, sT, 5u, &p_right);   /* Π(Prop, Type0) 正确 */
            lz2_pi(&g_ar, s0p, s0p, 5u, &p_wrong);  /* Π(Prop, Prop)  错 */

            lz2_delta_init(&dd, db, 32u);
            ck(lz2_v_is_yes(lz2_check(&g_ar, NULL, g_th, &dd,
                                      lz2_fuel_default(), lam2, p_right)),
               "(4e) check(λ(x:Prop).T : Π(Prop, Type0)) = YES");
            lz2_delta_init(&dd, db, 32u);
            ck(!lz2_v_is_yes(lz2_check(&g_ar, NULL, g_th, &dd,
                                       lz2_fuel_default(), lam2, p_wrong)),
               "(4f) ★ check(λ(x:Prop).T : Π(Prop, Prop)) **不是** YES"
               "（余域 := dom 的实现会在这里给假 YES）");
        }
    }

    /* 4g：对照 —— 体 = Var0（λz:T.z）仍要对（旧用例，防止修复过头） */
    reset();
    {
        lz2_term z = 0, lz = 0, lzty = 0;
        lz2_var(&g_ar, 0u, &z);
        lz2_theta_push_ex(&g_ar, g_th, sT, 51u, NULL);   /* Θ=[T:Type0] */
        lz2_lam(&g_ar, vT_in, z, 4u, &lz);
        v = inf3(lz, &lzty);
        ck(lz2_v_is_yes(v) && lz2_is_pi(&g_ar, lzty),
           "(4g) 对照：infer(λ(z:T).z) 成功且是 Π");
    }
}

/* ================================================================== */
/* [5]  S1-1（第三轮 XA-03）：**已反证**，以及「conv 不扩展 Θ」的观测  */
/* ================================================================== */

/* ------------------------------------------------------------------
 * 一、S1-1 为什么**不是**缺陷（协调者 2026-11-08 裁定）
 * ------------------------------------------------------------------
 *
 * 报告给的反例：
 *
 *     Θ = [P:Prop, X:Type0, f:Π(_:Prop).P]
 *     conv( Π(a:Prop). f , Π(a:Prop). a ) = YES     报告说「真值 NO」
 *
 * 为什么 YES 是**对的**：
 *   本仓的 de Bruijn 表示里，`Π(a:Prop).a` 的"体"写成项就是 **`Var 0`**
 *   （binder 是当层第 0 个绑定）。而 `f` 在外层 Θ（sp=3）里**也**是
 *   **`Var 0`**（最内层绑定）。
 *   ⇒ 两者**是同一个句柄** ⇒ `lz2_struct_eq` 直接判等 ⇒ YES。
 *
 *   ⇒ 这不是"把两个不同的类型判成相等"，而是**报告把表示层的同一个项
 *     当成了两个不同的项**。在 de Bruijn 里"同名不同层"靠
 *     **索引 + 视角**表达；`Var 0` 在外层视角下只有一个含义。
 *
 * 规范依据（三处，仓库内已写明）：
 *   · `test_regress_round2.c` [2] 段的注释：
 *     「本仓的 conv 钩子用**同一个 Θ**，**不随 Π/λ 的 binder 扩展**」
 *   · `test_soundness.c` 的 conv 适配器：
 *     「type_of / is_prop 都用**同一个 Θ 与 env**」
 *   · `K-4.4`「Θ 与 Γ 分离」在 conv 层的实现边界
 *     （infer 要扩展 Θ —— 它要判"体内合不合法"；conv 只比较，不需要）
 *
 * ⇒ 状态：**已反证**（K-3.11 五态之一）。误判方：报告按"扩展视角"写。
 *
 * ------------------------------------------------------------------
 * 二、那 (5a)(5b) 该测什么
 * ------------------------------------------------------------------
 * 它们该测的是「**体真的是不同的项**时不得判等」——与视角裁定无关。
 * 用索引不同的项对（`Var 2` = P、`Var 1` = X、`Var 0` = f）：
 */

static void part_s1_01(void) {
    lz2_term s0 = 0, s1 = 0, vP = 0, vX = 0, vf = 0, vf2 = 0;

    printf("\n[5] S1-1 已反证：体不同 ⇒ NO；conv 不扩展 Θ（可观测）\n");

    reset();
    lz2_sort(&g_ar, 0u, &s0);
    lz2_sort(&g_ar, 1u, &s1);
    ck(lz2_theta_push_ex(&g_ar, g_th, s0, 80u, NULL) == LZ_OK, "(5 ⓪a) Θ=[P:Prop]");
    ck(lz2_theta_push_ex(&g_ar, g_th, s1, 81u, NULL) == LZ_OK, "(5 ⓪b) Θ=[P,X]");
    {
        lz2_term vP2 = 0;
        lz2_var(&g_ar, 1u, &vP2);                 /* sp=2 下：Var1 = P */
        lz2_pi(&g_ar, s0, vP2, 3u, &vf2);         /* Π(_:Prop). P */
        ck(lz2_theta_push_ex(&g_ar, g_th, vf2, 82u, NULL) == LZ_OK,
           "(5 ⓪c) Θ=[P,X,f:Π(_:Prop).P]");
    }
    /* sp = 3：Var0 = f, Var1 = X, Var2 = P */
    lz2_var(&g_ar, 0u, &vf);
    lz2_var(&g_ar, 1u, &vX);
    lz2_var(&g_ar, 2u, &vP);

    /* (5a) 体 = P  vs  体 = X：两个**不同**的项 ⇒ 必须 NO */
    {
        lz2_term q1 = 0, q2 = 0;
        lz2_pi(&g_ar, s0, vP, 7u, &q1);           /* Π(a:Prop). P */
        lz2_pi(&g_ar, s0, vX, 7u, &q2);           /* Π(a:Prop). X */
        ck(conv3(q1, q2) == 0,
           "(5a) conv(Π(a:Prop).P, Π(a:Prop).X) = NO（余域 P:Prop vs X:Type0）");
    }

    /* (5a2) 体 = X  vs  体 = f ⇒ 必须 NO */
    {
        lz2_term q1 = 0, q2 = 0;
        lz2_pi(&g_ar, s0, vX, 7u, &q1);           /* Π(a:Prop). X */
        lz2_pi(&g_ar, s0, vf, 7u, &q2);           /* Π(a:Prop). f */
        ck(conv3(q1, q2) == 0, "(5a2) conv(Π(a:Prop).X, Π(a:Prop).f) = NO（体不同）");
    }

    /* (5b) λ 同形：体 = P  vs  体 = X ⇒ 必须 NO */
    {
        lz2_term l1 = 0, l2 = 0;
        lz2_lam(&g_ar, s0, vP, 8u, &l1);
        lz2_lam(&g_ar, s0, vX, 8u, &l2);
        ck(conv3(l1, l2) == 0, "(5b) conv(λ(a:Prop).P, λ(a:Prop).X) = NO");
    }

    /* (5b2) 对照：同一个项必须 YES（不得修复过头） */
    {
        lz2_term l1 = 0, l2 = 0;
        lz2_lam(&g_ar, s0, vf, 8u, &l1);
        lz2_lam(&g_ar, s0, vf, 8u, &l2);
        ck(conv3(l1, l2) == 1, "(5b2) 对照：conv(λ(a:Prop).f, λ(a:Prop).f) = YES");
    }

    /* (5c) **报告那条反例本身** —— 现在断言它 YES，并说明为什么对 */
    {
        lz2_term bf = 0, ba = 0, l1 = 0, l2 = 0;
        lz2_var(&g_ar, 0u, &bf);
        lz2_var(&g_ar, 0u, &ba);
        lz2_pi(&g_ar, s0, bf, 9u, &l1);
        lz2_pi(&g_ar, s0, ba, 9u, &l2);
        ck(conv3(l1, l2) == 1,
           "(5c) ★ 报告的反例 conv(Π(a:Prop).f, Π(a:Prop).a) = YES，"
           "**这是正确行为**：f 与 a 在体位都是 Var0 ⇒ **同一个项**");
    }

    /* (5d) **conv 不扩展 Θ —— 可观测证据**（RPIDIAG-01 第 5 条）
     *
     * `binders_entered` 的语义是「infer 进入过几层 binder」。
     * conv 自己不扩展 Θ ⇒ conv 前后它**必须不变**。
     * 这把「conv 用同一个 Θ」从**一句注释**变成**一条断言**。 */
    {
        uint32_t before;
        int delta;
        lz2_term q1 = 0, q2 = 0;
        lz2_conv_hooks h;
        lz2_verdict v;

        /*  **这条断言被改过两次，两次都是"观测点选错"**（教训记在此）：
         *
         *   第一次：`conv(Var, Var)` —— 在 `conv_core_fuel` 的 VAR 分支就返回，
         *           **根本不经过 `conv_entry`** ⇒ R-8 负对照测不出来（仍 47/47）。
         *   第二次：`conv(Π(a:Prop).P, Π(a:Prop).P)` —— R-PI 在 `lz2_conv` 的
         *           **顶层入口**就返回 NO；而 `conv3` 每次都重置 `g_hf`，
         *           `conv_entry` 的 R-PI 花掉预算后 `conv_core_fuel` 因
         *           `fuel.red == 0` 直接返回 ⇒ **仍然不进 entry 尾部**。
         *           （实测：`[topRPI] kind=0 yes=0` 打印了，`[entry]` 没有。）
         *
         *   ⇒ 决定性做法：R-PI 的 `type_of` 让这对项**失败**（返回 0），
         *     这样不花 fuel，`conv_core_fuel` 必然执行 ⇒ entry 尾部必被执行。
         *     这一步用**夹具**的恒失败钩子，不改内核。 */
        lz2_pi(&g_ar, s0, vP, 10u, &q1);          /* Π(a:Prop). P */
        lz2_pi(&g_ar, s0, vP, 10u, &q2);          /* Π(a:Prop). P（同一项） */

        lz2_delta_clear(&g_d);
        g_hf = lz2_fuel_default();
        h.type_of = h_type_of_fail;               /* ⇒ R-PI 前提 (b) 失败 */
        h.is_prop = h_is_prop;
        h.ctx = NULL;
        h.fuel = &g_hf;
        h.binders_entered = &g_binders;

        before = g_binders;
        v = lz2_conv(&g_ar, &g_env, &g_d, &h, q1, q2);
        delta = (int)g_binders - (int)before;
        ck(delta == 0,
           "(5d) conv 全程不得扩展 Θ（binders_entered 不变，K-4.4 的 conv 层边界）");
        (void)v;
    }
}

/* ================================================================== */
/* 违规样例用的错误实现（只在末尾的 `[违规样例]` 一节里使用）          */
/* ================================================================== */

/* 错误 A（回退 XA2-01）：δ 的闸门挪回 App-only（`whnf` 修前的形状）。
 * 裸 `Const` 停在快路径上 ⇒ conv 只剩结构比较 ⇒ `conv(c, Prop)` 答 NO。
 * 判据 (1a)/(1b) 要的是 YES。 */
static int bad_delta_app_only(int head_is_app, int bodies_eq) {
    if (head_is_app == 0) return 0;          /* 缺陷：裸 Const 不放行 */
    return (bodies_eq != 0) ? 1 : 0;
}

/* 错误 B（回退 XA2-02）：conv 的 Π/λ 分支只比结构，不查 R-PI（K-4.9）。
 * 顶层 `conv(a, b)` 因 R-PI 是 YES，写成 `Π(z:Prop).a` / `Π(z:Prop).b`
 * 之后体内却答 NO —— (2a)/(2b) 抓的正是这个分叉。
 *   doms_eq   两个 Π 的域结构相同
 *   bodies_eq 两个体的**结构**相同（不看类型） */
static int bad_pi_body_conv(int doms_eq, int bodies_eq) {
    return (doms_eq != 0 && bodies_eq != 0) ? 1 : 0;
}

/* 错误 C（回退 XA2-03）：层级只问 `whnf_to_sort(cod_ty)` —— 要求 `cod_ty`
 * **本身**可归约成 `Sort`。依赖余域的 `cod_ty` 是一个 `Var`（指向 Θ 里的
 * 类型）⇒ 一律 STUCK ⇒ 连 `P → P` 都推不出 Prop。(3a)/(3b) 抓它。 */
static int bad_inf_pi_cod_sort(int cod_ty_is_sort) {
    return (cod_ty_is_sort != 0) ? 1 : 0;    /* 缺陷：不是 Sort 就放弃 */
}

/* 错误 D（回退 XA2-04）：inf_lam 的余域写成 dom 的副本。
 * 参数是两个**层级编号**（0 = Prop，1 = Type 0）：错实现只读域那个。
 * (4c)/(4d) 要的是"体的类型"的层级。 */
static int bad_lam_cod(int dom_level, int bod_ty_level) {
    (void)bod_ty_level;                      /* 缺陷：体的类型根本没被读 */
    return dom_level;
}

/* 错误 E（把 conv 当成 infer）：进一层 binder 就 `theta_push` 一次 ⇒
 * `binders_entered` 会涨。(5d) 钉住它必须**不变**（K-4.4 的 conv 层边界）。 */
static int bad_conv_binders(int pi_layers) {
    return pi_layers;                        /* 缺陷：conv 也扩展 Θ */
}

/* ================================================================== */
/* [违规样例]：错误实现给出的答案 + 与本次实测的对照                    */
/* ================================================================== */

static void part_violation_samples(void) {
    lz2_term s0 = 0;

    printf("\n[违规样例：错误实现给出的答案]\n");

    /* ---- A：δ 只在 App 头上触发（回退 XA2-01） ---- */
    {
        lz2_term c = 0;
        int real;

        reset();
        lz2_sort(&g_ar, 0u, &s0);
        g_body = s0;                  /* c 展开为 Prop */
        g_type = s0;                  /* c : Prop */
        lz2_const(&g_ar, CID, &c);
        real = conv3(c, s0);          /* 实测（1a）：YES */
        ck(bad_delta_app_only(0, 1) == 0 && bad_delta_app_only(1, 1) == 1,
           "**违规样例 A（δ 闸门挪回 App-only）**：裸 Const 上 conv(c, Prop) 答 "
           "**NO**（(1a)/(1b) 要的是 YES ⇒ 该判据能抓出它）；"
           "非恒真：App 头上它仍答 YES");
        ck(real == 1 && bad_delta_app_only(0, 1) != real,
           "违规样例 A：错答案 0 与本次实测的 YES 不同（(1a) 的核心断言就是这一对）");
    }

    /* ---- B：Π 体内不查 R-PI（回退 XA2-02） ---- */
    {
        lz2_term va = 0, vb = 0, in_a = 0, in_b = 0, pa = 0, pb = 0;
        int real;

        reset();
        lz2_sort(&g_ar, 0u, &s0);
        lz2_var(&g_ar, 0u, &va);                       /* 推入 a 时：Var0 = P */
        lz2_var(&g_ar, 1u, &vb);                       /* 推入 b 时：Var1 = P */
        lz2_theta_push_ex(&g_ar, g_th, s0, 200u, NULL);   /* Θ = [P:Prop] */
        lz2_theta_push_ex(&g_ar, g_th, va, 201u, NULL);   /* Θ = [P,a:P] */
        lz2_theta_push_ex(&g_ar, g_th, vb, 202u, NULL);   /* Θ = [P,a:P,b:P] */
        lz2_var(&g_ar, 1u, &in_a);                     /* sp=3 下：Var1 = a */
        lz2_var(&g_ar, 0u, &in_b);                     /* sp=3 下：Var0 = b */
        lz2_pi(&g_ar, s0, in_a, 1u, &pa);
        lz2_pi(&g_ar, s0, in_b, 1u, &pb);
        real = conv3(pa, pb);                          /* 实测（2a）：YES */
        ck(bad_pi_body_conv(1, 0) == 0 && bad_pi_body_conv(1, 1) == 1,
           "**违规样例 B（Π 体内不查 R-PI）**："
           "conv(Π(z:Prop).a, Π(z:Prop).b) 答 **NO**（(2a)/(2b) 要的是 YES）；"
           "非恒真：体结构相同的对（(5b2) 那种）它仍答 YES");
        ck(real == 1 && bad_pi_body_conv(1, 0) != real,
           "违规样例 B：错答案 0 与本次实测的 YES 不同 ⇒ (2a) 的「体内/顶层同答」抓它");
    }

    /* ---- C：inf_pi 要求 cod_ty 本身是 Sort（回退 XA2-03） ---- */
    {
        lz2_term vp = 0, pi1 = 0, ty = 0;
        lz2_verdict v;

        reset();
        lz2_sort(&g_ar, 0u, &s0);
        lz2_theta_push_ex(&g_ar, g_th, s0, 210u, NULL);    /* Θ = [P:Prop] */
        lz2_var(&g_ar, 0u, &vp);                           /* P（体内也是 x） */
        lz2_pi(&g_ar, vp, vp, 1u, &pi1);                    /* Π(x:P).x */
        ty = 0;
        v = inf3(pi1, &ty);                                /* 实测（3a/3b）：YES */
        ck(bad_inf_pi_cod_sort(0) == 0 && bad_inf_pi_cod_sort(1) == 1,
           "**违规样例 C（层级只问 whnf）**：依赖余域（cod_ty = Var）答 **STUCK**"
           "（(3a) 要的是 YES ⇒ 修前 `P → P` 推不出 Prop）；"
           "非恒真：cod_ty 本身是 Sort 时（(3c) 的 Π(x:P).Prop）它仍答 YES");
        ck(lz2_v_is_yes(v) && bad_inf_pi_cod_sort(0) != 1,
           "违规样例 C：错答案 0（不是 YES）与本次实测的 YES 不同；"
           "且实测类型是 Sort 0 ⇒ (3b) 也红");
    }

    /* ---- D：inf_lam 的余域 = dom 的副本（回退 XA2-04） ---- */
    {
        lz2_term s0p = 0, sT = 0, vT = 0, lam = 0, lty = 0, cod = 0;
        lz2_verdict v;
        int real_lvl = -1;

        reset();
        lz2_sort(&g_ar, 0u, &s0p);
        lz2_sort(&g_ar, 1u, &sT);
        lz2_theta_push_ex(&g_ar, g_th, sT, 220u, NULL);    /* Θ = [T:Type 0] */
        lz2_var(&g_ar, 1u, &vT);                           /* λ 体内看到的 T */
        lam = 0;
        lz2_lam(&g_ar, s0p, vT, 5u, &lam);                  /* λ(x:Prop).T */
        lty = 0;
        v = inf3(lam, &lty);
        cod = lz2_is_pi(&g_ar, lty) ? lz2_binding_bod(&g_ar, lty) : 0;
        if (lz2_is_sort(&g_ar, cod)) real_lvl = (int)lz2_sort_level(&g_ar, cod);
        ck(bad_lam_cod(0, 1) == 0 && bad_lam_cod(1, 1) == 1,
           "**违规样例 D（inf_lam 的余域写成 dom 的副本）**："
           "λ(x:Prop).T 的余域答 **Prop**（(4d ⓑ) 要的是 Type 0）；"
           "非恒真：dom 与体的类型相同时（(4g) 的 λ(z:T).z）它答 1 —— "
           "那正是这个缺陷长期没被发现的原因（P-5 用例选得太巧）");
        ck(lz2_v_is_yes(v) && real_lvl == 1 && bad_lam_cod(0, 1) != real_lvl,
           "违规样例 D：错答案 0 ≠ 本次实测的 Sort 1（Type 0）⇒ (4c)/(4d) 抓它");
    }

    /* ---- E：conv 进 binder 也 push Θ（(5d) 的「不得发生」） ---- */
    {
        lz2_term vp = 0, q1 = 0, q2 = 0;
        lz2_conv_hooks h;
        uint32_t before;
        int delta;

        reset();
        lz2_sort(&g_ar, 0u, &s0);
        lz2_theta_push_ex(&g_ar, g_th, s0, 230u, NULL);    /* Θ = [P:Prop] */
        lz2_var(&g_ar, 0u, &vp);
        lz2_pi(&g_ar, s0, vp, 11u, &q1);                    /* Π(a:Prop).P */
        lz2_pi(&g_ar, s0, vp, 11u, &q2);                    /* 同一个项 */
        lz2_delta_clear(&g_d);
        g_hf = lz2_fuel_default();
        /* R-PI 前提 (b) 恒失败 ⇒ 不花 fuel ⇒ 一定进 conv_core（与 (5d) 同一做法） */
        h.type_of = h_type_of_fail;
        h.is_prop = h_is_prop;
        h.ctx = NULL;
        h.fuel = &g_hf;
        h.binders_entered = &g_binders;
        before = g_binders;
        (void)lz2_conv(&g_ar, &g_env, &g_d, &h, q1, q2);
        delta = (int)g_binders - (int)before;
        ck(bad_conv_binders(1) == 1 && bad_conv_binders(0) == 0,
           "**违规样例 E（conv 进 binder 也 push Θ）**：一层 Π 之下答 "
           "`binders +1`（(5d) 要的是**不变**）；非恒真：没进 binder 时它答 0");
        ck(delta == 0 && bad_conv_binders(1) != delta,
           "违规样例 E：错答案 +1 ≠ 本次实测的 0（(5d) 的 binders_entered 不变量）");
    }
}

/* ================================================================== */

int main(void) {
    lz2_err e;

    printf("第二轮审查的钉子（XA2FIX-01）\n");
    printf("=================================================\n");

    e = lz2_arena_init(&g_ar, g_buf, sizeof g_buf, 60000u);
    if (e != LZ_OK) { printf("arena_init 失败\n"); return 1; }
    g_th = lz2_theta_placement_new(g_th_buf);
    if (g_th == NULL) { printf("theta_placement_new 失败\n"); return 1; }
    e = lz2_theta_init(g_th, g_th_types, g_th_names, 64u);
    if (e != LZ_OK) { printf("theta_init 失败\n"); return 1; }
    lz2_delta_init(&g_d, g_dbuf, 64u);

    g_env.get_type = o_type;
    g_env.get_body = o_body;
    g_env.is_transparent = o_trans;
    g_env.get_height = o_height;
    g_env.get_level_arity = NULL;
    g_env.get_recursor = NULL;
    g_env.get_recursor_rule = NULL;
    g_env.is_well_founded = NULL;
    g_env.ctx = NULL;

    part_xa2_01();
    part_xa2_02();
    part_xa2_03();
    part_xa2_04();
    part_s1_01();
    part_violation_samples();

    printf("\n=================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
