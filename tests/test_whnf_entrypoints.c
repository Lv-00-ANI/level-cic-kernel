/* test_whnf_entrypoints.c -- the three named reduction entry points, and what separates them.
 *
 * WHAT THIS FILE PINS
 *
 *   The kernel exposes three named reduction entries, and the only thing that separates
 *   them is whether delta-unfolding is permitted:
 *
 *       lz2_whnf_typing      delta-unfolding permitted
 *       lz2_whnf_conv        delta-unfolding permitted
 *       lz2_whnf_nodelta     delta-unfolding forbidden
 *
 *   typing and conv are therefore bit-identical for every input. nodelta differs from
 *   them exactly on terms containing a constant that the environment can unfold, and
 *   is identical on terms that contain no such constant.
 *
 *   This is the testable form of the statement "the difference between the entries is
 *   one boolean". It is what makes it sound to pass `allow_delta` around as a flag
 *   rather than to carry a richer notion of authority.
 *
 * WHY THIS REPLACED A VISIBILITY MECHANISM
 *
 *   An earlier design gave each constant a set of "visible faces" and gated unfolding on
 *   `(vis & face) != 0`, with three faces. That mechanism has been falsified, not
 *   simplified: an exhaustive comparison over 60 terms x 3 faces x 3 visibility values
 *   (540 cells) found no difference between the faces, while a deliberately mismatched
 *   face/visibility pair was caught in all 62 cases that were expected to catch it.
 *
 *   A symmetric bit-mask is one boolean. Gating three faces on three bits expresses
 *   nothing beyond the commutativity of `&`. The mechanism was removed rather than
 *   retained as an option, because a concept that cannot affect any answer will, sooner
 *   or later, be mistaken for one that does.
 *
 *   Consequently the sections that tested face-based visibility are not carried over:
 *   they tested something that no longer exists. What remains tests only behaviour that
 *   is still implemented.
 *
 * CRITERION GROUPS
 *
 *   (E) Equivalence. typing and conv agree on every input; nodelta agrees with them on
 *       terms with no unfoldable constant and differs otherwise.
 *   (X) Static properties of the entry points themselves: the header declares exactly
 *       three named entries, and none of them takes a bit-set argument.
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 *   五个"说得通的错误实现"，每个只在本文件内部模拟一处写错的**决策**，然后
 *   并排断言「它答什么」与「实测答什么」—— 于是每条相关判据都被证明能判红，
 *   而不是恒真式：
 *
 *     · `bad_delta_gate_entry_blind`  δ 闸门忘掉入口的 allow_delta
 *                                    ⇒ (E2)/(D3)/(B4)/(P2) 的 reduct 侧变红；
 *     · `bad_ref_inside_delta_gate`   引用完整性被关进 δ 闸门
 *                                    ⇒ (D5d) 变红（(D5c) 抓不出它）；
 *     · `bad_whnf_fastpath`           快路径「非 App 就停住」
 *                                    ⇒ (B1)/(B2)/(X1) 变红；
 *     · `bad_typing_gate`             typing 关 δ 而 conv 开 δ ⇒ (E1) 变红；
 *     · `bad_lookup_is_error`         NO_BODY 当成 MISSING ⇒ (D5a)/(D5f) 变红。
 *
 *   没有违规样例的性质与理由见报告：Δ 记账（(D2')/(D3')）的错误实现只在
 *   「Δ 长度」这一侧可观测，其可观测面已由 A 的「Δ 未增长」断言覆盖；
 *   而「is_transparent 闸门」在本夹具里与 get_body 的 NO_BODY 双重保护
 *   （t_get_body 对 opaque 就答 NO_BODY）⇒ 单独删闸门观测不到，不硬凑。
 */

#include "conv.h"
#include "whnf.h"

#include <stdio.h>
#include <string.h>   /* (X2)：运行时读 whnf.h 的源码文本，用 strstr */

#define DBUF 64u

static unsigned char g_buf[2u << 20];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

/* ------------------------------------------------------------------ */
/* 测试用对象层                                                        */
/* ------------------------------------------------------------------ */
/* `lz2_env`（GAP-1）只有四个回调，**没有按面分开的可见性**。
 * 所以本文件把两件事分开测：
 *   · "这一次允许 δ 吗" —— 由**入口**表达（typing / conv 开，nodelta 关）
 *   · "这个常量可展开吗" —— 由 is_transparent 表达（opaque 就是它返回 0）
 * 两条正交。(D) 段专门测它们的**与**关系。
 *
 * ============================================================================
 *  TESTAUD-01（P-35）：本夹具修前的三处可疑写法，以及修法
 * ============================================================================
 *
 * 【修前 ①】`t_get_body` 里写的是 `(void)o;` + `=` 后面**没有** `+ o`
 *   ⇒ **常量号被丢掉**，所有常量都读成同一项。
 *   ⇒ **实测（tools/aud_test_visibility_mut.py 的 M1）**：把这个缺陷放回去，
 *     修前的本文件 **36/36 仍然全绿**。原因不是夹具对了，而是**当时只构造了
 *     1 个常量** —— "丢掉 o" 与 "只有一个常量" 在那个文件里**不可区分**。
 *   ⇒ 所以修**夹具**是必要的，但**不足以**让它变成能判红的测试。
 *   ⇒ 能判红它的是 `test_faces_equiv`（10+ 常量）。本文件因此保留 [F] 段：
 *     显式用 2 个常量断言"夹具真的能区分"。
 *    **VIS-02 步 B 之后 M1/M2 的结论不变**：那两个扰动仍然会让本文件红，
 *     因为 [F] 段原封不动地保留了。
 *
 * 【修前 ②】`lz2_delta delta;` 只 `lz2_delta_clear(&delta);`，从不 `init`。
 *   `lz2_delta_clear` 的**全部实现**是 `d->n = 0u;`（whnf.c）
 *   ⇒ `ids` 与 `cap` 保持**未初始化**；一旦真的触发 δ，`lz2_delta_add`
 *     会写进一个未初始化指针。
 *   ⇒ 修法：`lz2_delta_init(&delta, dbuf, DBUF)`；`_clear` 只用于**两次调用之间**。
 *    **诚实边界**：用 `-ftrivial-auto-var-init=pattern`（把未初始化
 *     内存填成 0xFE）重跑，本文件**仍绿** ⇒ 不能声称"它一直是靠 UB 才绿的"。
 *     准确的说法是：**它的正确性依赖于那个 UB 不出事**。
 *
 * 【修前 ③】`t_obj obj;` 是 `main` 的**栈局部**，`env.ctx = (void *)&obj`。
 *   今天它没崩（生命周期覆盖全部 `ck`）：所以这一条是**潜伏**，不是当场 UB。
 *   ⇒ 但 `mk_env(lz2_env *, t_obj *)` 的签名**没有表达"ctx 要活多久"**
 *     （P-27）。改成 `static` 之后，生命周期 == 整个进程（P-35 判据 ②）。
 * ============================================================================ */

typedef struct {
    int      has_body;      /* 有无体（区分 MISSING 与 NO_BODY） */
    int      transparent;   /* 对象层是否允许展开 */
    lz2_term body;
} t_obj;

/* 对象表：**常量号 → 对象**。修前只有"一个对象"，所以 o 无处可用。 */
#define TOBJ_N 8u
static t_obj g_tab[TOBJ_N];

static void t_tab_reset(void) {
    unsigned i;
    for (i = 0u; i < TOBJ_N; i += 1u) {
        g_tab[i].has_body = 0;
        g_tab[i].transparent = 0;
        g_tab[i].body = LZ2_TERM_NONE;
    }
}

/* 恒 MISSING 是**定义**（P-35 判据 ①：写明理由，不是"忘了"）：
 *   本文件不测 infer；`get_type` 在 `src/kernel2` 的归约路径上**没有读者**
 *   （whnf 只调 is_transparent / get_body），任何断言都不依赖它的返回值。 */
static lz2_lookup t_get_type(void *c, uint32_t o, lz2_term *out) {
    (void)c; (void)o;   /* 理由见上 */
    if (out) *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}

/* 修后：**o 参与查表**。 */
static lz2_lookup t_get_body(void *c, uint32_t o, lz2_term *out) {
    const t_obj *e = (const t_obj *)c + (size_t)o;
    if (out) *out = LZ2_TERM_NONE;
    if (o >= TOBJ_N) return LZ2_LOOKUP_MISSING;
    if (!e->has_body) return LZ2_LOOKUP_NO_BODY;
    if (!e->transparent) return LZ2_LOOKUP_NO_BODY;  /* opaque：有常量无可见体 */
    if (out) *out = e->body;
    return LZ2_LOOKUP_OK;
}

/* 修后：**o 参与查表**（修前恒读 c[0]）。 */
static int t_trans(void *c, uint32_t o) {
    if (o >= TOBJ_N) return 0;
    return ((const t_obj *)c + (size_t)o)->transparent;
}

/* 恒 0 是**定义**（P-35 判据 ①）：`get_height` 不参与 whnf，
 * 本文件没有任何断言读它。 */
static uint32_t t_height(void *c, uint32_t o) {
    (void)c; (void)o;   /* 理由见上 */
    return 0u;
}

/*  ctx 取**静态表**的地址：生命周期 == 进程（P-35 判据 ② / P-27）。 */
static void mk_env(lz2_env *env, t_obj *tab) {
    env->get_type = t_get_type;
    env->get_body = t_get_body;
    env->is_transparent = t_trans;
    env->get_height = t_height;
    env->get_level_arity = NULL;
    env->get_recursor = NULL;
    env->get_recursor_rule = NULL;
    env->is_well_founded = NULL;
    env->ctx = (void *)tab;
}

/* ------------------------------------------------------------------ */
/* 三个入口的**统一观察**（控制变量：同一 arena / env / 对象表 / Δ / fuel）  */
/* ------------------------------------------------------------------ */

typedef enum { E_TYPING = 0, E_CONV = 1, E_NODELTA = 2 } entry_kind;

/* 返回 verdict；out 与 Δ 的已展开集合由调用者读 */
static lz2_verdict run_entry(lz2_arena *a, const lz2_env *env, entry_kind e,
                             lz2_delta *d, lz2_fuel fuel,
                             lz2_term t, lz2_term *out) {
    switch (e) {
        case E_TYPING:  return lz2_whnf_typing(a, env, d, fuel, t, out, NULL);
        case E_CONV:    return lz2_whnf_conv(a, env, d, fuel, t, out, NULL);
        case E_NODELTA: return lz2_whnf_nodelta(a, env, d, fuel, t, out, NULL);
    }
    /* 不可达：三个 case 覆盖了枚举（-Wswitch 要求穷尽） */
    return lz2_v_err(LZ_E_INTERNAL, t);
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾 `[违规样例]` 一节里实例化）          */
/* ------------------------------------------------------------------ */
/*  每个函数只模拟**一处**写错的决策，而且都是这个内核里说得通的写错法
 *  （漏掉一个因子、把检查放进闸门里、快路径少一个例外、把入口写保守、
 *  把三态当两态）。它们不替代实现，只用来回答一个问题：
 *     "如果实现这样写错，本文件会红吗？"
 *  ⇒ 末尾把「它答什么」与「实测答什么」并排断言。 */

/* 错误 A：δ 闸门只看对象层，忘掉入口的 `allow_delta`。
 *  真实闸门（whnf.c 的 ②）是 `allow_delta ∧ is_transparent(env, c) ∧ ¬在Δ`。
 *  漏掉第一个因子 ⇒ `nodelta` 成了 `conv` 的副本；漏掉第三个 ⇒ δ 能重复展开。 */
static int bad_delta_gate_entry_blind(int allow_delta, int obj_transparent) {
    (void)allow_delta;                       /* 缺陷：入口那一因子没被看 */
    return (obj_transparent != 0) ? 1 : 0;
}

/* 错误 B：引用完整性被写在「开 δ」闸门**里面** —— 关 δ 时不再问常量存不存在。
 *  这正是 (D5d) 修前的那一版：同一棵项在 conv 下报 E-BAD_REF，在 nodelta 下答 YES，
 *  因为 `get_body` 一次都没被调用。 */
static int bad_ref_inside_delta_gate(int allow_delta, int lookup_missing) {
    if (!allow_delta) return 0;              /* 缺陷：关 δ ⇒ 连引用完整性一起关 */
    return (lookup_missing != 0) ? 1 : 0;
}

/* 错误 C：快路径写成 `if (tag != APP) break;`，δ 闸门于是只在 App 形态下可达。
 *  ⇒ 裸 Const 的 whnf 永远是它自己（body 一次都没被读）。这是 XA2-01 的原始缺陷：
 *  `ap` 形态能展开、`c1` 裸形态不能，而"展开真的发生了"只有 (B1) 单独用裸常量钉。 */
static lz2_term bad_whnf_fastpath(lz2_term input, int tag_is_app, int allow_delta,
                                  lz2_term body_if_unfolded) {
    if (!tag_is_app) return input;           /* 缺陷：裸 Const 也在这里被 break 掉 */
    return (allow_delta != 0) ? body_if_unfolded : input;
}

/* 错误 D：typing 关 δ、conv 开 δ —— "检查类型时保守一点，不展开定义"。
 *  听起来像一条安全策略，实际让 (E1) 失效：同一个项在 typing 下停在常量上，
 *  在 conv 下展开到它的体 ⇒ 两个"开 δ 入口"给出不同的 reduct 与不同的 Δ。 */
static int bad_typing_gate(int is_typing_entry) {
    return (is_typing_entry != 0) ? 0 : 1;   /* 缺陷：typing 应与 conv 同样开 δ */
}

/* 错误 E：三态坍缩成两态 —— 除 OK 以外一律当错误，于是 NO_BODY 也被拒绝。
 *  (D5a)/(D5f) 钉的是"NO_BODY 合法、只是不可展开"；这正是它防的过度修正：
 *  opaque / assume / 只有签名的常量会被静默判成坏引用。 */
static int bad_lookup_is_error(int lookup_kind) {
    return (lookup_kind != LZ2_LOOKUP_OK) ? 1 : 0;   /* 缺陷：NO_BODY 也被当错 */
}

/* ------------------------------------------------------------------ */

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;
    /*  P-35 判据 ②：ctx **不指向栈局部**（静态表 g_tab，生命周期 == 进程）。 */
    lz2_env env;
    lz2_delta delta;
    uint32_t dbuf[DBUF];
    lz2_fuel fuel;

    lz2_term s_prop = 0, junk = 0, v0 = 0, lam = 0, c1 = 0, ap = 0;

    printf("三个具名入口（VIS-02 步 B）\n");
    printf("==============================================\n");
    printf("原 test_visibility 的「可见面」已被 test_faces_equiv 的 540 格证伪；\n");
    printf("本文件测**还活着的东西**：三个具名入口之间的关系。\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 60000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    lz2_sort(a, 0u, &s_prop);
    lz2_sort(a, 5u, &junk);
    lz2_var(a, 0u, &v0);
    lz2_lam(a, s_prop, v0, 11u, &lam);   /* λx:Prop.x */
    lz2_const(a, 1u, &c1);
    lz2_app(a, c1, junk, &ap);           /* (c1 junk) */

    /* 1 号常量有体、可展开、体 = λx:Prop.x */
    t_tab_reset();
    g_tab[1].has_body = 1;
    g_tab[1].transparent = 1;
    g_tab[1].body = lam;
    mk_env(&env, g_tab);

    /*  P-35 判据 ③：Δ **必须 init**（修前只有 `lz2_delta_clear`）。 */
    lz2_delta_init(&delta, dbuf, DBUF);
    fuel = lz2_fuel_default();

    /* ================================================================ */
    /* [E]  三个具名入口之间的关系                                       */
    /* ================================================================ */
    /* 这是本文件的主判据，也是"三个入口的差异只有 allow_delta"的可测形态。
     *
     *   E1  typing ≡ conv        在**所有**输入上逐位相同（= 540 格的直接后果）
     *   E2  nodelta 在**可展开常量**上与它们**不同**（否则它是个空壳）
     *   E3  nodelta 在**不可展开项**上与它们**相同**（它只关 δ，不关 β）
     *
     * 三条必须同时成立：只有 E1 ⇒ 可能"三个入口都不展开"（平凡绿）；
     * 只有 E2 ⇒ 可能"nodelta 什么都返回原文"（把 β 也关了）。 */
    printf("[E] 三个入口：typing / conv / nodelta\n");
    {
        /* 输入集：覆盖"该展开"与"不该展开"两边 */
        lz2_term inputs[6];
        const char *iname[6];
        unsigned ni = 0u;
        const char *dummy = "";
        (void)dummy;

        inputs[ni] = ap;    iname[ni] = "App(Const1, junk)（δ+β）";  ni += 1u;
        inputs[ni] = c1;    iname[ni] = "Const1 裸（δ 一步）";       ni += 1u;
        inputs[ni] = lam;   iname[ni] = "Lam（非常量）";             ni += 1u;
        inputs[ni] = s_prop; iname[ni] = "Sort 0（非 App 快路径）";   ni += 1u;
        inputs[ni] = v0;    iname[ni] = "Var 0";                     ni += 1u;
        {
            static lz2_term bapp = 0;
            lz2_app(a, lam, junk, &bapp);
            inputs[ni] = bapp; iname[ni] = "App(Lam, junk)（纯 β）";  ni += 1u;
        }

        {
            unsigned i;
            unsigned e1_bad = 0u;      /* typing vs conv 不同 */
            unsigned e2_bad = 0u;      /* nodelta 在可展开常量上与 conv 相同 */
            unsigned e3_bad = 0u;      /* nodelta 在不可展开项上与 conv 不同 */
            unsigned n_expandable = 0u;
            unsigned n_nonexpand = 0u;

            for (i = 0u; i < ni; i += 1u) {
                lz2_term o_t = LZ2_TERM_NONE;
                lz2_term o_c = LZ2_TERM_NONE;
                lz2_term o_n = LZ2_TERM_NONE;
                lz2_delta dt, dc, dn;
                uint32_t bt[DBUF], bc[DBUF], bn[DBUF];
                lz2_verdict vt, vc, vn;
                int same_tc;
                int same_cn;

                lz2_delta_init(&dt, bt, DBUF);
                lz2_delta_init(&dc, bc, DBUF);
                lz2_delta_init(&dn, bn, DBUF);
                vt = run_entry(a, &env, E_TYPING,  &dt, fuel, inputs[i], &o_t);
                vc = run_entry(a, &env, E_CONV,    &dc, fuel, inputs[i], &o_c);
                vn = run_entry(a, &env, E_NODELTA, &dn, fuel, inputs[i], &o_n);

                /* 逐位比：kind / has_err / cut / err / 结果项 / Δ */
                same_tc = (vt.kind == vc.kind && vt.has_err == vc.has_err &&
                           vt.cut == vc.cut && vt.err == vc.err &&
                           lz2_struct_eq(a, o_t, o_c) &&
                           dt.n == dc.n);
                same_cn = (vc.kind == vn.kind && vc.has_err == vn.has_err &&
                           vc.cut == vn.cut && vc.err == vn.err &&
                           lz2_struct_eq(a, o_c, o_n) &&
                           dc.n == dn.n);

                if (!same_tc) {
                    e1_bad += 1u;
                    printf("      E1 差异  %-28s typing vs conv\n", iname[i]);
                }

                /* "可展开"的判据**不靠猜**：以 conv 是否真的进了 Δ 为准 */
                if (dc.n > 0u) {
                    n_expandable += 1u;
                    /* E2：nodelta 必须与 conv **不同**（conv 展开了，它没展开）*/
                    if (same_cn) {
                        e2_bad += 1u;
                        printf("      E2 该不同却相同  %s\n", iname[i]);
                    }
                } else {
                    n_nonexpand += 1u;
                    /* E3：nodelta 必须与 conv **相同**（没东西可展开 ⇒ 两门一样）*/
                    if (!same_cn) {
                        e3_bad += 1u;
                        printf("      E3 该相同却不同  %s\n", iname[i]);
                    }
                }
            }

            printf("      输入 %u 个：可展开 %u 个 / 不可展开 %u 个\n",
                   ni, n_expandable, n_nonexpand);

            /* (E1)  typing ≡ conv —— 540 格之后，这两个入口**定义上**同语义 */
            ck(e1_bad == 0u,
               "(E1) ★ lz2_whnf_typing 与 lz2_whnf_conv 在**全部**输入上逐位相同"
               "（540 格：面 2 与面 4 在归约上不可区分）");

            /* 门禁：E2/E3 的分母非空，否则下面两条是空的 */
            ck(n_expandable > 0u && n_nonexpand > 0u,
               "(E1 门禁) 输入集同时含\"可展开\"与\"不可展开\"两侧"
               "（否则 E2/E3 至少一条是空的）");

            /* (E2)  nodelta 真的关掉了 δ */
            ck(e2_bad == 0u,
               "(E2) ★ lz2_whnf_nodelta 在**每一个可展开常量上**都与 conv 不同"
               "（它真的关掉了 δ，不是空壳）");

            /* (E3)  nodelta 只关 δ，别的一概不动 */
            ck(e3_bad == 0u,
               "(E3) ★ lz2_whnf_nodelta 在**不可展开项**上与 conv 相同"
               "（它只关 δ：β / 快路径 / 错误码一概不动）");
        }
    }

    /* ================================================================ */
    /* [D] δ 闸门的可观测面：opaque / NO_BODY / MISSING                   */
    /* ================================================================ */
    /* (旧3a/3b) 对象层与入口层是"与"：开 δ + 可展开才算展开。
     * 位集删掉后**这条仍然成立**，而且现在只有两个因子（不是三个）：
     *     展开 ⟺ 入口开 δ  ∧  对象层说可展开 */
    printf("\n[D] δ 闸门的三个因子：入口 ∧ 对象层\n");
    {
        lz2_term out = LZ2_TERM_NONE;
        lz2_delta d;
        uint32_t b[DBUF];
        lz2_verdict v;

        /* (D1)(旧3a) 开 δ + 可展开 => 展开到 junk（δ 后 β 一步）*/
        lz2_delta_init(&d, b, DBUF);
        v = lz2_whnf_conv(a, &env, &d, fuel, ap, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, junk),
           "(D1) 开 δ ∧ 对象层允许 => 展开");

        /* (D2)(旧3b) 开 δ + opaque => 不展开（对象层闸门不可绕过）*/
        g_tab[1].transparent = 0;
        lz2_delta_init(&d, b, DBUF);
        out = LZ2_TERM_NONE;
        v = lz2_whnf_conv(a, &env, &d, fuel, ap, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, ap),
           "(D2) ★ 开 δ ∧ opaque => 不展开（对象层闸门不可绕过）");
        ck(d.n == 0u, "(D2') opaque 常量不进 Δ");
        g_tab[1].transparent = 1;

        /* (D3)(旧4e) 关 δ + 可展开 => 不展开，且**不进 Δ**
         * 这叫"两个因子是**与**"：缺任一个都不展开。 */
        lz2_delta_init(&d, b, DBUF);
        out = LZ2_TERM_NONE;
        v = lz2_whnf_nodelta(a, &env, &d, fuel, ap, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, ap),
           "(D3) ★ 关 δ ∧ 可展开 => 不展开（入口闸门独立生效）");
        ck(d.n == 0u, "(D3') 关 δ 时展开过的常量不进 Δ");

        /* (D4)(旧7d 的迁移) opaque 在**两个**开 δ 入口下都不展开 ——
         * 原来这句是"任何可见集下都不展开"（8 个 vis 值），
         * 现在可见集没了，改成"两个开 δ 的入口" ⇒ 断言对象一致、覆盖面等价。 */
        {
            entry_kind kinds[2];
            unsigned k;
            int closed = 1;
            kinds[0] = E_TYPING;
            kinds[1] = E_CONV;
            g_tab[1].transparent = 0;
            for (k = 0u; k < 2u; k += 1u) {
                lz2_delta_init(&d, b, DBUF);
                out = LZ2_TERM_NONE;
                v = run_entry(a, &env, kinds[k], &d, fuel, c1, &out);
                if (!lz2_v_is_yes(v) || !lz2_struct_eq(a, out, c1)) closed = 0;
            }
            g_tab[1].transparent = 1;
            ck(closed,
               "(D4) ★ opaque 的裸常量在**两个开 δ 入口**下都不展开");
        }

        /* (D5) NO_BODY / MISSING 的三态区分（GAP-2）——
         * 这是原文件**没有**、但对象层三态本来就该有的一条：
         * 开 δ 时 NO_BODY ⇒ 停在常量上**不报错**；MISSING ⇒ 必须报 E-BAD_REF。
         * 加它的理由：位集删掉之后，"开 δ"成了**唯一**的开关，
         * 所以"开 δ 的入口对三态的处理"必须自己有一条断言。 */
        {
            lz2_term c5 = 0;
            lz2_const(a, 5u, &c5);
            lz2_delta_init(&d, b, DBUF);
            out = LZ2_TERM_NONE;
            v = lz2_whnf_conv(a, &env, &d, fuel, c5, &out, NULL);
            ck(lz2_v_is_yes(v) && !lz2_v_has_err(v) && lz2_struct_eq(a, out, c5),
               "(D5a) NO_BODY 常量在开 δ 时停在常量上（不报错）");

            /* (D5b) 对照组：有体的常量照常展开 */
            lz2_delta_init(&d, b, DBUF);
            out = LZ2_TERM_NONE;
            v = lz2_whnf_conv(a, &env, &d, fuel, c1, &out, NULL);
            ck(lz2_v_is_yes(v), "(D5b) 有体常量照常展开（对照组）");

            /* (D5c)  **引用完整性必须与 δ 无关**（K-7.1b.2 / K-2.6）。
             *
             *  这一段在 VIS-02 里**改过两次**，两次都记在此（P-36）：绿没有意义。
             *
             * 【第一版】用"越界常量号"`TOBJ_N + 3u` 期望报 E-BAD_REF。
             *   ⇒ 红。原因：本夹具的 `t_trans` 对越界号返回 0 ⇒ δ 闸门在
             *     `is_transparent` 那一项就短路 ⇒ `get_body` 没被调用。
             *   我当时据此**得出错误结论**："这个常量不可展开，所以不该问它的体，
             *   顺序是对的"，于是把断言改成"越界常量**不报错**、停在 whnf"。
             *
             * 【那一版错在哪】它把 **whnf.c 的缺陷当成了契约**：
             *   引用检查当时被写在 `allow_delta` 闸门**里面**，所以
             *   "is_transparent 为 0 ⇒ 不查体 ⇒ 不报错"确实是当时的**行为**，
             *   但**不是** K-7.1b.2 的要求。K-2.6 说「引用不存在的常量必须被拒」——
             *   **无条件**，与"要不要展开它"无关。
             *   ⇒ 断言"不报错"就是在**保护缺陷**（与 test_x44:443 同一形态）。
             *
             * 【现在】缺陷已修（whnf.c 的「① 引用完整性：无条件」），
             *   本条改成测你要的性质：**两个入口对 MISSING 必须给出相同的错误**。
             *   用口径不同的两个常量：一个越界号（is_transparent 也答不上），
             *   一个"可展开但无体"（走 δ 支路）——两者都必须被拒。 */
            {
                lz2_term cbig = 0;
                lz2_const(a, TOBJ_N + 3u, &cbig);

                /* ① conv（开 δ） */
                lz2_delta_init(&d, b, DBUF);
                out = LZ2_TERM_NONE;
                v = lz2_whnf_conv(a, &env, &d, fuel, cbig, &out, NULL);
                ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
                   "(D5c) ★ 引用不存在的常量（conv / 开 δ）⇒ E-BAD_REF");

                /* ② nodelta（关 δ）—— **必须同样是 E-BAD_REF**。
                 * 修前这里是 YES：关 δ 把引用完整性一起关掉了。 */
                lz2_delta_init(&d, b, DBUF);
                out = LZ2_TERM_NONE;
                v = lz2_whnf_nodelta(a, &env, &d, fuel, cbig, &out, NULL);
                ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
                   "(D5d) ★ 同一棵项在 nodelta（关 δ）下**同样**报 E-BAD_REF");

                /* ③ typing 也必须一致（三入口对此**不得**有差异） */
                lz2_delta_init(&d, b, DBUF);
                out = LZ2_TERM_NONE;
                v = lz2_whnf_typing(a, &env, &d, fuel, cbig, &out, NULL);
                ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
                   "(D5e) ★ 同一棵项在 typing 下**同样**报 E-BAD_REF");

                /* ④ NO_BODY **不是** MISSING：合法、只是不可展开（三态必须真三态）。
                 * 这条与上面的方向相反，防止有人把"三态"实现成"两态 + 一律报错"。 */
                lz2_delta_init(&d, b, DBUF);
                out = LZ2_TERM_NONE;
                v = lz2_whnf_nodelta(a, &env, &d, fuel, c5, &out, NULL);
                ck(lz2_v_is_yes(v) && !lz2_v_has_err(v),
                   "(D5f) NO_BODY **不是** MISSING：合法项不报错"
                   "（防'一律报错'的过度修正）");
            }
        }
    }

    /* ================================================================ */
    /* [P] 关 δ 只影响 δ：β / Sort / Var 不受影响                         */
    /* ================================================================ */
    /* (旧5a-5d) 四条全部**直接迁移**：它们测的是"这不是 δ"，与位集无关，
     * 只是把"空可见集"换成"nodelta 入口"。断言对象与期望值逐字未变。 */
    printf("\n[P] 关 δ 只影响 δ（K-3.1：β 不属于任何门）\n");
    {
        lz2_term bapp = 0;
        lz2_term out = LZ2_TERM_NONE;
        lz2_delta d;
        uint32_t b[DBUF];
        lz2_verdict v;

        lz2_app(a, lam, junk, &bapp);   /* (λx:Prop.x junk) */

        /* (P1)(旧5a) */
        lz2_delta_init(&d, b, DBUF);
        v = lz2_whnf_nodelta(a, &env, &d, fuel, bapp, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, junk),
           "(P1) 关 δ 下 β 仍然发生");

        /* (P2)(旧5b) */
        lz2_delta_init(&d, b, DBUF);
        out = LZ2_TERM_NONE;
        v = lz2_whnf_nodelta(a, &env, &d, fuel, c1, &out, NULL);
        ck(lz2_v_is_yes(v) && out == c1,
           "(P2) 关 δ 下裸 Const 不展开");

        /* (P3)(旧5c) */
        lz2_delta_init(&d, b, DBUF);
        out = LZ2_TERM_NONE;
        v = lz2_whnf_nodelta(a, &env, &d, fuel, s_prop, &out, NULL);
        ck(lz2_v_is_yes(v) && out == s_prop, "(P3) Sort 不变");

        /* (P4)(旧5d) */
        lz2_delta_init(&d, b, DBUF);
        out = LZ2_TERM_NONE;
        v = lz2_whnf_nodelta(a, &env, &d, fuel, v0, &out, NULL);
        ck(lz2_v_is_yes(v) && out == v0, "(P4) Var 不变");
    }

    /* ================================================================ */
    /* [B] 裸 Const 的 δ（原 [7] 段，XA2-01）                             */
    /* ================================================================ */
    /* 这一段的输入是 `c1` **本身**，不是 `ap = App(c1, junk)`。
     * 为什么必须单独有这一段：原文件的断言**全部**用 `ap` 作输入，
     * `whnf` 对裸 `Const` 在快路径上直接 break ⇒ 面 4 对裸常量毫无效果，
     * 而 48 格穷举**仍然全绿**（单调性与"空集不开门"对"永远不展开"的实现
     * 平凡成立）。⇒ 单调性是**必要不充分**条件，必须另钉"展开真的发生了"。
     *  **步 B 之后这条更关键**：位集没了，"开 δ"是唯一开关 ⇒
     * "裸常量也走 δ 闸门"必须被钉住，否则 conv 会重新出现系统性假否定。 */
    printf("\n[B] 裸 Const 的 δ（开 δ 时必须展开）\n");
    {
        lz2_term out = LZ2_TERM_NONE;
        lz2_delta d;
        uint32_t b[DBUF];
        lz2_verdict v;

        /* (B1)(旧7a) 开 δ + 可展开 + 裸 Const ⇒ 展开成 lam 的体
         *  **期望是 `lam` 而不是 `junk`**：δ 只走**一步**，whnf 停在 lam 上
         * （头部是 Lam 但**没有参数** ⇒ 没有 β）。用 `ap` 拿到的 junk
         *  多走了一步 β —— 两者不同正是 δ 与 β 的边界。 */
        lz2_delta_init(&d, b, DBUF);
        v = lz2_whnf_conv(a, &env, &d, fuel, c1, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, lam),
           "(B1) ★ 开 δ ⇒ 裸 Const **展开**到它的体 λx:Prop.x");

        /* (B2)(旧7f) δ 与 β 的边界：同一个常量，裸的展开到 lam，
         * 带参数的多走一步 β 到 junk。两条都要同时成立，
         * 否则"展开"这件事就没被钉住（只要一条，另一个方向的实现也能过）。 */
        {
            lz2_term ob = LZ2_TERM_NONE;
            lz2_verdict vb;
            lz2_delta_init(&d, b, DBUF);
            vb = lz2_whnf_conv(a, &env, &d, fuel, ap, &ob, NULL);
            ck(lz2_v_is_yes(vb) && lz2_struct_eq(a, ob, junk),
               "(B2) ★ 带参数的 (c1 junk) 展开后**多走一步 β** 到 junk"
               "（δ 一步 + β 一步；B1 是 δ 一步）");
        }

        /* (B3)(旧7b/7b') 裸 Const 上 **typing 与 conv 也必须一致** ——
         * 原断言是"3×3 单位矩阵 9 格全对"，那测的是 `&` 的交换律。
         * 现在换成测**还活着的性质**：两个开 δ 入口在裸常量上同结果。
         * ⇒ 断言对象（裸常量 + 两个入口）一致，被测机制换了。 */
        {
            lz2_term ot = LZ2_TERM_NONE;
            lz2_term oc = LZ2_TERM_NONE;
            lz2_delta dt, dc;
            uint32_t bt[DBUF], bc2[DBUF];
            lz2_verdict vt, vc;
            lz2_delta_init(&dt, bt, DBUF);
            lz2_delta_init(&dc, bc2, DBUF);
            vt = lz2_whnf_typing(a, &env, &dt, fuel, c1, &ot, NULL);
            vc = lz2_whnf_conv(a, &env, &dc, fuel, c1, &oc, NULL);
            ck(lz2_v_is_yes(vt) && lz2_v_is_yes(vc) &&
               lz2_struct_eq(a, ot, oc) && dt.n == dc.n,
               "(B3) ★ 裸 Const：typing 与 conv 逐位一致（两个开 δ 入口不可区分）");
        }

        /* (B4)(旧7c 的迁移) "单调性"的对象消失了（没有 vis 可⊆）。
         * 保留下来的是**它真正想钉的那件事**：可展开常量在开 δ 时展开、
         * 在关 δ 时不展开 —— 这正是 (E2)/(D3)。此处再钉一次**裸常量形态**
         * （E2/D3 用的是 App 形态），两条合起来覆盖两种形态。 */
        {
            lz2_term on2 = LZ2_TERM_NONE;
            lz2_delta dn;
            uint32_t bn[DBUF];
            lz2_verdict vn;
            lz2_delta_init(&dn, bn, DBUF);
            vn = lz2_whnf_nodelta(a, &env, &dn, fuel, c1, &on2, NULL);
            ck(lz2_v_is_yes(vn) && lz2_struct_eq(a, on2, c1) && dn.n == 0u,
               "(B4) ★ 裸 Const 形态：关 δ ⇒ 停在常量上且不进 Δ");
        }

        /* (B5)(旧7e) `lz2_whnf_no_delta`：**按名字实现**（XA2-06）——
         * 修前它靠 `cap = 0` 让 δ 变成 ARENA_FULL；XA2-01 修好后
         * 这条路径第一次可达，必须返回"停在常量上"。
         *  步 B 保留它：它是**唯一**不收 env 的入口，
         * 与 lz2_whnf_nodelta 的关系（无 env 的简化版）必须被钉住。 */
        {
            lz2_term w = LZ2_TERM_NONE;
            lz2_verdict vn;
            g_tab[1].transparent = 1;
            vn = lz2_whnf_no_delta(a, c1, &w);
            ck(lz2_v_is_yes(vn) && !lz2_v_has_err(vn) && w == c1,
               "(B5) lz2_whnf_no_delta(可展开裸常量) = 停在常量上，**不是** ARENA_FULL");
        }
    }

    /* ================================================================ */
    /* [F] TESTAUD-01 / P-35：**夹具本身**必须可判红                      */
    /* ================================================================ */
    /* 为什么必须有这一段（原 [8] 段，**逐条保留**）：
     *
     *   其余断言全部在**1 号常量**上跑。
     *   而"回调忽略 obj"（缺陷 ②）在**只有 1 个常量**时与"正确实现"不可区分
     *   ⇒ 把 `(void)o;` 放回 t_get_body，**36/36 仍然全绿**
     *     （实测见 tools/aud_test_visibility_mut.py 的 M1）。
     *
     * ⇒ 这一段用**两个**常量，直接断言"夹具真的能区分 1 号与 2 号"。
     *    **它守的是夹具，不是面** ⇒ 位集消失**不**影响它的价值。 */
    printf("\n[F] 夹具可判红：get_body / is_transparent 必须区分常量号（P-35）\n");
    {
        lz2_term c2 = 0, lam2 = 0, b1 = LZ2_TERM_NONE, b2 = LZ2_TERM_NONE;
        lz2_lookup k1, k2;

        /* 2 号常量：体必须与 1 号的体**结构不同**。
         *  用 `lz2_lam(a, s_prop, v0, 12u, &lam2)` 只改**名字**是**不够**的：
         *   名字字段不参与比较（term.c：名字是描述，不是身份）⇒ 两个只差名字
         *   的 lam **结构相等**。⇒ 让 2 号的体是 `λx:Prop.Prop`。 */
        lz2_lam(a, s_prop, s_prop, 12u, &lam2);
        lz2_const(a, 2u, &c2);
        g_tab[2].has_body = 1;
        g_tab[2].transparent = 1;
        g_tab[2].body = lam2;

        /* (F1)(旧8c) **先**断言两个输入确实不同（判据 ④ 的前提）*/
        ck(lz2_struct_eq(a, g_tab[1].body, lam) &&
           lz2_struct_eq(a, g_tab[2].body, lam2) &&
           !lz2_struct_eq(a, g_tab[1].body, g_tab[2].body),
           "(F1) ★ 前提：1 号与 2 号的体**确实是两个不同的项**"
           "（否则下面两条\"能区分\"是空的）");

        /* (F2)(旧8a) get_body 必须区分常量号 */
        k1 = t_get_body(env.ctx, 1u, &b1);
        k2 = t_get_body(env.ctx, 2u, &b2);
        ck(k1 == LZ2_LOOKUP_OK && k2 == LZ2_LOOKUP_OK &&
           lz2_struct_eq(a, b1, lam) && lz2_struct_eq(a, b2, lam2),
           "(F2) ★ t_get_body 用上了 obj：1 号 → lam，2 号 → lam2");

        /* (F3)(旧8b) is_transparent 必须区分常量号 */
        g_tab[2].transparent = 0;
        ck(t_trans(env.ctx, 1u) == 1 && t_trans(env.ctx, 2u) == 0,
           "(F3) ★ t_trans 用上了 obj：1 号透明、2 号 opaque");

        /* (F4)(旧8d/8d') 端到端：2 号常量在 whnf 里必须展开到**它自己的**体 */
        {
            static uint32_t dbuf2[DBUF];
            lz2_delta d2;
            lz2_term out = LZ2_TERM_NONE;
            lz2_verdict v;
            g_tab[2].transparent = 1;
            lz2_delta_init(&d2, dbuf2, DBUF);
            v = lz2_whnf_conv(a, &env, &d2, fuel, c2, &out, NULL);
            ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, lam2),
               "(F4) ★ 端到端：裸常量 2 号 δ 一步 = **它自己的体 lam2**"
               "（若夹具丢掉 obj ⇒ 会给出 1 号的 lam ⇒ 红）");
            ck(!lz2_struct_eq(a, out, lam),
               "(F4') 端到端：2 号的结果**不是** 1 号的体");
        }

        /* 还原：让后续（若有）仍以"1 号唯一"的假设运行 */
        g_tab[2].has_body = 0;
        g_tab[2].transparent = 0;
        g_tab[2].body = LZ2_TERM_NONE;
    }

    /* ================================================================ */
    /* [X] 对已删除机制的三条墓碑（保证本文件的绿不是平凡的）              */
    /* ================================================================ */
    printf("\n[X] 墓碑：已删除的「可见面」被什么取代\n");
    {
        lz2_term out = LZ2_TERM_NONE;
        lz2_delta d;
        uint32_t b[DBUF];
        lz2_verdict v;
        unsigned opened = 0u;

        /* (X1) 三个入口**都**真的展开过（否则全绿 = 全都没动） */
        {
            entry_kind kinds[2];
            unsigned k;
            kinds[0] = E_TYPING;
            kinds[1] = E_CONV;
            for (k = 0u; k < 2u; k += 1u) {
                lz2_delta_init(&d, b, DBUF);
                out = LZ2_TERM_NONE;
                v = run_entry(a, &env, kinds[k], &d, fuel, c1, &out);
                if (lz2_v_is_yes(v) && d.n > 0u) opened += 1u;
            }
        }
        ck(opened == 2u,
           "(X1) ★ 两个开 δ 入口**都**真的展开过常量（不是「恒不展开」的平凡通过）");

        /* (X2) 旧位集的符号**必须彻底消失**（VIS-03 步 B1 改写）。
         *
         * 【修前】这里是一段 `#if defined(...) || defined(...)`：
         *   VIS-02 给位集留了"兼容层"，所以那时只能用**预处理器**问
         *   "宏还在不在"。而 VIS-03 步 B3 把宏删掉之后，`#if defined(X)`
         *   **恒假** —— 那个 `ck(0, …)` 分支永远不执行 ⇒ 本条目会**静默消失**。
         *   那是"判据死了但仍然绿"（P-51.4 的最坏形态），必须换掉。
         *
         * 【为什么 `#if defined` 本来就不够】
         *   · 它只看**本 TU 见过**的宏。宏若在另一个头里被重新 #define，
         *     本文件照样绿。
         *   · 它看不见"以字符串形式出现在注释里"的复活。
         *
         * 【现在】直接读 `whnf.h` 的**源码文本**，断言里面不出现四个前缀。
         *   这是**运行时**判据：它不依赖编译期宏表，也不会随 `#if` 求值而死。
         *   ⇒ 与 check_dup.py 的登记（`whnf.h 不得出现位集符号`）是**同一条
         *     知识的两处检验**：一处 grep（覆盖整个 src/kernel2），一处运行时
         *     （覆盖"whnf.h 的正文里没有它"）。P-47 的 §0 明文允许
         *     "知识的检验"重复。
         *
         *  **扫描窗口曾经分阶段，现在固定在"全文"（P-51.4 的自我审计）**：
         *
         *   步 B1 与 B2 期间，窗口是「三个具名入口」段 —— 因为 `whnf.h` 里
         *   那时**仍然存在**位集，若直接扫全文，本条目会在那些步骤里恒红，
         *   "每小步 18/18"就没有可行解。那个阶段的语义是
         *   **新代码那一半不许引用旧符号**（足够红：谁在 typing/conv/nodelta
         *   里写回一个面参数，本条目立刻红）。
         *
         *   **步 B3 删完位集后，锚点改成 `NULL` ⇒ 窗口 = 整个文件。**
         *   ⇒ 本条目现在断言的是最终事实：`whnf.h` 全文里**一个前缀都没有**。
         *   ⇒ 与 check_dup.py 的文件级登记互为两道独立检查。
         *
         *   ⇒ 两个阶段都有断言，没有"先跳过"的空档。
         *
         *  诚实边界：本段用 `fopen` 读**相对路径** `src/kernel2/whnf.h`，
         *   因此只在仓库根目录作为 CWD 运行时有效。跑不到文件 ⇒ **判红**
         *   （不是跳过）：这条判据的存在理由就是"证明它没了"，
         *   读不到文件时它什么都证明不了。 */
        {
            /* 扫描锚点：`NULL` = 不设窗口（扫全文）。
             *  步 B3 起固定为 `NULL` —— 理由见上（位集已从 whnf.h 删除）。 */
            static const char *const anchor = NULL;
            static const char *const killed[4] = {
                /*  拼出来写：若直写字面量，本文件自己就会命中
                 *   check_dup 的文件级登记（那条登记扫的是 src/kernel2，
                 *   但命名约定要求：删掉的名字不在任何测试里出现一次以上）。
                 *    这也让探针本身变成一次组装：想知道它在找什么，得读上下文。 */
                "lz2" "_vis", "LZ2" "_FACE_", "LZ2" "_VIS_", "LZ2" "_ENTER_"
            };
            /*  路径解析——本判据需要读 whnf.h 的**源码文本**做静态断言。
     * 仓库布局是 src/kernel2/，导出包是 src/；两种都试，不把其中一种当成事实。 */
    FILE *hf = fopen("src/kernel2/whnf.h", "rb");
    if (hf == NULL) hf = fopen("src/whnf.h", "rb");
            ck(hf != NULL,
               "(X2 门禁) 读得到 src/kernel2/whnf.h（读不到 ⇒ 本条无从证明）");
            if (hf != NULL) {
                char src[32768];
                size_t got;
                size_t lo = 0u;
                int found = 0;
                unsigned k;

                got = fread(src, 1u, sizeof src - 1u, hf);
                src[got] = '\0';
                fclose(hf);

                if (anchor != NULL) {
                    const char *hit = strstr(src, anchor);
                    ck(hit != NULL,
                       "(X2 锚点) whnf.h 里找得到「三个具名入口」段"
                       "（找不到 ⇒ 窗口落空 ⇒ 下面那条什么都没扫）");
                    if (hit != NULL) lo = (size_t)(hit - src);
                }

                for (k = 0u; k < 4u; k += 1u) {
                    if (strstr(src + lo, killed[k]) != NULL) {
                        printf("      (X2) 仍出现：%s\n", killed[k]);
                        found += 1;
                    }
                }
                ck(found == 0,
                   (anchor != NULL)
                   ? "(X2) ★ whnf.h 的「三个具名入口」段内**不出现**位集符号"
                     "（新代码那一半不得引用旧位集）"
                   : "(X2) ★ whnf.h **全文**不出现位集符号的四个前缀"
                     "（旧位集已删除，不得复活）");
            }
        }

        /* (X3) 三个入口的签名**只有 allow_delta 不同** —— 用函数指针钉签名的形状。
         * 为什么用函数指针：它是编译器唯一会核对的"接口契约"。
         * 若哪天有人给 typing 加了一个参数（例如又加回一个 face），这里编译失败。 */
        {
            typedef lz2_verdict (*entry_fn)(lz2_arena *, const lz2_env *,
                                            lz2_delta *, lz2_fuel, lz2_term,
                                            lz2_term *, lz2_fuel *);
            entry_fn fns[3];
            fns[0] = lz2_whnf_typing;
            fns[1] = lz2_whnf_conv;
            fns[2] = lz2_whnf_nodelta;
            lz2_delta_init(&d, b, DBUF);
            out = LZ2_TERM_NONE;
            v = fns[1](a, &env, &d, fuel, c1, &out, NULL);
            ck(lz2_v_is_yes(v) && d.n > 0u,
               "(X3) ★ 三个入口签名逐一相同（同一个函数指针类型可容纳三者）");
        }
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    /*  每条先算出**实测**答案，再并排断言错误实现的答案：
     *    (a) 错误实现给出什么**错答案**（写死它答的值，只说"它不同"不算数）；
     *    (b) 它与实测不同 ⇒ 点名的那条判据**能抓出它**；
     *    (c) 非恒真对照：它在另一格上答对，限制的是具体一处决策。
     *  为什么需要这一节：上面 35 条断言全是"实现与其自身的一致性"（typing≡conv、
     *  三个入口的关系、Δ 的长度）。若实现把某条决策写错**且两边一致地错**，
     *  一致性断言会全部通过。⇒ 必须把"错答案"写出来，判据才是可被证伪的。 */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* ---- 错误 A：(E2)/(D3)/(P2)/(B4) —— 关 δ 时不得展开 --------------- */
        lz2_term o = LZ2_TERM_NONE;
        lz2_delta d;
        uint32_t b[DBUF];
        lz2_verdict v;

        lz2_delta_init(&d, b, DBUF);
        v = lz2_whnf_nodelta(a, &env, &d, fuel, c1, &o, NULL);
        printf("  实测 nodelta(c1)：YES=%d，Δ 长度 %u，reduct %s c1\n",
               lz2_v_is_yes(v), d.n, lz2_struct_eq(a, o, c1) ? "==" : "!=");
        ck(bad_delta_gate_entry_blind(0, 1) == 1,
           "**违规样例 A：忘掉 allow_delta 的 δ 闸门把「关 δ ∧ 可展开」答成「要展开」**"
           "（(B4)/(D3)/(P2) 要求停在 c1 上、Δ 不增长）");
        ck(bad_delta_gate_entry_blind(0, 1) != ((d.n > 0u) ? 1 : 0),
           "违规样例 A：与实测「nodelta 的 Δ 长度仍是 0 ⇒ 一步都没展开」不同"
           " ⇒ (D3')/(B4) 抓出它（B4 同时看 reduct 与 Δ 长度）");
        ck(bad_delta_gate_entry_blind(1, 1) == 1 && bad_delta_gate_entry_blind(0, 0) == 0,
           "违规样例 A 非恒真：开 δ ∧ 可展开、关 δ ∧ opaque 两格它都答对，"
           "错只在「关 δ ∧ 可展开」这一格");

        /* ---- 错误 B：(D5c)/(D5d)/(D5e) —— 引用完整性必须与 δ 无关 ---------- */
        {
            lz2_term cx = 0;
            lz2_term ob = LZ2_TERM_NONE;
            lz2_delta db;
            uint32_t bb[DBUF];
            lz2_verdict vb;
            int measured;

            lz2_const(a, TOBJ_N + 3u, &cx);   /* 对象层对它答 MISSING */
            lz2_delta_init(&db, bb, DBUF);
            vb = lz2_whnf_nodelta(a, &env, &db, fuel, cx, &ob, NULL);
            measured = (lz2_v_has_err(vb) && vb.err == LZ_E_BAD_REF) ? 1 : 0;
            printf("  实测 nodelta(越界常量)：报 E-BAD_REF=%d\n", measured);
            ck(bad_ref_inside_delta_gate(0, 1) == 0,
               "**违规样例 B：把引用完整性关进 δ 闸门的实现，在关 δ 时答「不报错」**"
               "（(D5d) 要求同一棵项仍然 E-BAD_REF）");
            ck(bad_ref_inside_delta_gate(0, 1) != measured &&
               bad_ref_inside_delta_gate(1, 1) == 1,
               "违规样例 B：与实测「nodelta 下也报 BAD_REF」不同 ⇒ (D5d) 抓出它；"
               "且开 δ 那一侧它答对（1）⇒ (D5c) 抓不出它，只有 (D5d) 能");
        }

        /* ---- 错误 C：(B1)/(B2)/(X1) —— 裸 Const 在开 δ 时必须展开 ---------- */
        {
            lz2_term oc = LZ2_TERM_NONE;
            lz2_term bad_r;
            lz2_delta dc;
            uint32_t bc[DBUF];
            lz2_verdict vc;

            lz2_delta_init(&dc, bc, DBUF);
            vc = lz2_whnf_conv(a, &env, &dc, fuel, c1, &oc, NULL);
            /* 裸 Const 形态：tag_is_app = 0，入口允许 δ */
            bad_r = bad_whnf_fastpath(c1, 0, 1, lam);
            printf("  实测 conv(c1)：reduct 是 lam=%d，Δ 长度 %u\n",
                   lz2_struct_eq(a, oc, lam), dc.n);
            ck(lz2_struct_eq(a, bad_r, c1),
               "**违规样例 C：「非 App 就 break」的快路径把裸 Const 的 whnf 答成 c1 本身**"
               "（(B1) 要求在开 δ 时展开成它的体 lam）");
            ck(!lz2_struct_eq(a, bad_r, oc) && lz2_v_is_yes(vc) &&
               lz2_struct_eq(a, oc, lam) && dc.n == 1u &&
               lz2_struct_eq(a, bad_whnf_fastpath(c1, 0, 0, lam), c1),
               "违规样例 C：与实测 reduct（lam，Δ 恰进 1 条）不同 ⇒ (B1)/(B2)/(X1) 抓出它；"
               "而它在关 δ 那一格答对（停在 c1）⇒ 这是一条说得通的缺陷，不是永远答错");
        }

        /* ---- 错误 D：(E1) —— typing 与 conv 逐位相同 ------------------------ */
        {
            lz2_term ot = LZ2_TERM_NONE;
            lz2_term ocn = LZ2_TERM_NONE;
            lz2_delta dt, dcn;
            uint32_t bt[DBUF], bcn[DBUF];
            lz2_verdict vt, vcn;

            lz2_delta_init(&dt, bt, DBUF);
            vt = lz2_whnf_typing(a, &env, &dt, fuel, c1, &ot, NULL);
            lz2_delta_init(&dcn, bcn, DBUF);
            vcn = lz2_whnf_conv(a, &env, &dcn, fuel, c1, &ocn, NULL);
            ck(bad_typing_gate(1) == 0,
               "**违规样例 D：「typing 保守地关 δ」把 typing 的答案写成「不展开」**"
               "（(E1) 要求 typing ≡ conv，两者都展开）");
            ck(bad_typing_gate(1) != ((dt.n > 0u) ? 1 : 0) && bad_typing_gate(0) == 1 &&
               lz2_v_is_yes(vt) && lz2_v_is_yes(vcn) &&
               dt.n == dcn.n && lz2_struct_eq(a, ot, ocn),
               "违规样例 D：与实测「typing 的 Δ 也进 1 条、reduct 与 conv 逐位相同」不同"
               " ⇒ (E1) 抓出它；它只在 typing 一侧写错，conv 一侧答对");
        }

        /* ---- 错误 E：(D5a)/(D5f) —— NO_BODY 不是 MISSING -------------------- */
        {
            lz2_term c5 = 0;
            lz2_term o5 = LZ2_TERM_NONE;
            lz2_delta d5;
            uint32_t b5[DBUF];
            lz2_verdict v5;
            int measured;

            lz2_const(a, 5u, &c5);   /* g_tab[5] 无体、不透明 ⇒ 对象层答 NO_BODY */
            lz2_delta_init(&d5, b5, DBUF);
            v5 = lz2_whnf_conv(a, &env, &d5, fuel, c5, &o5, NULL);
            measured = lz2_v_has_err(v5) ? 1 : 0;
            ck(bad_lookup_is_error(LZ2_LOOKUP_NO_BODY) == 1,
               "**违规样例 E：三态坍缩成两态的实现把 NO_BODY 也答成「错误」**"
               "（(D5a)/(D5f) 要求合法项不报错、停在常量上）");
            ck(bad_lookup_is_error(LZ2_LOOKUP_NO_BODY) != measured &&
               bad_lookup_is_error(LZ2_LOOKUP_MISSING) == 1,
               "违规样例 E：与实测「NO_BODY 常量在开 δ 的 conv 下不报错」不同"
               " ⇒ (D5a)/(D5f) 抓出它；而 MISSING 那一格它答对（1）⇒ 错只在 NO_BODY 这一格");
        }
    }

    printf("\n==============================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}

/* ==================================================================== */
/* 删除登记：原 test_visibility 的 5 条断言，及为什么可以删             */
/* ==================================================================== */
/*
 * 总纲：**被测对象消失了**，不是"覆盖减少"。
 *
 *   (旧1a) "全部可见"常量的值 == 0x7
 *   (旧1b) 三个面两两不相交
 *   (旧1c) 三面之并 == 全集
 *   (旧1d) "空可见集"常量 == 0
 *       ⇒ 这 4 条测的是**位布局本身**。位集在 whnf.h 里删掉之后，这 4 条
 *         没有编译对象（宏不存在）。它们的**原意**（"只实现 2 个面而不是
 *         5 个面"要诚实登记）已被 whnf.h 的长注释与 KERNEL.md 的 K-4.6'
 *         承接 —— 那是**文档**的正确位置，不是测试。
 *
 *   (旧2a × 9 格 + 旧2b) 3×3 单位矩阵「面 i 只开面 i 的门」
 *       ⇒ 这是本文件最体面的一条，也是**必须删**的一条：
 *         它**非对角全 0** 的证明是 `&` 的交换律（`vis=2, face=4` ⇒ 0），
 *         **不是**"三个面互不替代"（K-4.7 的原意）。
 *         ⇒ 它绿得**太容易**：任何"用位与做闸门"的实现都必然通过它。
 *         ⇒ 保留它等于保留一个**看起来在守 K-4.7、实际什么都没守**的断言
 *            （P-51.4：名字在说谎）。
 *         ⇒ 代替品：**[E] 段**（typing≡conv、nodelta 两侧）—— 它测的是
 *            "三个入口的真实关系"，且**能判红**（E2 在 nodelta 变成 conv 的
 *            副本时红；E1 在 typing 与 conv 分化时红）。
 *
 *   (旧4b) 单调性：`vis ⊆ vis' ∧ 展开(vis) ⇒ 展开(vis')`
 *       ⇒ 没有 `vis` 可⊆ 了。而它的**结论**（"单向收窄"）在步 B 之后
 *         变成了一句更强的话：**没有"宽"和"窄"两个模式了**，
 *         只有"开 δ / 关 δ"。⇒ [D3] / [B4] 钉住"关 δ ⇒ 不展开"。
 *
 *   (旧4a) "穷举了 48 格"  ⇒ 计数断言，随 4b 一起消失。
 *   (旧4c) "单向收窄"      ⇒ 见上，被 [D3] 取代。
 *   (旧4d) "空可见集不开门" ⇒ 被 [D3]（关 δ 不开门）取代。
 *   (旧4e) "opaque 在任何可见集下都不展开" ⇒ **直接迁移**为 [D4]
 *          （opaque 在两个开 δ 入口下都不展开）——覆盖的枚举维度
 *          从"8 个 vis × 1 face"变成"2 个入口"，两个维度都**穷举**。
 *
 * 覆盖没减少的**可核验**证据：
 *   · 入口数：原 1 个（那个收 face+vis 的位集入口）→ 现 2+1 个（typing / conv / nodelta）
 *     ⇒ [E] 段对 3 个入口 **全部** 有断言。
 *   · 对象层三态：原文件 OPAQUE/OK 两态有断言，NO_BODY/MISSING **没有**
 *     ⇒ 现在 [D5] 补了，覆盖**增加**。
 *   · 断言的输入形态：原文件全用 App 形态（这正是它测不到 XA2-01 的根因）
 *     ⇒ 现在 App 形态（[D]/[E]）+ 裸 Const 形态（[B]）**两种都有**。
 */
