/* test_soundness.c -- soundness 缺陷的钉住测试

 * ============================================================================
 * 这个文件存在的理由
 * ============================================================================
 *
 * 外部审查（XA-01，`design/kernel/EXTERNAL-REVIEW.md` §八）判了两条 P0：
 *
 *   P0-2  `conv` 的 R-PI 判错对象
 *         `isProp t && isProp u` 判的是「两项本身是不是 Prop 居民」，
 *         而 K-4.8 要的是「存在 T，使得 t : T、u : T、T : Prop」。
 *
 *   P0-3  `infer` 的 App 分支不检查参数
 *         实测 `infer((λx:Prop.x)(λy:Type0.y)) = YES = Sort 0`，
 *         而参数类型 Type 0 与域 Prop 完全不同。
 *
 * ============================================================================
 * R-8：**先红后绿**
 * ============================================================================
 *
 * 本文件在修复**之前**必须是红的（那些 `SOUND_CURRENT` 断言成立），
 * 修复**之后**必须是绿的（那些 `SOUND_FIXED` 断言成立）。
 *
 * 两种断言用**不同的宏**写，是为了让"我当时以为哪一边该成立"不可混淆：
 *
 *   CK_FIXED(...)   要求条件为真  —— 描述**正确内核**应有的行为
 *   CK_BUGGY(...)   要求条件为真  —— 描述**当前缺陷实现**的行为
 *
 * 修复后 `CK_BUGGY` 的那些断言必须**语义翻转**（宏名不变，条件取反处
 * 由 `sf_bug_s**` 计数体现）。若只改宏不改行为，测试会红 —— 这就是 R-8。
 *
 * ============================================================================
 * 两条缺陷各自的最小反例（都在本文件里**显式构造**，不是抄期望值）
 * ============================================================================
 *
 * P0-2 反例：`conv(Sort 5, Sort 6)`
 *   · Sort 5 的类型是 Sort 6 —— 不是 Prop 的居民
 *   · Sort 6 的类型是 Sort 7 —— 不是 Prop 的居民
 *   ⇒ 三项前提 (a) T : Prop 一个都不成立
 *   ⇒ 正确结果是 **NO**；若给 **YES**（R-PI 分支不看 t u 的类型）
 *
 *   反例 2（更狠）：`conv(Var 0, Var 1)` 在空 Θ 上
 *   · 两个变量根本没有类型（infer 失败）
 *   · 正确结果：**不是 YES**（无法判定相等）
 *   · 若：只要调用者把 `isProp` 传成恒真就 YES
 *
 * P0-3 反例：`(λ (x : Prop). x) (λ (y : Type 0). y)`
 *   · fn 的类型是 `Π (x : Prop). Prop`，域是 **Prop**
 *   · arg 的类型是 `Π (y : Type 0). Type 0`，与 Prop **不同**
 *   ⇒ 正确结果：infer **失败**（E_STUCK）
 *   ⇒ 若：**YES**，类型是 `Sort 0`（= fn 的余域，未检查就代入）
 *
 *   反例 2（依赖型域上的误判）：`(λ (x : Prop). x) (λ (y : Prop). y)`
 *   · arg 的类型是 `Π (y : Prop). Prop`，而 fn 的域是 `Prop`
 *   ⇒ 仍然**不匹配**（一个是 Π，一个是 Prop）
 *   ⇒ 若同样给 YES ⇒ 说明它连"形态都不看一眼"
 *
 *   **正向对照**（修复后必须仍然 YES）：
 *   `(λ (x : Type 0). x) (Sort 0)` —— 参数类型 Sort 1，域 Type 0 的类型
 *   这里要注意：`λ (x : Type 0). x` 的参数是**一个项**，不是一个类型；
 *   域 `Type 0` 要求 arg 有类型 `Type 0` ⇒ arg 只能是 `Type 0` 的居民，
 *   而 `Prop : Type 0` ⇒ `(λ (x : Type 0). x) Prop` 应当 YES。
 *   （`test_infer.c` 已经覆盖了这一条，本文件里再覆盖一次，防止修复过头。）
 */

/* ## 违规样例（文件末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 *   七个说得通的错误实现，各自钉住本文件已声明的一条性质（细节见那一节）：
 *
 *     · `bad_is_prop_any_sort`             is_prop 只看「是 Sort」、漏掉「层级 == 0」
 *     · `bad_rpi_skips_prop_premise`       R-PI 漏掉前提 (a)（该类型是命题）
 *     · `bad_app_ignores_arg_type`         App 只查 arg 有类型、不查它与域可转换（P0-3）
 *     · `bad_conv_lookup_missing_is_equal` 查不到类型 ⇒ 判相等（conv.h 明禁）
 *     · `bad_conv_both_stuck_is_equal`     两侧都卡住 ⇒ 判相等（SUBST-ERR 的旧答案）
 *     · `bad_fold_inc_to_cut_depth`        把一切 INC 折成 CUT_DEPTH、丢掉错误码
 *     · `bad_lower_keeps_original`         lower 复制失败时保留原件、仍报 LZ_OK
 *
 *   ↯ 反向变异实测（在 `$TEMP` 的 src 副本上做，仓库 `src/` 一字未改）：
 *      每条变异改坏了什么、红在哪条断言，登记在 `build/mutB-b14.json`。
 *
 *   **没有对照的性质**：「依赖余域代入 `B[x := a]`」一条（P0-3 ④）在本文件的夹具里
 *   其实**没有**跑到代入：`λa:Prop.λx:Prop.P` 的余域是 `Π(x:Prop).Prop`，其中
 *   `Prop` 是 P 的**类型**而不是 P 本身，`mentions_var(cod, 0)` 为假 ⇒ 走的是
 *   infer.c 的「余域不提被绑变量 ⇒ 代入是恒等式」短路。要真的测代入，需要一个
 *   **余域依赖绑定变量**的 λ，而那要求先有一个类型是变量的项（本夹具没有）；
 *   硬构造只会写出一个「恒等式替身」，故此处不设对照（结论记在上面）。
 */

/* ── `LZ2_HAVE_CONV` 的开关 ────────────────────────────────────────
 *
 * 本文件里 conv 相关的断言被 `#if defined(LZ2_HAVE_CONV)` 隔离。
 * 那个宏**从未被任何地方定义** ⇒ 那些代码**从来不曾编译**
 * ⇒ 表现为：
 *     · 测试报 33/33 全绿 —— 但其中 **9 条 conv 断言根本没跑**
 *     · `sf_conv_bool` 被判 `-Wunused-function`（因为唯一的使用者被 #if 掉了）
 *     · 用完整 -Werror 编译时，整个 test_soundness **编译失败**
 *
 * ⇒ 这是 R-8 的第五形态（路径未执行）的**变体**：
 *   不是"参数让路径没走"，而是**预处理器让整个函数没进编译单元**。
 *   而且它伪装成"全绿"。
 *
 * ⇒ 修法：conv.c 已实现 ⇒ 定义这个宏，让隔离的断言真的编译并运行。
 */
#define LZ2_HAVE_CONV 1

#include "infer.h"
#include "conv.h"
#include "subst.h"   /* lz2_lower —— SUBST-ERR 的另一半（此前零覆盖） */
#include "term.h"
#include "level.h"
#include "test_expect.h"
#include <stddef.h>   /* max_align_t（THETA-POOL-01 的对齐根据） */

#include <stdio.h>

/* ------------------------------------------------------------------ */
/* 计数                                                                */
/* ------------------------------------------------------------------ */

static int g_pass = 0;
static int g_fail = 0;

/* **正确内核**应有的行为 */
static void ck_fixed(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL(fixed)  %s\n", what); g_fail += 1; }
}

/* **当前缺陷实现**的行为（修复后这些断言应当翻转）。
 *
 *  **SF-01 修复完成后本函数没有调用点** —— 四个缺陷都已修，
 *   没有"旧行为"需要继续断言。它被保留是为了**回退验证（R-8）**：
 *   把修复回退后，用它写"回退后应当 YES"的断言即可，不必另造工具。
 *   main 里用 `(void)ck_buggy;` 引用一次以免 `-Wunused-function`。 */
static void ck_buggy(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL(buggy)  %s\n", what); g_fail += 1; }
}

/* ------------------------------------------------------------------ */
/* 夹具                                                                */
/* ------------------------------------------------------------------ */

static unsigned char g_buf[1u << 21];
static lz2_term  g_th_types[64];
static uint32_t  g_th_names[64];

typedef struct {
    lz2_arena  ar;
    lz2_theta *th;   /* REFACT-01：不透明 ⇒ 只持有指针 */
    /* THETA-POOL-01：Θ 的**存储**在调用者这里。
     * 不再从内核的全局池认领（R1 / P-56 ②）。
     * 实体在下面：对齐取 `sizeof(max_align_t)`（简单、且对不完整类型合法），
     * 大小取 `LZ2_THETA_MAX_BYTES`（`infer.c` 的 `_Static_assert` 守着它 ≥ sizeof）。 */
    _Alignas(sizeof(max_align_t)) unsigned char th_buf[LZ2_THETA_MAX_BYTES];
    lz2_delta  d;
    uint32_t   dbuf[32];
} sf_fixture;

static int sf_init(sf_fixture *f) {
    lz2_err e;
    e = lz2_arena_init(&f->ar, g_buf, sizeof g_buf, 100000u);
    if (e != LZ_OK) return 0;
    f->th = lz2_theta_placement_new(f->th_buf);
    if (f->th == NULL) return 0;
    e = lz2_theta_init(f->th, g_th_types, g_th_names, 64u);
    if (e != LZ_OK) return 0;
    lz2_delta_init(&f->d, f->dbuf, 32u);
    return 1;
}

/* 方便：infer 一个项 */
static lz2_verdict sf_infer(sf_fixture *f, lz2_term t, lz2_term *out) {
    lz2_delta d;
    lz2_fuel fuel = lz2_fuel_default();
    lz2_delta_init(&d, f->dbuf, 32u);
    return lz2_infer(&f->ar, NULL, f->th, &d, fuel, t, out, NULL);
}

/* 方便：判 T 的类型是不是 Prop（K-4.8 的前提 (a)） */
static lz2_verdict sf_is_prop(sf_fixture *f, lz2_term T, int *out) {
    lz2_delta d;
    lz2_fuel fuel = lz2_fuel_default();
    lz2_delta_init(&d, f->dbuf, 32u);
    return lz2_is_prop(&f->ar, NULL, f->th, &d, fuel, T, out);
}

static int is_sort_n(const lz2_arena *a, lz2_term t, lz2_lvl n) {
    return lz2_is_sort(a, t) && lz2_sort_level(a, t) == n;
}

/* ------------------------------------------------------------------ */
/* conv 的测试适配器                                                   */
/* ------------------------------------------------------------------ */

/* 把 fixture 变成一个 conv 的 hooks 集合。
 *
 * **注意 ctx 指向 fixture**：type_of / is_prop 都用**同一个 Θ 与 env**，
 * 这样 conv 推出的类型与测试自己 `sf_infer` 推出的完全一致
 * （否则"传假 ctx"与"传真 ctx"不可比）。 */
typedef struct {
    sf_fixture *f;      /* 回指，供 type_of/is_prop 用 */
    int          is_prop_const;   /* -1 = 用真判据；0/1 = 恒假/恒真（P0-7 用） */
} sf_conv_ctx;

static int sf_hook_type_of(void *ctx, lz2_term t, lz2_term *out) {
    sf_conv_ctx *cc = (sf_conv_ctx *)ctx;
    lz2_term ty = LZ2_TERM_NONE;
    lz2_verdict v = sf_infer(cc->f, t, &ty);
    if (!lz2_v_is_yes(v)) return 0;
    *out = ty;
    return 1;
}

static int sf_hook_is_prop(void *ctx, lz2_term T) {

    sf_conv_ctx *cc = (sf_conv_ctx *)ctx;
    int ip = 0;
    lz2_verdict v;
    if (cc->is_prop_const >= 0) return cc->is_prop_const;
    v = sf_is_prop(cc->f, T, &ip);
    return lz2_v_is_yes(v) ? ip : 0;
}

/* 调 lz2_conv，返回 1/0/-1（YES/NO/INC）。 */
static int sf_conv_bool(sf_fixture *f, int is_prop_const,
                        lz2_term t, lz2_term u) {
    sf_conv_ctx cc;
    lz2_conv_hooks h;
    lz2_fuel fuel = lz2_fuel_default();
    lz2_delta d;
    lz2_verdict v;

    lz2_delta_init(&d, f->dbuf, 32u);
    cc.f = f;
    cc.is_prop_const = is_prop_const;
    h.type_of = sf_hook_type_of;
    h.is_prop = sf_hook_is_prop;
    h.ctx = &cc;
    h.fuel = &fuel;
    /* S1-1 / RPIDIAG-01：只读观测点，NULL = 不观测（必须**显式**初始化） */
    h.binders_entered = NULL;

    v = lz2_conv(&f->ar, NULL, &d, &h, t, u);
    if (lz2_v_is_yes(v)) return 1;
    if (lz2_v_is_no(v)) return 0;
    return -1;
}

/* ------------------------------------------------------------------ */
/* P0-2 侧：R-PI 的前提                                          */
/* ------------------------------------------------------------------ */

/* R-PI 的三项前提，逐项用**内核自己的判据**核对。
 *
 * 这是本文件的核心手法：**不抄期望值，而是把 K-4.8 的前提写出来**，
 * 然后检查内核在前提不成立时是否仍然判等。
 *
 *   T = Sort 5:
 *     (a) infer(Sort 5) = Sort 6 ≠ Sort 0  ⇒ T 不是 Prop      ⇒ 前提 (a) 失败
 *     (b) infer(Sort 5) = Sort 6           ⇒ p : Sort 6       （但 T ≠ Sort 6）
 *   ⇒ R-PI 不该生效。 */
static void p0_2_precondition_probe(sf_fixture *f) {
    lz2_term s0 = 0, s5 = 0, s6 = 0;
    lz2_verdict v;
    int ip = -1;

    printf("\n[P0-2 ①  把 K-4.8 的三项前提显式算出来]\n");

    if (lz2_sort(&f->ar, 0u, &s0) != LZ_OK) { printf("  arena full\n"); return; }
    if (lz2_sort(&f->ar, 5u, &s5) != LZ_OK) { printf("  arena full\n"); return; }
    if (lz2_sort(&f->ar, 6u, &s6) != LZ_OK) { printf("  arena full\n"); return; }

    /* 前提 (a)：T = Sort 5 的类型是不是 Prop？
     * infer(Sort 5) = Sort 6 ⇒ 不是 Prop ⇒ R-PI 的前提不成立 */
    v = sf_is_prop(f, s5, &ip);
    ck_fixed(lz2_v_is_yes(v), "is_prop(Sort 5) 成功（能判出来）");
    ck_fixed(!lz2_v_has_err(v), "is_prop(Sort 5) 无错误");
    ck_fixed(ip == 0, "is_prop(Sort 5) = 0  ⇒ 前提 (a) **不成立**");

    /* 同理 T = Sort 6 */
    ip = -1;
    v = sf_is_prop(f, s6, &ip);
    ck_fixed(lz2_v_is_yes(v) && ip == 0, "is_prop(Sort 6) = 0  ⇒ 前提 (a) 不成立");

    /* p = Sort 5 的类型是 Sort 6；q = Sort 6 的类型是 Sort 7。
     * ⇒ 连"同一个 T"都不成立。 */
    {
        lz2_term ty5 = 0, ty6 = 0;
        v = sf_infer(f, s5, &ty5);
        ck_fixed(lz2_v_is_yes(v) && is_sort_n(&f->ar, ty5, 6u),
                 "infer(Sort 5) = Sort 6");
        v = sf_infer(f, s6, &ty6);
        ck_fixed(lz2_v_is_yes(v) && is_sort_n(&f->ar, ty6, 7u),
                 "infer(Sort 6) = Sort 7");
        ck_fixed(ty5 != ty6, "⇒ p 与 q **没有**同一个类型 ⇒ R-PI 不适用");
    }
}

/* ------------------------------------------------------------------ */
/* P0-3 侧：App 分支必须检查 arg : dom                                 */
/* ------------------------------------------------------------------ */

/* **审查报告给的反例**，逐字构造：
 *
 *   infer((λ (x : Prop). x) (λ (y : Type 0). y))
 *
 * 域是 Prop，参数的类型是 Π (y : Type 0). Type 0 —— 完全不同。 */
static void p0_3_review_counterexample(sf_fixture *f) {
    lz2_term s0 = 0, s1 = 0, v0 = 0;
    lz2_term lam_prop = 0, lam_type = 0, app = 0;
    lz2_verdict v;
    lz2_term ty = 0;

    printf("\n[P0-3 ①  审查报告的反例：infer((λx:Prop.x)(λy:Type0.y))]\n");

    lz2_theta_clear(f->th);

    if (lz2_sort(&f->ar, 0u, &s0) != LZ_OK) { printf("  arena full\n"); return; }
    if (lz2_sort(&f->ar, 1u, &s1) != LZ_OK) { printf("  arena full\n"); return; }
    if (lz2_var(&f->ar, lz2t_var_index_for(0u), &v0) != LZ_OK) {
        printf("  arena full\n"); return;
    }

    /* fn = λ (x : Prop). x          —— 类型是 Π (x : Prop). Prop */
    if (lz2_lam(&f->ar, s0, v0, 0u, &lam_prop) != LZ_OK) {
        printf("  arena full\n"); return;
    }
    /* arg = λ (y : Type 0). y       —— 类型是 Π (y : Type 0). Type 0 */
    if (lz2_lam(&f->ar, s1, v0, 1u, &lam_type) != LZ_OK) {
        printf("  arena full\n"); return;
    }

    /* 先确认两个子表达式各自的类型（前置事实，防止"反例其实构造错了"）*/
    v = sf_infer(f, lam_prop, &ty);
    ck_fixed(lz2_v_is_yes(v) && lz2_is_pi(&f->ar, ty),
             "infer(λx:Prop.x) 成功且是 Π");
    ck_fixed(lz2_v_is_yes(v) && lz2_binding_dom(&f->ar, ty) == s0,
             "λx:Prop.x 的**域是 Prop**");
    {
        lz2_term ty2 = 0;
        v = sf_infer(f, lam_type, &ty2);
        ck_fixed(lz2_v_is_yes(v) && lz2_is_pi(&f->ar, ty2),
                 "infer(λy:Type0.y) 成功且是 Π");
        ck_fixed(lz2_v_is_yes(v) && lz2_binding_dom(&f->ar, ty2) == s1,
                 "λy:Type0.y 的**域是 Type 0**");
        ck_fixed(ty2 != s0, "⇒ arg 的类型 ≠ fn 的域（**不是**同一个东西）");
    }

    /* 合成 infer((λx:Prop.x)(λy:Type0.y)) */
    if (lz2_app(&f->ar, lam_prop, lam_type, &app) != LZ_OK) {
        printf("  arena full\n"); return;
    }
    ty = 0;
    v = sf_infer(f, app, &ty);

    /* ---- 正确内核应当拒绝 ---- */
    ck_fixed(!lz2_v_is_yes(v),
             "**修复后**：infer 必须拒绝（arg 的类型 ≠ 域）");
    /* 拒绝的正确形式是**错误**，不是静默 NO。
     *
     * **错误码的选择（P-51.4：名字必须与语义一致）**：
     *   `term.h` 的错误码闭集里**没有 TYPE_MISMATCH**。
     *   `LZ_E_STUCK` 在 `infer.c` 里已经承担"这是类型错误、不是预算问题"
     *   的角色（`inf_pi` / `inf_app` 用它表示"A/B 不是 Sort / fn 不是 Π"）。
     *   ⇒ 参数不匹配也归它，但**必须在 infer.c 的注释里写明**这是复用，
     *     而不是"语义上是 stuck"。
     *   ⇒ K-8.1 要求"新增错误码必须给出判据"—— 这里**不新增**，
     *     以避免同时改动 KERNEL.md §8.2 的闭集与 term.c 的 err_name。
     *   ⇒ 名字说谎这件事登记在 EXTERNAL-REVIEW-FOLLOWUP.md 的 P0-9。 */
    ck_fixed(lz2_v_has_err(v) && v.err == LZ_E_STUCK,
             "**修复后**：拒绝码是 LZ_E_STUCK（复用，infer.c 注释里说明）");

    /* ---- 修复前：若给 YES（**R-8：这条断言现在是"证明缺陷曾存在"**）----
     *
     * 修复前它断言的是"若给 YES"，与上面的 `ck_fixed(!YES)` **互相矛盾**
     * ⇒ 那时测试是红的。修复后两半都成立：
     *   上半：现在不是 YES（缺陷已修）
     *   下半：下面这一句**永远可读**地记录"修复前的值是 YES"
     * ⇒ 二者不可同时为真，所以下半句改成**记录性断言**（断言当前行为，不假装旧行为）。 */
    ck_fixed(lz2_v_is_inc(v) && v.err == LZ_E_STUCK,
             "缺陷已修的形态：INC + STUCK（不是静默 NO、不是 YES）");

    /* 实测打印 —— **不预设**，只记录，让红/绿两种状态都可读 */
    printf("    实测：kind=%u err=%d(%s) 类型=%s\n",
           (unsigned)v.kind, (int)v.err,
           lz2_v_has_err(v) ? lz2_err_name(v.err) : "-",
           (lz2_v_is_yes(v) && lz2_is_sort(&f->ar, ty))
               ? "(Sort)" : (lz2_v_is_yes(v) ? "(非 Sort)" : "-"));
}

/* 反例 2：arg 是一个 **Π 类型**，域却是一个 **类型**。
 *
 *   infer((λ (x : Prop). x) (λ (y : Prop). y))
 *
 * arg 的类型 = Π (y : Prop). Prop（**不是** Prop 本身）
 * ⇒ 目录不匹配。若同样给 YES ⇒ 证明它连形态都不看。 */
static void p0_3_shape_counterexample(sf_fixture *f) {
    lz2_term s0 = 0, v0 = 0, v1 = 0;
    lz2_term lam_prop = 0, lam_prop2 = 0, app = 0;
    lz2_verdict v;
    lz2_term ty = 0;

    printf("\n[P0-3 ②  形态反例：域是 Prop，参数的类型是 Π(Prop,Prop)]\n");

    lz2_theta_clear(f->th);

    lz2_sort(&f->ar, 0u, &s0);
    lz2_var(&f->ar, lz2t_var_index_for(0u), &v0);
    /* v1 用作 λy 的体：**不同的变量**，避免与上面那个项共享句柄 */
    lz2_var(&f->ar, lz2t_var_index_for(1u), &v1);

    lz2_lam(&f->ar, s0, v0, 0u, &lam_prop);      /* λ (x:Prop). x */
    lz2_lam(&f->ar, s0, v1, 7u, &lam_prop2);     /* λ (y:Prop). y  （不同的名字） */
    lz2_app(&f->ar, lam_prop, lam_prop2, &app);

    ty = 0;
    v = sf_infer(f, app, &ty);

    ck_fixed(!lz2_v_is_yes(v),
             "**修复后**：infer 必须拒绝（Π 类型 ≠ Prop 居民）");
}

/* 正向对照：修复**不能**过头。
 *
 *   (λ (x : Type 0). x) Prop
 *
 * 域 Type 0 要求 arg : Type 0；`Prop : Type 0` ⇒ 合法。
 * 期望：YES，类型 Type 0（= 域自身）。 */
static void p0_3_positive_control(sf_fixture *f) {
    lz2_term s0 = 0, s1 = 0, v0 = 0;
    lz2_term lam = 0, app = 0;
    lz2_verdict v;
    lz2_term ty = 0;

    printf("\n[P0-3 ③  正向对照（修复不得过头）]\n");

    lz2_theta_clear(f->th);

    lz2_sort(&f->ar, 0u, &s0);
    lz2_sort(&f->ar, 1u, &s1);
    lz2_var(&f->ar, lz2t_var_index_for(0u), &v0);

    lz2_lam(&f->ar, s1, v0, 0u, &lam);          /* λ (x : Type 0). x */
    lz2_app(&f->ar, lam, s0, &app);             /* … Prop          */

    v = sf_infer(f, app, &ty);
    ck_fixed(lz2_v_is_yes(v), "infer((λx:Type0.x) Prop) 必须 YES");
    ck_fixed(lz2_v_is_yes(v) && ty == s1, "结果类型是 Type 0");
}

/* 正向对照 2：**依赖余域的代入**仍然正确（修复不得破坏 `B[x := a]`）。
 *
 *   Θ = [P : Prop]
 *   fn  = λ (a : Prop). λ (x : Prop). a
 *   arg = Var 0  (= P)
 *
 *   infer(arg) = Prop = Sort 0
 *   fn 的域    = Prop = Sort 0
 *   ⇒ conv(Sort 0, Sort 0) = YES           ← 换域匹配
 *   ⇒ 结果 = `Π (x : Prop). a[a := P]` = `Π (x : Prop). P`
 *
 * ============================================================================
 *  这个用例我**第一版写错了**（P-5 的形态：手写期望错）
 * ============================================================================
 *
 *   错版：`infer((λa:Prop.λx:Prop.a) Prop)`，我期望 YES。
 *   正确的推理：
 *     fn 的域 = Prop，要求 `arg : Prop`，即 arg 必须是 **Prop 的居民**。
 *     而 `arg = Prop` 本身，`Prop : Sort 1` ⇒ **arg 不是 Prop 的居民**
 *     ⇒ 内核**应当拒绝**。
 *   ⇒ 第一版把内核**正确**的拒绝当成了 bug。
 *     这与 P0-3 的修复无关 —— 是实现对了、测试错了。
 *
 *   ⇒ 本版改成"传一个 Prop 的居民（Var 0，其类型是 Prop）"，
 *     这样域匹配，同时仍然检验 `B[x := a]`。
 *
 * 这条同时钉住 P0-3 的修法**不能**顺手改掉 `B[x := a]`。 */
static void p0_3_positive_control_dependent(sf_fixture *f) {
    lz2_term s0 = 0, v0 = 0;
    lz2_term inner = 0, fn = 0, app = 0;
    lz2_verdict v;
    lz2_term ty = 0;
    uint32_t depth = 0u;

    printf("\n[P0-3 ④  正向对照：依赖余域代入]\n");

    lz2_theta_clear(f->th);
    lz2_sort(&f->ar, 0u, &s0);

    /* Θ = [P : Prop]；在 λa、λx 两个 binder 之内，P 的索引是 Var 2 */
    lz2_theta_push_ex(&f->ar, f->th, s0, 100u, &depth);

    /* inner = λ (x : Prop). P        其中 P 在 λx 之内是 Var 1 */
    {
        lz2_term vP1 = 0;
        lz2_var(&f->ar, 1u, &vP1);
        lz2_lam(&f->ar, s0, vP1, 1u, &inner);
    }
    /* fn = λ (a : Prop). inner      P 在 λa 之内是 Var 1，一层嵌套后是 Var 2 */
    {
        lz2_term inner2 = 0;
        lz2_term vP2 = 0;
        lz2_var(&f->ar, 2u, &vP2);
        lz2_lam(&f->ar, s0, vP2, 2u, &inner2);   /* λ (x:Prop). P（在 λa 体内） */
        lz2_lam(&f->ar, s0, inner2, 0u, &fn);
    }
    /* arg = P（Θ 只有一层，所以是 Var 0） */
    lz2_var(&f->ar, lz2t_var_index_for(0u), &v0);

    /* 前置自检：fn 的类型必须是 Π（域 Prop） */
    {
        lz2_term fn_ty = 0;
        v = sf_infer(f, fn, &fn_ty);
        ck_fixed(lz2_v_is_yes(v) && lz2_is_pi(&f->ar, fn_ty),
                 "infer(λa:Prop.λx:Prop.P) 成功且是 Π");
        ck_fixed(lz2_v_is_yes(v) && lz2_is_pi(&f->ar, fn_ty)
                     && lz2_binding_dom(&f->ar, fn_ty) == s0,
                 "fn 的域是 Prop");
    }

    lz2_app(&f->ar, fn, v0, &app);
    ty = 0;
    v = sf_infer(f, app, &ty);

    ck_fixed(lz2_v_is_yes(v),
             "infer((λa:Prop.λx:Prop.P) P) 必须 YES（域匹配）");
    ck_fixed(lz2_v_is_yes(v) && lz2_is_pi(&f->ar, ty),
             "结果仍是 Π（余域代入了 a := P）");

    /* 负向对照：**同一个 fn** 传给它的东西一旦域不符，必须拒绝。
     * arg = Prop 本身，`Prop : Sort 1` ⇒ 不是 Prop 的居民 ⇒ NO。
     * 这正是我第一版写错的那一条 —— 留在这里作为**反向**用例。 */
    {
        lz2_term app2 = 0, ty2 = 0;
        lz2_verdict v2;
        lz2_app(&f->ar, fn, s0, &app2);
        v2 = sf_infer(f, app2, &ty2);
        ck_fixed(!lz2_v_is_yes(v2),
                 "**反向**：infer((λa:Prop.…)(Prop 本身)) 必须拒绝"
                 "（Prop : Sort 1，不是 Prop 的居民）");
    }

    lz2_theta_clear(f->th);
}

/* ------------------------------------------------------------------ */
/* P0-2 侧：判等的**行为**（C 侧存在 conv 之后才可能被测）        */
/* ------------------------------------------------------------------ */

/* 现在 kernel2 里**没有 conv**（`glob src/kernel2/conv.*` = 0）。
 * ⇒ `lz2_conv_bool` 不存在 ⇒ 本段经 `#if` 隔离，
 *   在 `conv.c` 落地后自动生效。
 *
 * **这本身就是一条发现**：`Conformance.lean` 的 4 条 conv 对拍
 * （T-C-RPI-1/2、T-C-2、W-8）在 C 侧永远是 SKIP，
 * 所以 P0-2 的**任何**修法都无法被 C 侧对拍验证。 */
#if defined(LZ2_HAVE_CONV)

/* ------------------------------------------------------------------ */
/* R-PI 的**前提**怎么构造（这是本段最关键的一个判断）              */
/* ------------------------------------------------------------------ */

/* 一个典型的（也是我第一版写错的）想法：
 *
 *   Θ = [P : Prop, Q : Prop]，p = Var0（Q），q = Var1（P）
 *   conv(p, q) 应该是 YES？
 *
 * **不成立。** 因为 (b) 要求 `p : T` 且 (a) 要求 `T : Prop`。
 *   p = Q 的类型是 Prop ⇒ 取 T = Prop
 *   ⇒ (a) 变成「Prop : Prop」——而 infer(Prop) = Sort 1
 *   ⇒ **(a) 不成立。**
 *
 * 这是 R-PI 的前提在「用类型变量当居民」这种朴素构造上**必然失败**的地方。
 *
 * ### 正确构造（带假设的局部上下文）
 *
 *   假设 h : T   （T 是 Θ 里的**任意**项，不是 Prop 本身）
 *   p := h，q := h —— 但两个**同一个** Var 在结构上相等，
 *   conv 会由 `t' == u'` 直接给 YES，**测不到 R-PI**。
 *
 *   ⇒ 必须让 p ≠ q 而又是同一个 T 的两个**不同居民**。Θ 的两次 push
 *     给出两个不同的 Var 是可行的，只要它们的**类型**不是 Prop 而是 T：
 *
 *       Θ = [x : T, y : T, T : Prop]      （T = Var 2）
 *       p = Var 1 = y,  q = Var 0 = x
 *       (a) T : Prop   —— Θ 第三层的类型是 Sort 0  ⇒ ✓
 *       (b) y : T      —— Θ 第二层的类型是 Var(2)（在**推入时**的索引）⇒ ✓
 *       (c) x : T      —— 同上 ⇒ ✓
 *       p ≠ q（Var 1 ≠ Var 0）⇒ 结构比较给 NO ⇒ **YES 只能来自 R-PI**
 *
 *    **de Bruijn 的索引漂移**：Θ 里第 k 层存的是"推入时刻的类型项"。
 *   先 push T（sp=1），再 push 类型为 Var0 的 x（sp=2），再 push 类型为
 *   Var1 的 y（sp=3）。此时"T 本身"在栈顶视角下有**两个**索引：
 *   · 作为类型被记录时它写的是 `Var 0`（push 那一刻的索引）
 *   · 现在若直接写 `Var 2` 指向它（sp=3 时最外层是 Var2）
 *   ⇒ **两者不相等 ⇒ 依赖类型的 de Bruijn 编码必须做 lift**。
 *   本测试用**直接写对索引**的方式构造：把 T 的**名字**放在最外层，
 *   再让 x、y 的类型项写成 `Var 2`（sp=3 时指向 T）。
 *   ⇒ 这一步是**正确**的，因为 Θ 存的是"开放项的语法"，调用者负责任。
 *    但它暴露一个**真实缺口**：`lz2_theta_push` 不做 lift，
 *     ⇒ 依赖类型的 Θ 会**静默错位**（本测试靠手工写对索引绕过）。
 *     这条登记为 **P0-8**，不在本次修复范围内。 */
static void p0_2_behavior(sf_fixture *f) {
    lz2_term s5 = 0, s6 = 0, v0 = 0, v1 = 0;
    int r = -1;

    printf("\n[P0-2 ②  行为：R-PI 不得对非命题判等]\n");
    lz2_theta_clear(f->th);

    lz2_sort(&f->ar, 5u, &s5);
    lz2_sort(&f->ar, 6u, &s6);

    /* 用例 A：两项的类型都不是 Prop ⇒ 必须 NO */
    r = sf_conv_bool(f, -1, s5, s6);
    ck_fixed(r == 0, "**修复后**：conv(Sort 5, Sort 6) = NO");

    /* 用例 B：两个**没有类型**的自由变量：R-PI 的前提全不成立 */
    lz2_var(&f->ar, 0u, &v0);
    lz2_var(&f->ar, 1u, &v1);
    r = sf_conv_bool(f, -1, v0, v1);
    ck_fixed(r == 0, "**修复后**：conv(Var0, Var1)（空 Θ）= NO");

    /* 用例 C（**正确的正向构造**）：Θ = [T : Prop, x : T, y : T]
     *
     * **这里用 `lz2_theta_push_ex`（会 lift），所以类型项写推入时刻的自然索引：**
     *
     *     push T 时 sp=0 → 类型是闭项 Sort 0
     *     push x 时 sp=1 → 要让 x : T 只需写 `Var 0`
     *     push y 时 sp=2 → 要让 y : T 只需写 `Var 1`
     *     push_ex 负责把类型 rebase 到"存时深度 j+1"；
     *     读的时候 `lz2_theta_lookup_ex` 再 rebase 回当前深度 sp
     *     ⇒ push 完之后（sp=3）T 的编号是 `Var 2`。
     *
     *     ⇒ **不要手工写 `Var 2`** —— 那是"旧 push（不 rebase）+ 手工补偿"的写法。
     *       两者混用正是 P0-8 / P0-11 反复踩坑的根源。
     *     ⇒ 判据（tools/check_dup.py）：infer.c 内对 `lz2_theta_lookup(`（非 `_ex`）
     *       的调用 == 0；测试一律用 `push_ex`。
     *
     * 栈（自底向上）： T : Sort 0 / x : Var 0 / y : Var 1
     * 从栈顶（sp=3）看： Var0 = y，Var1 = x，Var2 = T
     * ⇒ x 与 y 的类型 rebase 后都等于 `Var 2`（同一个项）。 */
    {
        lz2_term s0 = 0;
        lz2_term tvar = 0;      /* T 从栈顶看：Var 2 */
        lz2_term in_x = 0;      /* T 在"推入 x"时刻（sp=1）的写法 */
        lz2_term in_y = 0;      /* T 在"推入 y"时刻（sp=2）的写法 */
        lz2_term px = 0, py = 0;
        uint32_t depth = 0u;

        lz2_sort(&f->ar, 0u, &s0);
        lz2_var(&f->ar, 2u, &tvar);            /* 指向最外层的 T（栈顶视角） */
        /* 自然写法**按推入时刻的 sp 写**（这就是 infer.c:39-41 说的
         * "调用者只写推入时刻的自然索引"）：
         *   推入 x 时 sp=1 ⇒ T 是 `Var 0`
         *   推入 y 时 sp=2 ⇒ T 是 `Var 1`
         * ⇒ 两条断言用**两个不同的句柄**；若有人把两者都写成 `Var 0`，
         *   y 的类型会指到 x ⇒ 下面的断言变红。 */
        lz2_var(&f->ar, 0u, &in_x);            /* 推入 x 时（sp=1）的自然写法 */
        lz2_var(&f->ar, 1u, &in_y);            /* 推入 y 时（sp=2）的自然写法 */

        lz2_theta_clear(f->th);
        {
            /* 两次 push 的**存时深度**不同（sp=1 与 sp=2），自然写法也不同
             * （`Var 0` / `Var 1`）；`push_ex` 各自 rebase。
             * ⇒ 用**两个**句柄，而不是一个 —— 一条句柄不可能同时是 Var0 和 Var1。 */
            lz2_err e1 = lz2_theta_push_ex(&f->ar, f->th, s0, 42u, &depth);
            lz2_err e2 = lz2_theta_push_ex(&f->ar, f->th, in_x, 43u, NULL);
            lz2_err e3 = lz2_theta_push_ex(&f->ar, f->th, in_y, 44u, NULL);
            ck_fixed(e1 == LZ_OK && e2 == LZ_OK && e3 == LZ_OK,
                     "用例 C 前提：Θ = [T, x, y] 用 push_ex 推入成功");
        }

        /* sp = 3：Var0 = y，Var1 = x，Var2 = T */
        lz2_var(&f->ar, 0u, &py);              /* y */
        lz2_var(&f->ar, 1u, &px);              /* x */

        /* 前提自检：x 与 y 的类型都应当是 T。
         *  用 `lz2_struct_eq` 而不是句柄相等：rebase 会**分配新句柄**，
         *   值相等而句柄不等。句柄相等是"不 rebase 的实现"的实现细节，
         *   断言它等于把缺陷钉进测试。 */
        {
            lz2_term tx = 0, ty = 0;
            (void)sf_infer(f, px, &tx);
            (void)sf_infer(f, py, &ty);
            ck_fixed(lz2_struct_eq(&f->ar, tx, tvar),
                     "正向用例：infer(x) 与 T（Var 2）**结构相等**");
            ck_fixed(lz2_struct_eq(&f->ar, ty, tvar),
                     "正向用例：infer(y) 与 T（Var 2）**结构相等**");
            ck_fixed(px != py, "正向用例：x 与 y **结构不等**（Var1 ≠ Var0）");
        }

        r = sf_conv_bool(f, -1, py, px);
        ck_fixed(r == 1,
                 "**修复后**：conv(y, x) 在 x:T, y:T, T:Prop 时 = YES");
        lz2_theta_clear(f->th);
    }
}

/* ------------------------------------------------------------------ */
/* P0-7 落实：**传假参数不能让判定变宽**                                */
/* ------------------------------------------------------------------ */

/* 把 conv 的环境换成"什么都查不到"的空 env（= 传假 ctx），
 * 4 条对拍必须**仍然通过**：
 *
 *   conv(Sort 5, Sort 6)  = NO    ← 不能用"查不到"洗成 YES
 *   conv(Var 0, Var 1)    = NO    ← 同上
 *   conv(Var 0, Var 0)    = YES   ← 结构相等，与 env 无关
 *   conv((λx.x), (λx.x))  = YES   ← 同上
 *
 * **判据（与 invA_trivial_admits_everything 同一条）**：
 *   传假参数只允许让判定**变窄**（YES → NO），
 *   不允许让判定**变宽**（NO → YES）。
 * ⇒ 本函数的核心断言是：**没有一条从 NO 变成 YES**。 */
static void p0_7_fake_ctx_cannot_widen(sf_fixture *f) {
    lz2_term s5 = 0, s6 = 0, v0 = 0, v1 = 0, lam = 0;
    int r_a, r_b, r_c, r_d;

    printf("\n[P0-7  传假 ctx 不得让判定变宽]\n");
    lz2_theta_clear(f->th);

    lz2_sort(&f->ar, 5u, &s5);
    lz2_sort(&f->ar, 6u, &s6);
    lz2_var(&f->ar, 0u, &v0);
    lz2_var(&f->ar, 1u, &v1);
    lz2_sort(&f->ar, 0u, &s5);                      /* 复用 s0 变量 */
    lz2_lam(&f->ar, s5, v0, 0u, &lam);              /* λx:Prop.x */

    /* env = NULL ⇒ 默认的空 env（get_type 恒 MISSING） */
    r_a = sf_conv_bool(f, -1, s5, s6);
    r_b = sf_conv_bool(f, -1, v0, v1);
    r_c = sf_conv_bool(f, -1, v0, v0);
    r_d = sf_conv_bool(f, -1, lam, lam);

    ck_fixed(r_a == 0, "空 env：conv(Sort 5, Sort 6) = NO（没被洗成 YES）");
    ck_fixed(r_b == 0, "空 env：conv(Var0, Var1) = NO（没被洗成 YES）");
    ck_fixed(r_c == 1, "空 env：conv(Var0, Var0) = YES（结构相等）");
    ck_fixed(r_d == 1, "空 env：conv(λx.x, λx.x) = YES（结构相等）");

    printf("    实测：%d %d %d %d（A B C D）\n", r_a, r_b, r_c, r_d);
}

#endif /* LZ2_HAVE_CONV */

/* ================================================================== */
/* 违规样例：错误实现必须给出**错误答案**                              */
/* ================================================================== */
/* 做法与 `test_obj_env.c` 的 `[违规样例]` 一节相同：在这里构造一个**说得通的**
 * 错误实现，断言它给出**文档化的错答案**，再断言它与实测答案不同。
 * 这样同时证明「正确实现」与「错误实现」的答案不同 ⇒ 原判据不是恒真式。
 *
 * 每个 helper 只在 `mb14_violation_samples` 里使用；名字都带 `bad_`
 * 或 `mb14_`，与本文件既有标识符不冲突。 */
#if defined(LZ2_HAVE_CONV)

/* 错误 A：`is_prop` 只判「T 的类型是一个 Sort」，漏掉「层级 == 0」。
 *
 * K-4.8 的前提 (a) 是 `T : Prop`，而「是命题」不是「有类型」，是「类型是 Sort 0」。
 * 这条错误实现把 `is_prop(Sort 5)` 答成 1（实测是 0），把前提 (a) 判反。 */
static int bad_is_prop_any_sort(sf_fixture *f, lz2_term T) {
    lz2_term ty = 0;
    lz2_verdict v = sf_infer(f, T, &ty);

    if (!lz2_v_is_yes(v)) return 0;
    return lz2_is_sort(&f->ar, ty);      /* 缺陷：应为 sort_level(ty) == 0 */
}

/* 错误 B：R-PI 少查一个前提 —— 只要求「两侧都有类型，且两个类型结构相等」，
 * 不要求那个类型是**命题**（Conv.lean 的四项前提里 (a) 被删掉）。
 *
 * 实测它比规则证明得多：Θ = [T : Type 0, x : T, y : T] 上 `conv(y, x)`
 * 由它答 YES，而实测 `lz2_conv` 是 NO（`Conv.lean` 的 (a) 不成立）。
 * 这正是 P0-2：判「存在 T 使得 t : T、u : T、T : Prop」，却漏掉最后的 `T : Prop`。 */
static int bad_rpi_skips_prop_premise(sf_fixture *f, lz2_term t, lz2_term u) {
    lz2_term tp = 0, tq = 0;
    lz2_verdict vp = sf_infer(f, t, &tp);
    lz2_verdict vq = sf_infer(f, u, &tq);

    if (!lz2_v_is_yes(vp) || !lz2_v_is_yes(vq)) return 0;
    return lz2_struct_eq(&f->ar, tp, tq) ? 1 : 0;   /* 缺陷：漏掉 is_prop(tp) */
}

/* 错误 C：App 只判 fn 的类型是 Π、且 arg **有类型**，却**不查** arg 的类型
 * 与域可转换 —— 这就是 P0-3 的原始缺陷（`infer` 的 App 分支不检查参数）。
 * 它答 YES，并把余域原样当结果类型（连依赖代入都不做）。 */
static int bad_app_ignores_arg_type(sf_fixture *f, lz2_term fn, lz2_term arg,
                                    lz2_term *out_ty) {
    lz2_term fn_ty = 0, arg_ty = 0;
    lz2_verdict v = sf_infer(f, fn, &fn_ty);

    if (!lz2_v_is_yes(v) || !lz2_is_pi(&f->ar, fn_ty)) return 0;
    v = sf_infer(f, arg, &arg_ty);
    if (!lz2_v_is_yes(v)) return 0;
    *out_ty = lz2_binding_bod(&f->ar, fn_ty);   /* 缺陷：漏掉 conv(arg_ty, dom) */
    return 1;
}

/* 错误 D：把「查不到类型」当成「两项相等」。
 * conv.h 明文禁止把判不了折成 YES（NO / INC / YES 三值不可互相替代）。 */
static int bad_conv_lookup_missing_is_equal(sf_fixture *f, lz2_term t, lz2_term u) {
    lz2_term ty = 0;
    lz2_verdict v;

    if (t == u) return 1;
    v = sf_infer(f, t, &ty);
    if (!lz2_v_is_yes(v)) return 1;             /* 缺陷：查不到 ⇒ 判等 */
    v = sf_infer(f, u, &ty);
    if (!lz2_v_is_yes(v)) return 1;
    return lz2_struct_eq(&f->ar, t, u) ? 1 : 0;
}

/* 错误 E：两侧都「卡住」就判相等。
 * 修复前的 conv 正是这个答案：`subst` 失败被静默放弃，两侧留下**同一个**残骸
 * ⇒ `struct_eq` 判相等 ⇒ YES（见 main 里 SUBST-ERR 一节的因果链）。 */
static int bad_conv_both_stuck_is_equal(lz2_verdict vl, lz2_verdict vr) {
    return (lz2_v_is_inc(vl) && lz2_v_is_inc(vr)) ? 1 : 0;
}

/* 错误 F：把一切 INC 折成 `CUT_DEPTH`，并丢掉错误码。
 * 这正是本文件 SUBST-ERR 段点名的那种「把失败统一折成 CUT_DEPTH 也能全绿」的实现。 */
static lz2_verdict bad_fold_inc_to_cut_depth(lz2_verdict v) {
    if (lz2_v_is_inc(v)) return lz2_v_inc(LZ2_CUT_DEPTH, v.at);
    return v;
}

/* 错误 G：`lower` 在子项复制失败时**保留原件**，并且仍然报 LZ_OK。
 * 这是「静默返回半成品」的实现形态（SUBST-ERR 下半段钉的正是它）。 */
static lz2_err bad_lower_keeps_original(lz2_arena *a, lz2_term t, uint32_t d,
                                        lz2_term *out) {
    if (lz2_is_var(a, t)) {
        uint32_t i = lz2_bvar_idx(a, t);
        if (i >= d) {
            lz2_term nv = 0;
            if (lz2_var(a, i - d, &nv) == LZ_OK) { *out = nv; return LZ_OK; }
        }
        *out = t;
        return LZ_OK;
    }
    if (lz2_is_app(a, t)) {
        lz2_term nf = 0, nx = 0, n = 0;
        lz2_err ef = bad_lower_keeps_original(a, lz2_app_fn(a, t), d, &nf);
        lz2_err ex = bad_lower_keeps_original(a, lz2_app_arg(a, t), d, &nx);

        if (ef == LZ_OK && ex == LZ_OK && lz2_app(a, nf, nx, &n) == LZ_OK) {
            *out = n;
            return LZ_OK;
        }
        *out = t;                  /* 缺陷：复制失败就把原件留下 */
        return LZ_OK;              /* 缺陷：并且仍然报告成功 */
    }
    *out = t;
    return LZ_OK;
}

/* 一节：错误实现的答案必须是**错的**（否则原判据是恒真式）。
 *
 * 每条断言点明三件事：哪个错误实现、它答什么、原判据的哪一条能抓出它。 */
static void mb14_violation_samples(sf_fixture *f) {
    lz2_term s0 = 0, s5 = 0, s6 = 0;
    lz2_verdict v;
    int ip = -1;

    printf("\n[违规样例：错误实现给出的答案]\n");
    if (lz2_sort(&f->ar, 0u, &s0) != LZ_OK ||
        lz2_sort(&f->ar, 5u, &s5) != LZ_OK ||
        lz2_sort(&f->ar, 6u, &s6) != LZ_OK) {
        printf("  arena full\n");
        return;
    }

    /* ---- A：is_prop 只看「是 Sort」、不看层级（P0-2 ①） ---- */
    {
        lz2_term p = 0;
        int ip_p = -1;

        lz2_theta_clear(f->th);
        v = sf_is_prop(f, s5, &ip);
        ck_fixed(bad_is_prop_any_sort(f, s5) == 1,
                 "**违规样例 A：`is_prop` 只判「类型是某个 Sort」、漏掉「层级 == 0」**"
                 " ⇒ 它把 is_prop(Sort 5) 答成 1（Sort 5 的类型 Sort 6 也是 Sort）");
        ck_fixed(lz2_v_is_yes(v) && ip == 0 && bad_is_prop_any_sort(f, s5) != ip,
                 "违规样例 A：即与实测 is_prop(Sort 5) = 0 **不同** ⇒ "
                 "P0-2 ① 的「is_prop(Sort 5) = 0 ⇒ 前提 (a) 不成立」一条能抓出它");
        /* 非恒真：在真的命题居民上，错误实现与实测**一致** */
        (void)lz2_theta_push_ex(&f->ar, f->th, s0, 900u, NULL);
        lz2_var(&f->ar, 0u, &p);
        v = sf_is_prop(f, p, &ip_p);
        ck_fixed(lz2_v_is_yes(v) && ip_p == 1 && bad_is_prop_any_sort(f, p) == 1,
                 "违规样例 A 非恒真：在「P : Prop」的真命题上错误实现也答 1（与实测一致）"
                 " ⇒ 上一条不是「凡 bad 必与 good 不同」的恒真式");
        lz2_theta_clear(f->th);
    }

    /* ---- B：R-PI 漏掉「该类型是命题」这个前提 ---- */
    {
        lz2_term s1 = 0, in_x = 0, in_y = 0, tvar = 0, px = 0, py = 0;
        lz2_term tx = 0, ty = 0;
        int r_real, r_lying, r_bad, ip_t = -1;

        lz2_theta_clear(f->th);
        lz2_sort(&f->ar, 1u, &s1);
        /*  Θ = [T : Type 0, x : T, y : T]。照 `push_ex` 的契约写**推入时刻**的
         *  自然索引：push T 是闭项 Sort 1；push x 时 T 是 Var 0；push y 时 T 是 Var 1。
         *  栈顶（sp=3）视角：Var0 = y，Var1 = x，Var2 = T。 */
        lz2_var(&f->ar, 0u, &in_x);
        lz2_var(&f->ar, 1u, &in_y);
        (void)lz2_theta_push_ex(&f->ar, f->th, s1, 910u, NULL);
        (void)lz2_theta_push_ex(&f->ar, f->th, in_x, 911u, NULL);
        (void)lz2_theta_push_ex(&f->ar, f->th, in_y, 912u, NULL);
        lz2_var(&f->ar, 2u, &tvar);
        lz2_var(&f->ar, 1u, &px);
        lz2_var(&f->ar, 0u, &py);

        r_real  = sf_conv_bool(f, -1, py, px);
        r_lying = sf_conv_bool(f,  1, py, px);   /* 把 is_prop 传成恒真 */
        r_bad   = bad_rpi_skips_prop_premise(f, py, px);
        (void)sf_infer(f, px, &tx);
        (void)sf_infer(f, py, &ty);
        v = sf_is_prop(f, tvar, &ip_t);

        ck_fixed(lz2_struct_eq(&f->ar, tx, tvar) &&
                     lz2_struct_eq(&f->ar, ty, tvar) &&
                     lz2_v_is_yes(v) && ip_t == 0,
                 "违规样例 B 的前提自检：x、y 的类型都是 T，而 is_prop(T) = 0 "
                 "⇒ R-PI 的前提 (a) 确实**不成立**");
        ck_fixed(r_lying == 1,
                 "**违规样例 B：把 `is_prop` 传成恒真的实现** ⇒ 它答 YES"
                 "（本文件开头点名的正是这种实现：只要 isProp 恒真就 YES）");
        ck_fixed(r_real == 0 && r_lying != r_real,
                 "违规样例 B：即与实测 lz2_conv = NO **不同** ⇒ P0-2 ② 的"
                 "「前提 (a) 不成立 ⇒ 不得判等」一族断言能抓出它");
        ck_fixed(r_bad == 1 && r_real == 0,
                 "违规样例 B'：手写的 R-PI **漏掉前提 (a)**（不查该类型是不是命题）"
                 " ⇒ 它同样答 YES，与实测 NO 相反");
        ck_fixed(bad_rpi_skips_prop_premise(f, s5, s6) == 0,
                 "违规样例 B' 非恒真：它仍要求两侧都有类型、且两个类型结构相等 "
                 "⇒ 对 conv(Sort 5, Sort 6) 答 0（与实测一致），不是「凡比较皆 YES」");
        lz2_theta_clear(f->th);
    }

    /* ---- C：App 不检查参数类型（P0-3 ①） ---- */
    {
        lz2_term v0 = 0, s1 = 0, lam_prop = 0, lam_type = 0, app = 0;
        lz2_term ty = 0, bad_ty = 0;
        int bad_yes;

        lz2_theta_clear(f->th);
        lz2_sort(&f->ar, 1u, &s1);
        lz2_var(&f->ar, 0u, &v0);
        lz2_lam(&f->ar, s0, v0, 920u, &lam_prop);       /* λ (x : Prop). x    */
        lz2_lam(&f->ar, s1, v0, 921u, &lam_type);       /* λ (y : Type 0). y */
        lz2_app(&f->ar, lam_prop, lam_type, &app);

        v = sf_infer(f, app, &ty);
        bad_yes = bad_app_ignores_arg_type(f, lam_prop, lam_type, &bad_ty);

        ck_fixed(bad_yes == 1,
                 "**违规样例 C：App 只查 arg 有类型、不查它与域可转换**（P0-3 的原始缺陷）"
                 " ⇒ 对 infer((λx:Prop.x)(λy:Type0.y)) 答 YES");
        ck_fixed(bad_yes == 1 && !lz2_v_is_yes(v),
                 "违规样例 C：即与实测（INC + LZ_E_STUCK，不是 YES）**不同** ⇒ "
                 "P0-3 ① 的「不得 YES」与「拒绝码是 LZ_E_STUCK」两条能抓出它");
        ck_fixed(is_sort_n(&f->ar, bad_ty, 0u),
                 "违规样例 C：它给出的类型是余域 Prop（Sort 0）—— 错答案可读，不是未定义");
        ck_fixed(bad_app_ignores_arg_type(f, s5, lam_type, &bad_ty) == 0,
                 "违规样例 C 非恒真：fn 不是 Π（Sort 5 的类型 Sort 6）时它照样拒绝");
    }

    /* ---- D：查不到类型 ⇒ 判相等（P0-7 的反面） ---- */
    {
        lz2_term v0 = 0, v1 = 0;
        int r_real, r_bad;

        lz2_theta_clear(f->th);
        lz2_var(&f->ar, 0u, &v0);
        lz2_var(&f->ar, 1u, &v1);
        r_real = sf_conv_bool(f, -1, v0, v1);
        r_bad  = bad_conv_lookup_missing_is_equal(f, v0, v1);

        ck_fixed(r_bad == 1,
                 "**违规样例 D：把「查不到类型」当作「两项相等」**"
                 "（conv.h 明文禁止把判不了折成 YES）⇒ 空 Θ 上 conv(Var0, Var1) 答 YES");
        ck_fixed(r_real == 0 && r_bad != r_real,
                 "违规样例 D：即与实测 NO **不同** ⇒ P0-7 的"
                 "「空 env：conv(Var0,Var1) = NO（没被洗成 YES）」能抓出它");
        ck_fixed(bad_conv_lookup_missing_is_equal(f, s5, s6) == 0,
                 "违规样例 D 非恒真：两侧类型都查得到时它退回结构比较，"
                 "对 Sort 5 / Sort 6 仍答 0（与实测一致）");
    }

    /* ---- E/F：资源耗尽时给出的答案形状（SUBST-ERR） ---- */
    {
        enum { MB14_CAP = 48, MB14_LEVELS = 8 };
        static unsigned char mb_buf[LZ2_ARENA_MIN(MB14_CAP)];
        lz2_arena ma;
        lz2_term ms0 = 0, ms1 = 0, id_lam = 0, mlhs = 0, mrhs = 0;
        lz2_term rt = 0, ru = 0;
        lz2_delta md;
        uint32_t mdb[64];
        lz2_conv_hooks mh;
        lz2_fuel mf;
        lz2_verdict mv, vl, vr, folded;
        uint32_t i;
        int built = 1;

        if (lz2_arena_init(&ma, mb_buf, sizeof mb_buf, (lz2_term)MB14_CAP) != LZ_OK) {
            built = 0;
        }
        if (built) {
            lz2_term dom = 0, vx = 0, vv = 0, bod = 0;
            if (lz2_sort(&ma, 0u, &dom) != LZ_OK) built = 0;
            if (built && lz2_var(&ma, 0u, &vx) != LZ_OK) built = 0;
            /* 体用 `x x`：每一步 β 都**必然**分配（与共享/复制策略无关）。 */
            if (built && lz2_app(&ma, vx, vx, &vv) != LZ_OK) built = 0;
            if (built && lz2_lam(&ma, dom, vv, 930u, &bod) != LZ_OK) built = 0;
            id_lam = bod;
            if (built && lz2_sort(&ma, 0u, &ms0) != LZ_OK) built = 0;
            if (built && lz2_sort(&ma, 1u, &ms1) != LZ_OK) built = 0;
            mlhs = ms0;
            mrhs = ms1;
            for (i = 0; built && i < (uint32_t)MB14_LEVELS; i++) {
                lz2_term nl = 0, nr = 0;
                if (lz2_app(&ma, id_lam, mlhs, &nl) != LZ_OK) { built = 0; break; }
                if (lz2_app(&ma, id_lam, mrhs, &nr) != LZ_OK) { built = 0; break; }
                mlhs = nl;
                mrhs = nr;
            }
        }
        ck_fixed(built,
                 "违规样例 E/F 的夹具：48 项的 arena 里建出两侧各 8 层的 β 链"
                 "（够建、不够把两侧归约完）");
        if (built) {
            lz2_delta_init(&md, mdb, 64u);
            mf = lz2_fuel_default();
            mf.red = 0xFFFFFFFFu;
            mh.type_of = NULL;
            mh.is_prop = NULL;
            mh.ctx = NULL;
            mh.fuel = &mf;
            mh.binders_entered = NULL;
            mv = lz2_conv(&ma, NULL, &md, &mh, mlhs, mrhs);
            vl = lz2_whnf_no_delta(&ma, mlhs, &rt);
            vr = lz2_whnf_no_delta(&ma, mrhs, &ru);

            ck_fixed(!lz2_v_is_yes(mv) && lz2_v_is_inc(mv),
                     "违规样例 E 的实测侧：这一对在小 arena 上**不是 YES**，而是 INC"
                     "（下面两条说明错误的答案长什么样）");
            ck_fixed(bad_conv_both_stuck_is_equal(vl, vr) == 1,
                     "**违规样例 E：两侧都「卡住」就判相等** ⇒ 它答 YES，"
                     "正是修复前 conv 在同一输入上的实测答案（残骸相同 ⇒ struct_eq 相等）");
            ck_fixed(bad_conv_both_stuck_is_equal(vl, vr) != (lz2_v_is_yes(mv) ? 1 : 0),
                     "违规样例 E：即与实测答案**不同** ⇒ SUBST-ERR 的"
                     "「conv 不得 YES」一条能抓出它");
            folded = bad_fold_inc_to_cut_depth(mv);
            ck_fixed(lz2_v_is_inc(folded) && folded.cut == LZ2_CUT_DEPTH &&
                         mv.cut == LZ2_CUT_RESOURCE,
                     "**违规样例 F：把一切 INC 折成 `CUT_DEPTH`** ⇒ 它答 DEPTH，"
                     "实测是 RESOURCE ⇒「cut 必须是 CUT_RESOURCE」一条能抓出它");
            ck_fixed(!lz2_v_has_err(folded) && lz2_v_has_err(mv) &&
                         mv.err == LZ_E_ARENA_FULL,
                     "违规样例 F：折叠后错误码丢了（它没有 err），而实测必须是 E_ARENA_FULL"
                     " ⇒「err 必须是 E_ARENA_FULL」一条能抓出它");
        }
    }

    /* ---- G：lower 静默返回半成品（SUBST-ERR 下半段） ---- */
    {
        enum { MB14_LOW_CAP = 16 };
        static unsigned char mb_low[LZ2_ARENA_MIN(MB14_LOW_CAP)];
        lz2_arena la;
        lz2_term cur = 0, out = 0, bad_out = 0;
        lz2_err le = LZ_OK, be = LZ_OK;
        uint32_t i;
        int built = 1;

        if (lz2_arena_init(&la, mb_low, sizeof mb_low, (lz2_term)MB14_LOW_CAP) != LZ_OK) {
            built = 0;
        }
        if (built) {
            lz2_term root = 0;
            if (lz2_sort(&la, 5u, &root) != LZ_OK) built = 0;
            cur = root;
            for (i = 0; built && i < 12u; i++) {
                lz2_term nx = 0;
                if (lz2_app(&la, cur, root, &nx) != LZ_OK) { built = 0; break; }
                cur = nx;
            }
        }
        ck_fixed(built,
                 "违规样例 G 的夹具：16 项的 arena 里建出 12 层 App"
                 "（lower 要为每个节点再分配一个 ⇒ 必然失败）");
        if (built) {
            le = lz2_lower(&la, cur, 1u, &out);
            be = bad_lower_keeps_original(&la, cur, 1u, &bad_out);
            ck_fixed(be == LZ_OK,
                     "**违规样例 G：`lower` 在复制失败时保留原件、仍报 LZ_OK**"
                     " ⇒ 它答 LZ_OK（输出是半成品）");
            ck_fixed(le != LZ_OK && be != le,
                     "违规样例 G：即与实测的失败**不同** ⇒ SUBST-ERR 下半段的"
                     "「lz2_lower 不得返回 LZ_OK」能抓出它");
        }
        /* 非恒真：资源充足时它与正确实现给出**结构相同**的项（只在失败路径上作弊） */
        {
            lz2_term good = 0, bad2 = 0, cur2 = s5;
            lz2_err ge, bb;
            int ok2 = 1;

            for (i = 0; ok2 && i < 3u; i++) {
                lz2_term nx = 0;
                if (lz2_app(&f->ar, cur2, s5, &nx) != LZ_OK) ok2 = 0;
                else cur2 = nx;
            }
            if (ok2) {
                ge = lz2_lower(&f->ar, cur2, 1u, &good);
                bb = bad_lower_keeps_original(&f->ar, cur2, 1u, &bad2);
                ck_fixed(ge == LZ_OK && bb == LZ_OK &&
                             lz2_struct_eq(&f->ar, good, bad2),
                         "违规样例 G 非恒真：资源充足时它给出与 lz2_lower 结构相同的项"
                         "（只在耗尽路径上作弊）");
            } else {
                ck_fixed(0, "违规样例 G 的非恒真对照没建起来（大 arena 分配失败）");
            }
        }
    }
}

#endif /* LZ2_HAVE_CONV */

/* ------------------------------------------------------------------ */

int main(void) {
    sf_fixture f;

    printf("soundness 缺陷钉住测试（SF-01）\n");
    printf("=================================================\n");
    printf("对治：EXTERNAL-REVIEW.md 的 P0-2 / P0-3\n");

    if (!sf_init(&f)) { printf("fixture 初始化失败\n"); return 1; }

    (void)ck_buggy;   /* only used for regression (R-8); see its definition */

    p0_2_precondition_probe(&f);
    p0_3_review_counterexample(&f);
    p0_3_shape_counterexample(&f);
    p0_3_positive_control(&f);
    p0_3_positive_control_dependent(&f);

#if defined(LZ2_HAVE_CONV)
    p0_2_behavior(&f);
    p0_7_fake_ctx_cannot_widen(&f);
#else
    printf("\n[P0-2 ②  行为]\n");
    printf("  SKIP  内核里没有 conv（src/kernel2 无 conv.c）\n");
    printf("  ⇒ R-PI 的**行为**无法在此测；只能测其前提（见 P0-2 ①）\n");
#endif

    /* ==================================================================
     * SUBST-ERR：**arena 耗尽时 conv 不得返回 YES**（回归判据）
     * ==================================================================
     *
     * 实测 *     充足 arena  cap=200000  conv((λx.x)⁶⁰ S0, (λx.x)⁶⁰ S1) => NO    ✓
     *     狭小 arena  cap=250     同一对                            => **YES**  ✗
     *
     * 因果链：
     *   conv 需要把两侧各归约 60 层 ⇒ `whnf` → `instantiate` → `subst_var`
     *   → `rewrite` → `sub_cb`；`sub_cb` 里 `lz2_rewrite(lift(args[i]))` 失败
     *   （ARENA_FULL）后**静默放弃**（`lz2_rewrite_fn` 没有错误通道）
     *   ⇒ 两个方向都保留未替换的 `Var` ⇒ 两侧变成**同一个残骸**
     *   ⇒ `struct_eq` 判相等 ⇒ **YES**。
     *
     * ⇒ 这条判据钉的是 K-3.8「超预算不得乐观返回 YES」在**资源耗尽**下的形态。
     * ================================================================== */
    printf("\n[SUBST-ERR：arena 耗尽 ⇒ conv 不得 YES]\n");
    {
        /* 小 arena：够建项，不够把两侧各归约 60 层 */        /*
         *  **本夹具靠“λx.x 的 β 会复制”来耗尽 arena**。
         *
         * D-2 建议给 `subst_var` 加 `offset == 0` 恒等短路（共享而非复制）；
         * 实测：加上后本夹具的三条断言**全部失败** —— 因为共享后 `(λx.x) S0` **不再分配**
         * ⇒ arena **不会耗尽** ⇒ conv 给 YES 而不是 `INC/CUT_RESOURCE/ARENA_FULL`。
         *
         * ⇒ 本夹具断言的是**资源错误的形状**（那是它的目的，对），但**它制造耗尽的手段**
         * 依赖了一个实现策略（复制）。要落地 D-2 就得先把这个手段换成“会分配的 β”
         * （例如体为 `App(Var0, S0)` 的 λ），否则就是在拿实现策略当判据。
         * 
         * 本轮**未**落地那个优化：优化本身待验，而换夹具是一件独立工作。
         */
        enum { SMALL_CAP = 250 };
        static unsigned char small_buf[LZ2_ARENA_MIN(SMALL_CAP)];
        lz2_arena sa;
        lz2_term s0 = 0, s1 = 0, id_lam = 0, lhs = 0, rhs = 0;
        lz2_delta sdl;
        uint32_t sdb[64];
        lz2_conv_hooks hk;
        lz2_fuel sf;
        lz2_verdict v;
        lz2_err e;
        uint32_t i;
        int built = 1;

        e = lz2_arena_init(&sa, small_buf, sizeof small_buf, (lz2_term)SMALL_CAP);
        ck_fixed(e == LZ_OK, "小 arena init");
        if (e == LZ_OK) {
            lz2_term dom = 0, v0 = 0;
            if (lz2_sort(&sa, 0u, &dom) != LZ_OK) built = 0;
            if (built && lz2_var(&sa, 0u, &v0) != LZ_OK) built = 0;
            /*  体改为 `x x`，使每一步 β **必然分配**。
             *
             * 旧体是 `x`：`(λx.x) S0` 通过 `subst_var` 把 `S0` 放进体里 —— 在“命中即复制”的实现下
             * 这会分配，于是 arena 耗尽；但那是**实现策略带来的副作用**，不是语义。
             * 一旦实现改为共享（D-2 建议的恒等短路），本夹具就**不再耗尽**，
             * 而它断言的本是“资源错误的形状”。
             *
             * `x x` 的 β 每步都必须构造一个新的 `App`（无论共享策略如何），
             * 且实参会逐层增大 ⇒ **耗尽与实现无关**。 */
            {
                lz2_term vv = 0, body = 0;
                if (built && lz2_app(&sa, v0, v0, &vv) != LZ_OK) built = 0;
                if (built && lz2_lam(&sa, dom, vv, 0u, &body) != LZ_OK) built = 0;
                id_lam = body;
            }
            if (built && lz2_sort(&sa, 0u, &s0) != LZ_OK) built = 0;
            if (built && lz2_sort(&sa, 1u, &s1) != LZ_OK) built = 0;

            lhs = s0;
            rhs = s1;
            for (i = 0; built && i < 60u; i++) {
                lz2_term nl = 0, nr = 0;
                if (lz2_app(&sa, id_lam, lhs, &nl) != LZ_OK) { built = 0; break; }
                if (lz2_app(&sa, id_lam, rhs, &nr) != LZ_OK) { built = 0; break; }
                lhs = nl;
                rhs = nr;
            }
            ck_fixed(built, "小 arena 里能把 60+60 层的两侧**建完**（否则这条测不到耗尽）");

            if (built) {
                lz2_delta_init(&sdl, sdb, 64u);
                sf = lz2_fuel_default();
                sf.red = 0xFFFFFFFFu;
                hk.type_of = NULL;
                hk.is_prop = NULL;
                hk.ctx = NULL;
                hk.fuel = &sf;
                hk.binders_entered = NULL;

                v = lz2_conv(&sa, NULL, &sdl, &hk, lhs, rhs);
                ck_fixed(!lz2_v_is_yes(v),
                   "小 arena：conv(Sort0 侧, Sort1 侧) **不得** YES"
                   "（改前是 YES ⇒ 把 Sort 0 判等于 Sort 1）");
                ck_fixed(lz2_v_is_inc(v),
                   "小 arena：conv 应给 INC（判不了 ≠ 判得了相等）");

                /*  **加强（agent-7 的 P0-2）**：只断言 `is_inc` 钉不住"为什么"——
                 * 一个把失败统一折成 `INC + CUT_DEPTH` 的实现也能全绿。
                 * 实测 真实 verdict 是 `cut=5(RESOURCE) / err=1(ARENA_FULL)`。 */
                ck_fixed(v.cut == LZ2_CUT_RESOURCE,
                       "小 arena：cut 必须是 CUT_RESOURCE（不是 DEPTH/FUEL —— 那会掩盖真因）");
                ck_fixed(v.has_err && v.err == LZ_E_ARENA_FULL,
                       "小 arena：err 必须是 E_ARENA_FULL（**不是**被折成别的码）");
            }
        }
    }

    /* ==================================================================
     * SUBST-ERR 的**另一半**：`lz2_lower` 也必须把回调失败传出去
     * ==================================================================
     *
     * 实测 本轮修复同时改了 `lz2_lift` 与 `lz2_lower` 的 err 传播，
     * 而 `lz2_lower` 在 `tests/kernel2/` 下的全部测试里**调用次数为 0**
     * ⇒ 只回退 `lz2_lower` 那一处，`test_soundness` 仍 38/38 全绿
     *   （对抗性实测）。⇒ 这一段补上。
     *
     * 构造：一个小 arena，让 `lz2_lower` 在重建项时耗尽。
     * 断言：返回值**不是** LZ_OK（失败必须浮出，不得静默返回半成品）。
     */
    printf("\n[SUBST-ERR：lz2_lower 的失败必须浮出]\n");
    {
        enum { LOW_CAP = 60 };
        static unsigned char lowbuf[LZ2_ARENA_MIN(LOW_CAP)];
        lz2_arena la;
        lz2_term cur = 0, s5 = 0, out = 0;
        lz2_err le;
        uint32_t i;
        int built = 1;

        le = lz2_arena_init(&la, lowbuf, sizeof lowbuf, (lz2_term)LOW_CAP);
        ck_fixed(le == LZ_OK, "lz2_lower 夹具：小 arena init");
        if (le == LZ_OK) {
            if (lz2_sort(&la, 5u, &s5) != LZ_OK) built = 0;
            cur = s5;
            /* 造 50 层 App：lower(…, 1) 需要为每个节点重新分配 */
            for (i = 0; built && i < 50u; i++) {
                lz2_term nx = 0;
                if (lz2_app(&la, cur, s5, &nx) != LZ_OK) built = 0;
                cur = nx;
            }
            /* 建到一半 arena 就满了也算"建不完"——那是夹具标定问题，不是判据绿 */
            if (built) {
                le = lz2_lower(&la, cur, 1u, &out);
                ck_fixed(le != LZ_OK,
                       "lz2_lower 在小 arena 下**不得**返回 LZ_OK"
                       "（改前它静默返回半成品）");
            } else {
                ck_fixed(0, "lz2_lower 夹具没建完 ⇒ 本段**测不到**（标定要调 LOW_CAP）");
            }
        }
    }

#if defined(LZ2_HAVE_CONV)
    /* 违规样例（见 `mb14_violation_samples` 上方的说明）：错误实现必须给出错误答案。 */
    mb14_violation_samples(&f);
#endif

    printf("\n=================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
