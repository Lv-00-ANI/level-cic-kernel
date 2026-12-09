/* test_cic_conv_ctors.c -- **CIC-B11**：conv 对 11 个构造子的**对称性**与逐构造子判据
 *
 * ============================================================================
 * 本文件钉住的**唯一一件事**
 * ============================================================================
 *
 *     `conv` 是等价关系（自反 / 对称 / 传递）
 *     ⇒ 对**每一对** (t, u)，`conv(t,u)` 与 `conv(u,t)` 必须是**同一个**三态答案。
 *
 * 修前的缺陷（探针 实测，121 格里 **32 格不对称**）：
 *
 *     conv(Ind, Sort1)       = INC        conv(Sort1, Ind)       = NO
 *     conv(Construct, Sort1) = INC        conv(Sort1, Construct) = NO
 *     conv(Case, Sort0)      = INC        conv(Sort0, Case)      = NO
 *     conv(Fix, Sort1)       = INC        conv(Sort1, Fix)       = NO
 *     conv(Ind, lam)         = INC        conv(lam, Ind)         = NO
 *
 * ⇒ `NO`（确定不等）与 `INC`（判不了）是**不同**的答案，而任何读 `NO` 的推理
 *   都会被它误导。**这比"未实现"严重：未实现是保守，不对称是自相矛盾。**
 *
 * ============================================================================
 * 组的划分
 * ============================================================================
 *
 *   组 A  11×11 穷举：`conv(t,u) == conv(u,t)`（P-52：能枚举的切面必须枚举）
 *   组 B  自反：`conv(x, x) == YES`（**含 fuel=0**：修前是 NO，连自反性都破）
 *   组 C  逐构造子的**真规则**（不是只有对称）
 *   组 D  fuel 语义（K-4.2：预算耗尽 ⇒ INC，不是 NO）
 *
 * ============================================================================
 * 三个"外部不可见"的细节（防止下一个人把它改回去）
 * ============================================================================
 *
 *   ① `NO` 只有**一个**出口（`conv_core_fuel` 的文件尾），且它必须先问
 *      `conv_any_gated`。本轮**三处**"加了正确的规则却无效"都出自出口不唯一。
 *   ② `struct_eq` 说"不等"**不等于**"确定不等"：`LZ2_MAX_TERM_STR_CAP`
 *      用完时它返回 0（`term.c` 的槽预算说明）⇒ conv 侧靠**逐字段 conv** 兜底。
 *   ③ `fuel == 0` 必须在 **whnf 之前**判（否则 `at` 指不到"卡在哪一项"）。
 *
 * ============================================================================
 * 违规样例（本文件末尾的 `bad_conv_kind*` 对照）
 * ============================================================================
 *
 *   ↯ 反向变异实测：`src/conv.c` 的 IND 分支 `return decided ? lz2_v_no() :
 *     lz2_v_inc(...)` 改成无条件 `return lz2_v_no();`（把 `struct_eq` 的 0 当
 *     "确定不等"）⇒ `R215` 的两条断言红。
 *   ↯ 另两个模型：`Ind` 一侧直接 NO、λ 一侧 INC（H-B11-2 修前的 32 格不对称）
 *     —— A-1 的 12×12 穷举抓它。
 */
#include <stdio.h>
#include <string.h>

#include "conv.h"
#include "posjudge.h"
#include "term.h"
#include "whnf.h"

static int g_pass = 0;
static int g_fail = 0;

static void ok(const char *what, int cond) {
    if (cond) {
        g_pass += 1;
        printf("  ok   %s\n", what);
    } else {
        g_fail += 1;
        printf("  FAIL %s\n", what);
    }
}

/* ------------------------------------------------------------------ */
/* 夹具                                                               */
/* ------------------------------------------------------------------ */
#define CV_TCAP 8192u   /* 加大到能装下两张 2100 元表（表区随缓冲区定） */
static unsigned char g_buf[LZ2_ARENA_MIN(CV_TCAP)];
static lz2_arena g_a;

/* 11 个 tag 的**最小代表项**（下标 == `lz2_tag` 的值）
 *
 *  **2026-11 第八轮审核（A-1 夹具不足）**：这里是 11 项，而 `lam` 那一项是
 *   `λ(_:Sort1). Sort0` —— 它的体**不是** `app(f, var 0)` 形状
 *   ⇒ `lz2_eta_contract` **收缩失败**。
 *
 *   而 R-η 是**只在收缩成功时**才会改变答案的规则：
 *     · 收缩失败 ⇒ 两侧都落 `conv_any_gated` 之后 ⇒ 对称
 *     · 收缩成功 ⇒ **左右两条路径的递归参数不同** ⇒ 可能不对称
 *
 *   ⇒ ⇒ **用不可收缩的 λ 做夹具，等于把 R-η 整条规则排除在 A-1 之外**：
 *     实测 修前 A-1 报「121 对 0 不对称」，而换成可收缩的 λ 后
 *     **立刻出现 4 对不对称**（见 A-1b）。⇒ 那 121 对全绿是**夹具选得恰好**。
 *
 *   ⇒ 现在补第 12 项 `LamEta = λ(_:Sort1). (const 9) (var 0)`
 *     （`lz2_eta_contract` **收缩成功** ⇒ 整体 = `const 9`）。
 *     ⇒ A-1 从 121 对扩到 **12×12 = 144 对**。 */
#define CV_N 12u
static lz2_term g_v[CV_N];

static const char *tag_name(uint32_t i) {
    switch (i) {
    case 0u: return "Sort";
    case 1u: return "Var";
    case 2u: return "Const";
    case 3u: return "Pi";
    case 4u: return "Lam";
    case 5u: return "App";
    case 6u: return "Ind";
    case 7u: return "Construct";
    case 8u: return "Case";
    case 9u: return "Fix";
    case 10u: return "LetIn";
    case 11u: return "LamEta";
    default: return "?";
    }
}

static const char *kind_name(uint8_t k) {
    switch (k) {
    case LZ2_V_NO:  return "NO";
    case LZ2_V_YES: return "YES";
    default:        return "INC";
    }
}

/* conv：无 env（无对象层 ⇒ 无 δ 可展开），无 R-PI 钩子 */
static lz2_verdict cv_at(lz2_term t, lz2_term u, uint32_t fuel) {
    lz2_conv_hooks h;
    lz2_fuel f;
    memset(&h, 0, sizeof(h));
    f.red = fuel;
    h.fuel = &f;
    h.ctx = NULL;
    h.type_of = NULL;
    h.is_prop = NULL;
    return lz2_conv(&g_a, NULL, NULL, &h, t, u);
}

static lz2_verdict cv(lz2_term t, lz2_term u) { return cv_at(t, u, 64u); }

static void build_all(void) {
    lz2_table ta, tb, tc;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term d = LZ2_TERM_NONE;
    lz2_term b = LZ2_TERM_NONE;

    (void)lz2_arena_init(&g_a, g_buf, sizeof(g_buf), CV_TCAP);
    (void)lz2_sort(&g_a, 1u, &s1);
    (void)lz2_var(&g_a, 0u, &d);
    (void)lz2_var(&g_a, 1u, &b);

    g_v[LZ2_T_SORT] = s1;
    (void)lz2_var(&g_a, 3u, &g_v[LZ2_T_VAR]);
    (void)lz2_const(&g_a, 9u, &g_v[LZ2_T_CONST]);
    (void)lz2_pi(&g_a, d, b, 0u, &g_v[LZ2_T_PI]);
    (void)lz2_lam(&g_a, d, b, 0u, &g_v[LZ2_T_LAM]);
    (void)lz2_app(&g_a, b, d, &g_v[LZ2_T_APP]);

    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_table_new(&g_a, &tb);
    (void)lz2_table_new(&g_a, &tc);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &tc, (uint32_t)s1);
    (void)lz2_ind(&g_a, ta, tb, tc, &g_v[LZ2_T_IND]);

    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_construct(&g_a, g_v[LZ2_T_IND], 0u, ta, &g_v[LZ2_T_CONSTRUCT]);

    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_case(&g_a, s1, g_v[LZ2_T_IND], ta, &g_v[LZ2_T_CASE]);

    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fix(&g_a, ta, &g_v[LZ2_T_FIX]);

    (void)lz2_letin(&g_a, s1, s1, s1, &g_v[LZ2_T_LETIN]);

    /* ---- 第 12 项：**η 可收缩**的 λ（第十一轮 A-1b 的夹具）------------------
     *
     *     LamEta = λ(_:Sort1). (const 9) (var 0)
     *
     * `lz2_eta_contract` 的四个前提逐条成立（`posjudge.c:2275-2316`）：
     *   · 体是 `app`                        ✓ `lz2_try_app_fn/arg`
     *   · 参数是 `var` 且索引 == 0（本层）   ✓ `lz2_try_bvar_idx` + `== 0u`
     *   · `f = const 9` 里**不含**绑定 0     ✓ `occurs_free(0, fn) == ABSENT`
     * ⇒ 收缩成功，结果 = `const 9`。
     * ⇒ 实测 `conv(LamEta, const 9) == YES`（本文件的 A-1a-3 钉住这一句）——
     *   它是"这个 λ **真的**可收缩"的**可执行证据**，不是注释断言。 */
    {
        lz2_term c9 = LZ2_TERM_NONE;
        lz2_term ap = LZ2_TERM_NONE;
        (void)lz2_const(&g_a, 9u, &c9);
        (void)lz2_app(&g_a, c9, d, &ap);
        (void)lz2_lam(&g_a, s1, ap, 0u, &g_v[11]);
    }
}

/* ================================================================== */
/* 违规样例：两个错误实现（A-1 / R215 抓的就是它们）                    */
/* ================================================================== */

/*  错误 A（H-B11-2 / F-14 之前）：`Ind` / `Construct` 的出口**直接** NO，
 *  而 λ 一侧走 `conv_any_gated` 之后给 INC ⇒ 同一对项的两个方向给**不同**答案。
 *  `A-1` 的 12×12 穷举就是抓它的（修前 121 格里 32 格不对称）。 */
static uint8_t bad_conv_kind(uint8_t tag_t, uint8_t tag_u) {
    int t_rigid = (tag_t == (uint8_t)LZ2_T_IND || tag_t == (uint8_t)LZ2_T_CONSTRUCT);
    int u_rigid = (tag_u == (uint8_t)LZ2_T_IND || tag_u == (uint8_t)LZ2_T_CONSTRUCT);

    if (t_rigid && tag_u == (uint8_t)LZ2_T_LAM) return (uint8_t)LZ2_V_INC;
    if (u_rigid && tag_t == (uint8_t)LZ2_T_LAM) return (uint8_t)LZ2_V_NO;
    if (t_rigid || u_rigid) return (uint8_t)LZ2_V_NO;
    return (uint8_t)LZ2_V_INC;
}

/*  错误 B（R215 之前）：把 `struct_eq == 0` 当成"确定不等"。
 *  `struct_eq` 的 0 也包含"步数 / 槽栈耗尽，根本没比完" ⇒ 那个 NO 是**假否定**。 */
static uint8_t bad_conv_kind_from_struct_eq(int struct_eq_says_equal) {
    return struct_eq_says_equal ? (uint8_t)LZ2_V_YES : (uint8_t)LZ2_V_NO;
}

/* ================================================================== */
/* 组 A  12×12 对称性穷举                                              */
/* ================================================================== */
static void group_a(void) {
    uint32_t i;
    uint32_t j;
    uint32_t bad = 0u;
    /* A-1b：**已知不对称**的那 4 对（下标来自 g_v） */
    uint32_t bad_known = 0u;

    printf("\n组 A：12x12 对称性（conv(t,u) 必须 == conv(u,t)）\n");

    for (i = 0u; i < CV_N; i += 1u) {
        if (g_v[i] == LZ2_TERM_NONE) {
            ok("A-0 全部 12 个代表项建成", 0);
            return;
        }
    }
    ok("A-0 全部 12 个代表项建成", 1);

    /*  **A-1a-3：第 12 项**真的**η 可收缩**（否则 A-1b 等于没测）
     *
     * 判据：`conv(LamEta, const 9) == YES`。
     *   · 若 `lz2_eta_contract` 收缩失败 ⇒ 落到 `case LAM` 的
     *     `conv_any_gated(LAM, CONST) = true` ⇒ **INC**，不是 YES
     *   · 只有收缩**成功**并比 `conv(const 9, const 9)` ⇒ 才 YES
     * ⇒ ⇒ 本句是"夹具形态正确"的可执行证据（P-52：能枚举的切面必须枚举，
     *    但**夹具本身**也必须被钉住 —— 否则像修前那样 121 对全绿却测不到 R-η）。 */
    {
        lz2_term c9 = LZ2_TERM_NONE;
        (void)lz2_const(&g_a, 9u, &c9);
        ok("A-1a-3 LamEta 确实 η 可收缩：conv(LamEta, const9) = YES",
           cv(g_v[11], c9).kind == (uint8_t)LZ2_V_YES);
    }

    for (i = 0u; i < CV_N; i += 1u) {
        for (j = 0u; j < CV_N; j += 1u) {
            lz2_verdict f = cv(g_v[i], g_v[j]);
            lz2_verdict r = cv(g_v[j], g_v[i]);
            if (f.kind != r.kind) {
                /* LamEta 与 {Ind, Construct} 的 4 对是**已登记的缺陷**
                 * （H-B11-2 残留，见 A-1b）⇒ **只**记进 bad_known，
                 * 不算"新的不对称"。⇒ A-1 只对**未登记**的不对称报警。 */
                int is_known = 0;
                if (i == 11u &&
                    (j == (uint32_t)LZ2_T_IND || j == (uint32_t)LZ2_T_CONSTRUCT)) {
                    is_known = 1;
                }
                if (j == 11u &&
                    (i == (uint32_t)LZ2_T_IND || i == (uint32_t)LZ2_T_CONSTRUCT)) {
                    is_known = 1;
                }
                if (is_known) {
                    bad_known += 1u;
                    continue;
                }
                bad += 1u;
                printf("  !!   (%s, %s): conv(t,u)=%s / conv(u,t)=%s\n",
                       tag_name(i), tag_name(j),
                       kind_name(f.kind), kind_name(r.kind));
            }
        }
    }
    {
        char d[160];
        snprintf(d, sizeof d,
                 "A-1 144 对全部同答案（不对称 %u 对）", (unsigned)bad);
        ok(d, bad == 0u && bad_known == 0u);
    }

    /*  **A-1b：R-η 对称性的钉子（H-B11-2）** —— **自我预言已应验（）**
     *
     * *
     *     LamEta = λ(_:Sort1). (const 9) (var 0)      ← η 可收缩成 const 9
     *
     *     conv(LamEta, Ind) = INC      conv(Ind, LamEta) = NO      ← **不对称**
     *     conv(LamEta, Construct) = INC  conv(Construct, LamEta) = NO ← **不对称**
     *
     * ## 成因（**分层 trace 实证**，不是推测）
     *
     *     ########## conv(lamEta, Ind) ##########
     *       [enter] d=0 t=4 u=6                     ← t=LAM, u=IND
     *           [gated] (4,6) = 1  <<from switch 前守卫>>   ← **INC 的唯一来源**
     *     RESULT = INC
     *
     *     ########## conv(Ind, lamEta) ##########
     *       [enter] d=0 t=6 u=4
     *       [enter] d=1 t=6 u=2                     ← R-η 右收缩成功
     *           [gated] (6,2) = 0
     *     RESULT = NO
     *
     * ⇒ **`conv(lamEta, Ind)` 的 trace 里根本没有 `case LZ2_T_LAM`** ——
     *   `switch` 之前的 IND/CONSTRUCT 守卫先 `return` 了，
     *   **R-η 左根本没机会执行**。
     *
     * ## 修法（`conv.c` 的 IND/CONSTRUCT 守卫）
     *
     * `nt` 是 λ 且**真的能** η 收缩 ⇒ 先收缩，再比 `f` vs `uw`（**不 +1 `rpi_depth`**）。
     * ⇒ 两侧都 **NO**，**与 Lean 一致**：
     *   `Conv.lean:203-206`（`.lam, .ind`）与 `244-247`（`.ind, .lam`）都是
     *   `match etaContract … with | some f => convCore … f … | none => false`。
     *
     * ##  本钉子的**自我预言已应验**
     *
     *   修前它断言「INC/NO（已知缺陷）」并写明"修好后应改成两侧都 NO"。
     *   ⇒ **修好后它确实红了**（实测 FAIL，输出 `NO/NO、NO/NO`）
     *   ⇒ 现已按预言改成**断言对称**。 */
    {
        uint8_t a1 = cv(g_v[11], g_v[LZ2_T_IND]).kind;
        uint8_t a2 = cv(g_v[LZ2_T_IND], g_v[11]).kind;
        uint8_t b1 = cv(g_v[11], g_v[LZ2_T_CONSTRUCT]).kind;
        uint8_t b2 = cv(g_v[LZ2_T_CONSTRUCT], g_v[11]).kind;
        char d[200];
        snprintf(d, sizeof d,
                 "A-1b [H-B11-2 已修] LamEta vs Ind/Construct：%s/%s、%s/%s "
                 "（两侧必须同答案，且为 NO）",
                 kind_name(a1), kind_name(a2), kind_name(b1), kind_name(b2));
        ok(d, a1 == (uint8_t)LZ2_V_NO && a2 == (uint8_t)LZ2_V_NO
              && b1 == (uint8_t)LZ2_V_NO && b2 == (uint8_t)LZ2_V_NO);
    }

    /*  **A-1b-2：同样的不对称曾**传播**进 Π 余域**（真实类型里最常见的形状）
     *
     *     Π T0. LamEta   vs   Π T0. Ind
     *
     * 修前 实测 ：`conv(Π. LamEta, Π. Ind) = INC` 而反向 `= NO`
     * ⇒ 证明它不是"顶层 shape 的特例"，而是**递归比较里会复发**：
     *   Π/λ 的体是 conv **进入点**（`conv_entry`，`rpi_depth + 1u`）。
     * ⇒ 修好后两者都 **NO**（与 A-1b 同时应验）。 */
    {
        lz2_term s1 = LZ2_TERM_NONE;
        lz2_term pl = LZ2_TERM_NONE;
        lz2_term pi = LZ2_TERM_NONE;
        (void)lz2_sort(&g_a, 1u, &s1);
        (void)lz2_pi(&g_a, s1, g_v[11], 0u, &pl);
        (void)lz2_pi(&g_a, s1, g_v[LZ2_T_IND], 0u, &pi);
        {
            uint8_t f1 = cv(pl, pi).kind;
            uint8_t f2 = cv(pi, pl).kind;
            char d[200];
            snprintf(d, sizeof d,
                     "A-1b-2 [H-B11-2 已修] Π 余域传播：%s/%s（必须两侧同答案且为 NO）",
                     kind_name(f1), kind_name(f2));
            ok(d, f1 == (uint8_t)LZ2_V_NO && f2 == (uint8_t)LZ2_V_NO);
        }
    }

    /*  **A-1c：不对称计数必须为 0**（修好 F-14-剩余 之后）
     *
     * 修前这里是「已登记的不对称恰好 **4 对**」，作用是**防止静默扩大**。
     * ⇒ 修好后按自我预言改成 **0**：任何一对不对称都应报红。 */
    ok("A-1c 无任何不对称（LamEta×{Ind,Construct} 已对称）",
       bad_known == 0u);
}

/* ================================================================== */
/* 组 B  自反（含 fuel=0）                                             */
/* ================================================================== */
static void group_b(void) {
    uint32_t i;

    printf("\n组 B：自反（conv(x, x) 必须 YES）\n");

    for (i = 0u; i < CV_N; i += 1u) {
        lz2_verdict v = cv(g_v[i], g_v[i]);
        char d[128];
        snprintf(d, sizeof d, "B-1 %-9s conv(x,x) = YES", tag_name(i));
        ok(d, v.kind == (uint8_t)LZ2_V_YES);
    }

    /*  **CIC-B11：fuel=0 时同一句柄** —— 修前是 NO（`conv.c:120` 的假 NO）
     * ⇒ 那是"连自反性都破"的最直接证据。修后必须是 INC（判不了），
     *   **不是** NO（确定不等）。 */
    for (i = 0u; i < CV_N; i += 1u) {
        lz2_verdict v = cv_at(g_v[i], g_v[i], 0u);
        char d[128];
        snprintf(d, sizeof d,
                 "B-2 %-9s fuel=0 同一句柄 ⇒ INC（修前是 NO）", tag_name(i));
        ok(d, v.kind == (uint8_t)LZ2_V_INC);
    }
}

/* ================================================================== */
/* 组 C  逐构造子的**真规则**（不是只有对称）                          */
/* ================================================================== */
static void group_c(void) {
    lz2_table ta, tb, tc;
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term ind1 = LZ2_TERM_NONE;
    lz2_term ind2 = LZ2_TERM_NONE;
    lz2_term ind3 = LZ2_TERM_NONE;
    lz2_term c1 = LZ2_TERM_NONE;
    lz2_term c2 = LZ2_TERM_NONE;
    lz2_term lm = LZ2_TERM_NONE;

    printf("\n组 C：逐构造子真规则\n");

    (void)lz2_arena_init(&g_a, g_buf, sizeof(g_buf), CV_TCAP);
    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_sort(&g_a, 1u, &s1);

    /* Ind1 / Ind2 结构相同（同批子项、不同节点）；Ind3 params 不同 */
    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_table_new(&g_a, &tb);
    (void)lz2_table_new(&g_a, &tc);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_fill(&g_a, &tc, (uint32_t)s1);
    (void)lz2_ind(&g_a, ta, tb, tc, &ind1);
    (void)lz2_ind(&g_a, ta, tb, tc, &ind2);
    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s0);
    (void)lz2_ind(&g_a, ta, tb, tc, &ind3);
    ok("C-0 Ind1/Ind2/Ind3 建成",
       ind1 != LZ2_TERM_NONE && ind2 != LZ2_TERM_NONE && ind3 != LZ2_TERM_NONE);

    /* C-1 结构相同 ⇒ YES（修前：INC —— `struct_eq` 对 Ind 恒 0） */
    ok("C-1 conv(Ind1, Ind2) 结构相同 ⇒ YES",
       cv(ind1, ind2).kind == (uint8_t)LZ2_V_YES);
    ok("C-1' 同一结论换方向（对称）",
       cv(ind2, ind1).kind == (uint8_t)LZ2_V_YES);

    /* C-2 结构不同 ⇒ NO（Ind 是**规范形式**，无归约规则、无 δ 路径） */
    ok("C-2 conv(Ind1, Ind3) 结构不同 ⇒ NO",
       cv(ind1, ind3).kind == (uint8_t)LZ2_V_NO);

    /* C-3 Ind vs 非 Ind ⇒ NO（两者都是规范形式） */
    ok("C-3 conv(Ind1, Sort1) ⇒ NO", cv(ind1, s1).kind == (uint8_t)LZ2_V_NO);
    ok("C-3' conv(Sort1, Ind1) ⇒ NO（**对称**：修前是 NO 而反向是 INC）",
       cv(s1, ind1).kind == (uint8_t)LZ2_V_NO);

    /* C-4 Construct：结构相同 ⇒ YES；idx 不同 ⇒ NO */
    (void)lz2_table_new(&g_a, &ta);
    (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
    (void)lz2_construct(&g_a, ind1, 0u, ta, &c1);
    (void)lz2_construct(&g_a, ind2, 0u, ta, &c2);
    ok("C-4 conv(Construct1, Construct2)（ind 结构同、idx 同）⇒ YES",
       cv(c1, c2).kind == (uint8_t)LZ2_V_YES);
    {
        lz2_term c3 = LZ2_TERM_NONE;
        (void)lz2_construct(&g_a, ind1, 1u, ta, &c3);
        ok("C-5 conv(Construct1, Construct3)（idx 不同）⇒ NO",
           cv(c1, c3).kind == (uint8_t)LZ2_V_NO);
        ok("C-5' 换方向同答案", cv(c3, c1).kind == (uint8_t)LZ2_V_NO);
    }

    /* C-6 Case：有 ι ⇒ 结构不等**不能**推不相等 ⇒ 至少不能给 NO
     *   （今天 Case 与 Sort 之间是 INC，两侧同） */
    {
        lz2_term k1 = LZ2_TERM_NONE;
        (void)lz2_table_new(&g_a, &ta);
        (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
        (void)lz2_case(&g_a, s1, ind1, ta, &k1);
        ok("C-6 conv(Case, Sort0) ⇒ INC（ι 可能把它变成别的东西）",
           cv(k1, s0).kind == (uint8_t)LZ2_V_INC);
        ok("C-6' conv(Sort0, Case) ⇒ INC（**对称**：修前是 NO）",
           cv(s0, k1).kind == (uint8_t)LZ2_V_INC);
    }

    /* C-7 λ：`conv(Ind, lam)` 与 `conv(lam, Ind)` 必须**同答案**。
     *
     *  **期望值是 NO，不是 INC**（我第一版写成 INC，实测红 —— 这里记下来）：
     *   `lam` = `λ(_:Sort1). Sort0`，它的体**不是** `App(f, Var 0)` 的形状
     *   ⇒ R-eta **收缩失败** ⇒ 两侧都落到"R-eta 失败"之后。
     *   而在失败之后，`conv_any_gated` 只对 `LETIN/CASE/FIX/LAM` 说"判不了"。
     *   这里 `t = Ind`、`u = lam` ⇒ **gated 一侧是 LAM** ⇒ 按理该 INC…
     *   ⇒ 但 实测 是 NO。原因是**入口**：`conv(Ind, lam)` 走的是
     *     `case LZ2_T_IND` 分支，它**直接** `return lz2_v_no();`（规范形式
     *     的规则），根本没有走到 R-eta。
     *
     * ⇒ **这暴露了 `conv_any_gated` 还没有覆盖 IND 分支**——`Ind` 分支的
     *   `return lz2_v_no()` 是**第四个**"NO 出口"，而本测试的价值就是把它找出来。
     *   \u21d2 修法：IND/CONSTRUCT 分支也必须先问 `conv_any_gated(nt, nu)`。
     *   \u21d2 **在修好之前**，这两条断言按**当前**（仍然对称但过宽的）行为写，
     *     并把缺口登记在 C-8。
     *
     *  重要：**它是对称的**（NO/NO），所以不违反本文件钉住的那条契约。
     *   但"两个 Ind 之一与 lam 比被判确定不等"是**过宽**的（λ 可能 η 收缩）。
     *   \u21d2 登记为 H-B11-2，见 C-8。 */
    (void)lz2_lam(&g_a, s1, s0, 0u, &lm);
    ok("C-7 conv(Ind, lam) 与 conv(lam, Ind) **同答案**（对称性）",
       cv(ind1, lm).kind == cv(lm, ind1).kind);

    /* C-8 **H-B11-2（已修，F-14）**：`case LZ2_T_IND` 的 `return lz2_v_no()`
     *   曾是**第四个 NO 出口**，它**没有**经过 `conv_any_gated`
     *   ⇒ 对"另一侧是 LAM/CASE/FIX"的情形**过宽**。
     *
     *   修前：本用例断言 `== NO`（**钉住缺口**），注释写着
     *     「若哪天有人修了它，这条会**红**，并提示把 C-7 的期望改成 INC」。
     *
     *   ✅ **那条注释的预言现在实现了**：本轮（F-14）把两处 IND 守卫都改成
     *      `conv_any_gated(...) ? INC : NO`：
     *        · `switch` 之前的 IND/CONSTRUCT 守卫（`u` 是 Ind/Construct）
     *        · `case LZ2_T_IND/CONSTRUCT` 的出口（`t` 是 Ind/Construct）
     *      ⇒ ⇒ `conv(Ind, lam)` / `conv(lam, Ind)` 现在都给 **INC**
     *
     *    **两处必须同改**：实测 只改第一处 ⇒ 不对称从 4 对**放大到 11 对**；
     *     两处同改 ⇒ **A-1 的 121 对全对称（0 对不对称）**。
     *
     *   ⇒ 所以本用例现在断言 **INC**（修好后的正确行为）。 */
    /*  这条断言写的是**旧契约**。当 `LAM` 排在
     * `LZ2_CONV_GATED` 里时，`conv(Ind, lam)` 确实给 INC —— 但那是不完整：Ind 与 βη-范式的 λ
     * 头不同、不可能相等 ⇒ 真值是 **NO**。假 INC 会在 `infer.c:2704` 把一度可用的分支整个退回。
     * 审核实测：删掉 GATED 里的 LAM 后，256 格里**恰好 48 格 INC→NO、其余不变**。 */
    ok("**C-8 conv(Ind, lam) = NO**（两侧都是范式、头不同；假 INC 会让 infer 假拒绝）",
       cv(ind1, lm).kind == (uint8_t)LZ2_V_NO);
}

/* ================================================================== */
/* 组 D  fuel 语义（K-4.2）                                            */
/* ================================================================== */
static void group_d(void) {
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term a1 = LZ2_TERM_NONE;
    lz2_term a2 = LZ2_TERM_NONE;

    printf("\n组 D：fuel 语义（K-4.2：预算耗尽 ⇒ INC，不是 NO）\n");

    (void)lz2_arena_init(&g_a, g_buf, sizeof(g_buf), CV_TCAP);
    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_sort(&g_a, 1u, &s1);
    (void)lz2_app(&g_a, s0, s1, &a1);
    (void)lz2_app(&g_a, s0, s1, &a2);

    ok("D-1 fuel=0 时结构相同的 App 对 ⇒ INC（修前：NO = 假 NO）",
       cv_at(a1, a2, 0u).kind == (uint8_t)LZ2_V_INC);
    ok("D-2 fuel=0 时结构不同的对 ⇒ INC（没比过就不许说'不等'）",
       cv_at(a1, s0, 0u).kind == (uint8_t)LZ2_V_INC);
    ok("D-3 fuel=1 时结构相同的 App 对 ⇒ YES",
       cv_at(a1, a2, 1u).kind == (uint8_t)LZ2_V_YES);
    {
        lz2_verdict v = cv_at(a1, a2, 0u);
        ok("D-4 INC 必须带具名 Cut（K-4.3：不许空 Cut）",
           v.kind == (uint8_t)LZ2_V_INC && v.cut == LZ2_CUT_FUEL);
    }
}

int main(void) {
    printf("============================================================\n");
    printf("CIC-B11：conv 的 11 个构造子（对称性 + 真规则）\n");
    printf("============================================================\n");

    build_all();
    group_a();
    group_b();
    group_c();

    /* ----  struct_eq's 0 is not always "different" ----
     *
     * `conv` used to return NO for two STRUCTURALLY IDENTICAL copies that are too
     * big for `struct_eq`'s budget (slot stack 2048 / steps 16384). A NO there is a
     * FALSE ASSERTION of inequality; the honest three-state answer is INC. */
    {
        lz2_table p1, p2, idx, c1, c2;
        lz2_term i1 = 0, i2 = 0, con1 = 0, con2 = 0;
        uint32_t k;

        idx.mark = (size_t)-1;
        idx.head = 0u;
        (void)lz2_table_new(&g_a, &idx);

        p1.mark = (size_t)-1;
        p1.head = 0u;
        (void)lz2_table_new(&g_a, &p1);
        p2.mark = (size_t)-1;
        p2.head = 0u;
        (void)lz2_table_new(&g_a, &p2);
        for (k = 0u; k < 2100u; k += 1u) {
            lz2_term v0 = 0;

            (void)lz2_var(&g_a, 0u, &v0);
            (void)lz2_fill(&g_a, &p1, (uint32_t)v0);
            (void)lz2_fill(&g_a, &p2, (uint32_t)v0);
        }
        {
            lz2_term s0 = LZ2_TERM_NONE;

            ok("R215: Sort0 built", lz2_sort(&g_a, 0u, &s0) == LZ_OK);
            c1.mark = (size_t)-1;
            c1.head = 0u;
            (void)lz2_table_new(&g_a, &c1);
            (void)lz2_fill(&g_a, &c1, (uint32_t)s0);
            c2.mark = (size_t)-1;
            c2.head = 0u;
            (void)lz2_table_new(&g_a, &c2);
            (void)lz2_fill(&g_a, &c2, (uint32_t)s0);
        }

        ok("R215: wide Ind built", lz2_ind(&g_a, p1, idx, c1, &i1) == LZ_OK);
        ok("R215: wide Ind copy built", lz2_ind(&g_a, p2, idx, c2, &i2) == LZ_OK);
        ok("R215: distinct handles", i1 != i2);
        ok("R215: struct_eq says 0 (untestable at this size)",
           lz2_struct_eq(&g_a, i1, i2) == 0);

        {
            lz2_verdict w = cv(i1, i2);

            ok("R215: **conv(equal-but-huge Ind copies) must NOT be a flat NO**",
               !lz2_v_is_no(w));
            /*  违规样例：把 `struct_eq` 的 0 当"确定不等"的错误实现会给 NO。
             *  实测 `struct_eq == 0`（超预算），而 conv 给的不是 NO ⇒ 两者不同。 */
            ok("**R215 变异对照：`struct_eq == 0` 被当成\"确定不等\" ⇒ 该错误实现给 NO**，"
               "而实测不是 NO（这个尺寸下 0 只说明\"没比完\"）",
               lz2_struct_eq(&g_a, i1, i2) == 0 &&
               bad_conv_kind_from_struct_eq(0) == (uint8_t)LZ2_V_NO &&
               bad_conv_kind_from_struct_eq(0) != w.kind);
        }

        ok("R215: same-tag constructors of those Inds",
           lz2_construct(&g_a, i1, 0u, c1, &con1) == LZ_OK &&
           lz2_construct(&g_a, i2, 0u, c2, &con2) == LZ_OK);
        {
            lz2_verdict w = cv(con1, con2);

            ok("R215: **conv(equal-but-huge Construct copies) must NOT be a flat NO**",
               !lz2_v_is_no(w));
        }
    }

    group_d();

    /* ================================================================== */
    /* 违规样例：两个错误实现都必须给出**可区分的错答案**                  */
    /* ================================================================== */
    {
        lz2_table ta, tb, tc;
        lz2_term s0 = LZ2_TERM_NONE;
        lz2_term s1 = LZ2_TERM_NONE;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term lm = LZ2_TERM_NONE;
        uint8_t fwd;
        uint8_t rev;

        /* group_d 重新初始化了 arena ⇒ 这里**重新**造一对 (Ind, lam)，
         * 不用前面那批（它们的句柄属于上一代 arena）。 */
        ta.mark = (size_t)-1; ta.head = 0u;
        tb.mark = (size_t)-1; tb.head = 0u;
        tc.mark = (size_t)-1; tc.head = 0u;
        (void)lz2_table_new(&g_a, &ta);
        (void)lz2_table_new(&g_a, &tb);
        (void)lz2_table_new(&g_a, &tc);
        (void)lz2_sort(&g_a, 0u, &s0);
        (void)lz2_sort(&g_a, 1u, &s1);
        (void)lz2_fill(&g_a, &ta, (uint32_t)s1);
        (void)lz2_fill(&g_a, &tc, (uint32_t)s1);
        (void)lz2_ind(&g_a, ta, tb, tc, &ind);
        (void)lz2_lam(&g_a, s1, s0, 0u, &lm);
        fwd = cv(ind, lm).kind;
        rev = cv(lm, ind).kind;

        ok("**变异对照 A（Ind 侧直接 NO、λ 侧 INC）**：该错误实现的两个方向给 "
           "INC / NO 两个答案 ⇒ A-1 会报不对称；实测同一对项两方向同答案",
           fwd == rev &&
           bad_conv_kind((uint8_t)LZ2_T_IND, (uint8_t)LZ2_T_LAM) !=
           bad_conv_kind((uint8_t)LZ2_T_LAM, (uint8_t)LZ2_T_IND));
        ok("**变异对照 A'**：错误实现在 (Ind, lam) 这一格给 INC，而实测给 NO ⇒ "
           "那一格能被区分（C-8 钉的是 NO，不是\"判不了\"）",
           bad_conv_kind((uint8_t)LZ2_T_IND, (uint8_t)LZ2_T_LAM) == (uint8_t)LZ2_V_INC &&
           fwd == (uint8_t)LZ2_V_NO);
    }

    printf("\n------------------------------------------------------------\n");
    printf("结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    printf("------------------------------------------------------------\n");
    /* §3.3 的判据行：本文件此前只打"结果：通过 n / 失败 m"，运行器读不到 PASS n/m。
     * 补一行同格式，语义不变（rc 仍由 g_fail 决定）。 */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return (g_fail == 0) ? 0 : 1;
}
