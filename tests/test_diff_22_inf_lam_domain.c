/* test_diff_22_inf_lam_domain.c --  第 22 处差异的钉子（随机语料差分发现）
 *
 * ============================================================================
 * 本文件钉的是什么
 * ============================================================================
 *
 * `infer(λ(x : A). b)` 里，C 会**先推 λ 的域 A**；Lean 规范**不推**。
 *
 *     C        `infer.c:1041-1042`（`inf_lam`）
 *                  v = inf(c, dom, &dom_ty);
 *                  if (!lz2_v_is_yes(v)) return v;      ← 域推不出来 ⇒ 整个 λ 失败
 *
 *     Lean 规范 `Infer.lean:168-174`
 *                  | .lam x A b =>
 *                    match inferCore env isProp m (Ctx.extend ctx x A) b with
 *                    | some B => some (.pi x A B)       ← **只推体**，A 原样放进 Π
 *
 *     Lean 语料用的 `InferExt.lean:4006-4012` 与规范**逐字一致**：
 *                  match inferWithFull conv env isProp m (th.pushEx A x) b with
 *                  | some B => some (.pi x A B)
 *
 * ⇒ **C 比 Lean 规范多推了一步域。**
 *
 * ============================================================================
 * 为什么这是"更严"而不是"更宽"
 * ============================================================================
 *
 * 空 Θ 下 `infer(Var i)` 恒 `LZ_E_BAD_DEBRUIJN` ⇒ 只要域的**任何位置**出现
 * 自由 `Var`，C 就拒绝整个 λ，而 Lean 照样给 YES。
 * ⇒ 方向是**拒绝合法项**（保守），**不会接受非法项**。
 * ⇒ 所以它**不违反**「假 hook 只能让 conv 更窄」那条不变量 —— 那条约束的是
 *    **conv hook**，而这里是 **infer 的 λ 分支**（见 `AXIOMS.md` 第 22 处的
 *    「与第 18 处的区别」一节）。
 *
 * ============================================================================
 * 语料里的 6 个实例（`tests/rand/snapshot/diff_classes.tsv` 的 C 类）
 * ============================================================================
 *
 *     rt-42-0029  λ(x : LetIn(Var 1, Sort 1, Sort 2)). Sort 1   C=INC  Lean=YES
 *     rt-42-0060  λ(x : Var 0).                       …          C=INC  Lean=YES
 *     rt-42-0081  λ(x : Var 2).                       …          C=INC  Lean=YES
 *     rt-42-0114  λ(x : Pi(Var 1, Sort 1, 15)).       …          C=INC  Lean=YES
 *     rt-42-0151  λ(x : Pi(Var 0, Var 0, 13)).        …          C=INC  Lean=YES
 *     rt-42-0156  λ(x : App(Var 2, Sort 1)).          …          C=INC  Lean=YES
 *
 * 本文件取最简的一类（域是**光秃的** `Var 0`）作为判据。
 *
 * ============================================================================
 *  自我预言（学 `test_cic_conv_ctors.c` 的 A-1b 模式）—— **已应验（）**
 * ============================================================================
 *
 * 本文件原先断言 C 侧**当时**的行为（INC + `BAD_DEBRUIJN`）—— 那是**已知缺陷**，
 * 不是"正确行为"。它写成"如实钉住"而不是"断言 YES"，理由：
 *
 *   · 若断言 YES ⇒ 当时红（缺陷在）⇒ 测不出来
 *   · 若断言 INC ⇒ 当时绿（钉住缺陷）⇒ **缺陷修好时本文件自己变红**
 *
 * ⇒ **它确实红了。** 修 `infer.c` 的 `inf_lam`（删掉域推断）之后，
 *   `infer(λ(x : Var 0). Sort 1)` 变成 **YES** ⇒ 本文件按预言把
 *   `EXPECT_DOMAIN_INFER_FAILS` 从 **1 改成 0**，断言切到"应给 YES"。
 *
 * 实物证据（`tests/rand/snapshot/`）：那 6 条从 `INC/BAD_DEBRUIJN` 变 `YES`，
 * 差分 C 类（Lean 更宽）**6 条 → 0 条**。
 *
 * ============================================================================
 *  违规样例（变异对照）—— 见 `main` 末尾那一段
 * ============================================================================
 *
 *  本文件原来只证明"缺陷修好后它变绿"（自我预言）。现在它**还**证明"把缺陷装回去
 *  它会变红"：`bad_lam_domain_infer()` 就是修前 `inf_lam` 的那一步
 *  （`v = inf(c, dom, &dom_ty); if (!lz2_v_is_yes(v)) return v;`）的可执行版本，
 *  断言它对同一个域项给出 **INC / BAD_DEBRUIJN**，而判据要求 λ = **YES**。
 *
 *  ↯ 反向变异实测：`src/infer.c` 的 `inf_lam` 里把域推断加回去 ⇒ 本判据非 0 退出。
 */

#include <stdio.h>
#include <string.h>
#include <stddef.h>
#include <stdint.h>

#include "term.h"
#include "infer.h"
/*  `lz2_theta_*` 的声明在 **`infer.h`**，没有 `theta.h`（实测 ：include 它报
 *    `fatal error: theta.h: No such file or directory`）。
 *    权威：`infer.h:107`（`lz2_theta_init`）/ `infer.h:198`（`lz2_theta_placement_new`）。 */

/*  自我预言开关：1 = 钉住"域推断失败"（缺陷未修）；0 = 缺陷已修。
 *
 * 修好 `inf_lam`（删掉 `inf(c, dom, &dom_ty)` 那两行）之后，
 * λ(x : Var 0). Sort 1 在空 Θ 下应当给 **YES**（类型 Π(Var 0, Sort 1)）。
 * ⇒ 那时本常量改成 0，下面的断言自动切到新口径。
 *
 * ##  **自我预言已应验（）**
 *
 *   实测 修前：`infer(λ(x : Var 0). Sort 1)` = **INC / BAD_DEBRUIJN**
 *             （本文件当时断言 INC，**绿**）
 *   修后（`infer.c` 的 `inf_lam` 删掉域推断）：**YES**
 *   ⇒ ⇒ **本常量已按预言从 1 改成 0**，断言切到"应给 YES"。
 *
 *   实物证据：`tests/rand/snapshot/snapshot_c.tsv` 里那 6 条
 *   （rt-42-0029/0060/0081/0114/0151/0156）从 `INC / BAD_DEBRUIJN`
 *   变成 `YES`，C 类（Lean 更宽）从 **6 条降到 0 条**。 */
#define EXPECT_DOMAIN_INFER_FAILS 0

static unsigned char g_buf[LZ2_ARENA_MIN(4096)];
static lz2_arena g_a;

/* 结果分类（供断言与诊断共用） */
typedef struct {
    int  is_yes;          /* 1 = YES */
    char kind[8];
    char cut[16];
    char err[24];
} lam_obs;

static lam_obs infer_lam_domain_var(void)
{
    static lz2_term th_t[16];
    static uint32_t th_n[16];
    _Alignas(sizeof(max_align_t)) unsigned char th_buf[LZ2_THETA_MAX_BYTES];
    lz2_theta *th;
    lz2_term v0 = LZ2_TERM_NONE;
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term lam = LZ2_TERM_NONE;
    lz2_term ty = LZ2_TERM_NONE;
    lz2_delta d;
    uint32_t dbuf[32];
    lz2_verdict v;
    lam_obs o;

    memset(&o, 0, sizeof o);
    (void)snprintf(o.kind, sizeof o.kind, "SETUP");
    (void)snprintf(o.cut, sizeof o.cut, "-");
    (void)snprintf(o.err, sizeof o.err, "-");

    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, 4096) != LZ_OK) return o;

    /* Θ = （深度 0）—— 与 `snapshot_c.tsv` 的文件头 `#theta empty(depth=0)` 同一口径。
     *  `lz2_infer` 把 `th == NULL` 当不变量破坏 ⇒ 必须构造一个**真的**空 Θ。 */
    th = lz2_theta_placement_new(th_buf);
    if (th == NULL) return o;
    if (lz2_theta_init(th, th_t, th_n, 16u) != LZ_OK) return o;
    if (lz2_theta_depth(th) != 0u) return o;

    /* 项 = λ(x : Var 0). Sort 1
     *   域 = Var 0  —— 空 Θ 下**推不出类型**（BAD_DEBRUIJN）
     *   体 = Sort 1 —— 闭项，不依赖 Θ
     * ⇒ C：先推域 ⇒ 失败 ⇒ INC
     * ⇒ Lean 规范：只推体 ⇒ YES，类型 Π(Var 0, Sort 1) */
    if (lz2_var(&g_a, 0u, &v0) != LZ_OK) return o;
    if (lz2_sort(&g_a, 0u, &s0) != LZ_OK) return o;
    if (lz2_sort(&g_a, 1u, &s1) != LZ_OK) return o;
    if (lz2_lam(&g_a, v0, s1, 7u, &lam) != LZ_OK) return o;

    lz2_delta_init(&d, dbuf, 32u);
    v = lz2_infer(&g_a, NULL, th, &d, lz2_fuel_default(), lam, &ty, NULL);
    lz2_delta_clear(&d);

    o.is_yes = lz2_v_is_yes(v) ? 1 : 0;
    (void)snprintf(o.kind, sizeof o.kind, "%s",
                   o.is_yes ? "YES"
                            : (lz2_v_is_no(v) ? "NO"
                                              : (lz2_v_is_inc(v) ? "INC" : "BAD")));
    if (lz2_v_is_inc(v)) {
        switch (v.cut) {
        case LZ2_CUT_FUEL:     (void)snprintf(o.cut, sizeof o.cut, "FUEL"); break;
        case LZ2_CUT_DEPTH:    (void)snprintf(o.cut, sizeof o.cut, "DEPTH"); break;
        case LZ2_CUT_LEVEL:    (void)snprintf(o.cut, sizeof o.cut, "LEVEL"); break;
        case LZ2_CUT_LOOKUP:   (void)snprintf(o.cut, sizeof o.cut, "LOOKUP"); break;
        case LZ2_CUT_RESOURCE: (void)snprintf(o.cut, sizeof o.cut, "RESOURCE"); break;
        default:               (void)snprintf(o.cut, sizeof o.cut, "UNKNOWN"); break;
        }
    }
    if (v.has_err) {
        (void)snprintf(o.err, sizeof o.err, "%s", lz2_err_name(v.err));
    }
    return o;
}

/* ============================================================================
 *  违规样例（变异对照）：把 `inf_lam` 的"先推域"装回去
 * ============================================================================
 *
 *  修前 `infer.c` 的 `inf_lam`：
 *
 *      v = inf(c, dom, &dom_ty);
 *      if (!lz2_v_is_yes(v)) return v;      ← 域推不出来 ⇒ 整个 λ 失败
 *
 *  `bad_lam_domain_infer()` 是这一步的**可执行版本**：它对**同一个**域项
 *  `Var 0` 调 `lz2_infer`，并把那个 verdict 原样当作 λ 的答案。
 *  ⇒ 空 Θ 下它给 INC / BAD_DEBRUIJN，而本判据要求 λ = YES。
 */
static lz2_verdict bad_lam_domain_infer(lz2_theta *th)
{
    lz2_term v0 = LZ2_TERM_NONE;
    lz2_term ty = LZ2_TERM_NONE;
    lz2_delta d;
    uint32_t dbuf[32];
    lz2_verdict v;

    if (th == NULL) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    if (lz2_var(&g_a, 0u, &v0) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);

    lz2_delta_init(&d, dbuf, 32u);
    v = lz2_infer(&g_a, NULL, th, &d, lz2_fuel_default(), v0, &ty, NULL);
    lz2_delta_clear(&d);
    return v;      /* ← 错误实现：域的 verdict 就是 λ 的 verdict */
}

/*  违规样例用的断言：与 `main` 的 `fail` 分开计数，
 *  两者都进退出码，也都进判据行。 */
static int g_ctl_pass = 0;
static int g_ctl_fail = 0;

static void ck_ctl(int cond, const char *what)
{
    if (cond) {
        g_ctl_pass += 1;
        printf("  OK    %s\n", what);
    } else {
        printf("  FAIL  %s\n", what);
        g_ctl_fail += 1;
    }
}

int main(void)
{
    lam_obs o = infer_lam_domain_var();
    int fail = 0;

    printf("----------------------------------------\n");
    printf("  第 22 处差异：infer(λ(x : Var 0). Sort 1)  [Θ = 空]\n");
    printf("    C 实测：kind=%s cut=%s err=%s\n", o.kind, o.cut, o.err);
    printf("    Lean 规范（Infer.lean:168-174）：只推体 ⇒ YES，类型 = Π(Var 0, Sort 1)\n");
    printf("----------------------------------------\n");

#if EXPECT_DOMAIN_INFER_FAILS
    /* 当前缺陷未修：C 应当给 INC + BAD_DEBRUIJN。
     *  这是**钉住已知缺陷**，不是"正确行为"。 */
    if (strcmp(o.kind, "INC") != 0) {
        printf("FAIL  kind=%s（钉住的是 INC —— 若已变成 YES，**缺陷修好了**，\n"
               "      请把本文件的 EXPECT_DOMAIN_INFER_FAILS 改成 0）\n", o.kind);
        fail += 1;
    } else if (strcmp(o.err, "BAD_DEBRUIJN") != 0) {
        printf("FAIL  err=%s（钉住的是 BAD_DEBRUIJN —— 域是自由 Var 0，空 Θ 查不到）\n",
               o.err);
        fail += 1;
    } else {
        printf("PASS  第 22 处差异已如实钉住：C 因「先推域」给 INC/BAD_DEBRUIJN，"
               "Lean 规范给 YES\n");
        printf("      ★ 自我预言：一旦 `inf_lam` 不再推域（`infer.c:1041-1042` 删掉），"
               "本行会变成 FAIL\n");
    }
#else
    /* 缺陷已修：应当给 YES，且类型是 Π(Var 0, Sort 1)。 */
    if (o.is_yes != 1) {
        printf("FAIL  kind=%s cut=%s err=%s（缺陷已修 ⇒ 应给 YES）\n",
               o.kind, o.cut, o.err);
        fail += 1;
    } else {
        printf("PASS  缺陷已修：infer(λ(x : Var 0). Sort 1) = YES\n");
    }
#endif

    /* ==== 违规样例（变异对照）：错误实现必须给出**已知的错误答案** ==== */
    {
        _Alignas(sizeof(max_align_t)) unsigned char th_buf[LZ2_THETA_MAX_BYTES];
        static lz2_term th_t[16];
        static uint32_t th_n[16];
        lz2_theta *th;
        lz2_verdict vb;
        int bad_is_yes;

        th = lz2_theta_placement_new(th_buf);
        if (th == NULL || lz2_theta_init(th, th_t, th_n, 16u) != LZ_OK ||
            lz2_theta_depth(th) != 0u) {
            printf("FAIL  setup: 违规样例的空 Θ 没造出来\n");
            fail += 1;
        } else {
            vb = bad_lam_domain_infer(th);
            bad_is_yes = lz2_v_is_yes(vb) ? 1 : 0;

            ck_ctl(!lz2_v_is_yes(vb) && lz2_v_is_inc(vb) &&
                       vb.err == LZ_E_BAD_DEBRUIJN,
                   "**M1 违规样例：先推域 ⇒ 域 `Var 0` 给 INC + BAD_DEBRUIJN，"
                   "整个 λ 跟着非 YES（正确实现：λ = YES）**");
            ck_ctl(bad_is_yes != 1,
                   "**M1：该错误答案（非 YES）与判据要求的 YES 不同 ⇒ 把域推断加回 "
                   "`inf_lam` 会让本判据变红**");
        }
    }

    printf("----------------------------------------\n");
    printf("  通过 %d / 失败 %d\n", fail == 0 ? 1 : 0, fail);
    /*  判据行（`tools/run_all_c.py` 只按退出码判，此行供人工核对断言数）。
     *  分子/分母里的第一条是**原有的**那一条（第 22 处差异的 kind），其余是
     *  上面违规样例新增的条数。 */
    printf("PASS %d/%d\n", (fail == 0 ? 1 : 0) + g_ctl_pass,
           1 + g_ctl_pass + g_ctl_fail);
    return (fail == 0 && g_ctl_fail == 0) ? 0 : 1;
}
