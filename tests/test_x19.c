/* LevelZero 内核 v2 · X-19：访问器对"类型不符"必须显式失败
 *
 * ============================================================================
 * 这个文件测什么
 * ============================================================================
 *
 * 台账 §4.3（EXTERNAL-REVIEW-LEDGER）：
 *
 *     lz2_bvar_idx(a, Sort 0) == 0
 *     lz2_bvar_idx(a, Var 0)  == 0
 *     ⇒ 调用者**无法区分**「这不是 Var」与「这是 Var 0」
 *
 * 而 0 **本身就是一个合法索引** ⇒ 方向是**更宽**（危险）。
 * 这正是 K-4.5 禁止的"查不到就静默返回"在**最小的一层**复发。
 *
 * ============================================================================
 * 判据（R-17 的两面）
 * ============================================================================
 *
 *   a  类型不符 ⇒ `lz2_try_*` 返回 `LZ_E_BAD_REF`，且 `out` 被写成明显错的值
 *   b  类型**相符** ⇒ 返回 `LZ_OK`，且 `out` 正好是那个字段
 *      —— 尤其 `Var 0` 必须**成功**并给出 0（否则"修法"会误伤合法输入）
 *
 * ⇒ **只测 a** ⇒ 一个恒返回 BAD_REF 的实现也能过
 * ⇒ **只测 b** ⇒ 修之前的代码也能过（它本来就把合法值返回对了）
 *
 * ============================================================================
 * 回退后会变红的证据（R-8）
 * ============================================================================
 *   把 `lz2_try_*` 改回"直接调旧访问器再检查值"（即丢掉 tag 检查）⇒
 *   组 A 的 bvar_idx(Sort 0) 会返回 OK + 0 ⇒ **红**。
 */
#include <stdio.h>
#include <string.h>

#include "config.h"
#include "level.h"
#include "pos.h"
#include "posjudge.h"
#include "term.h"

static int g_fail = 0;
static int g_pass = 0;

static void ok(const char *what) {
    g_pass += 1;
    printf("  ok    %s\n", what);
}

static void bad(const char *what, const char *detail) {
    g_fail += 1;
    printf("  FAIL  %s   %s\n", what, detail);
}

static unsigned char g_buf[1u << 20];

/* ------------------------------------------------------------------ */
/* 组 A：八个访问器 × 五个构造子（**类型不符必须 BAD_REF**）            */
/* ------------------------------------------------------------------ */
/* 这是台账 §4.3 那张矩阵的**可执行版**。
 * 修之前：整张表里"类型不符"的格子都返回 0 / NONE，且调用者无从分辨。
 * 修之后：那些格子全部 LZ_E_BAD_REF。 */

typedef enum {
    ACC_SORT_LEVEL = 0,
    ACC_BVAR_IDX,
    ACC_CONST_OBJ,
    ACC_APP_FN,
    ACC_APP_ARG,
    ACC_BINDING_DOM,
    ACC_BINDING_BOD,
    ACC_BINDING_NAME
} acc_kind;

static const char *acc_name(acc_kind k)
{
    switch (k) {
    case ACC_SORT_LEVEL:   return "lz2_try_sort_level";
    case ACC_BVAR_IDX:     return "lz2_try_bvar_idx";
    case ACC_CONST_OBJ:    return "lz2_try_const_obj";
    case ACC_APP_FN:       return "lz2_try_app_fn";
    case ACC_APP_ARG:      return "lz2_try_app_arg";
    case ACC_BINDING_DOM:  return "lz2_try_binding_dom";
    case ACC_BINDING_BOD:  return "lz2_try_binding_bod";
    case ACC_BINDING_NAME: return "lz2_try_binding_name";
    }
    return "?";
}

/* 每个访问器期望的构造子。（-1 = 没有单 tag 期望，用 is_binding 判） */
static int acc_expects(acc_kind k)
{
    switch (k) {
    case ACC_SORT_LEVEL:   return (int)LZ2_T_SORT;
    case ACC_BVAR_IDX:     return (int)LZ2_T_VAR;
    case ACC_CONST_OBJ:    return (int)LZ2_T_CONST;
    case ACC_APP_FN:
    case ACC_APP_ARG:      return (int)LZ2_T_APP;
    case ACC_BINDING_DOM:
    case ACC_BINDING_BOD:
    case ACC_BINDING_NAME: return -1;   /* PI 或 LAM */
    }
    return -2;
}

/* 调一个访问器的 try 版，返回 err；*val 得到值（uint32 视角）。 */
static lz2_err call_try(acc_kind k, const lz2_arena *a, lz2_term t,
                        uint32_t *val)
{
    lz2_level lv = 0u;
    lz2_term tv = LZ2_TERM_NONE;
    lz2_err e;
    *val = 0u;
    switch (k) {
    case ACC_SORT_LEVEL:
        e = lz2_try_sort_level(a, t, &lv);
        *val = (uint32_t)lv;
        return e;
    case ACC_BVAR_IDX:
        return lz2_try_bvar_idx(a, t, val);
    case ACC_CONST_OBJ:
        return lz2_try_const_obj(a, t, val);
    case ACC_APP_FN:
        e = lz2_try_app_fn(a, t, &tv);
        *val = (uint32_t)tv;
        return e;
    case ACC_APP_ARG:
        e = lz2_try_app_arg(a, t, &tv);
        *val = (uint32_t)tv;
        return e;
    case ACC_BINDING_DOM:
        e = lz2_try_binding_dom(a, t, &tv);
        *val = (uint32_t)tv;
        return e;
    case ACC_BINDING_BOD:
        e = lz2_try_binding_bod(a, t, &tv);
        *val = (uint32_t)tv;
        return e;
    case ACC_BINDING_NAME:
        return lz2_try_binding_name(a, t, val);
    }
    return LZ_E_INTERNAL;
}

static void test_matrix(void)
{
    lz2_arena a;
    lz2_term s0, v0, v7, c3, ap, pi, lam;
    lz2_term terms[7];
    const char *names[7];
    uint32_t ti;
    int k;

    printf("\n组 A：八个访问器 × 七个项（类型不符必须 BAD_REF）\n");

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 4096u) != LZ_OK) {
        bad("组A arena init", "失败");
        return;
    }
    if (lz2_sort(&a, 0u, &s0) != LZ_OK ||
        lz2_var(&a, 0u, &v0) != LZ_OK ||
        lz2_var(&a, 7u, &v7) != LZ_OK ||
        lz2_const(&a, 3u, &c3) != LZ_OK ||
        lz2_app(&a, c3, v7, &ap) != LZ_OK ||
        lz2_pi(&a, s0, s0, 5u, &pi) != LZ_OK ||
        lz2_lam(&a, s0, v0, 6u, &lam) != LZ_OK) {
        bad("组A 构造项", "失败");
        return;
    }

    terms[0] = s0;  names[0] = "Sort 0";
    terms[1] = v0;  names[1] = "Var 0";
    terms[2] = v7;  names[2] = "Var 7";
    terms[3] = c3;  names[3] = "Const 3";
    terms[4] = ap;  names[4] = "App(c3,v7)";
    terms[5] = pi;  names[5] = "Pi(5)";
    terms[6] = lam; names[6] = "Lam(6)";

    for (k = 0; k < 8; k += 1) {
        int mismatches = 0;
        int correct = 0;
        for (ti = 0; ti < 7u; ti += 1u) {
            uint32_t val = 0u;
            lz2_err e = call_try((acc_kind)k, &a, terms[ti], &val);
            int exp = acc_expects((acc_kind)k);
            int matches;

            if (exp == -1) {
                matches = lz2_is_binding(&a, terms[ti]);
            } else {
                matches = (lz2_get(&a, terms[ti])->tag == (uint8_t)exp);
            }

            if (matches) {
                if (e == LZ_OK) correct += 1;
                else {
                    char d[200];
                    snprintf(d, sizeof d,
                             "%s(%s) 类型相符却返回 %s ⇒ 修法误伤了合法输入",
                             acc_name((acc_kind)k), names[ti], lz2_err_name(e));
                    bad("组A b 类型相符应成功", d);
                    mismatches += 1;
                }
            } else {
                if (e == LZ_E_BAD_REF) correct += 1;
                else {
                    char d[200];
                    snprintf(d, sizeof d,
                             "%s(%s) 类型不符却返回 %s（值 %u）"
                             "⇒ 静默返回，X-19 未修",
                             acc_name((acc_kind)k), names[ti], lz2_err_name(e),
                             (unsigned)val);
                    bad("组A a 类型不符应 BAD_REF", d);
                    mismatches += 1;
                }
            }
        }
        if (mismatches == 0) {
            printf("  ok    %-24s 7/7 格正确（相符⇒OK，不符⇒BAD_REF）\n",
                   acc_name((acc_kind)k));
            g_pass += 1;
        }
        (void)correct;
    }
}

/* ------------------------------------------------------------------ */
/* 组 B：**台账点名的那个歧义**必须消失                                 */
/* ------------------------------------------------------------------ */
/* 这是 X-19 的"一句话题目"：
 *
 *     lz2_bvar_idx(Sort 0) 与 lz2_bvar_idx(Var 0) 当前**不可区分**
 *     ⇒ 加 try 版后，前者 BAD_REF，后者 OK+0
 *
 * **必须同时断言这两半**，否则一个"恒失败"的实现也能过组 B。 */

static void test_ambiguity(void)
{
    lz2_arena a;
    lz2_term s0, v0;
    uint32_t out = 0xDEADBEEFu;
    lz2_err e;

    printf("\n组 B：台账点名的歧义（bvar_idx 的 Sort 0 vs Var 0）\n");

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 1024u) != LZ_OK) {
        bad("组B arena init", "失败");
        return;
    }
    if (lz2_sort(&a, 0u, &s0) != LZ_OK || lz2_var(&a, 0u, &v0) != LZ_OK) {
        bad("组B 构造", "失败");
        return;
    }

    /* a：Sort 0 ⇒ BAD_REF（且 out 被写成明显错的值，不是 0xDEADBEEF） */
    out = 0xDEADBEEFu;
    e = lz2_try_bvar_idx(&a, s0, &out);
    if (e == LZ_E_BAD_REF) {
        ok("组B a lz2_try_bvar_idx(Sort 0) ⇒ LZ_E_BAD_REF");
    } else {
        char d[160];
        snprintf(d, sizeof d, "返回 %s（out=%u）⇒ 仍把类型不符当成索引 %s",
                 lz2_err_name(e), (unsigned)out,
                 (out == 0u) ? "0（与 Var 0 不可区分）" : "值");
        bad("组B a Sort 0 应 BAD_REF", d);
    }
    if (out != 0xDEADBEEFu) {
        ok("组B a 失败时 out 被写成默认值（不是调用者的初值）");
    } else {
        bad("组B a out 未被初始化", "失败时应当写默认值，避免调用者读到自己的垃圾");
    }

    /* b：Var 0 ⇒ OK + 0。**这一半必须绿**，否则"修法"把合法输入也拒了。 */
    out = 0xDEADBEEFu;
    e = lz2_try_bvar_idx(&a, v0, &out);
    if (e == LZ_OK && out == 0u) {
        ok("组B b lz2_try_bvar_idx(Var 0) ⇒ LZ_OK 且 out == 0");
    } else {
        char d[160];
        snprintf(d, sizeof d, "返回 %s，out=%u（期望 OK / 0）",
                 lz2_err_name(e), (unsigned)out);
        bad("组B b Var 0 应成功", d);
    }
}

/* ------------------------------------------------------------------ */
/* 组 C：句柄无效（t = 0 / t > nterms）也要 BAD_REF                     */
/* ------------------------------------------------------------------ */
/* 旧访问器对这两种都返回 0，与"类型不符"**共用同一个答案**。
 * 台账说"后五个访问器：LZ2_TERM_NONE 也用于句柄无效 ⇒ 两种错误共用同一个哨兵"。 */

static void test_bad_handle(void)
{
    lz2_arena a;
    uint32_t out = 0u;
    lz2_err e;
    lz2_term bogus;

    printf("\n组 C：句柄无效（t == 0 / t > nterms）\n");

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 64u) != LZ_OK) {
        bad("组C arena init", "失败");
        return;
    }

    e = lz2_try_bvar_idx(&a, LZ2_TERM_NONE, &out);
    if (e == LZ_E_BAD_REF) {
        ok("组C t == LZ2_TERM_NONE ⇒ LZ_E_BAD_REF");
    } else {
        bad("组C t==0", lz2_err_name(e));
    }

    bogus = a.nterms + 100u;
    e = lz2_try_bvar_idx(&a, bogus, &out);
    if (e == LZ_E_BAD_REF) {
        ok("组C t > nterms ⇒ LZ_E_BAD_REF");
    } else {
        bad("组C t>nterms", lz2_err_name(e));
    }

    /* out == NULL 是**调用者的错**（前置条件破坏）⇒ INTERNAL，不是 BAD_REF */
    e = lz2_try_bvar_idx(&a, LZ2_TERM_NONE, NULL);
    if (e == LZ_E_INTERNAL) {
        ok("组C out == NULL ⇒ LZ_E_INTERNAL（不是 BAD_REF：这是编码错误）");
    } else {
        bad("组C out==NULL", lz2_err_name(e));
    }
}

/* ------------------------------------------------------------------ */
/* 组 D：try_* 与旧访问器的**成功路径**必须一致                          */
/* ------------------------------------------------------------------ */
/* try_* 引入的价值是"失败显式"，它**不该改变成功时的语义**。
 * 这条防的是"修 X-19 时顺手改坏了取值"。 */

static void test_same_on_success(void)
{
    lz2_arena a;
    lz2_term s2, v9, c7, ap, pi, lam;
    uint32_t u = 0u;
    lz2_level lv = 0u;
    lz2_term tv = LZ2_TERM_NONE;

    printf("\n组 D：成功路径与旧访问器逐字段一致\n");

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 1024u) != LZ_OK) {
        bad("组D arena init", "失败");
        return;
    }
    if (lz2_sort(&a, 2u, &s2) != LZ_OK ||
        lz2_var(&a, 9u, &v9) != LZ_OK ||
        lz2_const(&a, 7u, &c7) != LZ_OK ||
        lz2_app(&a, c7, v9, &ap) != LZ_OK ||
        lz2_pi(&a, s2, v9, 11u, &pi) != LZ_OK ||
        lz2_lam(&a, s2, v9, 12u, &lam) != LZ_OK) {
        bad("组D 构造", "失败");
        return;
    }

    if (lz2_try_sort_level(&a, s2, &lv) == LZ_OK &&
        (uint32_t)lv == (uint32_t)lz2_sort_level(&a, s2)) {
        ok("组D sort_level 一致");
    } else {
        bad("组D sort_level 不一致", "try_* 改了取值");
    }
    if (lz2_try_bvar_idx(&a, v9, &u) == LZ_OK && u == lz2_bvar_idx(&a, v9)) {
        ok("组D bvar_idx 一致");
    } else {
        bad("组D bvar_idx 不一致", "try_* 改了取值");
    }
    if (lz2_try_const_obj(&a, c7, &u) == LZ_OK && u == lz2_const_obj(&a, c7)) {
        ok("组D const_obj 一致");
    } else {
        bad("组D const_obj 不一致", "try_* 改了取值");
    }
    if (lz2_try_app_fn(&a, ap, &tv) == LZ_OK && tv == lz2_app_fn(&a, ap)) {
        ok("组D app_fn 一致");
    } else {
        bad("组D app_fn 不一致", "try_* 改了取值");
    }
    if (lz2_try_app_arg(&a, ap, &tv) == LZ_OK && tv == lz2_app_arg(&a, ap)) {
        ok("组D app_arg 一致");
    } else {
        bad("组D app_arg 不一致", "try_* 改了取值");
    }
    if (lz2_try_binding_dom(&a, pi, &tv) == LZ_OK &&
        tv == lz2_binding_dom(&a, pi)) {
        ok("组D binding_dom(Pi) 一致");
    } else {
        bad("组D binding_dom 不一致", "try_* 改了取值");
    }
    if (lz2_try_binding_bod(&a, lam, &tv) == LZ_OK &&
        tv == lz2_binding_bod(&a, lam)) {
        ok("组D binding_bod(Lam) 一致");
    } else {
        bad("组D binding_bod 不一致", "try_* 改了取值");
    }
    if (lz2_try_binding_name(&a, pi, &u) == LZ_OK &&
        u == lz2_binding_name(&a, pi)) {
        ok("组D binding_name 一致");
    } else {
        bad("组D binding_name 不一致", "try_* 改了取值");
    }
}

/* ------------------------------------------------------------------ */

int main(void)
{
    setvbuf(stdout, NULL, _IONBF, 0);
    printf("=== X-19：访问器对类型不符必须显式失败 ===\n");

    test_matrix();
    test_ambiguity();
    test_bad_handle();
    test_same_on_success();

    printf("\n结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    if (g_fail != 0) {
        printf("**有失败**\n");
        return 1;
    }
    return 0;
}
