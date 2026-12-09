/* test_x19.c -- X-19：访问器对"类型不符"必须显式失败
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
 *
 * ============================================================================
 * 违规样例（末尾 `[违规样例]` 一节）
 * ============================================================================
 *   六个错误实现，各对应 X-19 的一处"替修补法"；末尾逐条断言它们给出
 *   **可写下来的错误答案**：
 *     · `bad_try_bvar_idx_no_tag`   丢掉构造子检查（修之前的样子）
 *                                   ⇒ `bvar_idx(Sort 0)` 答 OK + 0
 *     · `bad_try_bvar_idx_keep_out` 失败分支不写默认值
 *                                   ⇒ 调用者读到自己的初值 0xDEADBEEF
 *     · `bad_try_always_bad_ref`    恒失败 ⇒ 合法的 `Var 0` 被拒
 *     · `bad_binding_dom_any_tag`   binding 一侧只判句柄
 *                                   ⇒ `binding_dom(Var 0)` 答 OK + 0
 *     · `bad_handle_check_skipped`  跳过句柄有效性
 *                                   ⇒ `t == 0` / `t > nterms` 答 OK
 *     · `bad_null_out_bad_ref`      把 `out == NULL` 折成 BAD_REF（应为 INTERNAL）
 *   ↯ 反向变异实测：`src/term.c:node_of_tag` 删掉 tag 检查 ⇒ 组 A a 变红；
 *     删掉 `lz2_try_bvar_idx` 的 `*out = 0u;` ⇒ 组 B a 变红；
 *     `node_of_binding` 只认 PI ⇒ 组 A b / 组 D 的 Lam 那几格变红。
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
/* 违规样例：错误实现（只被末尾 `[违规样例]` 一节调用）                 */
/* ------------------------------------------------------------------ */
/* 每个 `bad_*` 只把 X-19 的一处判断做错，因此它给出一个**可以写下来的
 * 错误答案**；末尾的断言写清："这个错误实现答什么"与"它与正确实现不同"。
 * 没有这层对照，本文件的断言仍可能被一个错误实现蒙混过去 —— 例如一个
 * 恒返回 BAD_REF 的实现能过组 A 的 a 半边。 */

/* A：**丢掉构造子检查** —— 这正是 X-19 修之前的样子：只取节点、直接读字段。
 * `bvar_idx(Sort 0)` 因此答 LZ_OK + 0，与 `bvar_idx(Var 0)` 不可区分。
 * 组 A 的 a 半边 / 组 B 的 a 半边抓它。 */
static lz2_err bad_try_bvar_idx_no_tag(const lz2_arena *a, lz2_term t,
                                       uint32_t *out)
{
    const struct lz2_tnode *n;

    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    n = lz2_get(a, t);
    if (n == NULL) return LZ_E_BAD_REF;
    *out = n->a;                        /* 缺陷：没有看 n->tag */
    return LZ_OK;
}

/* B：**失败分支不写默认值** —— 组 B 的 a 半边还有第二条断言，要求失败时
 * `out` 被写成默认值。这个实现直接 return BAD_REF，把调用者的初值留在 out 里。 */
static lz2_err bad_try_bvar_idx_keep_out(const lz2_arena *a, lz2_term t,
                                         uint32_t *out)
{
    const struct lz2_tnode *n;

    if (out == NULL) return LZ_E_INTERNAL;
    n = lz2_get(a, t);
    if (n == NULL || n->tag != (uint8_t)LZ2_T_VAR) return LZ_E_BAD_REF;
    *out = n->a;
    return LZ_OK;
}

/* C：**恒失败** —— 把"类型不符要显式失败"做过头。组 A 的 b 半边与组 B 的 b
 * 半边抓它：`Var 0` 是**合法输入**，必须成功并给出 0。 */
static lz2_err bad_try_always_bad_ref(const lz2_arena *a, lz2_term t,
                                      uint32_t *out)
{
    (void)a;
    (void)t;
    if (out != NULL) *out = 0u;
    return LZ_E_BAD_REF;                /* 缺陷：合法输入也被拒 */
}

/* D：**binding 一侧只判句柄、不判 PI/LAM** —— 组 A 的 binding 三格会因此把
 * `Var 0` 的域答成 OK + 0（Var 节点的 `a` 字段正好是索引 0）。 */
static lz2_err bad_binding_dom_any_tag(const lz2_arena *a, lz2_term t,
                                       uint32_t *out)
{
    const struct lz2_tnode *n;

    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    n = lz2_get(a, t);
    if (n == NULL) return LZ_E_BAD_REF;
    *out = n->a;                        /* 缺陷：PI/LAM 没被要求 */
    return LZ_OK;
}

/* E：**跳过句柄有效性检查** —— 组 C 的前两条（`t == 0` / `t > nterms`）抓它：
 * 无效句柄必须 BAD_REF，不能"读不到就算了、还是答成功"。 */
static lz2_err bad_handle_check_skipped(const lz2_arena *a, lz2_term t,
                                        uint32_t *out)
{
    const struct lz2_tnode *n;

    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    n = lz2_get(a, t);                  /* 缺陷：NULL 也当成"调用成功" */
    if (n != NULL) *out = n->a;
    return LZ_OK;
}

/* F：**把 `out == NULL` 折进 BAD_REF** —— 组 C 的第三条抓它：`out == NULL` 是
 * 调用者的编码错误，契约要求 INTERNAL；两种错误共用一个哨兵正是 X-19 反对的。 */
static lz2_err bad_null_out_bad_ref(uint32_t *out)
{
    if (out != NULL) *out = 0u;
    return LZ_E_BAD_REF;                /* 缺陷：编码错误被当成引用错误 */
}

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
/* 违规样例：错误实现必须给出**错误答案**（证明本判据不是恒真式）       */
/* ------------------------------------------------------------------ */

/* 违规样例专用的小断言：条件真 ⇒ 记一条 ok，假 ⇒ 记一条 FAIL。
 * 走的是本文件自己的 ok() / bad() 与 g_pass / g_fail，汇总行照旧。 */
static void vck(int cond, const char *what, const char *detail)
{
    if (cond) {
        ok(what);
    } else {
        bad(what, detail);
    }
}

static void test_violation_samples(void)
{
    lz2_arena a;
    lz2_term s0, v0;
    uint32_t out = 0u;
    lz2_err e;

    printf("\n[违规样例：错误实现给出的答案]\n");

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 256u) != LZ_OK ||
        lz2_sort(&a, 0u, &s0) != LZ_OK ||
        lz2_var(&a, 0u, &v0) != LZ_OK) {
        bad("违规样例 夹具", "arena init / 构造失败 ⇒ 对照无法进行");
        return;
    }

    /* A 对应组 A a / 组 B a：对**真实的** `Sort 0` 节点，错误实现答 OK + 0。 */
    out = 0u;
    e = bad_try_bvar_idx_no_tag(&a, s0, &out);
    printf("  违规样例 A：bvar_idx(Sort 0) ⇒ %s / out=%u（正确：LZ_E_BAD_REF）\n",
           lz2_err_name(e), (unsigned)out);
    vck(e == LZ_OK && out == 0u,
        "违规样例 A：丢掉 tag 检查的实现把 Sort 0 答成 OK + 0（与 Var 0 不可区分）",
        "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
    vck(e != LZ_E_BAD_REF,
        "违规样例 A：即与组 A a / 组 B a 要求的 LZ_E_BAD_REF **不同** ⇒ 那两半能抓出它",
        "错误实现也答了 BAD_REF ⇒ 这条对照失效，须重写");

    /* B 对应组 B a 的第二条断言：失败时 out 必须被写成默认值。 */
    out = 0xDEADBEEFu;
    e = bad_try_bvar_idx_keep_out(&a, s0, &out);
    printf("  违规样例 B：失败但 out 仍是 0x%X（正确实现会写默认值 0）\n",
           (unsigned)out);
    vck(e == LZ_E_BAD_REF && out == 0xDEADBEEFu,
        "违规样例 B：失败分支不写默认值的实现把调用者的初值 0xDEADBEEF 留在 out 里",
        "错误实现没有留下初值 ⇒ 这条对照失效，须重写");
    vck(out != 0u,
        "违规样例 B：即与组 B a 要求的\"失败写默认值 0\"不同 ⇒ 那条断言能抓出它",
        "错误实现也写了 0 ⇒ 这条对照失效，须重写");

    /* C 对应组 A b / 组 B b：`Var 0` 必须 OK + 0（否则"修法"误伤合法输入）。 */
    out = 0xFFFFFFFFu;
    e = bad_try_always_bad_ref(&a, v0, &out);
    printf("  违规样例 C：bvar_idx(Var 0) ⇒ %s / out=%u（正确：LZ_OK + 0）\n",
           lz2_err_name(e), (unsigned)out);
    vck(e == LZ_E_BAD_REF,
        "违规样例 C：恒失败的实现把合法的 Var 0 也拒了（答 BAD_REF）",
        "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
    vck(e != LZ_OK,
        "违规样例 C：即与组 A b / 组 B b 要求的 LZ_OK 不同 ⇒ 那两半能抓出它",
        "错误实现也答了 OK ⇒ 这条对照失效，须重写");

    /* D 对应组 A 的 binding 三格：`binding_dom(Var 0)` 必须 BAD_REF。 */
    out = 0u;
    e = bad_binding_dom_any_tag(&a, v0, &out);
    printf("  违规样例 D：binding_dom(Var 0) ⇒ %s / out=%u（正确：LZ_E_BAD_REF）\n",
           lz2_err_name(e), (unsigned)out);
    vck(e == LZ_OK && out == 0u,
        "违规样例 D：binding 一侧只判句柄的实现把 Var 0 的域答成 OK + 0",
        "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
    vck(e != LZ_E_BAD_REF,
        "违规样例 D：即与组 A 的 binding 三格要求的 LZ_E_BAD_REF 不同 ⇒ 它们能抓出它",
        "错误实现也答了 BAD_REF ⇒ 这条对照失效，须重写");

    /* E 对应组 C 的前两条：两种无效句柄都必须 BAD_REF。 */
    out = 0u;
    e = bad_handle_check_skipped(&a, LZ2_TERM_NONE, &out);
    {
        lz2_err e2;

        out = 0u;
        e2 = bad_handle_check_skipped(&a, a.nterms + 100u, &out);
        printf("  违规样例 E：t == 0 ⇒ %s、t > nterms ⇒ %s"
               "（正确：两者都是 LZ_E_BAD_REF）\n",
               lz2_err_name(e), lz2_err_name(e2));
        vck(e == LZ_OK,
            "违规样例 E：跳过句柄检查的实现把 t == LZ2_TERM_NONE 答成 LZ_OK",
            "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
        vck(e != LZ_E_BAD_REF && e2 == LZ_OK,
            "违规样例 E：t > nterms 也答 LZ_OK ⇒ 组 C 前两条抓出它（它俩要 BAD_REF）",
            "错误实现也把其中一种无效句柄答成 BAD_REF ⇒ 这条对照失效，须重写");
    }

    /* F 对应组 C 的第三条：`out == NULL` 是编码错误 ⇒ INTERNAL，不是 BAD_REF。 */
    e = bad_null_out_bad_ref(NULL);
    printf("  违规样例 F：out == NULL ⇒ %s（正确：LZ_E_INTERNAL）\n",
           lz2_err_name(e));
    vck(e == LZ_E_BAD_REF,
        "违规样例 F：把 out == NULL 折成 BAD_REF（引用错误与编码错误共用哨兵）",
        "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
    vck(e != LZ_E_INTERNAL,
        "违规样例 F：即与组 C 第三条要求的 LZ_E_INTERNAL 不同 ⇒ 那条断言能抓出它",
        "错误实现也答了 INTERNAL ⇒ 这条对照失效，须重写");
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
    test_violation_samples();

    printf("\n结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    if (g_fail != 0) {
        printf("**有失败**\n");
        return 1;
    }
    return 0;
}
