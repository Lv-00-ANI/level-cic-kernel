/* test_conv_ind_nested_redex.c - \u5d4c\u5957\u5728 Pi \u91cc\u7684 IND\uff1a\u5b9a\u4e49\u57df\u4e0a\u6709\u4e00\u4fa7\u5e26 **\u03b2-redex**\uff0c\u4e24\u4fa7\u4ecd\u53ef\u8f6c\u6362
 *
 * ## \u8fd9\u4e2a\u5224\u636e\u9489\u7684\u662f R751 \u4fee\u6389\u7684\u4e00\u4e2a**\u5047 NO**
 *
 * \u5f62\u72b6\uff08`[\\u5b9e\\u6d4b]`\uff09\uff1a
 *
 *     t = \u03a0((\u03bbx.x) Sort0, indA)        u = \u03a0(Sort0, indB)
 *
 * \u00b7 \u9876\u5c42 `struct_eq(t, u) == 0` \u2014\u2014 \u56e0\u4e3a\u5b9a\u4e49\u57df\u4e00\u4fa7\u662f\u4e2a **redex**\u3001\u53e6\u4e00\u4fa7\u4e0d\u662f\u3002
 * \u00b7 \u4f46 `(\u03bbx.x) Sort0` \u5f52\u7ea6\u5230 `Sort0`\uff0c\u4e24\u4e2a `indA`/`indB` \u53c8\u662f\u540c\u4e00\u4e2a\u7c7b\u578b \u21d2 \u4e24\u4fa7**\u53ef\u8f6c\u6362**\u3002
 *
 * \u6539\u524d\u540e\u5bf9\u7167\uff08\u540c\u4e00\u4e2a\u63a2\u9488\uff0c\u7528 `git worktree add --detach` \u5728 8460410 \u4e0e\u5f53\u524d\u5404\u8dd1\u4e00\u6b21\uff09\uff1a
 *
 *     \u6539\u524d 8460410\uff1a **NO**   \u2190 \u5047 NO\uff08\u4f1a\u8ba9 `check` \u62d2\u7edd\u4e00\u4e2a\u5408\u6cd5\u9879\uff09
 *     \u6539\u540e\uff1a        **YES**  \u2190 \u6b63\u786e
 *
 * ## \u4e3a\u4ec0\u4e48\u5f53\u521d\u6ca1\u6d4b\u5230\uff08\u5199\u4e0b\u6765\u907f\u514d\u91cd\u8e48\uff09
 *
 * \u6211\u7b2c\u4e00\u7248\u63a2\u9488\u7528\u7684\u662f `\u03a0(IND, Sort0)` \u4e24\u4fa7**\u540c\u6784**\uff0c\u9876\u5c42 `struct_eq == 1` \u21d2 \u8d70\u7684\u662f\u5feb\u8def\u5f84\u7684 YES\uff0c
 * **\u6839\u672c\u6ca1\u8fdb\u5165** \u7b2c\u4e09\u4e2a\u53c2\u6570\u5206\u652f\u3002\u8981\u8fdb\u53bb\uff0c\u9876\u5c42 `struct_eq` \u5fc5\u987b\u4e3a 0\u2014\u2014\u800c**\u4e24\u4fa7\u53c8\u5fc5\u987b\u53ef\u8f6c\u6362**\uff0c
 * \u90a3\u5c31\u9700\u8981"\u4e00\u4fa7\u6709 redex\u3001\u53e6\u4e00\u4fa7\u6ca1\u6709"\u8fd9\u79cd\u7ed3\u6784\u3002\u2212\u2212 \u8fd9\u662f\u672c\u6d4b\u8bd5\u7576\u521d\u6ca1\u5199\u5bf9\u7684\u539f\u56e0\u3002
 */
#include "conv.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(40000u)];
static lz2_delta g_dl;
static uint32_t g_dbuf[32];

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

static lz2_verdict cv(lz2_term x, lz2_term y)
{
    lz2_conv_hooks hk;
    lz2_fuel f;

    memset(&hk, 0, sizeof hk);
    f = lz2_fuel_default();
    f.red = 4000000u;
    f.depth = 1000000u;
    hk.fuel = &f;
    return lz2_conv(&g_a, NULL, &g_dl, &hk, x, y);
}

/* Ind with 8 params, one ctor: two separate but identical nodes */
static lz2_term mk_ind(void)
{
    lz2_term ctor = 0, s0 = 0, h = 0;
    lz2_table params, ctors, empty;
    uint32_t i;

    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_pi(&g_a, s0, s0, 0u, &ctor);
    memset(&params, 0, sizeof params);
    (void)lz2_table_new(&g_a, &params);
    for (i = 0u; i < 8u; i += 1u) (void)lz2_fill(&g_a, &params, (uint32_t)s0);
    memset(&ctors, 0, sizeof ctors);
    (void)lz2_table_new(&g_a, &ctors);
    (void)lz2_fill(&g_a, &ctors, (uint32_t)ctor);
    memset(&empty, 0, sizeof empty);
    (void)lz2_table_new(&g_a, &empty);
    if (lz2_ind_begin(&g_a, &h) != LZ_OK) return 0;
    if (lz2_ind_set_tables(&g_a, h, params, empty, ctors) != LZ_OK) return 0;
    return h;
}

int main(void)
{
    lz2_term s0 = 0, indA, indB, x = 0, lam = 0, redex = 0, t = 0, u = 0;

    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, 40000u) != LZ_OK) return 2;
    lz2_delta_init(&g_dl, g_dbuf, 32u);
    (void)lz2_sort(&g_a, 0u, &s0);

    indA = mk_ind();
    indB = mk_ind();
    ck(indA != 0 && indB != 0, "setup: 两个结构相同的 Ind");
    ck(lz2_struct_eq(&g_a, indA, indB) == 1, "setup: 它们结构相等");

    /* (\u03bbx.x) Sort0 \u2014\u2014 \u4e00\u4e2a \u03b2-redex\u3002`lz2_lam` \u7684\u7b7e\u540d\u662f (a, dom, bod, name, out)\u3002 */
    ck(lz2_var(&g_a, 0u, &x) == LZ_OK, "setup: Var 0\uff08\u4f53\u91cc\u7684 x\uff09");
    ck(lz2_lam(&g_a, s0, x, 0u, &lam) == LZ_OK, "setup: \u03bbx.x");
    ck(lz2_app(&g_a, lam, s0, &redex) == LZ_OK, "setup: (\u03bbx.x) Sort0");

    ck(lz2_pi(&g_a, redex, indA, 0u, &t) == LZ_OK, "setup: \u03a0((\u03bbx.x)Sort0, indA)");
    ck(lz2_pi(&g_a, s0, indB, 0u, &u) == LZ_OK, "setup: \u03a0(Sort0, indB)");

    /* \u524d\u63d0\uff1a\u9876\u5c42\u7ed3\u6784\u4e0d\u7b49 \u2014\u2014 \u5426\u5219\u6839\u672c\u6d4b\u4e0d\u5230\u53ef\u4fe1\u533a\u90a3\u6761\u8def */
    ck(lz2_struct_eq(&g_a, t, u) == 0, "**\u524d\u63d0\uff1a\u9876\u5c42 struct_eq == 0**\uff08\u5426\u5219\u8d70\u7684\u662f\u5feb\u8def\u5f84\uff0c\u6d4b\u4e0d\u5230\u672c\u7f3a\u9677\uff09");

    ck(lz2_v_is_yes(cv(t, u)),
       "**\u03a0((\u03bbx.x)Sort0, indA) \u2261 \u03a0(Sort0, indB) \u21d2 YES**\uff08\u6539\u524d\u662f**\u5047 NO**\uff09");
    ck(lz2_v_is_yes(cv(u, t)), "**\u5bf9\u79f0\u65b9\u5411\u4e5f\u662f YES**\uff08\u8f6c\u6362\u5e94\u5bf9\u79f0\uff09");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}