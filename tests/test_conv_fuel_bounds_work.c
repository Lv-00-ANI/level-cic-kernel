/* test_conv_fuel_bounds_work.c - `fuel` must bound the WORK of a table comparison, not just step count (R721)
 *
 * ## \u4fee\u524d\u5b9e\u6d4b\uff08R720\uff09
 *
 * `conv_table_pair` \u5bf9\u6bcf\u4e2a\u5143\u7d20\u4f20**\u540c\u4e00\u4e2a `sub`\uff08\u6309\u503c\uff09**\uff0c\u800c `conv_field_pair` \u7684\u6263\u51cf\u4e0d\u56de\u6d41
 * \u21d2 \u6bd4\u8f83\u4e24\u4e2a 1000 \u5143\u7d20\u7684\u8868\u65f6 `fuel_left` **\u59cb\u7ec8\u4e0d\u53d8**\uff1a\u8fd9\u6761\u8def\u5f84**\u4e00\u5206\u71c3\u6599\u90fd\u4e0d\u6263**\u3002
 * \u4e8e\u662f ``fuel`` \u5bf9"\u8868\u6bd4\u8f83"\u5b8c\u5168\u4e0d\u6784\u6210\u7ea6\u675f \u2014\u2014 \u7ed9\u5b83\u4e00\u4e2a\u5f88\u5c0f\u7684\u9884\u7b97\uff0c\u5b83\u7167\u6837\u628a\u6574\u5f20\u8868\u6bd4\u5b8c\u5e76\u8fd4 YES\u3002
 *
 * R721\uff1a**\u6bcf\u6bd4\u4e00\u4e2a\u5143\u7d20\u4ece\u5171\u4eab\u9884\u7b97 `hooks->fuel` \u6263 1**\uff0c\u8017\u5c3d \u21d2 `INC(LZ2_CUT_FUEL)`\u3002
 *
 * ## \u5224\u636e
 *
 *   1  \u5bbd\u8868\uff08500 / 2000 \u5143\uff09+ \u5145\u8db3\u9884\u7b97 \u21d2 **YES**\uff0c\u4e14 **\u6263\u8d39\u91cf \u2265 \u8868\u5bbd**\uff08\u8bf4\u660e\u786e\u5b9e\u6309\u5143\u7d20\u8ba1\u8d39\uff09
 *   2  \u540c\u4e00\u5bf9 + **\u5f88\u5c0f\u7684\u9884\u7b97**\uff08`red = 10`\uff09\u21d2 **INC**\uff0c\u4e14\u71c3\u6599\u88ab\u8017\u5c3d\uff08\u4fee\u524d\uff1aYES \u4e14\u4e00\u5206\u4e0d\u6263\uff09
 *   3  \u5c0f\u5bf9\uff0810 \u5143\uff09\u8d70 `struct_eq` \u7684\u53ef\u4fe1\u533a\u5feb\u6377\u8def\u5f84 \u21d2 \u5373\u4f7f\u5c0f\u9884\u7b97\u4e5f **YES**\uff0c\u4e14\u96f6\u6263\u8d39
 *      \uff08\u8fd9\u662f**\u6709\u610f\u7684\u4e0d\u5bf9\u79f0**\uff1a\u5c0f\u9879\u7684\u5de5\u4f5c\u91cf\u5df2\u7531 `LZ2_CONV_EQ_NODES` \u7684\u53ef\u4fe1\u533a\u9650\u4f4f\uff0c
 *      \u4e0d\u518d\u53e6\u6263\u71c3\u6599\uff1b\u5b83\u4e5f\u662f R720 \u90a3\u4e2a\u5047 NO \u4fee\u6b63\u7684\u524d\u63d0\uff09
 */
#include "conv.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(4000000u)];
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

static lz2_table wide(lz2_arena *a, uint32_t n, lz2_term v)
{
    lz2_table t;
    uint32_t i;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(a, &t);
    for (i = 0u; i < n; i += 1u) (void)lz2_fill(a, &t, (uint32_t)v);
    return t;
}

/* compare two Constructs with `n` identical args; report the verdict and the fuel consumed */
static lz2_verdict run(lz2_term ind, lz2_term s0, uint32_t n, uint32_t budget, uint32_t *used)
{
    lz2_term x = 0, y = 0;
    lz2_conv_hooks hk;
    lz2_fuel f;

    if (lz2_construct(&g_a, ind, 0u, wide(&g_a, n, s0), &x) != LZ_OK) return lz2_v_inc(LZ2_CUT_UNKNOWN, 0u);
    if (lz2_construct(&g_a, ind, 0u, wide(&g_a, n, s0), &y) != LZ_OK) return lz2_v_inc(LZ2_CUT_UNKNOWN, 0u);
    memset(&hk, 0, sizeof hk);
    f = lz2_fuel_default();
    f.red = budget;
    f.depth = 1000000u;
    hk.fuel = &f;
    {
        lz2_verdict v = lz2_conv(&g_a, NULL, &g_dl, &hk, x, y);

        *used = budget - f.red;
        return v;
    }
}

int main(void)
{
    lz2_term ind, s0 = 0;

    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, 200000u) != LZ_OK) return 2;
    lz2_delta_init(&g_dl, g_dbuf, 32u);
    (void)lz2_sort(&g_a, 0u, &s0);
    {
        lz2_term ctor = 0, h = 0;

        (void)lz2_pi(&g_a, s0, s0, 0u, &ctor);
        ck(lz2_ind_begin(&g_a, &h) == LZ_OK, "setup: ind_begin");
        ck(lz2_ind_set_tables(&g_a, h, wide(&g_a, 0u, s0), wide(&g_a, 0u, s0),
                              wide(&g_a, 1u, ctor)) == LZ_OK, "setup: ind_set_tables");
        ind = h;
    }

    /* 1: wide tables with plenty of budget -- YES, and the fuel charged is at least the table width */
    {
        uint32_t use500 = 0u, use2000 = 0u;
        lz2_verdict v500 = run(ind, s0, 500u, 1000000u, &use500);
        lz2_verdict v2000 = run(ind, s0, 2000u, 1000000u, &use2000);

        printf("  500 args, 1e6 budget: %s, fuel used %u\n",
               lz2_v_is_yes(v500) ? "YES" : (lz2_v_is_no(v500) ? "NO" : "INC"), (unsigned)use500);
        printf("  2000 args, 1e6 budget: %s, fuel used %u\n",
               lz2_v_is_yes(v2000) ? "YES" : (lz2_v_is_no(v2000) ? "NO" : "INC"), (unsigned)use2000);
        ck(lz2_v_is_yes(v500) && lz2_v_is_yes(v2000), "1: wide identical Constructs are YES with a real budget");
        ck(use500 >= 500u, "**1: comparing a 500-element table charges >= 500 fuel** (it charged 0 before R721)");
        ck(use2000 >= 2000u, "1: and a 2000-element table charges >= 2000");
    }

    /* 2: the same pair with a tiny budget must be INC, not YES */
    {
        uint32_t use = 0u;
        lz2_verdict v = run(ind, s0, 2000u, 10u, &use);

        printf("  2000 args, budget 10: %s, fuel used %u\n",
               lz2_v_is_yes(v) ? "YES" : (lz2_v_is_no(v) ? "NO" : "INC"), (unsigned)use);
        ck(!lz2_v_is_yes(v), "**2: a 10-unit budget cannot buy a 2000-element comparison => not YES**");
        ck(lz2_v_is_inc(v), "2: and the answer is INC (not a false NO)");
        ck(use == 10u, "2: the budget really was exhausted (used == budget)");
    }

    /* 3: the small-pair shortcut is intentional and stays uncharged */
    {
        uint32_t use = 0u;
        lz2_verdict v = run(ind, s0, 10u, 10u, &use);

        printf("  10 args, budget 10: %s, fuel used %u\n",
               lz2_v_is_yes(v) ? "YES" : (lz2_v_is_no(v) ? "NO" : "INC"), (unsigned)use);
        ck(lz2_v_is_yes(v), "3: a 10-arg pair is still YES even with a tiny budget (trusted-region shortcut)");
        ck(use == 0u, "3: and it charges nothing -- bounded by LZ2_CONV_EQ_NODES instead");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}