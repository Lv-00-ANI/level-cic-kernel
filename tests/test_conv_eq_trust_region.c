/* test_conv_eq_trust_region.c - conv must not turn "struct_eq could not decide" into a definite NO
 *
 * ## \u7f3a\u9677\uff08R720\uff0c\u4e0e\u5ba1\u6838 #708 \u7684 D1 **\u540c\u4e00\u5f62\u72b6**\uff0c\u4f46\u5728\u5224\u5b9a\u5c42\uff09
 *
 * `conv` \u5bf9 `Ind`/`Construct` \u7684 NO \u4f9d\u8d56\u4e00\u4e2a\u524d\u63d0\uff1a\u300c\u4e24\u4fa7\u90fd**\u53ef\u8bc1\u5c0f** \u21d2 `struct_eq` \u7684 0 \u53ef\u4fe1\u300d\u3002
 * \u800c\u90a3\u4e2a\u300c\u53ef\u8bc1\u5c0f\u300d\u7684\u95e8\u69db `LZ2_CONV_EQ_NODES` \u65e7\u5199\u786c\u7f16\u7801 **1024**\uff0c`struct_eq` \u7684\u5f85\u5b9a\u5bf9\u6808
 * \u5374\u53ea\u6709 `LZ2_MAX_TERM_STR_CAP`\uff08= 256\uff09\u3002\u4e8e\u662f **257\u20261024 \u8282\u70b9**\u7684\u9879\u8d70\u8fdb\u4e86 NO \u5206\u652f\uff0c
 * \u800c `struct_eq` \u5b9e\u9645\u662f**\u56e0\u4e3a\u69fd\u6808\u8017\u5c3d**\u8fd4 0 \u21d2 **\u5047 NO**\uff08\u8ba9 `check` \u62d2\u7edd\u5408\u6cd5\u9879\uff09\u3002
 *
 * `[\u5b9e\u6d4b\uff0cR720]` \u4e24\u4e2a**\u7ed3\u6784\u5b8c\u5168\u76f8\u540c**\u7684 1000 \u5143 `Ind`\uff08\u4ec5\u53e5\u67c4\u4e0d\u540c\uff09\uff1a`struct_eq`=0\u3001`conv`=**NO**\u3002
 *
 * R720\uff1a\u95e8\u69db\u4ece\u69fd\u5bb9\u91cf\u6d3e\u751f\uff08`LZ2_MAX_TERM_STR_CAP - 1` = 255\uff09+ `_Static_assert` \u5b88\u536b\u3002
 *
 * ## \u5224\u636e
 *
 *   1  \u5c0f\u9879\uff08\u2264 100 \u5143\uff09\uff1a`struct_eq`=1 \u21d2 `conv` **YES**
 *   2  **\u5927\u9879\uff08256 / 1000 / 2000 \u5143\uff09\uff1a`struct_eq`=0\uff08\u9884\u7b97\u8017\u5c3d\uff09\u21d2 `conv` \u5fc5\u987b\u662f **INC**\uff0c\u7edd\u4e0d\u80fd\u662f NO**
 *      \uff08\u8fd9\u5c31\u662f"\u5224\u4e0d\u4e86\u4e0d\u5f97\u964d\u7ea7\u6210\u4e0d\u7b49"\uff0cK-4.2\uff09
 *   3  \u524d\u63d0\u53ef\u89c1\uff1a`size_bounded(\u2026, LZ2_CONV_EQ_NODES)` \u5728 256+ \u4e0a\u5fc5\u987b\u8fd4 0\uff08\u8bf4\u660e\u95e8\u69db\u786e\u5b9e\u751f\u6548\uff09
 *   4  \u5e76\u975e\u5168\u76d8\u53d8\u6210 INC\uff1a\u4e24\u4e2a**\u4e0d\u540c**\u7684\u5c0f\u9879\u4ecd\u5fc5\u987b\u662f **NO**\uff08\u5426\u5219\u6539\u6cd5\u628a\u80fd\u5224\u7684\u4e5f\u5f04\u6210\u4e86\u5224\u4e0d\u4e86\uff09
 */
/* 违规样例（文件内反向控制）：`bad_trust_struct_zero` 就是 R720 之前的判定 ——
 * 把 `struct_eq` 的 0 **当成"确定不等"**，于是"结构相同但预算比不完"的一对
 * 大 `Ind` 得到 **NO**，而正确实现在 `decided == 0` 时必须给 **INC(RESOURCE)**。
 *   ↯ 反向变异实测：`src/conv.c` 的 IND 分支把
 *     `struct_eq_decided ⇒ YES / decided ⇒ NO / 其余 INC` 改成
 *     `struct_eq ⇒ YES / 否则 NO` ⇒ 本判据红（判据 2 报 NO）。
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

static lz2_term mk_ind(lz2_arena *a, uint32_t n, lz2_term ctor_body)
{
    lz2_term h = 0, s0 = 0, ctor = 0;

    (void)lz2_sort(a, 0u, &s0);
    if (lz2_ind_begin(a, &h) != LZ_OK) return 0;
    (void)lz2_pi(a, s0, ctor_body, 0u, &ctor);
    if (lz2_ind_set_tables(a, h, wide(a, n, s0), wide(a, 0u, s0), wide(a, 1u, ctor)) != LZ_OK) {
        return 0;
    }
    return h;
}

static lz2_verdict conv_of(lz2_term x, lz2_term y)
{
    lz2_conv_hooks hk;
    lz2_fuel f;

    memset(&hk, 0, sizeof hk);
    f = lz2_fuel_default();
    hk.fuel = &f;
    return lz2_conv(&g_a, NULL, &g_dl, &hk, x, y);
}

/* 违规样例：R720 之前的判定 —— 把 `struct_eq` 的 0 当成"确定不等"。
 *
 * `lz2_struct_eq` 返回 0 有两个含义："确实不等" 与 "没比完（槽栈/步数耗尽）"。
 * 这个实现只问前者、不问后者 ⇒ 对"结构相同但比不完"的一对答 **NO**（假 NO），
 * 而正确实现必须答 **INC**（判不了）。 */
static lz2_verdict bad_trust_struct_zero(lz2_term x, lz2_term y)
{
    return (lz2_struct_eq(&g_a, x, y) == 1) ? lz2_v_yes() : lz2_v_no();
}

int main(void)
{
    lz2_term s0, s1;

    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, 200000u) != LZ_OK) return 2;
    lz2_delta_init(&g_dl, g_dbuf, 32u);
    s0 = 0;
    s1 = 0;
    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_sort(&g_a, 1u, &s1);

    printf("  LZ2_CONV_EQ_NODES=%u  LZ2_MAX_TERM_STR_CAP=%u\n",
           (unsigned)LZ2_CONV_EQ_NODES, (unsigned)LZ2_MAX_TERM_STR_CAP);

    /* 1: small identical pairs are YES */
    {
        lz2_term x = mk_ind(&g_a, 10u, s0), y = mk_ind(&g_a, 10u, s0);
        ck(x != 0 && y != 0, "setup: two 10-param Inds");
        ck(lz2_struct_eq(&g_a, x, y) == 1, "1: struct_eq decides them equal");
        ck(lz2_v_is_yes(conv_of(x, y)), "**1: conv says YES for a small identical pair**");
    }

    /* 2/3: big identical pairs must be INC, never NO */
    {
        uint32_t sizes[3];
        unsigned k;
        int all_inc = 1, all_big = 1;

        sizes[0] = 256u; sizes[1] = 1000u; sizes[2] = 2000u;
        for (k = 0u; k < 3u; k += 1u) {
            lz2_term x = mk_ind(&g_a, sizes[k], s0);
            lz2_term y = mk_ind(&g_a, sizes[k], s0);
            uint32_t n = 0u;
            lz2_verdict v;

            if (x == 0 || y == 0) { all_inc = 0; continue; }
            v = conv_of(x, y);
            all_big = all_big &&
                      (lz2_struct_size_bounded(&g_a, x, LZ2_CONV_EQ_NODES, &n) == 0);
            all_inc = all_inc && !lz2_v_is_yes(v) && !lz2_v_is_no(v);
            printf("  %5u params: struct_eq=%d conv=%s\n", (unsigned)sizes[k],
                   lz2_struct_eq(&g_a, x, y),
                   lz2_v_is_yes(v) ? "YES" : (lz2_v_is_no(v) ? "NO" : "INC"));
        }
        ck(all_big, "3: the trusted-region gate really rejects 256+ node terms");
        ck(all_inc, "**2: conv answers INC (not NO) whenever struct_eq could not decide**");
    }

    /* 4: genuinely different small terms are still NO */
    {
        lz2_term x = mk_ind(&g_a, 10u, s0);
        lz2_term y = mk_ind(&g_a, 10u, s1);

        ck(x != 0 && y != 0, "setup: two 10-param Inds with different ctor bodies");
        ck(lz2_v_is_no(conv_of(x, y)),
           "**4: two genuinely different small ones are still NO** (the fix did not turn everything into INC)");
    }

    /* 5: 反向控制 —— 把 `struct_eq` 的 0 当成"不等"的实现必须给出 NO */
    {
        lz2_term x = mk_ind(&g_a, 1000u, s0);
        lz2_term y = mk_ind(&g_a, 1000u, s0);
        int decided = 1;
        lz2_verdict good, bad;

        ck(x != 0 && y != 0, "setup: two 1000-param Inds for the control");
        ck(lz2_struct_eq(&g_a, x, y) == 0 &&
           lz2_struct_eq_decided(&g_a, x, y, &decided) == 0 && decided == 0,
           "**5 前置：这一对的 0 来自「没比完」（decided == 0），不是「不等」**");
        good = conv_of(x, y);
        bad = bad_trust_struct_zero(x, y);
        ck(lz2_v_is_inc(good), "5 对照：正确实现给 INC（判不了）");
        ck(lz2_v_is_no(bad),
           "**5 反向控制：把 0 当「不等」的错误实现给 NO（假 NO）**");
        ck(!lz2_v_is_no(good) && lz2_v_is_no(bad),
           "**5 反向控制：该错误答案与判据 2 要求的 INC 不同 ⇒ 判据 2 能抓出它**");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
