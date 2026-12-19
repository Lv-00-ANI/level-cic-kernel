/* test_conv_ind_verdicts.c - \u4e09\u4e2a IND \u5224\u5b9a\u683c\u7684**\u5f53\u524d\u884c\u4e3a**\uff08R751 \u4e4b\u540e\u7684\u57fa\u7ebf\uff09
 *
 * ## \u4e3a\u4ec0\u4e48\u8981\u9489\u5b83
 *
 * R751 \u628a `conv` \u7684"\u5c3a\u5bf8\u4ee3\u7406\u91cf\u201d\u6362\u6210\u4e86 `lz2_struct_eq_decided` \u7684"\u6bd4\u5b8c\u4e86\u6ca1\u6709"\u3002
 * \u6539\u5b8c\u540e\u6211**\u7528\u540c\u4e00\u4e2a\u63a2\u9488\u5728\u6539\u524d/\u6539\u540e\u5404\u6d4b\u4e00\u904d**\uff0c
 * \u4e94\u683c\u7ed3\u679c**\u9010\u683c\u76f8\u540c**\uff1a
 *
 *     A \u5c0f\u800c\u4e0d\u540c (n=3, \u9996\u5143\u4e0d\u540c)   NO   -> NO
 *     B \u5c0f\u800c\u76f8\u540c (n=3)                 YES  -> YES
 *     C \u5927\u800c\u76f8\u540c (n=1000)              INC  -> INC
 *     D \u5927\u800c\u4e0d\u540c (1000 vs 999)           NO   -> NO
 *     E \u5d4c\u5957\u540c\u6784 (Pi(IND,Sort0))         YES  -> YES
 *
 * \u21d2 **\u786e\u8ba4\uff1a\u4ec1\u5206\u5b50\u9884\u6d4b\u7684\u4e24\u683c"\u53d8\u5bbd"\u5728\u6211\u7684\u63a2\u9488\u4e0a\u6ca1\u6709\u590d\u73b0**\uff08\u5c24\u5176\u300c\u5d4c\u5957\u540c\u6784 \u4e0a\u5f53\u65f6\u662f\u5047 NO\u300d\u4e0d\u6210\u7acb\uff1a
 * \u5b83\u5728\u6539\u524d\u5c31\u5df2\u7ecf\u662f YES\uff09\u3002\u53ef\u80fd\u7684\u89e3\u91ca：\uff08a\uff09\u53ef\u4fe1\u533a\u5728\u8fd9\u4e9b\u5f62\u72b6\u4e0a\u672c\u6765\u5c31\u6ca1\u6709\u751f\u6548；
 * \uff08b\uff09\u5b50\u4ee3\u7406\u7528\u7684\u5f62\u72b6\u4e0e\u6211\u7684\u4e0d\u540c\uff08\u5b83\u53ef\u80fd\u9700\u8981\u66f4\u6df1\u7684\u5d4c\u5957\u624d\u78b0\u5230\u9884\u7b97\u8017\u5c3d\uff09\u3002
 * \u672c\u6d4b\u8f6c\u4e00\u4e8b\u5b9e\u8bb0\u5728\u8fd9\u91cc\uff1a\u4e0b\u4e00\u4e2a\u4eba\u82e5\u60f3\u9a8c\u8bc1"\u53d8\u5bbd\u4e86"\uff0c\u5fc5\u987b**\u5148\u590d\u73b0\u4e00\u683c\u53d8\u5316**\uff0c
 * \u800c\u4e0d\u662f\u76f8\u4fe1\u63a8\u5bfc\u3002
 *
 * ## \u5224\u636e
 *
 * \u4e94\u6761\u65ad\u8a00\u9489\u4f4f**\u5f53\u524d**\u7684\u4e09\u503c\u7b54\u6848\u3002\u5b83\u4e0d\u65ad\u8a00"\u8fd9\u5c31\u662f\u5bf9\u7684\u8bed\u4e49"\uff0c
 * \u53ea\u65ad\u8a00"\u4e0b\u4e00\u6b21\u6539\u52a8\u82e5\u628a\u5b83\u5f04\u53d8\u4e86\uff0c\u5fc5\u987b\u88ab\u770b\u89c1"\u3002
 */
/* 违规样例（文件内反向控制）：`bad_ind_size_proxy` 是 R720 之前的尺寸代理 ——
 * 两侧节点数都 ≤ **1024** 就认为 `struct_eq` 的 0 可信。1000 元的同构 IND 装得进
 * 1024 的代理，于是 C 格从 INC 变成 **NO（假 NO）**；A/B/D 三格与正确实现相同，
 * 所以这个缺陷是**静默的**，只有 C 格能抓。
 *   ↯ 反向变异实测：`src/conv.c` 的 IND/IND 分支换回
 *     `struct_size_bounded(…, 1024) ⇒ struct_eq ? YES : NO，否则 INC`
 *     ⇒ 本判据红（C 格报 NO）。
 */
#include "conv.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(400000u)];
static lz2_delta g_dl;
static uint32_t g_dbuf[64];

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
    f.depth_cap = 0u;
    hk.fuel = &f;
    return lz2_conv(&g_a, NULL, &g_dl, &hk, x, y);
}

static lz2_term mk_ind(uint32_t n, uint32_t first_level)
{
    lz2_term ctor = 0, s0 = 0, h = 0;
    lz2_table params, ctors, empty;
    uint32_t i;

    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_pi(&g_a, s0, s0, 0u, &ctor);

    memset(&params, 0, sizeof params);
    (void)lz2_table_new(&g_a, &params);
    for (i = 0u; i < n; i += 1u) {
        lz2_term e = 0;
        (void)lz2_sort(&g_a, (i == 0u) ? first_level : 0u, &e);
        (void)lz2_fill(&g_a, &params, (uint32_t)e);
    }
    memset(&ctors, 0, sizeof ctors);
    (void)lz2_table_new(&g_a, &ctors);
    (void)lz2_fill(&g_a, &ctors, (uint32_t)ctor);
    memset(&empty, 0, sizeof empty);
    (void)lz2_table_new(&g_a, &empty);

    if (lz2_ind_begin(&g_a, &h) != LZ_OK) return 0;
    if (lz2_ind_set_tables(&g_a, h, params, empty, ctors) != LZ_OK) return 0;
    return h;
}

/* 违规样例：R720 之前的尺寸代理（常量硬编码 1024，与真实槽容量不同步）。
 *
 * 语义：两侧节点数都 ≤ 1024 ⇒ 认为 `struct_eq` 的 0 一定"比完了"，于是
 * 相等给 YES、其余给 NO；装不下才给 INC(RESOURCE)。
 * 1000 元的同构 IND 装得进这个代理 ⇒ 假 NO（判据 C 格要的是 INC）。 */
static lz2_verdict bad_ind_size_proxy(lz2_term x, lz2_term y)
{
    uint32_t sx = 0u, sy = 0u;

    if (lz2_struct_size_bounded(&g_a, x, 1024u, &sx) != 0 &&
        lz2_struct_size_bounded(&g_a, y, 1024u, &sy) != 0) {
        return (lz2_struct_eq(&g_a, x, y) == 1) ? lz2_v_yes() : lz2_v_no();
    }
    return lz2_v_inc(LZ2_CUT_RESOURCE, x);
}

int main(void)
{
    lz2_term a1, a2, b1, b2, c1, c2, d1, d2, p1, p2, s0 = 0;

    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, 400000u) != LZ_OK) return 2;
    lz2_delta_init(&g_dl, g_dbuf, 64u);

    a1 = mk_ind(3u, 0u);
    a2 = mk_ind(3u, 1u);
    b1 = mk_ind(3u, 0u);
    b2 = mk_ind(3u, 0u);
    c1 = mk_ind(1000u, 0u);
    c2 = mk_ind(1000u, 0u);
    d1 = mk_ind(1000u, 0u);
    d2 = mk_ind(999u, 0u);
    ck(a1 != 0 && b1 != 0 && c1 != 0 && d1 != 0, "setup: 五个 Ind 构造成功");
    if (a1 == 0 || b1 == 0 || c1 == 0 || d1 == 0) {
        printf("\n======================================================================\nPASS %d/%d\n",
               g_pass, g_pass + g_fail);
        return 1;
    }

    ck(lz2_v_is_no(cv(a1, a2)), "A: 小而不同 \u21d2 NO");
    ck(lz2_v_is_yes(cv(b1, b2)), "B: 小而相同 \u21d2 YES");
    ck(lz2_v_is_inc(cv(c1, c2)), "C: 大而相同 \u21d2 INC（`struct_eq` 比不完，诚实答判不了）");
    ck(lz2_v_is_no(cv(d1, d2)), "D: 大而不同（表长不同）\u21d2 NO（差异一眼就比出来）");

    (void)lz2_sort(&g_a, 0u, &s0);
    ck(lz2_pi(&g_a, b1, s0, 0u, &p1) == LZ_OK && lz2_pi(&g_a, b2, s0, 0u, &p2) == LZ_OK,
       "setup: Pi(IND, Sort0) 两份");
    ck(lz2_v_is_yes(cv(p1, p2)), "E: 嵌套同构 \u21d2 YES");

    /* ---- 反向控制：尺寸代理只在 C 格分道扬镳 ---- */
    {
        uint32_t sx = 0u, sy = 0u;

        ck(lz2_struct_size_bounded(&g_a, c1, 1024u, &sx) != 0 &&
           lz2_struct_size_bounded(&g_a, c2, 1024u, &sy) != 0,
           "反向控制前置：1000 元的 IND 装得进 1024 的尺寸代理");

        ck(lz2_v_is_no(bad_ind_size_proxy(a1, a2)) && lz2_v_is_no(cv(a1, a2)),
           "反向控制：A 格（小而不同）错误实现与正确实现同为 NO");
        ck(lz2_v_is_yes(bad_ind_size_proxy(b1, b2)) && lz2_v_is_yes(cv(b1, b2)),
           "反向控制：B 格（小而相同）两者同为 YES");
        ck(lz2_v_is_no(bad_ind_size_proxy(c1, c2)),
           "**反向控制：C 格错误实现给 NO（假 NO），正确实现给 INC**");
        ck(lz2_v_is_inc(cv(c1, c2)) && lz2_v_is_no(bad_ind_size_proxy(c1, c2)),
           "**反向控制：该错误答案与判据 C 要求的 INC 不同 \u21d2 判据能抓出它**");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
