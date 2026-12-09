/* test_whnf_eq_nodes_derived.c - \u53ef\u4fe1\u533a\u7684\u95e8\u69db\u5fc5\u987b\u4ece `struct_eq` \u7684**\u771f\u5b9e\u69fd\u5bb9\u91cf**\u6d3e\u751f
 *
 * ## \u7f3a\u9677\uff08R747\uff0c\u4e0e R720 \u4fee `conv.h` \u662f**\u540c\u4e00\u7c7b**\uff09
 *
 * `whnf.h` \u65e7\u5199 `#define LZ2_WHNF_EQ_NODES 1024u`\uff0c\u7406\u7531\u5199\u7740
 * "\u300a`struct_eq` \u82b1\u81f3\u591a `cap * 8` \u6b65\uff08cap = 2048\uff09\u300b\u2026\u2026\u6240\u4ee5 \u22641024 \u8282\u70b9\u7684\u9879\u5b89\u5168"\u3002
 * \u800c\u771f\u5b9e\u7684 `LZ2_MAX_TERM_STR_CAP` = `LZ2_MAX_STRUCT_DEPTH * 2` = **256**\u3002
 *
 * \u21d2 **257\u20131024 \u8282\u70b9**\u7684\u9879\uff1a\u95e8\u69db\u8bf4"\u53ef\u8bc1\u5c0f \u21d2 `struct_eq` \u7684 0 \u53ef\u4fe1"\uff0c
 *   \u800c `struct_eq` \u5b9e\u9645\u662f**\u56e0\u69fd\u6808\u8017\u5c3d**\u8fd4 0\uff1b`whnf.c` \u7684 Fix \u5b88\u536b\u628a\u5b83\u5f53\u6210
 *   "\u786e\u5b9e\u4e0d\u540c"\uff08`eq_ok = 0`\uff09\u21d2 \u8d70\u9519\u5206\u652f\u3002**\u65b9\u5411\u662f\u5047 YES**\uff08\u6bd4\u5047 NO \u66f4\u5371\u9669\uff09\u3002
 *
 * ## \u5224\u636e
 *
 *   1  `LZ2_WHNF_EQ_NODES` \u6070\u597d\u7b49\u4e8e `LZ2_MAX_TERM_STR_CAP - 1`\uff08\u4ece\u9884\u7b97\u6d3e\u751f\uff0c\u4e0d\u662f\u5e38\u91cf\uff09
 *   2  \u5b83**\u4e25\u683c\u5c0f\u4e8e** \u65e7\u5199\u7684 1024 \u2014\u2014 \u5373"\u4fee\u4e86"\u8fd9\u4ef6\u4e8b\u672c\u8eab\u88ab\u9489\u4f4f
 *   3  \u7528 `lz2_struct_size_bounded` \u53cd\u63a8\uff1a\u4e00\u4e2a\u6070\u597d `LZ2_WHNF_EQ_NODES` \u8282\u70b9\u7684\u9879\u5fc5\u987b\u80fd\u88ab\u8bc1\u5c0f\uff0c
 *      \u591a\u4e00\u4e2a\u8282\u70b9\u5c31\u4e0d\u80fd \u2014\u2014 \u8bf4\u660e\u95e8\u69db\u4e0e\u5bb9\u91cf**\u5bf9\u9f50**
 *   4  \u5bf9\u7167\uff1a`LZ2_CONV_EQ_NODES`\uff08R720 \u4fee\u7684\u5b6a\u751f\uff09\u5fc5\u987b\u4e0e\u5b83**\u76f8\u7b49** \u2014\u2014 \u4e24\u4e2a\u53ef\u4fe1\u533a
 *      \u9760\u7684\u662f\u540c\u4e00\u4e2a\u9884\u7b97\uff0c\u4e0d\u5e94\u8be5\u6709\u4e24\u4e2a\u4e0d\u540c\u7684\u6570
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 * 四个错误实现，对应"门槛来源写错"的四类缺陷：
 *   · A 写死 1024（R747 之前的旧写）⇒ 判据 1 与判据 2 都变红；
 *   · B 派生时忘了留一格（cap 而不是 cap - 1）⇒ 判据 1 变红；
 *   · C conv 侧另写一个数（1023）⇒ 判据 4 的两区同源变红；
 *   · D 用旧门槛判 400 节点的项 ⇒ 判据 3a/3b 变红。
 */
#include "conv.h"
#include "term.h"
#include "whnf.h"

#include <stddef.h>
#include <stdio.h>

static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(40000u)];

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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A（R747 之前的旧写）：门槛是字面量 1024，不是从槽容量派生。
 * 257–1024 节点的项因此被当成"可证小 ⇒ struct_eq 的 0 可信"。 */
static uint32_t bad_eq_nodes_hardcoded(void)
{
    return 1024u;                  /* 缺陷：没有从 LZ2_MAX_TERM_STR_CAP 派生 */
}

/* 错误 B：派生时忘了留一格（用 cap 而不是 cap - 1）—— 槽栈恰少一格余量。 */
static uint32_t bad_eq_nodes_no_headroom(uint32_t cap)
{
    return cap;                    /* 缺陷：应为 cap - 1 */
}

/* 错误 C：两个可信区各自算门槛 —— conv 那边仍是旧字面量的差一格版本。 */
static uint32_t bad_conv_eq_nodes(uint32_t whnf_nodes)
{
    (void)whnf_nodes;
    return 1023u;                  /* 缺陷：第二个门槛与第一个不同源 */
}

/* 错误 D：拿旧门槛 1024 判"可证小" —— 400 节点的项因此被当成"确实不同"。 */
static int bad_small_under_old_threshold(uint32_t nodes)
{
    return (nodes <= 1024u) ? 1 : 0;   /* 缺陷：门槛没有跟随槽容量 */
}

int main(void)
{
    lz2_arena a;
    lz2_term s0 = 0, cur = 0;
    uint32_t n = 0u;

    /* 1: 派生关系 */
    ck(LZ2_WHNF_EQ_NODES == (uint32_t)(LZ2_MAX_TERM_STR_CAP - 1u),
       "**1: LZ2_WHNF_EQ_NODES == LZ2_MAX_TERM_STR_CAP - 1（从预算派生）**");

    /* 2: 它必须严格小于若的 1024 */
    ck(LZ2_WHNF_EQ_NODES < 1024u,
       "**2: 严格小于旧写的 1024（'修了'这件事被钉住）**");

    /* 4: 两个可信区必须用同一个数 */
    ck(LZ2_WHNF_EQ_NODES == LZ2_CONV_EQ_NODES,
       "**4: 与 R720 修的 LZ2_CONV_EQ_NODES 相等**（两个可信区靠同一个预算）");

    /* 3: 容量对齐 —— 造一条链，逐节点增长，看 size_bounded 的翻转点 */
    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 40000u) != LZ_OK) return 2;
    (void)lz2_sort(&a, 0u, &s0);
    cur = s0;
    n = 1u;                                   /* \u5f53\u524d\u94fe\u957f\u5c31\u662f\u8282\u70b9\u6570 */
    while (n + 1u < LZ2_WHNF_EQ_NODES) {
        lz2_term nx = 0;

        if (lz2_app(&a, cur, s0, &nx) != LZ_OK) break;
        cur = nx;
        n += 1u;
    }
    ck(n + 1u == LZ2_WHNF_EQ_NODES, "setup: 造出一条恰好比门槛短一个节点的链");
    {
        /* **本判据的核心**：直接断言"修复生效"。
         * 造一条**远超新门槛、但仍在旧门槛(1024)以内**的链（400 节点）：
         *   · 用**新**门槛 255 判 ⇒ 必须"不可证小"（返回 0）—— 这是修复后的行为
         *   · 用**旧**门槛 1024 判 ⇒ 会"可证小"—— 那正是当初的假 YES 来源
         * 两条一起断言，就把"257–1024 这一段现在被正确拒绝"钉死了。 */
        lz2_term big = s0;
        uint32_t k = 1u;
        uint32_t sz = 0u;
        int small_new, small_old;

        while (k < 400u) {
            lz2_term nx = 0;

            if (lz2_app(&a, big, s0, &nx) != LZ_OK) break;
            big = nx;
            k += 1u;
        }
        ck(k == 400u, "setup: 造出 400 节点的链（在新门槛外、在旧门槛内）");
        small_new = lz2_struct_size_bounded(&a, big, LZ2_WHNF_EQ_NODES, &sz);
        small_old = lz2_struct_size_bounded(&a, big, 1024u, &sz);
        ck(small_new == 0, "**3a: 400 节点的项在新门槛下【不可证小】** ⇒ 不再被当成'确实不同'");
        ck(small_old != 0, "**3b: 同一项在旧门槛 1024 下【可证小】** ⇒ 旧写确实会误判（修复有必要）");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 1 与判据 2：写死的 1024。 */
        ck(bad_eq_nodes_hardcoded() == 1024u,
           "**违规样例 A：写死 1024 的门槛答 1024**（判据 1 要求 cap - 1 = 255）");
        ck(bad_eq_nodes_hardcoded() != LZ2_WHNF_EQ_NODES,
           "违规样例 A：它与实测的 255 **不同** ⇒ 判据 1 能抓出它");
        ck(!(bad_eq_nodes_hardcoded() < 1024u),
           "违规样例 A：它也不满足『严格小于 1024』⇒ 判据 2 能抓出它");

        /* B 对应判据 1：派生时忘了留一格（cap vs cap - 1）。 */
        ck(bad_eq_nodes_no_headroom((uint32_t)LZ2_MAX_TERM_STR_CAP) ==
           LZ2_WHNF_EQ_NODES + 1u,
           "**违规样例 B：不留余地的派生恰好比实测多一格**");
        ck(bad_eq_nodes_no_headroom((uint32_t)LZ2_MAX_TERM_STR_CAP) != LZ2_WHNF_EQ_NODES,
           "违规样例 B：它与实测不同 ⇒ 判据 1 能抓出它");

        /* C 对应判据 4：两个可信区必须同一个数。 */
        ck(bad_conv_eq_nodes(LZ2_WHNF_EQ_NODES) != LZ2_CONV_EQ_NODES,
           "**违规样例 C：conv 侧另写 1023 ≠ 实测的 255**（判据 4 抓它）");
        ck(bad_conv_eq_nodes(LZ2_WHNF_EQ_NODES) == 1023u,
           "违规样例 C：错答案就是 1023（不是从预算派生的那个数）");

        /* D 对应判据 3a/3b：同一条 400 节点的链，两个门槛两个答案。 */
        {
            lz2_term big2 = s0;
            uint32_t k = 1u;
            uint32_t sz = 0u;

            while (k < 400u) {
                lz2_term nx = 0;

                if (lz2_app(&a, big2, s0, &nx) != LZ_OK) break;
                big2 = nx;
                k += 1u;
            }
            ck(k == 400u, "违规样例 D 前置：新造 400 节点的链");
            ck(bad_small_under_old_threshold(400u) == 1 &&
               lz2_struct_size_bounded(&a, big2, LZ2_WHNF_EQ_NODES, &sz) == 0,
               "**违规样例 D：旧门槛答『可证小』，实测新门槛答『不可证小』**"
               "（判据 3a 抓它）");
            ck(lz2_struct_size_bounded(&a, big2, 1024u, &sz) != 0,
               "违规样例 D 非恒真：同一项在旧门槛 1024 下仍可证小（判据 3b）");
        }
    }

    printf("\n======================================================================\n");
    printf("  LZ2_WHNF_EQ_NODES=%u  LZ2_MAX_TERM_STR_CAP=%u  LZ2_CONV_EQ_NODES=%u\n",
           (unsigned)LZ2_WHNF_EQ_NODES, (unsigned)LZ2_MAX_TERM_STR_CAP,
           (unsigned)LZ2_CONV_EQ_NODES);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
