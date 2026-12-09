/* test_table_owner_identity.c - a table carries the ARENA that opened it (audit #699 D-2)
 *
 * *
 * `lz2_fill` 的注释说 `mark` 是"**唯一**能防'把别的 arena 的表拿过来填'"的检查 —— **那是假的**。
 * `mark` 只是**应用侧建表时的 `ntbl` 快照**，不含 arena 身份。两个**新** arena 都给 `mark = 0`，于是：
 *
 *     Y \u4e0a\u5efa\u8868\uff08`mark=0, head=1`\uff09\u586b\u8fdb X \u21d2 **`LZ_OK`**\uff0c\u65b0\u8868\u5143 `next=1` \u88ab\u5f53\u6210 **X** \u7684\u4e0b\u6807\u89e3\u91ca
 *     \u21d2 **\u6df7\u94fe**\uff1a`len_ex` \u62a5\u957f\u5ea6 2\uff0c\u5374\u8de8\u8d8a\u4e24\u4e2a arena \u7684\u8868\u5143
 *
 * R706 \u7684\u4fee\u6cd5\uff1a`lz2_table` \u589e\u52a0 `owner`\uff08\u5efa\u8868/\u89c6\u56fe\u65f6\u5199\u5165\uff09\uff0c`lz2_fill` **\u5148**\u5224 `owner != a` \u21d2 `BAD_REF`\u3002
 *
 * ## \u5224\u636e
 *
 *   1  **\u5b8c\u5168\u91cd\u73b0\u5ba1\u6838\u7684\u5f62\u72b6**\uff1aX\u3001Y \u90fd\u65b0\u5efa\uff08\u4e24\u8fb9 `ntbl` \u76f8\u540c\uff09\uff0cY \u7684\u8868\u586b\u8fdb X \u21d2 **`LZ_E_BAD_REF`**
 *   2  \u540c\u4e00 arena \u7684\u8868\u7167\u65e7\u53ef\u586b\uff08\u4fee\u6cd5\u4e0d\u80fd\u628a\u6b63\u5e38\u7528\u6cd5\u4e5f\u62d2\u6389\uff09
 *   3  **\u9648\u65e7** mark\uff08`mark > ntbl`\uff09\u4ecd\u62d2 \u2014\u2014 \u4e24\u9053\u95f8\u5404\u7ba1\u5404\u7684\u4e8b
 *   4  `mark == SIZE_MAX`\uff08\u4ece\u672a\u5efa\u8868 / \u5df2 discard\uff09\u4ecd\u62d2
 *   5  \u89c6\u56fe\uff08`lz2_table_view`\uff09\u5e26\u7740\u5b83\u81ea\u5df1\u7684\u8eab\u4efd\uff1a\u540c arena \u53ef\u586b\uff0c\u8de8 arena \u62d2
 *   6  \u8de8 arena \u62d2\u7edd\u540e\uff0c**\u76ee\u6807 arena \u4e00\u5b57\u672a\u52a8**\uff08`ntbl` \u4e0d\u53d8\uff09\u2014\u2014 \u62d2\u7edd\u5fc5\u987b\u53d1\u751f\u5728**\u5199\u4e4b\u524d**
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 * 四个错误实现，对应 `owner` / `mark` 两道闸分开之后的四种写错法：
 *   · A 只比 `mark`（R706 之前的样子）⇒ 判据 1 变红；
 *   · B 先写后判 ⇒ 判据 6 的 `ntbl` 不变变红；
 *   · C 只比 `owner`、不查陈旧 `mark` ⇒ 判据 3 变红；
 *   · D `lz2_table_view` 漏写 `owner` ⇒ 判据 5 的视图身份变红。
 */
#include "term.h"

#include <stdio.h>
#include <string.h>

#define AB (256u << 10)
#define BB (256u << 10)
#define TERM_CAP 2000u

static unsigned char g_ab[AB];
static unsigned char g_bb[BB];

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

/* 错误 A（R706 之前的 `lz2_fill`）：守卫只比 `mark`、不比 `owner`。
 * 两个新建 arena 的 `mark` 都是 0 ⇒ 跨 arena 填表被当成合法。 */
static lz2_err bad_fill_mark_only(int owner_matches, int mark_ok)
{
    (void)owner_matches;                        /* 缺陷：身份没被比 */
    return (mark_ok != 0) ? LZ_OK : LZ_E_BAD_REF;
}

/* 错误 B：先写后判 —— 拒绝发生在写之后，于是被拒的那次调用仍改动了目标
 * arena 的 `ntbl`（判据 6 要求"拒绝在写之前"）。 */
static uint32_t bad_ntbl_after_refusal(uint32_t ntbl_before)
{
    return ntbl_before + 1u;                    /* 缺陷：写没被推迟到检查之后 */
}

/* 错误 C：只比 `owner`、不查陈旧 `mark` —— 目标 arena 在建表之后回退过
 * 的陈旧表被接受（判据 3）。 */
static lz2_err bad_fill_owner_only(int owner_matches, int mark_stale)
{
    (void)mark_stale;                           /* 缺陷：陈旧没被判 */
    return (owner_matches != 0) ? LZ_OK : LZ_E_BAD_REF;
}

/* 错误 D：`lz2_table_view` 忘了写 `owner`（留空）。身份未知时该实现回落到
 * 旧的两道闸，于是"从 Y 开出的视图"能被填进 X（判据 5）。 */
static lz2_err bad_view_owner_unset(int owner_known, int mark_ok)
{
    if (owner_known == 0) return (mark_ok != 0) ? LZ_OK : LZ_E_BAD_REF;
    return LZ_E_BAD_REF;
}

int main(void)
{
    lz2_arena x, y;
    lz2_term s0x = 0, s1x = 0, s0y = 0;
    lz2_table tsrc, tnever;

    if (lz2_arena_init(&x, g_ab, sizeof g_ab, TERM_CAP) != LZ_OK) return 2;
    if (lz2_arena_init(&y, g_bb, sizeof g_bb, TERM_CAP) != LZ_OK) return 2;
    (void)lz2_sort(&x, 0u, &s0x);
    (void)lz2_sort(&x, 1u, &s1x);
    (void)lz2_sort(&y, 0u, &s0y);

    ck(x.ntbl == y.ntbl, "setup: both arenas start with the same ntbl (the shape where `mark` cannot tell them apart)");

    /* ---- 1: a table opened on Y must not be filled into X ---- */
    memset(&tsrc, 0, sizeof tsrc);
    ck(lz2_table_new(&y, &tsrc) == LZ_OK, "setup: table on Y");
    ck(lz2_fill(&y, &tsrc, (uint32_t)s0y) == LZ_OK, "setup: one entry on Y");
    {
        uint32_t ntbl_before = x.ntbl;
        lz2_err e = lz2_fill(&x, &tsrc, (uint32_t)s0x);
        printf("  cross-arena fill: err=%d(%s)  X.ntbl %u -> %u\n", (int)e, lz2_err_name(e),
               (unsigned)ntbl_before, (unsigned)x.ntbl);
        ck(e == LZ_E_BAD_REF, "**1: filling arena Y's table into arena X is refused** (was OK before R706)");
        ck(x.ntbl == ntbl_before, "6: and X was not touched (the refusal happens before the write)");
    }

    /* ---- 2: the normal usage still works ---- */
    {
        lz2_table ok;

        memset(&ok, 0, sizeof ok);
        ck(lz2_table_new(&x, &ok) == LZ_OK, "2: a table on X");
        ck(lz2_fill(&x, &ok, (uint32_t)s0x) == LZ_OK && lz2_fill(&x, &ok, (uint32_t)s1x) == LZ_OK,
           "2: **same-arena filling is untouched** (two entries accepted)");
        {
            uint32_t n = 0u;

            ck(lz2_table_len_ex(&x, ok, &n) == LZ_OK && n == 2u, "2: and the length reads 2");
        }
    }

    /* ---- 3/4: the old guards still work ---- */
    {
        lz2_table st;

        memset(&st, 0, sizeof st);
        ck(lz2_table_new(&x, &st) == LZ_OK, "setup: stale-mark table");
        st.mark = (size_t)x.ntbl + 5u;            /* pretend the arena rewound after the table was made */
        ck(lz2_fill(&x, &st, (uint32_t)s0x) == LZ_E_BAD_REF, "3: a STALE mark is still refused");

        memset(&tnever, 0, sizeof tnever);
        tnever.mark = (size_t)-1;
        tnever.owner = &x;
        ck(lz2_fill(&x, &tnever, (uint32_t)s0x) == LZ_E_BAD_REF, "4: mark == SIZE_MAX is still refused");
    }

    /* ---- 5: a view carries its own identity ---- */
    {
        lz2_table base;
        lz2_table view;

        memset(&base, 0, sizeof base);
        ck(lz2_table_new(&x, &base) == LZ_OK && lz2_fill(&x, &base, (uint32_t)s0x) == LZ_OK,
           "setup: base table with one entry");
        view = lz2_table_view(&x, base.head);
        ck(lz2_fill(&x, &view, (uint32_t)s1x) == LZ_OK, "5: a view from X can be filled on X");
        {
            lz2_table vy = lz2_table_view(&y, base.head);

            ck(lz2_fill(&x, &vy, (uint32_t)s1x) == LZ_E_BAD_REF,
               "5: **a view from Y cannot be filled on X** (identity travels with the view)");
        }
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_table t2;
        uint32_t nb;
        lz2_err e2;

        /* 在 X 上再演一遍判据 1 的跨 arena 填表（并顺带量判据 6 的 ntbl）。 */
        memset(&t2, 0, sizeof t2);
        ck(lz2_table_new(&y, &t2) == LZ_OK && lz2_fill(&y, &t2, (uint32_t)s0y) == LZ_OK,
           "违规样例前置：Y 上再开一张表并填一元");
        nb = x.ntbl;
        e2 = lz2_fill(&x, &t2, (uint32_t)s0x);

        /* A 对应判据 1：正确答 BAD_REF，"只比 mark"答 LZ_OK。 */
        ck(bad_fill_mark_only(0, 1) == LZ_OK,
           "**违规样例 A：只比 mark 的守卫让跨 arena 填表答 LZ_OK**（判据 1 要求 BAD_REF）");
        ck(bad_fill_mark_only(0, 1) != e2,
           "违规样例 A：它与实测答案 BAD_REF **不同** ⇒ 判据 1 能抓出它");
        ck(bad_fill_mark_only(1, 0) == LZ_E_BAD_REF,
           "违规样例 A 非恒真：陈旧 mark 它仍拒（判据 3 那一半是对的）");

        /* B 对应判据 6：拒绝之后目标 arena 的 ntbl 必须一字未动。 */
        ck(x.ntbl == nb,
           "违规样例 B 前置：实测拒绝之后 X 的 ntbl 一字未动（判据 6）");
        ck(bad_ntbl_after_refusal(nb) == nb + 1u,
           "**违规样例 B：先写后判的实现在拒绝时仍把 ntbl 加 1**（判据 6 要求不变）");
        ck(bad_ntbl_after_refusal(nb) != x.ntbl,
           "违规样例 B：它与实测的 ntbl **不同** ⇒ 判据 6 能抓出它");

        /* C 对应判据 3：陈旧 mark（mark > ntbl）。 */
        ck(bad_fill_owner_only(1, 1) == LZ_OK,
           "**违规样例 C：只比 owner 的守卫让陈旧 mark 通过**（判据 3 要求 BAD_REF）");
        ck(bad_fill_owner_only(1, 1) != LZ_E_BAD_REF,
           "违规样例 C：它与实测答案 BAD_REF **不同** ⇒ 判据 3 能抓出它");

        /* D 对应判据 5：视图必须自带身份；不带时该实现按旧闸放行。 */
        ck(bad_view_owner_unset(0, 1) == LZ_OK,
           "**违规样例 D：视图不带身份的实现在跨 arena 视图上答 LZ_OK**（判据 5 要求 BAD_REF）");
        ck(bad_view_owner_unset(0, 1) != LZ_E_BAD_REF,
           "违规样例 D：它与实测答案 BAD_REF **不同** ⇒ 判据 5 能抓出它");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}