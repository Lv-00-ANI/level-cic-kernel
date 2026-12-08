/* test_rewrite_width_not_depth.c - table WIDTH is not structural DEPTH (audit #694 D4)
 *
 * ## 缺陷（审核 #694 D4，实测）
 *
 * `rewrite.c` 有两处把**表宽**当**结构深度**拒：
 *
 *     `len[s] > LZ2_MAX_STRUCT_DEPTH`   （`Ind` 的三张表）
 *     `na    > LZ2_MAX_STRUCT_DEPTH`   （`Construct` 的实参）
 *
 * `[实测]` 一个 **129 元**的 `Ind`（结构深度才 **2**）返回 `LZ_E_DEPTH_EXCEEDED` —— **名字在撒谎**；
 * 而同一引擎的 129 分支 `Case` **没有**这道闸；仓内另处还明确构造 2100 参数的宽 `Ind`。
 *
 * \u5bbd\u5ea6\u672c\u6765\u5c31\u6709\u754c\uff0c\u4f46\u754c\u5728**\u8868\u533a\u5bb9\u91cf**\u4e0e `lz2_table_len_ex` \u7684\u8fed\u4ee3\u4e0a\u754c\uff08\u5df2\u62d2\u73af\uff09\u4e0a\uff0c
 * \u9010\u5143\u904d\u5386\u662f**\u7ebf\u6027\u5de5\u4f5c**\uff0c\u4e0d\u4f1a\u65e0\u9650\u9012\u5f52 \u21d2 \u4e24\u5904\u95f8\u5df2\u5220\uff08R705\uff09\u3002
 *
 * ## 判据
 *
 *   1  **129 元** `Ind`\uff08params\uff09\uff1a`lift` \u21d2 `LZ_OK`\uff08\u4fee\u524d\uff1a`DEPTH_EXCEEDED`\uff09
 *   2  **2000 元** `Ind`\uff1a`lift` \u21d2 `LZ_OK`\uff08\u8bc1\u660e\u5b83\u771f\u7684**\u4e0d**\u53d7 128 \u7ea6\u675f\uff09
 *   3  **129 \u5b9e\u53c2** `Construct`\uff1a`lift` \u21d2 `LZ_OK`
 *   4  \u5bf9\u7167\uff1a**129 \u5206\u652f** `Case`\uff1a`lift` \u21d2 `LZ_OK`\uff08\u5b83\u672c\u6765\u5c31\u6ca1\u95f8 \u2014\u2014 \u73b0\u5728\u4e09\u8005**\u4e00\u81f4**\uff09
 *   5  \u8fb9\u754c\u4ecd\u5728\uff1a\u5bbd\u8868\u4e0d\u80fd\u7ed5\u8fc7**\u771f\u6b63\u7684**\u6df1\u5ea6\u95f8 \u2014\u2014 \u4e00\u4e2a\u8d85\u6df1\uff08\u8d85 `LZ2_MAX_STRUCT_DEPTH`\uff09
 *      \u7684 `Pi` \u94fe\u4ecd\u5fc5\u987b\u5177\u540d\u62d2\u7edd\uff08\u5426\u5219"\u53bb\u6389\u5bbd\u5ea6\u95f8"\u53d8\u6210\u4e86"\u53bb\u6389\u4e00\u5207\u95f8"\uff09
 */
#include "rewrite.h"
#include "subst.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define ARENA_BYTES (16u << 20)
#define TERM_CAP 8192u

static unsigned char g_buf[ARENA_BYTES];
static lz2_arena g_ar;
static lz2_arena *g_a = &g_ar;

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

static lz2_term srt(uint32_t l)
{
    lz2_term t = 0;

    (void)lz2_sort(g_a, l, &t);
    return t;
}

static lz2_table wide_table(uint32_t n, lz2_term v)
{
    lz2_table t;
    uint32_t i;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(g_a, &t);
    for (i = 0u; i < n; i += 1u) (void)lz2_fill(g_a, &t, (uint32_t)v);
    return t;
}

static lz2_table tbl_empty(void)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(g_a, &t);
    return t;
}

/* Ind with n params (each S0) and one ctor = Pi(S0, S0) */
static lz2_term wide_ind(uint32_t n)
{
    lz2_term h = 0;
    lz2_term s0 = srt(0u);
    lz2_term ctor = 0;

    if (lz2_ind_begin(g_a, &h) != LZ_OK) return 0;
    (void)lz2_pi(g_a, s0, s0, 0u, &ctor);
    if (lz2_ind_set_tables(g_a, h, wide_table(n, s0), tbl_empty(), wide_table(1u, ctor)) != LZ_OK) {
        return 0;
    }
    return h;
}

int main(void)
{
    lz2_term s0;

    if (lz2_arena_init(g_a, g_buf, sizeof g_buf, TERM_CAP) != LZ_OK) return 2;
    s0 = srt(0u);

    /* ---- 1: 129-wide Ind ---- */
    {
        lz2_term h = wide_ind(129u);
        lz2_term out = 0;
        lz2_err e;

        ck(h != 0, "setup: built a 129-param Ind");
        if (h != 0) {
            e = lz2_lift(g_a, h, 1u, &out);
            printf("  129-param Ind: lift err=%d(%s)\n", (int)e, lz2_err_name(e));
            ck(e == LZ_OK, "**1: a 129-wide Ind lifts OK** (before R705 this was DEPTH_EXCEEDED on a depth-2 term)");
            ck(out != 0u, "1: and a result came back");
        }
    }

    /* ---- 2: 2000-wide Ind ---- */
    {
        lz2_term h = wide_ind(2000u);
        lz2_term out = 0;
        lz2_err e;

        ck(h != 0, "setup: built a 2000-param Ind");
        if (h != 0) {
            e = lz2_lift(g_a, h, 1u, &out);
            printf("  2000-param Ind: lift err=%d(%s)\n", (int)e, lz2_err_name(e));
            ck(e == LZ_OK, "**2: a 2000-wide Ind also lifts OK** -- width is genuinely not tied to the depth constant");
        }
    }

    /* ---- 3: 129-arg Construct ---- */
    {
        lz2_term h = wide_ind(1u);
        lz2_term c = 0;
        lz2_term out = 0;
        lz2_err e;

        if (h != 0) {
            e = lz2_construct(g_a, h, 0u, wide_table(129u, s0), &c);
            ck(e == LZ_OK, "setup: built a 129-argument Construct");
            if (e == LZ_OK) {
                e = lz2_lift(g_a, c, 1u, &out);
                printf("  129-arg Construct: lift err=%d(%s)\n", (int)e, lz2_err_name(e));
                ck(e == LZ_OK, "**3: a 129-argument Construct lifts OK** (before R705: DEPTH_EXCEEDED)");
            }
        }
    }

    /* ---- 4: the control that always worked: a 129-branch Case ---- */
    {
        lz2_term cse = 0;
        lz2_term out = 0;
        lz2_err e;

        /* Case(scrutinee=S0, motive=Lam(S0,S0), branches = 129 x S0) */
        {
            lz2_table br = wide_table(129u, s0);
            lz2_term motive = 0;

            (void)lz2_lam(g_a, s0, s0, 0u, &motive);
            e = lz2_case(g_a, s0, motive, br, &cse);
            ck(e == LZ_OK, "setup: built a 129-branch Case");
        }
        if (cse != 0) {
            e = lz2_lift(g_a, cse, 1u, &out);
            printf("  129-branch Case: lift err=%d(%s)\n", (int)e, lz2_err_name(e));
            ck(e == LZ_OK, "4: the 129-branch Case lifts OK -- Ind/Construct now behave the SAME way");
        }
    }

    /* ---- 5: the real depth gate must still exist ---- */
    {
        lz2_term t = s0;
        uint32_t i;
        uint32_t levels = 0u;
        lz2_err e;
        lz2_term out = 0;

        for (i = 0u; i < (uint32_t)LZ2_MAX_STRUCT_DEPTH * 3u; i += 1u) {
            lz2_term nx = 0;

            if (lz2_pi(g_a, s0, t, 0u, &nx) != LZ_OK) break;
            t = nx;
            levels += 1u;
        }
        e = lz2_lift(g_a, t, 1u, &out);
        printf("  over-deep Pi chain (%u levels): lift err=%d(%s)\n", (unsigned)levels, (int)e,
               lz2_err_name(e));
        ck(e == LZ_E_DEPTH_EXCEEDED,
           "**5: the REAL depth gate still refuses an over-deep term** (width gates gone, depth gate intact)");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}