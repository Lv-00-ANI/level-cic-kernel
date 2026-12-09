/* test_rewrite_width_not_depth.c - table WIDTH is not structural DEPTH (audit #694 D4)
 *
 * *
 * `rewrite.c` 有两处把**表宽**当**结构深度**拒：
 *
 *     `len[s] > LZ2_MAX_STRUCT_DEPTH`   （`Ind` 的三张表）
 *     `na    > LZ2_MAX_STRUCT_DEPTH`   （`Construct` 的实参）
 *
 * 实测 一个 **129 元**的 `Ind`（结构深度才 **2**）返回 `LZ_E_DEPTH_EXCEEDED` —— **名字在撒谎**；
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
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *  四个错误实现：前三个是同一类"**看错了量**"（宽度被当成深度），第四个是它的逆错误
 *  （修宽度时把真正的深度闸也一起删了）：
 *    · `bad_ind_width_gated`     `Ind` 三张表各一道宽度闸（R705 之前的样子）⇒ 判据 1/2 抓它；
 *    · `bad_ctor_args_gated`     同一道闸套到 `Construct` 的实参个数上 ⇒ 判据 3 抓它；
 *    · `bad_case_branches_gated` 把闸"统一"到 `Case` 的分支表（这道闸从来不存在）⇒ 判据 4 抓它；
 *    · `bad_depth_gate_refuses`  任何深度都放行（真深度闸被删）⇒ 判据 5 抓它。
 *
 *  ↯ 反向变异实测：`build/mutB-b11.json` 记了 `src/rewrite.c` 上加回两道宽度闸的变异。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：表宽被当成结构深度 —— `Ind` 的三张表各一道 `> LZ2_MAX_STRUCT_DEPTH` 闸
 * （R705 之前的样子）。
 *   · 说得通的理由："这么大的表，遍历会太深/太慢"；
 *   · 答什么：129 元 `Ind`（结构深度才 2）被答成 `LZ_E_DEPTH_EXCEEDED`；
 *     2000 元那个更糟 —— 连"2 就够"的形状都被拒。 */
static int bad_ind_width_gated(uint32_t params_len, uint32_t ctors_len)
{
    return (params_len > (uint32_t)LZ2_MAX_STRUCT_DEPTH ||
            ctors_len > (uint32_t)LZ2_MAX_STRUCT_DEPTH) ? 1 : 0;
}

/* 错误 B：同一道闸套到 `Construct` 的实参个数上（"实参多 = 深"）。
 *   · 答什么：129 个实参的构造子被拒；判据 3 要 `LZ_OK` ⇒ 抓它。 */
static int bad_ctor_args_gated(uint32_t nargs)
{
    return (nargs > (uint32_t)LZ2_MAX_STRUCT_DEPTH) ? 1 : 0;
}

/* 错误 C：把宽度闸"统一"到 `Case` 的分支表上 —— 而这道闸从来不存在。
 *   · 说得通的理由："三处应该一致"（对，但一致的方向是**去掉闸**，不是加给 Case）；
 *   · 答什么：129 分支 `Case` 被拒；判据 4（对照组）要 `LZ_OK` ⇒ 抓它。 */
static int bad_case_branches_gated(uint32_t nbranches)
{
    return (nbranches > (uint32_t)LZ2_MAX_STRUCT_DEPTH) ? 1 : 0;
}

/* 错误 D：修 R705 时把**真正的**深度闸也一起删掉（"宽度都不是深度，深度就更不是"）。
 *   · 答什么：超深 `Pi` 链（比 `LZ2_MAX_STRUCT_DEPTH` 还深）被答成 OK ——
 *     "去掉宽度闸"于是变成了"去掉一切闸"。判据 5 要 `DEPTH_EXCEEDED` ⇒ 抓它。 */
static int bad_depth_gate_refuses(uint32_t depth)
{
    (void)depth;
    return 0;                                /* 缺陷：任何深度都放行 */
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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");

    /* A 对应判据 1/2：表宽被当成结构深度。 */
    {
        lz2_term h1 = wide_ind(129u);
        lz2_term h2 = wide_ind(2000u);
        lz2_term o1 = 0, o2 = 0;
        lz2_err e1 = LZ_E_INTERNAL, e2 = LZ_E_INTERNAL;

        if (h1 != 0) e1 = lz2_lift(g_a, h1, 1u, &o1);
        if (h2 != 0) e2 = lz2_lift(g_a, h2, 1u, &o2);
        ck(h1 != 0 && h2 != 0, "违规样例 A 的 setup：129 元与 2000 元的 Ind 都建出来了");
        ck(bad_ind_width_gated(129u, 1u) == 1,
           "**违规样例 A：把表宽当结构深度的 Ind 闸** ⇒ 129 元 Ind（真实深度 2）被答成 "
           "DEPTH_EXCEEDED；而判据 1 实测是 LZ_OK ⇒ 抓它");
        ck(e1 == LZ_OK && bad_ind_width_gated(129u, 1u) == 1,
           "违规样例 A：129 元 Ind 的 lift 实测确实是 LZ_OK");
        ck(e2 == LZ_OK && bad_ind_width_gated(2000u, 1u) == 1,
           "违规样例 A：2000 元 Ind 也实测 LZ_OK，而宽度闸仍然答拒绝 ⇒ 判据 2 抓它");
        ck(bad_ind_width_gated(128u, 1u) == 0 && bad_ind_width_gated(129u, 1u) == 1,
           "违规样例 A 非恒真：分界恰在 128/129（在 128 那一侧两条实现一致）");
        printf("  违规样例 A：129 元 lift err=%d，2000 元 lift err=%d；宽度闸答 1 / 1\n",
               (int)e1, (int)e2);
    }

    /* B 对应判据 3：同一道闸套到 `Construct` 的实参个数上。 */
    {
        lz2_term hi = wide_ind(1u);
        lz2_term c = 0, o3 = 0;
        lz2_err e3 = LZ_E_INTERNAL;

        if (hi != 0) {
            e3 = lz2_construct(g_a, hi, 0u, wide_table(129u, s0), &c);
            if (e3 == LZ_OK) e3 = lz2_lift(g_a, c, 1u, &o3);
        }
        ck(bad_ctor_args_gated(129u) == 1,
           "**违规样例 B：同一道宽度闸套到 Construct 的实参个数上** ⇒ 129 个实参被拒；"
           "判据 3 要 LZ_OK ⇒ 抓它");
        ck(e3 == LZ_OK && bad_ctor_args_gated(129u) == 1,
           "违规样例 B：实测 129 实参 Construct 的 lift 是 LZ_OK");
        ck(bad_ctor_args_gated(128u) == 0,
           "违规样例 B 非恒真：128 个实参上旧闸门也放行（差一在 128/129 之间）");
        printf("  违规样例 B：129 实参 Construct 的 lift err=%d；宽度闸答 1\n", (int)e3);
    }

    /* C 对应判据 4：把闸"统一"到 `Case` 的分支表（这道闸从来不存在）。 */
    {
        lz2_table br = wide_table(129u, s0);
        lz2_term motive = 0, cse = 0, o4 = 0;
        lz2_err e4;

        (void)lz2_lam(g_a, s0, s0, 0u, &motive);
        e4 = lz2_case(g_a, s0, motive, br, &cse);
        if (e4 == LZ_OK) e4 = lz2_lift(g_a, cse, 1u, &o4);
        ck(bad_case_branches_gated(129u) == 1,
           "**违规样例 C：把宽度闸\"统一\"到 Case 的分支表** ⇒ 129 分支被拒；"
           "判据 4（对照组）要 LZ_OK ⇒ 抓它");
        ck(e4 == LZ_OK && bad_case_branches_gated(129u) == 1,
           "违规样例 C：实测 129 分支 Case 的 lift 是 LZ_OK（它本来就没闸）");
        printf("  违规样例 C：129 分支 Case 的 lift err=%d；宽度闸答 1\n", (int)e4);
    }

    /* D 对应判据 5：真正的深度闸被一起删掉。 */
    {
        lz2_term t = s0, o5 = 0;
        uint32_t i;
        uint32_t levels = 0u;
        lz2_err e5;

        for (i = 0u; i < (uint32_t)LZ2_MAX_STRUCT_DEPTH * 3u; i += 1u) {
            lz2_term nx = 0;

            if (lz2_pi(g_a, s0, t, 0u, &nx) != LZ_OK) break;
            t = nx;
            levels += 1u;
        }
        e5 = lz2_lift(g_a, t, 1u, &o5);
        printf("  违规样例 D：%u 层 Pi 链 lift err=%d；\"任何深度都放行\"的实现答 0\n",
               (unsigned)levels, (int)e5);
        ck(bad_depth_gate_refuses(levels) == 0,
           "**违规样例 D：连真正的深度闸一起删掉** ⇒ 超深 Pi 链被答成 OK，"
           "而不是 DEPTH_EXCEEDED");
        ck(e5 == LZ_E_DEPTH_EXCEEDED && bad_depth_gate_refuses(levels) == 0,
           "违规样例 D：实测超深 Pi 链是 E-DEPTH_EXCEEDED ⇒ 判据 5 抓它");
        ck(levels >= (uint32_t)LZ2_MAX_STRUCT_DEPTH && levels > 0u,
           "违规样例 D 非恒真：链确实建到超过文档上限（否则\"放行\"与实测会重合）");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}