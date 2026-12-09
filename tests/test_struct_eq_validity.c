/* test_struct_eq_validity.c - invalid handles are NOT equal to themselves (audit #699 C-1)
 *
 * *
 * `lz2_struct_eq` 的 **identity 快路径在最前面**，先于有效性检查。于是：
 *
 *     `struct_eq(a, NONE, NONE) == 1`\u3001`struct_eq(a, \u8d8a\u754c, \u8d8a\u754c) == 1`\u3001`struct_eq(NULL, 5, 5) == 1`
 *
 * \u65b9\u5411\u662f**\u5047\u76f8\u7b49** \u2014\u2014 \u672c\u4ed3\u4e00\u8d2f\u7684\u53d6\u5411\u662f"\u5b81\u53ef\u6f0f\u5224\u4e5f\u4e0d\u8bef\u5224"\uff08\u89c1 `conv.h` \u7684 `[CV-RPI-SEM]`\uff09\uff0c\u6240\u4ee5\u8fd9\u4e00\u6761**\u9006\u7740**\u6765\u3002
 * \u4eca\u5929\u4e0d\u53ef\u8fbe\uff08`whnf` \u5148\u62d2\u574f\u53e5\u67c4\uff09\uff0c\u4f46\u4e0d\u53ef\u8fbe\u4e0d\u662f\u6b63\u786e\u6027\u3002
 *
 * **\u672c\u8f6e\u53d1\u73b0\u7684\u7b2c\u4e8c\u4ef6\uff08\u5ba1\u6838\u6ca1\u62a5\uff09**\uff1a\u4e24\u7248\u5bf9 `a == NULL` \u4e14 `x == y` **\u7ed9\u76f8\u53cd\u7b54\u6848** \u2014\u2014
 * \u5feb\u7248\u8fd4 1\uff08identity \u5728\u524d\uff09\u3001\u6162\u7248\u8fd4 0\uff08NULL \u5728\u524d\uff09\u3002\u5b83\u4eec\u662f**\u5bf9\u62cd**\u5173\u7cfb\uff0c\u800c\u90a3\u4e00\u683c\u6b63\u597d\u6ca1\u6709\u5224\u636e\u76d6\u5230\u3002
 *
 * R707 \u4fee\u6cd5\uff1a\u4e24\u7248\u6539\u6210**\u540c\u4e00\u4e2a\u524d\u7f6e\u5e8f\u5217** \u2014\u2014 `NULL` \u2192 `\u96f6/\u8d8a\u754c` \u2192 `identity`\u3002
 *
 * ## \u5224\u636e
 *
 *   1  `struct_eq(a, NONE, NONE) == 0`\uff08\u4fee\u524d\uff1a1\uff09
 *   2  `struct_eq(a, \u8d8a\u754c, \u8d8a\u754c) == 0`\uff08\u4fee\u524d\uff1a1\uff09
 *   3  `struct_eq(NULL, 5, 5) == 0`\uff08\u4fee\u524d\uff1a\u5feb\u7248 1\uff09
 *   4  `struct_eq(a, t, t) == 1` \u2014\u2014 **\u5408\u6cd5\u53e5\u67c4\u7684 identity \u7167\u65e7\u6210\u7acb**\uff08\u4fee\u6cd5\u4e0d\u80fd\u628a\u6b63\u5e38\u8def\u5f84\u4e5f\u7834\u574f\uff09
 *   5  **\u5bf9\u62cd**\uff1a\u4e0a\u9762\u6bcf\u4e00\u683c\uff0c`lz2_struct_eq` \u4e0e `lz2_struct_eq_slow` **\u7b54\u6848\u76f8\u540c**\uff08\u542b NULL+\u76f8\u7b49\u90a3\u4e00\u683c\uff09
 *   6  \u6709\u6548\u4f46\u4e0d\u540c\u7684\u9879 \u21d2 0\uff0c\u4e14\u4e24\u7248\u4e00\u81f4
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 * 四个错误实现，对应 R707 修法的四种写错法：编号前置序列里少一条
 * （identity 在前 / 漏 NULL）、把闸门收得过紧（identity 全关）、
 * 两版前置序列不一致（快版漏 NULL、慢版 NULL 在前）。
 * 它们分别让判据 1、3、4、5 变红；每条都写出错答案并断言它与实测不同，
 * 另有非恒真对照（合法 identity 那一半仍是对的）。
 */
#include "term.h"

#include <stdio.h>
#include <string.h>

#define AB (256u << 10)
#define TERM_CAP 2000u

static unsigned char g_buf[AB];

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

/* 错误 A（R707 修法前的快版）：identity 判断排在最前面，先于 NULL 与有效性
 * 检查。于是"两个无效句柄相等"——`NONE/NONE`、越界/越界——被判为相等。 */
static int bad_identity_first(int x_is_y, int x_valid)
{
    (void)x_valid;                              /* 缺陷：有效性没被查 */
    return (x_is_y != 0) ? 1 : 0;
}

/* 错误 B：查了有效性、也查了 identity，但**漏了 `a == NULL`** 这一条。
 * 于是一个空 arena 上"两个相等的句柄"被判相等（判据 3）。 */
static int bad_null_unchecked(int arena_is_null, int handles_equal)
{
    (void)arena_is_null;                        /* 缺陷：NULL arena 没被查 */
    return (handles_equal != 0) ? 1 : 0;
}

/* 错误 C：为了堵住假相等，把 identity 快路径**整条关掉** —— 方向过保守，
 * 合法句柄不再等于自己（判据 4）。 */
static int bad_no_identity(int x_is_y)
{
    (void)x_is_y;
    return 0;                                   /* 缺陷：正常路径也被破坏 */
}

/* 错误 D：只修好快版的一半 —— 快版漏了 NULL 闸，慢版仍把 NULL 放在最前
 * ⇒ 两版对 `(NULL, 5, 5)` 给出相反答案（判据 5 的对拍）。 */
static int bad_fast_null_missing(int arena_is_null, int handles_equal)
{
    (void)arena_is_null;
    return (handles_equal != 0) ? 1 : 0;
}

static int bad_slow_null_first(int arena_is_null, int handles_equal)
{
    if (arena_is_null != 0) return 0;
    return (handles_equal != 0) ? 1 : 0;
}

int main(void)
{
    lz2_arena a;
    lz2_term s0 = 0, s1 = 0, pi = 0;
    const lz2_term oob = (lz2_term)0x00FFFFFFu;

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, TERM_CAP) != LZ_OK) return 2;
    (void)lz2_sort(&a, 0u, &s0);
    (void)lz2_sort(&a, 1u, &s1);
    (void)lz2_pi(&a, s0, s1, 0u, &pi);

    /* ---- 1/2/3: invalid handles are not equal to themselves ---- */
    ck(lz2_struct_eq(&a, LZ2_TERM_NONE, LZ2_TERM_NONE) == 0,
       "**1: struct_eq(a, NONE, NONE) == 0** (before R707: 1 -- a false equality)");
    ck(lz2_struct_eq(&a, oob, oob) == 0,
       "**2: struct_eq(a, out-of-range, out-of-range) == 0** (before: 1)");
    ck(lz2_struct_eq(NULL, 5u, 5u) == 0,
       "**3: struct_eq(NULL, 5, 5) == 0** (before: the fast version said 1)");

    /* ---- 4: valid identity still holds ---- */
    ck(lz2_struct_eq(&a, pi, pi) == 1, "4: a VALID handle is still equal to itself");
    ck(lz2_struct_eq(&a, s0, s0) == 1, "4: (leaf too)");

    /* ---- 5: parity between the fast and the slow version, on every one of the above ---- */
    {
        struct {
            const lz2_arena *ar;
            lz2_term x;
            lz2_term y;
            const char *label;
        } cases[7];
        int same = 1;
        unsigned i;

        cases[0].ar = &a;    cases[0].x = LZ2_TERM_NONE; cases[0].y = LZ2_TERM_NONE; cases[0].label = "NONE,NONE";
        cases[1].ar = &a;    cases[1].x = oob;           cases[1].y = oob;           cases[1].label = "oob,oob";
        cases[2].ar = NULL;  cases[2].x = 5u;            cases[2].y = 5u;            cases[2].label = "NULL arena, 5,5";
        cases[3].ar = &a;    cases[3].x = pi;            cases[3].y = pi;            cases[3].label = "pi,pi";
        cases[4].ar = &a;    cases[4].x = s0;            cases[4].y = s0;            cases[4].label = "s0,s0";
        cases[5].ar = &a;    cases[5].x = s0;            cases[5].y = s1;            cases[5].label = "s0,s1";
        cases[6].ar = &a;    cases[6].x = pi;            cases[6].y = s0;            cases[6].label = "pi,s0";

        for (i = 0u; i < 7u; i += 1u) {
            int fastv = lz2_struct_eq(cases[i].ar, cases[i].x, cases[i].y);
            int slowv = lz2_struct_eq_slow(cases[i].ar, cases[i].x, cases[i].y);

            printf("  %-18s fast=%d slow=%d\n", cases[i].label, fastv, slowv);
            same = same && (fastv == slowv);
        }
        ck(same, "**5: the fast and slow versions agree on EVERY case** (incl. NULL arena with equal handles)");
    }

    /* ---- 6: valid but different => 0 in both ---- */
    ck(lz2_struct_eq(&a, s0, s1) == 0 && lz2_struct_eq_slow(&a, s0, s1) == 0,
       "6: two valid, different terms are unequal in both versions");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 1/2：无效句柄相等时正确答 0，"identity 在前"答 1。 */
        ck(bad_identity_first(1, 0) == 1,
           "**违规样例 A：identity 在前的实现把 (NONE, NONE) 答 1**（判据 1 要求 0）");
        ck(bad_identity_first(1, 0) != lz2_struct_eq(&a, LZ2_TERM_NONE, LZ2_TERM_NONE),
           "违规样例 A：它与实测答案 0 **不同** ⇒ 判据 1 能抓出它");
        ck(bad_identity_first(1, 1) == 1,
           "违规样例 A 非恒真：合法句柄的 identity 这一半仍是对的（判据 4）");

        /* B 对应判据 3：NULL arena + 相等句柄。 */
        ck(bad_null_unchecked(1, 1) == 1,
           "**违规样例 B：漏 NULL 闸的实现对 (NULL, 5, 5) 答 1**（判据 3 要求 0）");
        ck(bad_null_unchecked(1, 1) != lz2_struct_eq(NULL, 5u, 5u),
           "违规样例 B：它与实测答案 0 **不同** ⇒ 判据 3 能抓出它");

        /* C 对应判据 4：合法 identity 必须照旧成立。 */
        ck(bad_no_identity(1) == 0,
           "**违规样例 C：把 identity 整条关掉的实现把 (pi, pi) 答 0**（判据 4 要求 1）");
        ck(bad_no_identity(1) != lz2_struct_eq(&a, pi, pi),
           "违规样例 C：它与实测答案 1 **不同** ⇒ 判据 4 能抓出它");

        /* D 对应判据 5：两版对 (NULL, 5, 5) 必须同答；D 让快版答 1、慢版答 0。 */
        ck(bad_fast_null_missing(1, 1) == 1 && bad_slow_null_first(1, 1) == 0,
           "**违规样例 D：对 (NULL, 5, 5) 快版答 1、慢版答 0**（判据 5 的对拍会变红）");
        ck(bad_fast_null_missing(1, 1) != lz2_struct_eq(NULL, 5u, 5u),
           "违规样例 D：快版的答案与实测答案 0 **不同** ⇒ 判据 5 与判据 3 都能抓出它");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}