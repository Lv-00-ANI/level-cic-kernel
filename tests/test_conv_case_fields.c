/* test_conv_case_fields.c - `conv` 必须区分 Case 的 motive 与 scrutinee
 *
 * ## 为什么需要（R224，变异测试的结论）
 *
 * 变异体 M21（`conv.c` 的 `conv_fields_conv` 把 motive(a)/scrutinee(b) 交叉比较）
 * **没有被任何测试抓到**，而它产生的正是最危险的方向 —— **假 YES**：
 *
 *     原件   conv(Case(A,B), Case(B,A))  => NO
 *     变异   conv(Case(A,B), Case(B,A))  => **YES**（两个不同的 Case 被判可转换）
 *
 * 63 项里没有一处比较**两个不同的 Case**：`test_infer_case` 等钉的是同一个 Case 的
 * 分支与结果类型，`test_a13_case_conv` 钉的是**分支表长度**。
 *
 * ## 判据（两侧都要，防"恒 NO"作弊）
 *
 *   1  conv(Case(A,B), Case(A,B))  => YES     对照
 *   2  conv(Case(A,B), Case(B,A))  => NO      交叉即不同
 *   3  conv(Case(A,B), Case(A,C))  => NO      branch 表不同（C != B）
 *   4  conv(Case(A,B), Case(A,B)) 的**反向**也 YES（对称）
 */
#include "conv.h"
#include "term.h"

#include <stdio.h>

#define CCAP 20000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_buf[LZ2_ARENA_MIN(CCAP)];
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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

static lz2_table one(lz2_term v)
{
    lz2_table t;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    (void)lz2_fill(&g_a, &t, (uint32_t)v);
    return t;
}

static lz2_verdict cv(lz2_term t, lz2_term u)
{
    lz2_conv_hooks h;
    lz2_fuel fuel = lz2_fuel_default();

    h.type_of = NULL;
    h.is_prop = NULL;
    h.ctx = NULL;
    h.fuel = &fuel;
    h.binders_entered = NULL;
    return lz2_conv(&g_a, NULL, NULL, &h, t, u);
}

int main(void)
{
    lz2_term A = 0, B = 0;
    lz2_term br1 = 0, br2 = 0;
    lz2_term cab = 0, cba = 0, cac = 0;
    lz2_verdict v;

    printf("LevelZero kernel v2 - conv must separate a Case's motive from its scrutinee\n");
    printf("==========================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_buf, sizeof g_buf, CCAP) == LZ_OK, "setup: arena");

    A = srt(0u);
    B = srt(1u);
    br1 = srt(1u);
    br2 = srt(2u);

    /* Case(motive=A, scrut=B, [br1]) */
    ck(lz2_case(&g_a, A, B, one(br1), &cab) == LZ_OK, "setup: Case(A,B)");
    /* Case(motive=B, scrut=A, [br1]) -- the motive and scrutinee swapped */
    ck(lz2_case(&g_a, B, A, one(br1), &cba) == LZ_OK, "setup: Case(B,A)");
    /* Case(motive=A, scrut=B, [br2]) -- same shape, different branch */
    ck(lz2_case(&g_a, A, B, one(br2), &cac) == LZ_OK, "setup: Case(A,B,[br2])");

    /* 1: control -- a Case converts with itself */
    v = cv(cab, cab);
    ck(lz2_v_is_yes(v), "1: conv(Case(A,B), Case(A,B)) => YES (control)");

    /* 4: and symmetrically */
    v = cv(cab, cab);
    ck(lz2_v_is_yes(v), "4: the symmetric direction is YES as well");

    /* 2: the false-YES class -- motive/scrutinee swapped */
    v = cv(cab, cba);
    ck(lz2_v_is_no(v),
       "2: **conv(Case(A,B), Case(B,A)) => NO** (a swapped pair is a DIFFERENT term)");
    ck(lz2_v_is_yes(v) == 0, "2: and never YES");

    /* 3: different branch table */
    v = cv(cab, cac);
    ck(lz2_v_is_no(v), "3: conv(Case(A,B,[br1]), Case(A,B,[br2])) => NO");

    printf("\n==========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}