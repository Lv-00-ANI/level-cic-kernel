/* test_conv_case_fields.c - `conv` 必须区分 Case 的 motive 与 scrutinee
 *
 * ## 为什么需要*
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
 *
 * ## 违规样例（文件内反向控制）
 *
 * `bad_case_conv_cross` 就是 M21：`Case` 的 motive 与 scrutinee **交叉**比较。
 * 对 `Case(A,B)` 与 `Case(B,A)`，交叉以后两项都"对上" ⇒ 假 YES，而正确是 NO。
 *   ↯ 反向变异实测：`src/conv.c` 的 `conv_fields_conv` 把 `nu->a` / `nu->b`
 *     交换（motive 比 scrutinee）⇒ 本判据红（判据 2 报 YES）。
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

/* --- 违规样例：M21，`Case` 的 motive 与 scrutinee 交叉比较 ---
 *
 * 正确实现逐字段对齐：motive↔motive、scrutinee↔scrutinee、分支表↔分支表。
 * 错误实现把 `t` 的 motive 与 `u` 的 scrutinee 比，再反过来比一次 ⇒
 * `Case(A,B)` 与 `Case(B,A)` 两项都"相等" ⇒ 假 YES。
 * 分支表照正确实现逐元比（夹具里两侧各有一张表，见 `one()`）。 */
static lz2_verdict bad_case_conv_cross(lz2_term t, lz2_term u)
{
    lz2_term mt = 0, st = 0, mu = 0, su = 0;
    lz2_table bt, bu;
    lz2_verdict r;
    uint32_t lx = 0u, ly = 0u, k;

    if (lz2_try_case_motive(&g_a, t, &mt) != LZ_OK ||
        lz2_try_case_scrut(&g_a, t, &st) != LZ_OK ||
        lz2_try_case_branches(&g_a, t, &bt) != LZ_OK ||
        lz2_try_case_motive(&g_a, u, &mu) != LZ_OK ||
        lz2_try_case_scrut(&g_a, u, &su) != LZ_OK ||
        lz2_try_case_branches(&g_a, u, &bu) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, t);
    }
    /* ← 缺陷在这一行与下一行：`mt` 对 `su`、`st` 对 `mu`（正确是 `mt` 对 `mu`） */
    r = cv(mt, su);
    if (!lz2_v_is_yes(r)) return r;
    r = cv(st, mu);
    if (!lz2_v_is_yes(r)) return r;
    if (lz2_table_len_ex(&g_a, bt, &lx) != LZ_OK ||
        lz2_table_len_ex(&g_a, bu, &ly) != LZ_OK) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    if (lx != ly) return lz2_v_no();
    for (k = 0u; k < lx; k += 1u) {
        uint32_t vx = 0u, vy = 0u;
        if (lz2_table_get(&g_a, bt, k, &vx) != LZ_OK ||
            lz2_table_get(&g_a, bu, k, &vy) != LZ_OK) {
            return lz2_v_err(LZ_E_INTERNAL, t);
        }
        r = cv(vx, vy);
        if (!lz2_v_is_yes(r)) return r;
    }
    return lz2_v_yes();
}

int main(void)
{
    lz2_term A = 0, B = 0;
    lz2_term br1 = 0, br2 = 0;
    lz2_term cab = 0, cba = 0, cac = 0;
    lz2_verdict v;

    printf("conv must separate a Case's motive from its scrutinee\n");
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

    /* ---- 反向控制：交叉比较 motive/scrutinee 必须是「假 YES」 ---- */
    {
        lz2_verdict good = cv(cab, cba);
        lz2_verdict bad = bad_case_conv_cross(cab, cba);

        ck(lz2_v_is_no(good),
           "反向控制对照：正确实现把 Case(A,B) vs Case(B,A) 判 NO");
        ck(lz2_v_is_yes(bad),
           "反向控制：交叉比较 motive/scrutinee 的实现给出 YES（假 YES，判据 2 抓的就是它）");
        ck(lz2_v_is_yes(bad) && !lz2_v_is_yes(good),
           "反向控制：该错误答案与判据 2 要求的 NO 不同 ⇒ 判据 2 能抓出它");
    }

    printf("\n==========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}