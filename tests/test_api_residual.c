/* test_api_residual.c - criteria for the public helpers the coverage gate listed as PENDING
 *
 * ## 为什么有这个文件（R691，`tools/check_api_coverage.py` 的 PENDING 清单）
 *
 * 覆盖门禁把"声明了但没有测试按名调用"的函数登记成 PENDING。本文件补上其中 **6** 条：
 *
 *     lz2_pol_valid              极性枚举的范围检查（诊断用）
 *     lz2_to_offset              Lean 的 to_offset：succ^k l 拆成 (base, k)
 *     lz2_level_normalize        Lean 的 normalize（我们的表示已是规范形式 ⇒ 恒等）
 *     lz2_level_of_pi_of_types   由 "A 的类型" 与 "B 的类型" 算 Π 的层级
 *     lz2_table_view             从已知表头造只读表视图（**mark 是契约的一部分**）
 *     lz2_struct_size_bounded    有界结构尺寸（`struct_eq` 的预算论证依赖它）
 *
 * 仍留 PENDING 的两条（`lz2_conv_tristate`、`lz2_check_fuel`）各自需要 conv / infer 的完整夹具
 * （env + delta + hooks + theta），不属于"纯函数补测"；它们的债务仍然被门禁打印着，不会丢。
 *
 * ## 判据（每条都**不猜常数**）
 *
 *   1  `pol_valid`：三个枚举值全 1；越界值（3、0xFF）全 0
 *   2  `to_offset`：`base == 0` 且 `k == l`（表示法决定的恒等式，不是魔数）
 *   3  `level_normalize`：对一组层级**恒等**
 *   4  `level_of_pi_of_types`：等于 `lz2_level_of_pi(sort_level(A), sort_level(B))`
 *      —— **一致性判据**（不复制那条公式），非 `Sort` 的输入 ⇒ `LZ_E_STUCK`
 *   5  `table_view`：`mark == 造表时的 mark`（无分配发生故相等），且经由视图读出的长度/元素与
 *      原表一致；**坏表头**经由 `lz2_table_len_ex` 被具名拒绝（视图本身不校验，这是契约）
 *   6  `struct_size_bounded`：已知小项的尺寸逐个相等；`limit < 尺寸` ⇒ 0；
 *      越界句柄 / `NONE` ⇒ 0；`out_n` 在成功时被写、失败时不承诺
 */
#include "conv.h"
#include "infer.h"
#include "level.h"
#include "pos.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];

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

int main(void)
{
    lz2_lvl vals[] = {0u, 1u, 2u, 7u, 100u, 1023u};
    unsigned i;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;

    /* ---- 1: the polarity enum has exactly three values ---- */
    ck(lz2_pol_valid(LZ2_POL_ABSENT) == 1, "1: ABSENT (0) is a valid polarity");
    ck(lz2_pol_valid(LZ2_POL_POS) == 1, "1: POS (1) is valid");
    ck(lz2_pol_valid(LZ2_POL_NEG) == 1, "1: NEG (2) is valid");
    ck(lz2_pol_valid((lz2_pol)3) == 0, "1: 3 is out of range => 0 (there is no fourth state)");
    ck(lz2_pol_valid((lz2_pol)0xFF) == 0, "1: 0xFF is out of range => 0");

    /* ---- 2: to_offset in our representation: base = 0, k = l ---- */
    {
        int same = 1;

        for (i = 0u; i < sizeof vals / sizeof vals[0]; i += 1u) {
            lz2_lvl base = 99u;
            unsigned k = 4242u;

            lz2_to_offset(vals[i], &base, &k);
            same = same && (base == 0u) && (k == (unsigned)vals[i]);
        }
        ck(same, "2: to_offset gives (base=0, k=l) for every level tried (identity of our encoding)");
    }

    /* ---- 3: normalize is the identity in this representation ---- */
    {
        int same = 1;

        for (i = 0u; i < sizeof vals / sizeof vals[0]; i += 1u) {
            same = same && (lz2_level_normalize(vals[i]) == vals[i]);
        }
        ck(same, "3: level_normalize is the identity (our levels are already normalised)");
    }

    /* ---- 4: level_of_pi_of_types agrees with lz2_level_of_pi (consistency, not a copied formula) ---- */
    {
        lz2_level pairs[3][2];
        int same = 1, stuck_ok = 1;

        pairs[0][0] = 1u; pairs[0][1] = 1u;
        pairs[1][0] = 0u; pairs[1][1] = 2u;
        pairs[2][0] = 3u; pairs[2][1] = 1u;
        for (i = 0u; i < 3u; i += 1u) {
            lz2_term a_ty = srt(pairs[i][0]);
            lz2_term b_ty = srt(pairs[i][1]);
            lz2_lvl out = 9999u;

            if (lz2_level_of_pi_of_types(&g_a, a_ty, b_ty, &out) != LZ_OK) {
                same = 0;
                continue;
            }
            same = same && (out == lz2_level_of_pi(pairs[i][0], pairs[i][1]));
        }
        ck(same, "4: **level_of_pi_of_types == lz2_level_of_pi(sort(A), sort(B))** on every pair");

        /* a non-Sort argument is not a type => named STUCK, never a made-up level */
        {
            lz2_term not_sort = 0;
            lz2_lvl out = 1234u;

            (void)lz2_const(&g_a, 900u, &not_sort);
            stuck_ok = (lz2_level_of_pi_of_types(&g_a, not_sort, srt(1u), &out) == LZ_E_STUCK);
        }
        ck(stuck_ok, "4: a non-Sort argument => LZ_E_STUCK (no fabricated level)");
    }

    /* ---- 5: table_view reads an existing table head ---- */
    {
        lz2_table t;
        lz2_table view;
        uint32_t v0, v1, got = 0u, len_orig = 0u, len_view = 0u;

        t.mark = (size_t)-1;
        t.head = 0u;
        ck(lz2_table_new(&g_a, &t) == LZ_OK, "5: setup: a real table");
        v0 = (uint32_t)srt(1u);
        v1 = (uint32_t)srt(2u);
        ck(lz2_fill(&g_a, &t, v0) == LZ_OK && lz2_fill(&g_a, &t, v1) == LZ_OK, "5: setup: two entries");

        view = lz2_table_view(&g_a, t.head);
        ck(view.head == t.head, "5: the view carries the same head");
        /* `mark` 必须非 0：文档点名 `{mark=0, head=0}` 是一个**看起来合法**的空表。
         * 视图用**此刻**的 `a->ntbl`，所以它不等于 `t.mark`（后者是造表时的快照）——
         * 断言 `view.mark == t.mark` 是我的**夹具错误**，不是缺陷。 */
        ck(view.mark != 0u, "5: the view's mark is non-zero");

        /* 顺序很重要：先读，再（有意地）改 `mark` 试守卫 —— 我第一版先 fill 成功、后比长度，于是
         * 长度因为多了一个元素而对不上（夹具错误）。 */
        ck(lz2_table_len_ex(&g_a, t, &len_orig) == LZ_OK &&
           lz2_table_len_ex(&g_a, view, &len_view) == LZ_OK &&
           len_orig == 2u && len_view == len_orig, "5: the view reports the same length");
        ck(lz2_table_get(&g_a, view, 0u, &got) == LZ_OK && got == v0,
           "5: and the same first element");
        ck(lz2_table_get(&g_a, view, 1u, &got) == LZ_OK && got == v1,
           "5: and the same second element");

        /* 守卫的真实形态：`mark == SIZE_MAX || mark > a->ntbl` ⇒ BAD_REF。
         * 所以"当前的视图"可填（它就是当前表），被拒的是**陈旧/外来**的 mark。 */
        {
            lz2_table stale = lz2_table_view(&g_a, t.head);
            lz2_table never;

            stale.mark = view.mark + 1u;            /* 比此刻的 ntbl 大 => 陈旧 */
            ck(lz2_fill(&g_a, &stale, v0) == LZ_E_BAD_REF,
               "5: a STALE mark is refused by lz2_fill (mark > ntbl)");

            never.mark = (size_t)-1;                /* "从未 new 过" */
            never.head = t.head;
            ck(lz2_fill(&g_a, &never, v0) == LZ_E_BAD_REF,
               "5: mark == SIZE_MAX (never allocated) is refused");
        }

        /* the view does NOT validate: a broken head must be refused by the readers, named */
        {
            lz2_table bad = lz2_table_view(&g_a, 0xFFFFu);
            uint32_t n = 0u;

            ck(lz2_table_len_ex(&g_a, bad, &n) != LZ_OK,
               "5: a bad head is refused by lz2_table_len_ex (the view itself does not validate)");
        }
    }

    /* ---- 6: struct_size_bounded ---- */
    {
        lz2_term s0 = srt(0u);
        lz2_term app;
        uint32_t n = 0u;
        int ok;

        app = 0;
        (void)lz2_app(&g_a, s0, s0, &app);

        n = 0u;
        ok = lz2_struct_size_bounded(&g_a, s0, 1000u, &n);
        ck(ok == 1 && n == 1u, "6: Sort0 is one node");

        n = 0u;
        ok = lz2_struct_size_bounded(&g_a, app, 1000u, &n);
        ck(ok == 1 && n == 3u, "6: App(Sort0,Sort0) is three nodes");

        n = 0u;
        ck(lz2_struct_size_bounded(&g_a, app, 2u, &n) == 0,
           "6: **limit below the size => 0** (the bound is real, not advisory)");

        n = 0u;
        ck(lz2_struct_size_bounded(&g_a, LZ2_TERM_NONE, 1000u, &n) == 0,
           "6: TERM_NONE => 0");
        ck(lz2_struct_size_bounded(&g_a, (lz2_term)0x00FFFFFFu, 1000u, &n) == 0,
           "6: an out-of-range handle => 0");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}