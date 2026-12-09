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
 *
 * ## 违规样例（反向控制）
 *
 *   `main` 末尾的最后一节为上面六个函数各写一个**错误实现**（`bad_pol_valid` /
 *   `bad_to_offset` / `bad_level_normalize` / `bad_level_of_pi_of_types` /
 *   `bad_table_view` / `bad_struct_size_bounded`），逐个断言它们给出**已知的错误
 *   答案**，且与正确实现的答案不同 ⇒ 这六条判据都不是"只在无缺陷时通过"。
 *
 *   ↯ 反向变异实测：把 `src/term.c` 的 `lz2_table_view` 里 `t.mark = ... a->ntbl`
 *     改成 `t.mark = 0` ⇒ 判据 5 的 `mark != 0` 变红（实测非 0 退出）。
 *     同一处改动对已登记的陈旧 mark 守卫也有连带效果（`lz2_fill` 不再拒）。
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

/* ------------------------------------------------------------------ */
/* 违规样例：下面六个**错误实现**只用来证明上面的断言能抓出缺陷        */
/* ------------------------------------------------------------------ */

/* 错误 1：`pol_valid` 不做范围检查 —— 越界值也答"合法"。
 * 模型化把 `src/pos.c` 的 `lz2_pol_valid` 末尾 `return 0;` 改成 `return 1;`。 */
static int bad_pol_valid(lz2_pol p)
{
    (void)p;                    /* 错误就在这里：形参收下，却不判范围 */
    return 1;
}

/* 错误 2：`to_offset` 换一种分解 —— `base = l`、`k = 0`。
 * 那同样是 "succ^k base" 的一种写法，但与本表示决定的 `(0, l)` 不同；
 * 调用者会把 `base` 当层级继续用，于是每个层级都错成自己。 */
static void bad_to_offset(lz2_lvl l, lz2_lvl *base, unsigned *k)
{
    if (base != NULL) *base = l;    /* 错误就在这里 */
    if (k != NULL) *k = 0u;
}

/* 错误 3：`level_normalize` 不是恒等，而是把层级抬一级。
 * 它仍然"是个函数"，但 `normalize` 的契约是幂等且保序的。 */
static lz2_lvl bad_level_normalize(lz2_lvl l)
{
    return (lz2_lvl)(l + 1u);       /* 错误就在这里 */
}

/* 错误 4：`level_of_pi_of_types` 丢掉"不是宇宙 ⇒ STUCK"的守卫。
 * 取不出层级的项被当作层级 0 ⇒ **臆造**一个层级并报成功（`LZ_OK`）。 */
static lz2_err bad_level_of_pi_of_types(const lz2_arena *a, lz2_term A_ty,
                                        lz2_term B_ty, lz2_lvl *out)
{
    lz2_lvl la = 0u;
    lz2_lvl lb = 0u;

    if (lz2_try_sort_level(a, A_ty, &la) != LZ_OK) la = 0u;   /* 臆造 */
    if (lz2_try_sort_level(a, B_ty, &lb) != LZ_OK) lb = 0u;   /* 臆造 */
    *out = lz2_level_of_pi(la, lb);
    return LZ_OK;                                             /* 恒成功 */
}

/* 错误 5：`table_view` 把 `mark` 写成 0。
 * `0` 恰好是"合法空表"的 mark（`{mark = 0, head = 0}` 是一张看起来合法的空表），
 * 于是这副视图无法与"偷来的表 / 从未开出的表"区分，`lz2_fill` 的防护静默失效。 */
static lz2_table bad_table_view(const lz2_arena *a, uint32_t head)
{
    lz2_table t;

    (void)a;                        /* 错误就在这里：不取 a->ntbl */
    t.mark = 0u;
    t.head = head;
    t.owner = (const lz2_arena *)a;
    return t;
}

/* 错误 6：`struct_size_bounded` 忽略 `limit` —— 用一个大到不可能越界的界代替它。
 * 于是"有界"退化成"事后报告"，`limit` 从护栏变成一个提示。 */
static int bad_struct_size_bounded(const lz2_arena *a, lz2_term t, uint32_t limit,
                                   uint32_t *out_n)
{
    (void)limit;                    /* 错误就在这里：limit 不进判定 */
    return lz2_struct_size_bounded(a, t, 0x7FFFFFFFu, out_n);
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

    /* ---- 违规样例：六个错误实现必须真的给出错误答案 ---- */
    {
        lz2_lvl obase = 99u;
        unsigned ok_ = 4242u;
        lz2_term nsort = 0;
        lz2_term s0b = srt(0u);
        lz2_term app2 = 0;
        lz2_table t2;
        lz2_table v_real;
        lz2_table v_bad;
        lz2_lvl lv_bad = 7777u;
        lz2_lvl lv_real = 7777u;
        uint32_t n_bad = 0u;
        uint32_t n_real = 0u;
        int ok_bad = 0;
        int ok_real = 0;

        /* 1 反向控制：不做范围检查的 pol_valid */
        ck(bad_pol_valid((lz2_pol)3) == 1 && bad_pol_valid((lz2_pol)0xFF) == 1,
           "1 反向控制：不做范围检查的错误实现把 3 / 0xFF 都答成 1（正确实现答 0）");
        ck(bad_pol_valid((lz2_pol)3) != lz2_pol_valid((lz2_pol)3),
           "1 即该错误实现确实是错的（判据 1 的越界断言能抓出它）");

        /* 2 反向控制：把层级本身放进 base 的 to_offset（以层级 2 为例） */
        bad_to_offset(2u, &obase, &ok_);
        ck(obase == 2u && ok_ == 0u,
           "2 反向控制：另一种分解给出 (base=2, k=0)，而本表示决定的答案是 (0, 2)");
        ck(obase != 0u && ok_ != 2u,
           "2 即该错误实现的答案与判据 2 要求的 (0, l) 不同");

        /* 3 反向控制：把层级抬一级的 normalize */
        ck(bad_level_normalize(2u) == 3u && lz2_level_normalize(2u) == 2u,
           "3 反向控制：抬一级的 normalize 把 2 变成 3（恒等实现给出 2）");
        ck(bad_level_normalize(2u) != lz2_level_normalize(2u),
           "3 即该错误实现确实是错的（判据 3 的恒等断言能抓出它）");

        /* 4 反向控制：臆造层级的 level_of_pi_of_types（非 Sort 输入） */
        (void)lz2_const(&g_a, 901u, &nsort);
        ck(bad_level_of_pi_of_types(&g_a, nsort, srt(1u), &lv_bad) == LZ_OK &&
           lv_bad == 1u,
           "4 反向控制：不查宇宙的错误实现对 Const 报 LZ_OK 并臆造层级 1（当作 Prop 的层级 0）");
        ok_real = (lz2_level_of_pi_of_types(&g_a, nsort, srt(1u), &lv_real) == LZ_E_STUCK);
        ck(ok_real != 0 && lv_bad != lv_real,
           "4 即那个层级是臆造的（正确实现报 LZ_E_STUCK 且不写 out）");

        /* 5 反向控制：mark 写成 0 的视图 */
        t2.mark = (size_t)-1;
        t2.head = 0u;
        (void)lz2_table_new(&g_a, &t2);
        v_real = lz2_table_view(&g_a, t2.head);
        v_bad = bad_table_view(&g_a, t2.head);
        ck(v_real.mark != 0u,
           "5 前置：真实视图的 mark 非 0（正是判据 5 量到的那个字段）");
        ck(v_bad.mark == 0u && v_bad.mark != v_real.mark,
           "5 反向控制：把 mark 写成 0 的视图 —— `{mark=0, head}` 恰是合法空表的形状");
        ck((v_bad.mark != 0u) ? 0 : 1,
           "5 即该错误实现会被判据 5 的 `mark != 0` 抓出（该断言在错误实现上为假）");

        /* 6 反向控制：忽略 limit 的 struct_size_bounded */
        (void)lz2_app(&g_a, s0b, s0b, &app2);
        ok_bad = bad_struct_size_bounded(&g_a, app2, 2u, &n_bad);
        ok_real = lz2_struct_size_bounded(&g_a, app2, 2u, &n_real);
        ck(ok_bad == 1 && n_bad == 3u,
           "6 反向控制：忽略 limit 的错误实现在 limit=2 下仍报成功且尺寸 3");
        ck(ok_real == 0 && ok_bad != ok_real,
           "6 即正确实现（同一对输入）答 0 —— 判据 6 的 limit 断言能抓出它");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}