/* test_struct_size_bound_real.c - `limit` is the SIZE bound, not the stack budget (audit #699 C-2)
 *
 * *
 * `lz2_struct_size_bounded` 里写着 `if (limit == 0u || limit > LZ2_STRUCT_SIZE_MAX) return 0;`。
 * `[\u5b9e\u6d4b]` \u4e8e\u662f\u95ee"\u8fd9\u4e2a **3 \u8282\u70b9**\u7684\u9879\u662f\u5426 \u2264 **5000**\uff1f"\u5f97\u5230 **0** \u2014\u2014 \u4e00\u4e2a**\u672a\u6587\u6863\u5316\u7684\u524d\u7f6e\u6761\u4ef6**\uff1a
 * `limit > 1024` \u65f6\u5bf9**\u4efb\u4f55**\u9879\u90fd\u62a5"\u4e0d\u80fd\u6d4b"\u3002\u5728\u6811\u8c03\u7528\u70b9\u6070\u597d\u90fd\u4f20 1024\uff08\u4eca\u5929\u65e0\u5bb3\uff09\uff0c\u4f46\u90a3\u662f**\u5de7\u5408**\u3002
 *
 * R708\uff1a`limit` \u4ecd\u4e3a**\u5c3a\u5bf8\u4e0a\u754c**\uff1b`cap`\uff08\u672c\u51fd\u6570\u7684\u6808\u5bb9\u91cf\uff09\u88ab\u94b3\u5230 `LZ2_STRUCT_SIZE_MAX`\u3002
 *
 * ## \u5224\u636e
 *
 *   1  **3 \u8282\u70b9\u9879 + `limit = 5000` \u21d2 1\uff0c`n == 3`**\uff08\u4fee\u524d\uff1a0 \u2014\u2014 C-2 \u7684\u539f\u5f62\uff09
 *   2  \u540c\u4e00\u9879 + `limit = 1024` \u21d2 1\uff0c`n == 3`\uff08\u5728\u6811\u8c03\u7528\u70b9\u7684\u90a3\u4e2a\u503c\u7167\u65e7\u5bf9\uff09
 *   3  **\u4e0a\u754c\u662f\u771f\u7684**\uff1a`limit == \u5c3a\u5bf8` \u21d2 1\uff1b`limit == \u5c3a\u5bf8 - 1` \u21d2 0
 *   4  \u53c2\u6570\u8fb9\u754c\uff1a`limit == 0` \u21d2 0\uff1b`out_n == NULL` \u21d2 0\uff1b`NONE`/\u8d8a\u754c \u21d2 0
 *   5  **\u8868\u5143\u8ba1\u5165\u5c3a\u5bf8**\uff1a\u5e26\u8868\u7684\u6784\u9020\u5b50\u7684\u5c3a\u5bf8 > \u5b83\u7684\u76f4\u63a5\u5b50\u9879\u6570
 *   6  **\u6808\u9884\u7b97\u7684\u8bda\u5b9e\u8fb9\u754c**\uff1a\u5bbd\u5ea6/\u6df1\u5ea6\u8d85\u8fc7\u6808\u5bb9\u91cf\u7684\u9879 \u21d2 0\uff08"\u9884\u7b97\u5185\u6d4b\u4e0d\u4e86"\uff0c\u4e0d\u662f\u8c0e\u8a00\uff09
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 * 四个错误实现，对应 `limit` / `cap` 分工的四种写错法：
 *   · A 把 `limit` 当栈容量（R708 的原缺陷）⇒ 判据 1 变红；
 *   · B 上界差一格（`>=` 写成越界判据）⇒ 判据 3 变红；
 *   · C 只数节点、不数表元 ⇒ 判据 5 变红；
 *   · D 无视栈预算（"宽表当然能测"）⇒ 判据 6 变红。
 * 每个都断言错答案、它与实测不同，并配一半正确的非恒真对照。
 */
#include "term.h"

#include <stdio.h>
#include <string.h>

#define AB (8u << 20)
#define TERM_CAP 8192u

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

static lz2_term srt(const lz2_arena *a, uint32_t l)
{
    lz2_term t = 0;

    (void)lz2_sort((lz2_arena *)a, l, &t);
    return t;
}

static lz2_table tbl1(lz2_arena *a, lz2_term v)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(a, &t);
    (void)lz2_fill(a, &t, (uint32_t)v);
    return t;
}

static lz2_table tblempty(lz2_arena *a)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(a, &t);
    return t;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A（R708 修法前的原代码）：把 `limit` 当成"本函数的栈容量"，
 * `limit > 1024` 直接答"测不了"。于是"3 节点的项是否 ≤ 5000"被答成 0。 */
static int bad_limit_is_stack_budget(uint32_t limit)
{
    if (limit == 0u || limit > 1024u) return 0;   /* 缺陷：limit 不是尺寸上界 */
    return 1;
}

/* 错误 B：上界差一格 —— 越界判据写成 `cnt >= limit`（应为 `cnt > limit`），
 * 于是 `limit == 尺寸` 的项被答成"越过上界"。 */
static int bad_bound_off_by_one(uint32_t size, uint32_t limit)
{
    return (size < limit) ? 1 : 0;                /* 缺陷：应为 size <= limit */
}

/* 错误 C：只数节点、不数表元 —— `Ind` 的三张表一点都不计入尺寸，
 * 于是 `Ind` 的尺寸不会大于同等节点数的 `App`。 */
static uint32_t bad_ind_size_nodes_only(uint32_t ind_node_count)
{
    return ind_node_count;                        /* 缺陷：表元没有计入 */
}

/* 错误 D：无视栈预算 —— "宽表当然也能测"，于是对 2000 元的参数表答 1，
 * 而真实实现答 0（"预算内测不了"的诚实边界）。 */
static int bad_ignores_stack_budget(uint32_t table_width, uint32_t stack_cap)
{
    (void)stack_cap;                              /* 缺陷：栈容量没参与判断 */
    return (table_width < 5000u) ? 1 : 0;
}

int main(void)
{
    lz2_arena a;
    lz2_term s0, s1, app3, ind;

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, TERM_CAP) != LZ_OK) return 2;
    s0 = srt(&a, 0u);
    s1 = srt(&a, 1u);
    (void)lz2_app(&a, s0, s0, &app3);        /* App(S0,S0) = 3 nodes */

    /* ---- 1/2: the C-2 shape ---- */
    {
        uint32_t n = 0u;

        ck(lz2_struct_size_bounded(&a, app3, 5000u, &n) == 1 && n == 3u,
           "**1: a 3-node term with limit = 5000 => 1, n = 3** (before R708: 0, for ANY term)");
        n = 0u;
        ck(lz2_struct_size_bounded(&a, app3, 1024u, &n) == 1 && n == 3u,
           "2: the in-tree callers' value (1024) still works");
    }

    /* ---- 3: the bound is real ---- */
    {
        uint32_t n = 0u;

        ck(lz2_struct_size_bounded(&a, app3, 3u, &n) == 1 && n == 3u, "3: limit == size => 1");
        n = 0u;
        ck(lz2_struct_size_bounded(&a, app3, 2u, &n) == 0, "3: **limit == size - 1 => 0** (the bound bites)");
    }

    /* ---- 4: parameter edges ---- */
    {
        uint32_t n = 0u;

        ck(lz2_struct_size_bounded(&a, app3, 0u, &n) == 0, "4: limit == 0 => 0");
        ck(lz2_struct_size_bounded(&a, app3, 100u, NULL) == 0, "4: out_n == NULL => 0");
        ck(lz2_struct_size_bounded(&a, LZ2_TERM_NONE, 100u, &n) == 0, "4: NONE => 0");
        ck(lz2_struct_size_bounded(&a, (lz2_term)0x00FFFFFFu, 100u, &n) == 0, "4: out-of-range => 0");
    }

    /* ---- 5: table elements count toward the size ---- */
    {
        uint32_t n_ind = 0u;
        uint32_t n_app = 0u;

        (void)lz2_ind(&a, tbl1(&a, s0), tbl1(&a, s1), tbl1(&a, s0), &ind);
        ck(lz2_struct_size_bounded(&a, ind, 1024u, &n_ind) == 1, "5: an Ind measures within 1024");
        ck(lz2_struct_size_bounded(&a, app3, 1024u, &n_app) == 1, "5: (the App too)");
        printf("  Ind size=%u  App size=%u\n", (unsigned)n_ind, (unsigned)n_app);
        ck(n_ind > n_app, "5: **an Ind with three tables is larger than App(S0,S0)** -- table cells are counted");
    }

    /* ---- 6: the stack budget's honest 0 ---- */
    {
        lz2_term widest = 0;
        uint32_t n = 0u;
        int r;

        /* a Construct with 2000 leaf args: the node graph is small but the TABLE is wide */
        if (lz2_construct(&a, ind, 0u, tblempty(&a), &widest) == LZ_OK) {
            lz2_table wide;

            memset(&wide, 0, sizeof wide);
            (void)lz2_table_new(&a, &wide);
            {
                uint32_t i;

                for (i = 0u; i < 2000u; i += 1u) (void)lz2_fill(&a, &wide, (uint32_t)s0);
            }
            if (lz2_construct(&a, ind, 0u, wide, &widest) == LZ_OK) {
                r = lz2_struct_size_bounded(&a, widest, 5000u, &n);
                printf("  2000-arg Construct: size_bounded(limit=5000) => %d (n=%u)\n", r, (unsigned)n);
                ck(r == 0,
                   "**6: a table wider than the stack budget => 0** -- an honest 'cannot measure', not a lie");
            }
        }
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        uint32_t n1 = 0u, n3 = 0u, ni = 0u;

        /* A 对应判据 1：limit = 5000 时正确答 1（尺寸上界），旧写法答 0。 */
        ck(bad_limit_is_stack_budget(5000u) == 0,
           "**违规样例 A：把 limit 当栈容量的实现把 limit=5000 答 0**（判据 1 要求 1）");
        ck(bad_limit_is_stack_budget(5000u) !=
           lz2_struct_size_bounded(&a, app3, 5000u, &n1),
           "违规样例 A：它与实测答案 1 **不同** ⇒ 判据 1 能抓出它");
        ck(bad_limit_is_stack_budget(1024u) == 1,
           "违规样例 A 非恒真：limit=1024 这一侧它是对的（判据 2）");

        /* B 对应判据 3：limit == 尺寸（3）时正确答 1，差一格的写法答 0。 */
        ck(bad_bound_off_by_one(3u, 3u) == 0,
           "**违规样例 B：上界差一格的实现把 limit == 尺寸 答 0**（判据 3 要求 1）");
        ck(bad_bound_off_by_one(3u, 3u) != lz2_struct_size_bounded(&a, app3, 3u, &n3),
           "违规样例 B：它与实测答案 1 **不同** ⇒ 判据 3 能抓出它");
        ck(bad_bound_off_by_one(3u, 2u) == 0,
           "违规样例 B 非恒真：limit == 尺寸 - 1 两侧都是 0（判据 3 后半）");

        /* C 对应判据 5：Ind 的三张表各 1 元，尺寸 = 1 个节点 + 3 个表元。
         * "只数节点"的模型停在 1，差的那 3 就是表元。 */
        ck(lz2_struct_size_bounded(&a, ind, 1024u, &ni) == 1 && ni > 1u,
           "违规样例 C 前置：Ind 可测，且尺寸大于『只有一个节点』");
        ck(ni == bad_ind_size_nodes_only(1u) + 3u,
           "**违规样例 C：只数节点的模型给 1，实测比它多 3（三张表的表元）**"
           "（判据 5 的 n_ind > n_app 抓出它）");

        /* D 对应判据 6：宽表超过栈预算 ⇒ 诚实答 0。 */
        {
            lz2_term widest2 = 0;
            lz2_table wide;
            uint32_t i;
            uint32_t n6 = 0u;
            int r6;

            memset(&wide, 0, sizeof wide);
            (void)lz2_table_new(&a, &wide);
            for (i = 0u; i < 2000u; i += 1u) (void)lz2_fill(&a, &wide, (uint32_t)s0);
            ck(lz2_construct(&a, ind, 0u, wide, &widest2) == LZ_OK,
               "违规样例 D 前置：2000 元宽表的 Construct");
            r6 = lz2_struct_size_bounded(&a, widest2, 5000u, &n6);
            ck(r6 == 0 && bad_ignores_stack_budget(2000u, 1024u) == 1,
               "**违规样例 D：无视栈预算的实现对 2000 元宽表答 1，而实测答 0**"
               "（判据 6：『预算内测不了』必须如实报告）");
            ck(bad_ignores_stack_budget(2000u, 1024u) != r6,
               "违规样例 D：即错误答案与实测答案 **不同** ⇒ 判据 6 能抓出它");
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}