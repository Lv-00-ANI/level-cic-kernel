/* test_cic_auto_fix.c - the AUTO Fix (R = wf = 0) must be liftable and keep its sentinel *
 * `refs` legally stores 0 for R and wf: the AUTO form. Before R305 `rw_fix` rejected any 0 field,
 * so a Fix containing a free Var could not be lifted at all -- and before R302 the closed-term scan
 * hid that by claiming the term was closed (so it was never lifted either, silently unshifted).
 *
 * The criterion: the lift succeeds, the two zeros SURVIVE as zeros, and the free Var in F moves.
 *
 * 违规样例（文件末尾的 `bad_lift_*` 三件套，断言"错误实现给出的是别的答案"）：
 *   ↯ 反向变异实测：`src/rewrite.c` 的 `rw_fix` 把 `R` / `wf` 的 0 也当坏引用
 *     （R305 之前的形状）⇒ `lz2_lift` 返回 `LZ_E_BAD_REF` ⇒ 本文件第 2 条断言红。
 *   ↯ 另两个模型：闭性扫描误报"闭"（R302，lift 被静默跳过）、哨兵被折叠成真实项。
 */
#include "subst.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static int g_pass = 0, g_fail = 0;

static void ck(int c, const char *w)
{
    if (c) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", w);
        g_fail += 1;
    }
}

static lz2_term srt(lz2_level l) { lz2_term t = 0; (void)lz2_sort(&g_a, l, &t); return t; }
static lz2_term var_(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }

static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    return t;
}

/* --- 违规样例：R305 / R302 之前的两个**错误实现**（只被末尾的对照用到） --- */

/*  错误 A（R305 之前）：`rw_fix` 把任何 0 字段都当坏引用
 *  ⇒ AUTO 档的 `Fix`（`R = wf = 0`）根本不能被 lift。
 *  正确形态：只有 `A` / `P` / `F` 的 0 才是坏引用；`R` / `wf` 的 0 是 AUTO 哨兵。 */
static int bad_lift_accepts(uint32_t r, uint32_t wf)
{
    return r != (uint32_t)LZ2_TERM_NONE && wf != (uint32_t)LZ2_TERM_NONE;
}

/*  错误 B（R302 之前）：闭性扫描对含自由 Var 的 `Fix` 报"闭"
 *  ⇒ `lz2_lift` 走闭项短路，整项原样返回，自由 Var **静默不位移**。 */
static int bad_lift_is_closed(void)
{
    return 1;
}

/*  错误 C：lift 顺手把 AUTO 哨兵"补个默认值"折叠成真实项
 *  ⇒ "the AUTO sentinel survives" 那条会拿到别的值。 */
static lz2_term bad_lift_field(uint32_t f, lz2_term dflt)
{
    return (f == (uint32_t)LZ2_TERM_NONE) ? dflt : (lz2_term)f;
}

int main(void)
{
    lz2_term v[5], fx = 0, lifted = 0, s0;

    printf("the AUTO Fix survives a lift\n");
    printf("================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    s0 = srt(0u);

    /* A = S0, R = 0 (AUTO), wf = 0 (AUTO), P = S0, F = Var 0 (free, so lift must act) */
    v[0] = s0;
    v[1] = LZ2_TERM_NONE;
    v[2] = LZ2_TERM_NONE;
    v[3] = s0;
    v[4] = var_(0u);
    ck(lz2_fix(&g_a, tbl(v, 5u), &fx) == LZ_OK, "the AUTO Fix is built");

    ck(lz2_lift(&g_a, fx, 1u, &lifted) == LZ_OK,
       "**lift accepts it** (before R305 this was a named BAD_REF)");
    ck(lifted != LZ2_TERM_NONE, "and produced a term");

    {
        lz2_table r2;
        lz2_term k5[5];
        uint32_t i;
        int ok = 1;

        ck(lz2_try_fix_refs(&g_a, lifted, &r2) == LZ_OK, "the lifted term is still a Fix");
        for (i = 0u; i < 5u; i += 1u) {
            if (lz2_table_get(&g_a, r2, i, &k5[i]) != LZ_OK) ok = 0;
        }
        ck(ok, "its fields can be read back");
        ck(k5[1] == LZ2_TERM_NONE && k5[2] == LZ2_TERM_NONE,
           "**the AUTO sentinel survives** (R and wf are still 0)");
        ck(k5[4] != v[4], "**the free Var in F was shifted** (a different node)");
        /* lift only shifts FREE vars, so the closed leaves A and P are unchanged -- and
         * "unchanged" here means the SAME handle, because a closed subtree is not rebuilt. */
        ck(k5[0] == v[0] && k5[3] == v[3],
           "the closed fields A and P keep their handles (only the free Var moved)");
    }

    /* ---- 违规样例：三种错误实现都必须给出**可区分的错答案** ---- */
    {
        uint32_t budget = 4096u;
        int closed = lz2_term_is_closed(&g_a, fx, 0u, &budget);
        lz2_term again = 0;
        lz2_table r3;
        lz2_term f1 = 0;

        /*  前提：内核自己的闭性扫描必须看见 F 里的自由 Var。
         *  否则 lift 会走闭项短路，"F 里的自由 Var 被位移"就无从谈起。 */
        ck(closed == 0, "对照前提：`lz2_term_is_closed` 必须说这个 AUTO Fix **不闭**");

        /*  错误 B：报"闭" ⇒ 与实测相反 ⇒ lift 会整项原样返回（R302 的形态：
         *  自由 Var 静默不位移）。 */
        ck(bad_lift_is_closed() != closed,
           "**变异对照 B（R302）**：闭性误报成真 ⇒ lift 被整体跳过（自由 Var 不动）；"
           "实测闭性 = 0，正确实现会真的位移");

        /*  错误 A：0 字段当坏引用 ⇒ 拒绝构造。判据 2 要求 lift 必须 LZ_OK。 */
        ck(bad_lift_accepts((uint32_t)LZ2_TERM_NONE, (uint32_t)LZ2_TERM_NONE) == 0 &&
           lz2_lift(&g_a, fx, 1u, &again) == LZ_OK,
           "**变异对照 A（R305）**：把 R/wf 的 0 当坏引用 ⇒ 拒绝 lift（错答案 BAD_REF）；"
           "实测 lift 返回 LZ_OK");

        /*  错误 C：哨兵被折叠成 Sort 0 ⇒ 判据 4 的期望值（NONE）被换成一个真实项。 */
        ck(lz2_try_fix_refs(&g_a, lifted, &r3) == LZ_OK &&
           lz2_table_get(&g_a, r3, (uint32_t)LZ2_FIX_R, &f1) == LZ_OK &&
           f1 == (uint32_t)LZ2_TERM_NONE,
           "对照前提：读回 lifted 的 R 字段 == NONE");
        ck(bad_lift_field(f1, s0) != f1 && bad_lift_field(f1, s0) == (uint32_t)s0,
           "**变异对照 C**：把 AUTO 哨兵折叠成 Sort 0 ⇒ R 字段不再等于 NONE；"
           "实测 R 仍是 NONE（判据 4 能抓出这个折叠）");
    }

    printf("\n================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}