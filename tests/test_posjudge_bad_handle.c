/* test_posjudge_bad_handle.c - 坏句柄不得被报成"可以接受"
 *
 * ## 缺陷
 *
 * `lz2_check_positivity_backfilled` 原先只校验 `a == NULL` 与句柄范围，
 * 然后直接把句柄传下去。而内部的出现性判定对**无法解析的句柄**返回
 * `LZ2_POL_ABSENT` —— 一个**确定**的结论（"这个类型不出现"）。
 * 于是一个在范围内但不是归纳节点的句柄会得到 **POS_OK**。
 *
 * 方向与全文政策相反：判不了应当落在**拒绝侧**（UNKNOWN），不是接受侧。
 *
 * ## 判据
 *
 *   1  合法 Ind ⇒ 仍是 POS_OK（修复不得影响正常路径）
 *   2  **指向 Sort 的句柄 ⇒ UNKNOWN**（不是 POS_OK）
 *   3  **越界句柄 ⇒ UNKNOWN**
 *   4  **NONE 句柄 ⇒ UNKNOWN**
 *   5  反向控制：构造一个"只查范围"的错误包装，断言它会把 #2 的情形报成 POS_OK
 *      —— 这样本条判据本身是可证伪的
 */
#include "posjudge.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(40000u)];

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

/* 反向控制：修复前，Sort 句柄与 Ind 句柄都得到 POS_OK；修复后两者必须不同。
 * 不重建错误包装（那需要内部宏），而是直接断言这个差异 —— 若修复被撤销，它立刻变假。 */

static lz2_term mk_ind(void)
{
    lz2_term ctor = 0, s0 = 0, h = 0;
    lz2_table params, ctors, empty;

    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_pi(&g_a, s0, s0, 0u, &ctor);
    memset(&params, 0, sizeof params);
    (void)lz2_table_new(&g_a, &params);
    (void)lz2_fill(&g_a, &params, (uint32_t)s0);
    memset(&ctors, 0, sizeof ctors);
    (void)lz2_table_new(&g_a, &ctors);
    (void)lz2_fill(&g_a, &ctors, (uint32_t)ctor);
    memset(&empty, 0, sizeof empty);
    (void)lz2_table_new(&g_a, &empty);
    if (lz2_ind_begin(&g_a, &h) != LZ_OK) return 0;
    if (lz2_ind_set_tables(&g_a, h, params, empty, ctors) != LZ_OK) return 0;
    return h;
}

int main(void)
{
    lz2_term ind, s0 = 0;

    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, 40000u) != LZ_OK) return 2;

    ind = mk_ind();
    ck(ind != 0, "setup: 一个合法的 Ind");
    ck(lz2_check_positivity_backfilled(&g_a, ind) == LZ2_POS_OK,
       "**1: 合法 Ind ⇒ POS_OK**（修复不得影响正常路径）");

    ck(lz2_sort(&g_a, 0u, &s0) == LZ_OK, "setup: 一个 Sort 节点");
    ck(lz2_check_positivity_backfilled(&g_a, s0) == LZ2_POS_UNKNOWN,
       "**2: 指向 Sort 的句柄 ⇒ UNKNOWN**（不是 POS_OK）");

    ck(lz2_check_positivity_backfilled(&g_a, (lz2_term)0xFFFFFFFEu) == LZ2_POS_UNKNOWN,
       "**3: 越界句柄 ⇒ UNKNOWN**");
    ck(lz2_check_positivity_backfilled(&g_a, LZ2_TERM_NONE) == LZ2_POS_UNKNOWN,
       "**4: NONE 句柄 ⇒ UNKNOWN**");

    /* 反向控制：修复前两者同为 POS_OK ⇒ 本条会失败。 */
    ck(lz2_check_positivity_backfilled(&g_a, s0) != lz2_check_positivity_backfilled(&g_a, ind),
       "**5: 反向控制 —— Sort 句柄与 Ind 句柄的结果必须不同**（修复前两者同为 POS_OK）");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
