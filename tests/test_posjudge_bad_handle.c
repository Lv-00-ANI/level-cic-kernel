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
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   三个错误实现，分别对应这条缺陷的"源头、出口、闸门"三处：
 *     · `bad_range_only_verdict` 只查范围的包装 ⇒ Sort 句柄答 POS_OK（判据 2 红）；
 *     · `bad_pos_to_err`         唯一转换点只把 NEGATIVE 当错 ⇒ UNKNOWN 静默通过
 *                                （判据 2/3/4 的 UNKNOWN 全被转成成功）；
 *     · `bad_guard`              句柄闸门用 `>` 而不是 `>=` 且不验形状 ⇒ NONE 与
 *                                边界值被放行（判据 3/4 红）。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A（修复前的包装）：只查"arena 非空 + 句柄在范围内"，然后把句柄原样传下去。
 * 内部的出现性判定对无法解析的句柄答"确定不出现"（一个确定的结论）⇒ POS_OK。
 * 判据 2 要求"指向 Sort 的句柄 ⇒ UNKNOWN"。 */
static lz2_pos_result bad_range_only_verdict(int in_range)
{
    return (in_range != 0) ? LZ2_POS_OK : LZ2_POS_UNKNOWN;   /* 缺陷：形状未验 */
}

/* 错误 B：唯一的转换点写成"只把 NEGATIVE 变成错" ⇒ UNKNOWN（判不了）静默通过。
 * 判据 2/3/4 的结论全是 UNKNOWN；这样写它们全都变成 LZ_OK。 */
static lz2_err bad_pos_to_err(lz2_pos_result r)
{
    return (r == LZ2_POS_NEGATIVE) ? LZ_E_BAD_REF : LZ_OK;   /* 缺陷：UNKNOWN 被放过 */
}

/* 错误 C：句柄闸门写成 `raw > 上界`（而不是 `>=`），且没有"必须解析成一个 Ind"
 * 这一条 ⇒ NONE(0) 与边界值都被放行。判据 3/4 要求 UNKNOWN。 */
static lz2_pos_result bad_guard(uint32_t raw)
{
    if (raw > 0x7FFFFFFFu) return LZ2_POS_UNKNOWN;           /* 缺陷：`>` 而不是 `>=` */
    return LZ2_POS_OK;
}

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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：判据 2 —— 一个在范围内、但不是 Ind 的句柄。 */
        ck(bad_range_only_verdict(1) == LZ2_POS_OK,
           "**违规样例 A：只查范围的包装把 Sort 句柄报成 POS_OK**（判据 2 要求 UNKNOWN）");
        ck(bad_range_only_verdict(1) != LZ2_POS_UNKNOWN,
           "违规样例 A：即与判据 2 的拒绝侧不同 ⇒ 判不了被折到了接受侧");
        ck(bad_range_only_verdict(0) == LZ2_POS_UNKNOWN,
           "违规样例 A 非恒真：越界句柄它仍答 UNKNOWN（判据 3 那一半是对的）");

        /* B：唯一的转换点 —— 只有 POS_OK 能变成 LZ_OK。 */
        ck(bad_pos_to_err(LZ2_POS_UNKNOWN) == LZ_OK,
           "**违规样例 B：转换点只认 NEGATIVE ⇒ 判不了(UNKNOWN)被转成成功**"
           "（判据 2/3/4 的结论全是 UNKNOWN）");
        ck(lz2_pos_to_err(LZ2_POS_UNKNOWN) == LZ_E_BAD_REF,
           "对照（真值锚）：实测转换点把 UNKNOWN 转成 BAD_REF");
        ck(bad_pos_to_err(LZ2_POS_UNKNOWN) != lz2_pos_to_err(LZ2_POS_UNKNOWN),
           "违规样例 B：即与实测的转换结果不同 ⇒ P-59 的\"只有 OK 能过\"被削弱");
        ck(bad_pos_to_err(LZ2_POS_NOT_POSITIVE) == LZ_OK &&
           lz2_pos_to_err(LZ2_POS_NOT_POSITIVE) == LZ_E_BAD_REF,
           "违规样例 B：非严格正(NOT_POSITIVE)也被它放过，而实测转换点是 BAD_REF");
        ck(bad_pos_to_err(LZ2_POS_OK) == lz2_pos_to_err(LZ2_POS_OK),
           "违规样例 B 非恒真：OK ⇒ OK 这一半是对的");

        /* C：判据 3/4 —— NONE 与边界值都必须落在拒绝侧。 */
        ck(bad_guard((uint32_t)LZ2_TERM_NONE) == LZ2_POS_OK,
           "**违规样例 C：NONE(0) 句柄穿过只查上界的闸门 ⇒ POS_OK**（判据 4 要求 UNKNOWN）");
        ck(bad_guard((uint32_t)LZ2_TERM_NONE) != LZ2_POS_UNKNOWN,
           "违规样例 C：即与判据 4 的拒绝不同");
        ck(bad_guard(0x7FFFFFFFu) == LZ2_POS_OK,
           "**违规样例 C：上界差一（`>` 而不是 `>=`）让边界句柄穿过闸门**"
           "（实测闸门在这一值上就拒绝）");
        ck(bad_guard(0xFFFFFFFEu) == LZ2_POS_UNKNOWN,
           "违规样例 C 非恒真：越界句柄它仍答 UNKNOWN（判据 3 那一半是对的）");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
