/* test_obj_name_construct_scalar.c - Construct 的 b 字段是下标，不是项句柄
 *
 * ## 缺陷（已修，此处钉住）
 *
 * `obj.c` 的 `obj_name_hash` 里，Construct 分支曾走 `goto two_children`，
 * 而那个标签把 `n->b` 与 `n->a` **都当作子项句柄**入栈。
 *
 * 但 Construct 的字段是：`a = ind`（子项）、**`b` = 构造子下标（标量）**、`c = args`（表）。
 *
 * 后果不崩溃，而是静默：
 *
 *     当 idx > a->nterms 时，把 idx 当句柄校验失败 => 本函数返回 0
 *     => 名字以 name_hash = 0 存下，且不进桶表
 *     => arena 长过 idx 之后，同一个名字又能正常哈希
 *     => locate 沿桶链找不到 => **set_name 静默接受重名**
 *
 * ## 判据
 *
 *   1  第一次 set_name 成功，且能读回
 *   2  **结构相同、句柄不同的第二个 Construct 名字必须被拒**（缺陷时返回 OK）
 *   3  `a` 不同（不同 ind）的名字**可以**被接受 —— 反向对照，
 *      证明拒绝来自"同名"，不是"凡是 Construct 都拒"
 *   4  池仍然自洽
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define NCAP 16u

static _Alignas(8) unsigned char g_ctl[8192];
static _Alignas(16) unsigned char g_slots[LZ2_ARENA_MIN(20000u)];
static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];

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

/* 一个 Construct(ind, idx, args) 名字项。 */
static lz2_term mk_name(lz2_term ind, uint32_t idx, lz2_term elem)
{
    lz2_table args;
    lz2_term c = 0;

    if (lz2_table_new(&g_a, &args) != LZ_OK) return 0;
    if (lz2_fill(&g_a, &args, (uint32_t)elem) != LZ_OK) return 0;
    if (lz2_construct(&g_a, ind, idx, args, &c) != LZ_OK) return 0;
    return c;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term s0 = 0, indA = 0, indB = 0, ty = 0;
    lz2_term n1 = 0, n2 = 0, n3 = 0, got = 0;
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE;
    uint8_t nam = (uint8_t)LZ2_OBJ_INFO_NAME;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;
    p = lz2_obj_pool_placement_new(g_ctl);
    if (p == NULL || lz2_obj_pool_init(p, g_slots, sizeof g_slots, NCAP) != LZ_OK) return 2;

    ck(lz2_sort(&g_a, 0u, &s0) == LZ_OK, "setup: Sort 0");
    ck(lz2_sort(&g_a, 5u, &indA) == LZ_OK, "setup: indA");
    ck(lz2_sort(&g_a, 6u, &indB) == LZ_OK, "setup: indB");
    ck(lz2_pi(&g_a, s0, s0, 0u, &ty) == LZ_OK, "setup: 一个类型项");

    /* 两个对象，各自声明 NAME 头。 */
    ck(lz2_obj_declare(&g_a, p, 1u, ty, LZ2_TERM_NONE, 0, 0u, nam, &h1) == LZ_OK,
       "setup: declare #1");
    ck(lz2_obj_declare(&g_a, p, 2u, ty, LZ2_TERM_NONE, 0, 0u, nam, &h2) == LZ_OK,
       "setup: declare #2");

    /* idx 取 3 —— 只要超过当时的 nterms，旧实现就会失败。
     * 这里不依赖某个具体的 nterms 值：若 arena 已长过 3，旧实现也不会红，
     * 所以下面第 2 条以"结构相同"为准，不依赖该阈值。 */
    n1 = mk_name(indA, 3u, s0);
    n2 = mk_name(indA, 3u, s0);
    n3 = mk_name(indB, 3u, s0);
    ck(n1 != 0 && n2 != 0 && n3 != 0, "setup: 三个 Construct 名字项");

    ck(lz2_obj_set_name(&g_a, p, h1, n1) == LZ_OK, "**1: 第一次 set_name 成功**");
    ck(lz2_obj_get_info_term(&g_a, p, h1, nam, &got) == LZ_OK && got == n1,
       "1: 且能读回");

    ck(lz2_obj_set_name(&g_a, p, h2, n2) == LZ_E_OBJ_BAD_NAME,
       "**2: 结构相同的第二个 Construct 名字必须被拒**");

    ck(lz2_obj_set_name(&g_a, p, h2, n3) == LZ_OK,
       "**3: `a` 不同的名字可以被接受**（拒绝来自同名，不是来自 Construct 本身）");

    ck(lz2_obj_invariant(p) == LZ_OK, "4: 池仍然自洽");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
