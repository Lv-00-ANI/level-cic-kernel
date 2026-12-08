/* test_posjudge_self_alias.c — `lz2_check_positivity` 的**守卫**判据
 *
 * ## 为什么要有这条测试
 *
 * `posjudge.c` L2184 的注释写着：
 *
 *     若 `self == ind`（`ind` 是 `Ind` 节点的句柄），调用者可以把它"请回来"
 *     ⇒ `①b  mk : (T -> X)` 配 `self = ind 的句柄` ⇒ strictly-positive（放行）
 *     ⇒ 而 `B-1` 同一个项配 `self = 7` ⇒ not-strictly-positive
 *
 * ⇒ 这条守卫是「不让变量 id 与对象编号混用」的**唯一执行点**。
 *
 * ⚠ 而我 Round 55 差点用一个"在 `uint32` 里借高位编模式"的方案去实现
 *   `Const(id)` 自引用 —— 那会让这条守卫**无法平移**（const 模式下要检查
 *   "`self_const_id` 是否等于任何一个 `Ind` 句柄"，而两个域都是 `uint32`）。
 *   ⇒ 那件事我撤回了，但这个守卫**此前没有任何判据**。
 *
 * ## 判据
 *
 *   ① `self == 0`            ⇒ 不得 `POS_OK`
 *   ② `self == ind 的句柄`   ⇒ 不得 `POS_OK`（哪怕类型里真的含 `ind`）
 *   ③ `self == LZ2_POS_SELF_ANON` ⇒ 不得 `POS_OK`
 */
#include "posjudge.h"
#include "sig.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 20];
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

static lz2_term vvar(uint32_t i)
{
    lz2_term t = 0;
    (void)lz2_var(&g_a, i, &t);
    return t;
}

static lz2_term pii(lz2_term d, lz2_term c)
{
    lz2_term t = 0;
    (void)lz2_pi(&g_a, d, c, 0u, &t);
    return t;
}

static lz2_table tbl(const lz2_term *vals, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_fill(&g_a, &t, (uint32_t)vals[i]);
    }
    return t;
}

int main(void)
{
    lz2_term ty, param, ind = 0;
    lz2_term pv[1], cv[1];
    lz2_pos_result r;

    printf("LevelZero 内核 v2 · 正性判定的 `self` 守卫\n");
    printf("=========================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u);
    ty = srt(1u);

    /* 一个**含自引用**的构造子：`mk : (T -> T)`（`T` = `Var 0`）。
     * 这是"如果 self 被认成 T，就会放行"的那个形态。 */
    param = pii(vvar(0u), vvar(0u));
    pv[0] = ty;
    cv[0] = param;
    {
        lz2_err e = lz2_ind_indexed(&g_a, tbl(pv, 1u), tbl(pv, 0u), tbl(cv, 1u), &ind);
        ck(e == LZ_OK, "`Ind` 建成（`mk : (Var0 -> Var0)`）");
        if (e != LZ_OK) {
            printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
            return 1;
        }
    }

    /* ① `self == 0` */
    r = lz2_check_positivity(&g_a, ind, 0u);
    ck(r != LZ2_POS_OK, "`self == 0` ⇒ 不得 POS_OK（拿不到约定标识）");
    printf("  self=0            -> %d\n", (int)r);

    /* ② `self == ind 的句柄` —— **本文件的核心判据** */
    r = lz2_check_positivity(&g_a, ind, (uint32_t)ind);
    ck(r != LZ2_POS_OK,
       "`self == ind 的句柄` ⇒ 不得 POS_OK（否则把 ind 自己请回来了）");
    printf("  self=ind(handle)  -> %d\n", (int)r);

    /* ③ `self == LZ2_POS_SELF_ANON` */
    r = lz2_check_positivity(&g_a, ind, LZ2_POS_SELF_ANON);
    ck(r != LZ2_POS_OK, "`self == SELF_ANON` ⇒ 不得 POS_OK");

    /* ④ 正常情形：`self` 是一个**与 ind 无关**的变量 id ⇒ 允许 POS_OK
     *    （否则前面的"不得 POS_OK"可以靠"恒拒绝"作弊） */
    r = lz2_check_positivity(&g_a, ind, 0x1234u);
    ck(r == LZ2_POS_OK,
       "`self = 0x1234`（与 ind 无关）⇒ **必须** POS_OK（防止衡拒绝作弊）");
    printf("  self=0x1234       -> %d\n", (int)r);

    /* ⑤ 坏句柄 */
    r = lz2_check_positivity(&g_a, (lz2_term)999999u, 0x1234u);
    ck(r == LZ2_POS_UNKNOWN, "坏 `ind` 句柄 ⇒ UNKNOWN");

    /* ⑥ NULL */
    r = lz2_check_positivity(NULL, ind, 0x1234u);
    ck(r == LZ2_POS_UNKNOWN, "`a == NULL` ⇒ UNKNOWN");

    printf("\n=========================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
