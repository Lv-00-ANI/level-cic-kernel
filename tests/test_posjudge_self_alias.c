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
 *  而我 差点用一个"在 `uint32` 里借高位编模式"的方案去实现
 *   `Const(id)` 自引用 —— 那会让这条守卫**无法平移**（const 模式下要检查
 *   "`self_const_id` 是否等于任何一个 `Ind` 句柄"，而两个域都是 `uint32`）。
 *   ⇒ 那件事我撤回了，但这个守卫**此前没有任何判据**。
 *
 * ## 判据
 *
 *   ① `self == 0`            ⇒ 不得 `POS_OK`
 *   ② `self == ind 的句柄`   ⇒ 不得 `POS_OK`（哪怕类型里真的含 `ind`）
 *   ③ `self == LZ2_POS_SELF_ANON` ⇒ 不得 `POS_OK`
 *
 * ## 违规样例（末尾 `[违规样例]` 一节里的 `bad_*`）
 *
 *   ② 与 ③ 各有一个"说得通的错误实现"（漏掉对应守卫）给出 `POS_OK`；
 *   另有一个"恒拒绝"的错误实现被 ④ 抓出。
 *
 *   ① 在本夹具上**不可构造**：`self == 0` 恰好等于 `mk : (Var0 -> Var0)` 里
 *   `Var0` 的编号，负位置规则会独立拒绝（实测 `POS_NOT_POSITIVE`，仍 != OK）
 *   ⇒ 删掉 `self == 0` 守卫，① 照样通过。判别性夹具在
 *   `test_posjudge_self_guard.c`（`mk : Sort 0`），违规样例登记在那里。
 */
#include "posjudge.h"
#include "sig.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(60000u)];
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：入口守卫漏掉 `self == ind`（把 `Ind` 句柄与变量 id 压成一个域）。
 *
 *  这正是文件头 ② 点名的缺陷：别名被放行后 `mk : (Var0 -> Var0)` 里的 `T`
 *  认不出来（`self` 是个句柄，不是变量编号）⇒ 负位置规则不触发 ⇒ `POS_OK`。 */
static lz2_pos_result bad_guard_no_alias(uint32_t self, uint32_t ind)
{
    if (self == 0u) return LZ2_POS_UNKNOWN;
    if (self == LZ2_POS_SELF_ANON) return LZ2_POS_UNKNOWN;
    (void)ind;
    return LZ2_POS_OK;               /* 缺陷：self == ind 被接受 */
}

/* 错误 B：入口守卫漏掉 `self == LZ2_POS_SELF_ANON`（把 0xFFFFFFFF 当成一个
 *  普通变量 id）。本夹具里没有任何变量的编号是这个值 ⇒ `T` 认不出来
 *  ⇒ 负位置规则放行 ⇒ `POS_OK`。 */
static lz2_pos_result bad_guard_no_anon(uint32_t self, uint32_t ind)
{
    if (self == 0u) return LZ2_POS_UNKNOWN;
    if (self == ind) return LZ2_POS_UNKNOWN;
    return LZ2_POS_OK;               /* 缺陷：ANON 被当成合法标识 */
}

/* 错误 C：把"拒绝"当默认值（恒拒绝）。判据 ④ 的对照：一个与 `ind` 无关的
 *  健康 `self = 0x1234` **必须** `POS_OK`，否则"不得 POS_OK"可以靠恒拒绝作弊。 */
static lz2_pos_result bad_guard_reject_all(uint32_t self, uint32_t ind)
{
    (void)self;
    (void)ind;
    return LZ2_POS_UNKNOWN;          /* 缺陷：健康输入也拒绝 */
}

int main(void)
{
    lz2_term ty, param, ind = 0;
    lz2_term pv[1], cv[1];
    lz2_pos_result r;

    printf("正性判定的 `self` 守卫\n");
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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_pos_result r_alias = lz2_check_positivity(&g_a, ind, (uint32_t)ind);
        lz2_pos_result r_anon = lz2_check_positivity(&g_a, ind, LZ2_POS_SELF_ANON);
        lz2_pos_result r_ok = lz2_check_positivity(&g_a, ind, 0x1234u);

        /* A：对应判据 ②。正确的实测答案是 UNKNOWN，错误实现答 POS_OK。 */
        ck(bad_guard_no_alias((uint32_t)ind, (uint32_t)ind) == LZ2_POS_OK,
           "**违规样例 A：漏掉 `self == ind` 守卫 ⇒ 答 POS_OK**（把 ind 自己请回来了）");
        ck(bad_guard_no_alias((uint32_t)ind, (uint32_t)ind) != r_alias &&
           r_alias == LZ2_POS_UNKNOWN,
           "违规样例 A：该错答案与实测的 UNKNOWN **不同** ⇒ **判据 ②** 抓出它");
        printf("  违规样例 A：self=ind(handle) 错误实现 -> %d（实测 %d）\n",
               (int)bad_guard_no_alias((uint32_t)ind, (uint32_t)ind), (int)r_alias);

        /* B：对应判据 ③。 */
        ck(bad_guard_no_anon(LZ2_POS_SELF_ANON, (uint32_t)ind) == LZ2_POS_OK,
           "**违规样例 B：漏掉 `self == SELF_ANON` 守卫 ⇒ 答 POS_OK**");
        ck(bad_guard_no_anon(LZ2_POS_SELF_ANON, (uint32_t)ind) != r_anon &&
           r_anon == LZ2_POS_UNKNOWN,
           "违规样例 B：与实测的 UNKNOWN **不同** ⇒ **判据 ③** 抓出它");

        /* C：对应判据 ④（防"恒拒绝"作弊）。 */
        ck(bad_guard_reject_all(0x1234u, (uint32_t)ind) == LZ2_POS_UNKNOWN,
           "**违规样例 C：恒拒绝的错误实现把健康 `self = 0x1234` 答成 UNKNOWN**");
        ck(bad_guard_reject_all(0x1234u, (uint32_t)ind) != r_ok &&
           r_ok == LZ2_POS_OK,
           "违规样例 C：与实测的 POS_OK **不同** ⇒ **判据 ④** 抓出它");

        /* 非恒真对照：两个"漏守卫"的错误实现并不是对什么都放行。 */
        ck(bad_guard_no_alias(0x1234u, (uint32_t)ind) == LZ2_POS_OK,
           "违规样例 A 非恒真：无关 id 本来就该放行（这一半是对的）");
        ck(bad_guard_no_anon(0u, (uint32_t)ind) == LZ2_POS_UNKNOWN,
           "违规样例 B 非恒真：`self == 0` 它仍然拒绝（这一半是对的）");
    }

    printf("\n=========================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
