/* test_arena_rewind.c -  a FAILED inductive declaration must not leak arena nodes.
 *
 * Why this test exists (audit #468, closed in R565): every failed `lz2_declare_inductive` used to leave
 * +4 nterms / +1 ntbl behind. The reason was not a forgotten cleanup: the arena has no rollback primitive
 * (`lz2_table_discard` rolls back only the table region, and the existing node-rollback function deliberately
 * refuses FILLED nodes -- and the backfilled `Ind` is filled). R565 added `lz2_arena_rewind` and a thin wrapper
 * that checkpoints the two counters and rewinds them on failure.
 *
 * The test asserts the counters are unchanged after a refusal, that the arena invariant still holds, and that a
 * subsequent legitimate declaration still succeeds -- because a rollback that corrupts the arena would be worse
 * than the leak it fixes.
 *
 * 违规样例（反向控制）：文件末尾的 `bad_declare_no_rewind` 就是**回退之前**的形状 —— 失败路径
 * 已经分配了节点与表元（这里如实分配 1 个节点 + 1 个表元），却**没有** checkpoint、也不调
 * `lz2_arena_rewind`。于是同一份被拒绝的声明：
 *
 *     正确路径  nterms / ntbl 都不动          （判据 2/3）
 *     错误路径  nterms +1、ntbl +1            （判据 2/3 会变红）
 *
 * ⇒ 这两条断言不是"只在无缺陷时通过"。
 *
 *   ↯ 反向变异实测：让 `src/sig.c` 的 `lz2_declare_inductive_c` 在正性拒绝**之前**分配一个
 *     节点与一个表元 ⇒ 判据 2/3 变红（实测非 0 退出）。
 */
#include "sig.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(8000u)];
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

/* ------------------------------------------------------------------ */
/* 违规样例：失败路径不回退（R565 之前的形状）                         */
/* ------------------------------------------------------------------ */

/* 错误实现：先按旧 declare 的第二步那样**分配**（一张回填表 + 一个节点），再交给仍会
 * 拒绝的 `lz2_declare_inductive_c`，失败时**不**调用 `lz2_arena_rewind`。
 *
 * 记了两个计数器却不回退，正是本判据要抓的缺陷：那些节点从未被返回给调用者，却留在
 * arena 里，后续每一次分配都更早撞上 `ARENA_FULL`。 */
static lz2_err bad_declare_no_rewind(lz2_arena *a, lz2_term ind, uint32_t cid,
                                     lz2_term *out)
{
    lz2_table bt;
    lz2_term node = LZ2_TERM_NONE;
    lz2_err e;

    if (lz2_table_new(a, &bt) != LZ_OK) return LZ_E_ARENA_FULL;
    if (lz2_fill(a, &bt, (uint32_t)ind) != LZ_OK) return LZ_E_ARENA_FULL;   /* ntbl +1 */
    if (lz2_app(a, ind, ind, &node) != LZ_OK) return LZ_E_ARENA_FULL;       /* nterms +1 */
    e = lz2_declare_inductive_c(a, ind, cid, out);     /* 仍然拒绝 */
    return e;                       /* 错误就在这里：没有 checkpoint，更没有 rewind */
}

int main(void)
{
    lz2_term s0 = 0, t = 0, ind = 0, o = 0;

    printf("a refused declaration must leave the arena untouched\n");
    printf("=====================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_buf, sizeof g_buf, 8000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 0u, &s0);
    (void)lz2_pi(&g_a, s0, s0, 0u, &t);        /* ill-shaped ctor entry: Pi(S0,S0) */
    (void)lz2_const(&g_a, 7u, &o);

    {
        lz2_table tp, ti, tc;
        lz2_term tn0, tn1;
        uint32_t tb0, tb1;
        lz2_err e;

        ck(lz2_table_new(&g_a, &tp) == LZ_OK, "refused case: params");
        ck(lz2_table_new(&g_a, &ti) == LZ_OK, "refused case: indices");
        ck(lz2_table_new(&g_a, &tc) == LZ_OK, "refused case: ctors");
        ck(lz2_fill(&g_a, &tc, (uint32_t)t) == LZ_OK, "refused case: one ctor");
        ck(lz2_ind(&g_a, tp, ti, tc, &ind) == LZ_OK, "refused case: lz2_ind builds it");

        tn0 = g_a.nterms;
        tb0 = g_a.ntbl;
        e = lz2_declare_inductive_c(&g_a, ind, 7u, &o);
        tn1 = g_a.nterms;
        tb1 = g_a.ntbl;

        ck(e != LZ_OK, "**the declaration is refused**");
        ck(tn0 == tn1, "**nterms is unchanged (no leaked nodes)**");
        ck(tb0 == tb1, "**ntbl is unchanged (no leaked table entries)**");
    }

    ck(lz2_arena_invariant(&g_a) == LZ_OK, "the arena invariant still holds after a rewind");

    {
        lz2_term s1 = 0, c2 = 0, ind2 = 0, o2 = 0;
        lz2_table p2, i2, k2;
        lz2_err e3;

        (void)lz2_sort(&g_a, 0u, &s1);
        (void)lz2_const(&g_a, 9u, &c2);
        (void)lz2_table_new(&g_a, &p2);
        (void)lz2_table_new(&g_a, &i2);
        (void)lz2_table_new(&g_a, &k2);
        (void)lz2_fill(&g_a, &k2, (uint32_t)s1);
        (void)lz2_fill(&g_a, &k2, (uint32_t)c2);
        (void)lz2_ind(&g_a, p2, i2, k2, &ind2);
        e3 = lz2_declare_inductive_c(&g_a, ind2, 9u, &o2);
        ck(e3 == LZ_OK, "a NAT-style declaration still succeeds after the rewind");
    }

    /* ---- 违规样例：失败路径不回退 ⇒ 计数器前进（判据 2/3 会变红） ---- */
    {
        uint32_t tn0, tb0, tn1, tb1;
        lz2_err e4, e5;

        tn0 = g_a.nterms;
        tb0 = g_a.ntbl;
        e4 = bad_declare_no_rewind(&g_a, ind, 7u, &o);
        ck(e4 != LZ_OK, "反向控制前置：错误实现同样拒绝这份声明");
        ck(g_a.nterms == tn0 + 1u && g_a.ntbl == tb0 + 1u,
           "**反向控制：不回退的错误实现在拒绝之后留下 1 个节点 + 1 个表元**（量到的正是判据 2/3 的计数器）");

        /* 同一份声明走**正确**路径：同样拒绝，但两个计数器一动都不动。 */
        tn1 = g_a.nterms;
        tb1 = g_a.ntbl;
        e5 = lz2_declare_inductive_c(&g_a, ind, 7u, &o);
        ck(e5 != LZ_OK && g_a.nterms == tn1 && g_a.ntbl == tb1,
           "**反向控制对照：同一份声明走正确路径时拒绝且 nterms/ntbl 不变**（错误实现与它不同）");
    }

    printf("\n=====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return (g_fail == 0) ? 0 : 1;
}