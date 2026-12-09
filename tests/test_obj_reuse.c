/* test_obj_reuse.c - reusing released slots must stay cheap AND correct *
 * ## Why a criterion
 *
 * 探针 measured the cliff: re-declaring 20 000 already-used cids took 435 ms
 * (21.75 us each) against 0.05 us for never-seen cids -- a full scan per declaration, because the
 * index key of a dead entry was left behind (the scan answered correctly, so only the cost showed).
 * R297 replaced the removal with tombstones: now A == B.
 *
 * The criterion below is the ABSOLUTE version of that measurement, with a 50x margin:
 *
 *     re-declaring 20 000 released cids must take < 100 ms      (before: 435 ms, after: ~2 ms)
 *
 * and, because a fast index that became UNSOUND would also be fast, the same test re-checks:
 *
 *     every re-declared cid is findable again
 *     a handle from the PREVIOUS generation is rejected
 *     a duplicate cid is still refused
 *     the invariant holds and capacity is fully consumed again
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   四个错误实现，覆盖"快但错"与"慢"两侧：
 *     · `bad_redeclare_ms`        删槽留下索引键 ⇒ 每次重声明全扫（435 ms）越过 100 ms 预算；
 *     · `bad_handle_accepts`      句柄只比槽号不比世代 ⇒ 上一代句柄被接受（幽灵句柄）；
 *     · `bad_duplicate_after_reuse` 复用后 cid 没写回索引 ⇒ 重复声明被静默接受；
 *     · `bad_count_reads_used`    `count` 读历史 `used` 而非活对象数 `live`（问错字段）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <time.h>

#define REUSE_N 20000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 22];
static _Alignas(8) unsigned char g_ctl[4096];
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：删槽时把索引键留在原地（R297 之前的那条路径），于是"重声明一个已释放的
 * cid"每次都要全扫索引。实测单价 21.75 us ⇒ 20000 次 = 435 ms，越过本判据的
 * 100 ms 预算。这是**时间预算**类的违规样例：错误模型越过预算，而实测值没有。 */
static double bad_redeclare_ms(uint32_t n)
{
    return (double)n * 0.02175;              /* 21.75 us 换成 ms */
}

/* 错误 B：句柄比较只看槽号、不比世代 ⇒ 上一代的句柄仍然"合法"，能摸到新对象
 * （判据要它被拒成 BAD_REF）。 */
static int bad_handle_accepts(int same_slot, int same_gen)
{
    (void)same_gen;                          /* 缺陷：世代没被比 */
    return (same_slot != 0) ? 1 : 0;
}

/* 错误 C：复用后不把 cid 写回索引（或写进错的槽）⇒ 重复声明时"看起来还不存在"
 * ⇒ 重复 cid 被静默接受，而判据要求 BAD_REF。 */
static lz2_err bad_duplicate_after_reuse(int cid_indexed, int entry_live)
{
    return (cid_indexed != 0 && entry_live != 0) ? LZ_E_BAD_REF : LZ_OK;
}

/* 错误 D：`count` 读的是历史总数 `used` 而不是活对象数 `live` —— 问错了字段。
 * 全部释放之后 `used == 20000 ∧ live == 0`，它会答 20000。 */
static uint32_t bad_count_reads_used(uint32_t used, uint32_t live)
{
    (void)live;                              /* 缺陷：活对象数没被读 */
    return used;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    lz2_handle h = LZ2_HANDLE_NONE, stale = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE;
    uint32_t i;
    clock_t t0;
    double ms;
    int all_ok = 1, all_found = 1;

    printf("reusing released slots (cheap and correct)\n");
    printf("==============================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &ty);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, REUSE_N) == LZ_OK,
       "setup: pool");

    for (i = 0u; i < REUSE_N; i += 1u) {
        if (lz2_obj_declare(&g_a, p, i + 1u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) != LZ_OK) {
            all_ok = 0;
            break;
        }
        if (i == 0u) stale = h;            /* a handle from the FIRST generation */
    }
    ck(all_ok, "setup: 20000 declarations");
    ck(lz2_obj_count(p) == REUSE_N, "setup: all live");

    for (i = 0u; i < REUSE_N; i += 1u) {
        if (lz2_obj_undeclare(p, i + 1u) != LZ_OK) {
            all_ok = 0;
            break;
        }
    }
    ck(all_ok, "setup: 20000 releases");
    ck(lz2_obj_count(p) == 0u, "setup: nothing live");
    ck(lz2_obj_room(p) == REUSE_N, "setup: **capacity returned in full**");

    t0 = clock();
    for (i = 0u; i < REUSE_N; i += 1u) {
        if (lz2_obj_declare(&g_a, p, i + 1u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) != LZ_OK) {
            printf("  FAIL  re-declare failed at %u\n", (unsigned)i);
            return 1;
        }
    }
    ms = 1000.0 * (double)(clock() - t0) / (double)CLOCKS_PER_SEC;

    ck(ms < 100.0, "**re-declaring 20000 released cids is cheap** (criterion < 100 ms; "
                   "the scan path gave 435 ms)");
    printf("  measured: %.1f ms for %u re-declarations (%.3f us each)\n", ms, (unsigned)REUSE_N,
           ms * 1000.0 / (double)REUSE_N);

    for (i = 0u; i < REUSE_N; i += 1u) {
        if (lz2_obj_find(p, i + 1u, &found) != LZ_OK) all_found = 0;
    }
    ck(all_found, "**every re-declared cid is findable again**");
    ck(lz2_obj_count(p) == REUSE_N, "all live again");
    ck(lz2_obj_room(p) == 0u, "and the capacity is fully consumed again");
    ck(lz2_obj_invariant(p) == LZ_OK, "the invariant holds");

    /* the stale handle must not reach the NEW object in the same slot */
    ck(stale != LZ2_HANDLE_NONE && lz2_obj_unref(p, stale) == LZ_E_BAD_REF,
       "**a handle from the previous generation is rejected**");
    ck(lz2_obj_count(p) == REUSE_N, "and rejecting it changed nothing");

    /* the oracle still refuses a duplicate cid */
    ck(lz2_obj_declare(&g_a, p, 7u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_E_BAD_REF,
       "**a duplicate cid is still refused** after reuse");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应第一条判据（时间预算）：实测 ms 已打印在上方。 */
        ck(bad_redeclare_ms(REUSE_N) > 100.0,
           "**违规样例 A：索引留下死条目的键 ⇒ 重声明 20000 次要 435 ms，越过 100 ms 预算**");
        ck(ms < bad_redeclare_ms(REUSE_N),
           "违规样例 A：实测没有越过预算，且比该错误模型快两个数量级 ⇒ 判据能抓出它");
        printf("  违规样例 A：错误模型 %.0f ms，实测 %.1f ms（预算 100 ms）\n",
               bad_redeclare_ms(REUSE_N), ms);

        /* B 对应"上一代的句柄必须被拒"：stale 来自第一次声明（世代 0）。 */
        ck(bad_handle_accepts(1, 0) == 1,
           "**违规样例 B：句柄只比槽号 ⇒ 上一代的 stale 句柄被当成合法**"
           "（判据实测它必须被拒成 BAD_REF）");
        ck(bad_handle_accepts(1, 0) != 0,
           "违规样例 B：即与实测的「拒绝」不同 ⇒ 该判据能抓出它");
        ck(bad_handle_accepts(0, 1) == 0,
           "违规样例 B 非恒真：换了槽号仍然被拒（这一半是对的）");

        /* C 对应"重复 cid 仍被拒"：cid 7 在复用之后仍然活着。 */
        ck(bad_duplicate_after_reuse(0, 1) == LZ_OK,
           "**违规样例 C：复用后 cid 没写回索引 ⇒ 重复声明答 OK（静默覆盖）**"
           "（判据实测是 BAD_REF）");
        ck(bad_duplicate_after_reuse(0, 1) != LZ_E_BAD_REF,
           "违规样例 C：即与实测的 BAD_REF 不同 ⇒ 该判据能抓出它");
        ck(bad_duplicate_after_reuse(1, 1) == LZ_E_BAD_REF,
           "违规样例 C 非恒真：索引健全时它仍答 BAD_REF（这一半是对的）");

        /* D 对应"全部释放之后 count == 0"：used == REUSE_N、live == 0。 */
        ck(bad_count_reads_used(REUSE_N, 0u) == REUSE_N,
           "**违规样例 D：count 读历史 used ⇒ 全部释放后自报 20000 个活对象**"
           "（判据实测 count == 0）");
        ck(bad_count_reads_used(REUSE_N, 0u) != 0u,
           "违规样例 D：即与实测的 0 不同 ⇒ 该判据能抓出它");
        ck(bad_count_reads_used(REUSE_N, REUSE_N) == REUSE_N,
           "违规样例 D 非恒真：全部活着时两种口径一致（这一半是对的）");
    }

    printf("\n==============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}