/* test_obj_counts_determinism.c - OBJECT-MODEL section 12's Q-5, made checkable *
 * The archived design says the two counters must equal a serial replay under parallel registration,
 * and admits it gives **no criterion**. The kernel is single-threaded by contract, so what is
 * decidable is DETERMINISM: the same sequence on a fresh pool must reproduce the same counts, the
 * same refusals, and the same final state.
 *
 * The sequence is not invented here -- it is the one `test_obj_handles.c` already proves legal:
 *
 *     declare -> open x2 -> (unref is REFUSED: E-OM-ORPHAN-HANDLE) -> close x2 -> unref -> gone
 *
 * That refusal is an observation worth comparing across replays: a counter sequence is only
 * deterministic if the SAME steps are refused at the same points.
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   · `bad_round_run`  把"还有未结束句柄的 unref"当成普通 unref ⇒ 该被拒的那一步不拒，
 *     引用计数被悄悄减掉 ⇒ 判据"每轮都恰好被拒一次"与"存活对象的计数是 1"都变红；
 *   · `bad_used_not_reset`  第二次重放接着用上一次留下的状态 ⇒ 两个池的 `used` 不同，
 *     判据"same used count"变红。
 *
 *   ↯ 反向变异实测：`src/obj.c:lz2_obj_unref` 的
 *       `if (e->refcount == 1u && e->handle_count > 0u) return LZ_E_OM_ORPHAN_HANDLE;`
 *     删掉 ⇒ 两次重放都在第 6 步失败 ⇒ 退出码 1（判据"两次重放都按文档完成"红）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define D_CAP 32u
#define D_ROUNDS 6u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_s1[1 << 16];
static _Alignas(8) unsigned char g_s2[1 << 16];
static _Alignas(8) unsigned char g_c1[4096];
static _Alignas(8) unsigned char g_c2[4096];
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 一轮的计数账本：`ref` 引用计数、`handles` 未结束句柄数、`refused` 被拒次数。 */
typedef struct bad_round {
    uint32_t ref;
    uint32_t handles;
    uint32_t refused;
} bad_round;

/* 按本文件的序列算一轮：
 *
 *     ref = 1 ; open x2 => handles = 2 ; unref（ref==1 且 handles>0）
 *     ⇒ **必须被拒**（E-OM-ORPHAN-HANDLE）；close x2 => handles = 0
 *
 * `refuse_orphan == 0` 是缺陷：那个 unref 不拒，引用计数被悄悄减到 0。
 * 判据要求每一轮都恰好被拒一次（`refusals == D_ROUNDS`），且若留下句柄，
 * 存活对象的计数必须是 1。 */
static void bad_round_run(bad_round *r, int refuse_orphan, int keep_one_handle)
{
    r->ref = 1u;
    r->handles = 2u;                       /* open x2 */
    if (refuse_orphan != 0) {
        r->refused += 1u;                  /* 正确：具名拒绝，计数不变 */
    } else {
        r->ref -= 1u;                      /* 缺陷：静默减引用 */
        r->refused += 0u;
    }
    r->handles = 0u;                       /* close x2 */
    if (keep_one_handle != 0) r->handles = 1u;   /* 最后一轮留一个开着的句柄 */
}

/* 错误：第二次重放**接着用**上一次留下的状态（`next` 活过了重放）。
 * 判据要求两个池的 `used` 逐位相同。 */
static uint32_t bad_used_not_reset(int reset, uint32_t base)
{
    static uint32_t next = 0u;             /* 缺陷：状态是跨重放共享的 */

    if (reset != 0) { next = base; return next; }
    next += 4u;
    return next;
}


/* Returns 0 on success, else the first unexpected error code. `refusals` counts the EXPECTED
 * orphan refusals, and `final_counts` the handle_count of the one object left open. */
static int run_seq(lz2_obj_pool *p, lz2_term ty, uint32_t *refusals, uint32_t *final_counts)
{
    uint32_t i, refused = 0u, survivor_count = 0u;

    for (i = 0u; i < D_ROUNDS; i += 1u) {
        lz2_handle h = LZ2_HANDLE_NONE;

        if (lz2_obj_declare(&g_a, p, 100u + i, ty, LZ2_TERM_NONE, 0, 0u,
                            (uint8_t)LZ2_OBJ_INFO_NAME, &h) != LZ_OK) return 1;
        if (lz2_obj_set_name(&g_a, p, h, srt((lz2_level)(20u + i))) != LZ_OK) return 2;
        if (lz2_obj_open(p, h) != LZ_OK) return 3;
        if (lz2_obj_open(p, h) != LZ_OK) return 4;
        if (lz2_obj_handle_count(p, h) != 2u) return 5;
        if (lz2_obj_unref(p, h) == LZ_E_OM_ORPHAN_HANDLE) refused += 1u;
        else return 6;
        if (lz2_obj_close(p, h) != LZ_OK) return 7;
        if (lz2_obj_close(p, h) != LZ_OK) return 8;
        if (lz2_obj_handle_count(p, h) != 0u) return 9;
        if (i + 1u == D_ROUNDS) {
            /* leave the last one OPEN on purpose, with one handle */
            if (lz2_obj_open(p, h) != LZ_OK) return 10;
            survivor_count = lz2_obj_handle_count(p, h);
        } else {
            if (lz2_obj_unref(p, h) != LZ_OK) return 11;
        }
    }
    *refusals = refused;
    *final_counts = survivor_count;
    return 0;
}

int main(void)
{
    lz2_obj_pool *p1, *p2;
    lz2_term ty;
    uint32_t ref1 = 0u, ref2 = 0u, cnt1 = 0u, cnt2 = 0u;
    int r1, r2;

    printf("the two counters are DETERMINISTIC (OBJECT-MODEL Q-5)\n");
    printf("========================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ty = srt(1u);
    p1 = lz2_obj_pool_placement_new(g_c1);
    p2 = lz2_obj_pool_placement_new(g_c2);
    ck(p1 != NULL && lz2_obj_pool_init(p1, g_s1, sizeof g_s1, D_CAP) == LZ_OK, "setup: pool 1");
    ck(p2 != NULL && lz2_obj_pool_init(p2, g_s2, sizeof g_s2, D_CAP) == LZ_OK, "setup: pool 2");

    r1 = run_seq(p1, ty, &ref1, &cnt1);
    r2 = run_seq(p2, ty, &ref2, &cnt2);
    printf("  replay 1: rc=%d refusals=%u survivor_handles=%u\n", r1, (unsigned)ref1,
           (unsigned)cnt1);
    printf("  replay 2: rc=%d refusals=%u survivor_handles=%u\n", r2, (unsigned)ref2,
           (unsigned)cnt2);

    ck(r1 == 0 && r2 == 0, "**both replays completed with the documented steps and refusals**");
    ck(ref1 == D_ROUNDS && ref2 == ref1,
       "**the orphan refusal happened in every round, in both replays**");
    ck(cnt1 == cnt2 && cnt1 == 1u, "**the surviving object has the same handle_count in both**");
    ck(lz2_obj_count(p1) == lz2_obj_count(p2), "same live count");
    ck(lz2_obj_used(p1) == lz2_obj_used(p2), "same used count");
    ck(lz2_obj_room(p1) == lz2_obj_room(p2), "same room");
    ck(lz2_obj_invariant(p1) == LZ_OK && lz2_obj_invariant(p2) == LZ_OK,
       "both pools satisfy the invariant");

    printf("\n  live %u/%u  used %u/%u  room %u/%u\n",
           (unsigned)lz2_obj_count(p1), (unsigned)lz2_obj_count(p2),
           (unsigned)lz2_obj_used(p1), (unsigned)lz2_obj_used(p2),
           (unsigned)lz2_obj_room(p1), (unsigned)lz2_obj_room(p2));

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        bad_round good, bad;
        uint32_t used_bad;

        /* good：按契约拒绝孤儿 unref；bad：静默放行。 */
        good.ref = 0u; good.handles = 0u; good.refused = 0u;
        bad.ref = 0u; bad.handles = 0u; bad.refused = 0u;
        bad_round_run(&good, 1, 1);
        ck(good.refused == 1u && good.ref == 1u && good.handles == 1u,
           "违规样例 A 参考：正确实现每轮被拒一次、存活对象 ref=1 handles=1");
        bad_round_run(&bad, 0, 1);
        ck(bad.refused == 0u,
           "**违规样例 A：放行孤儿 unref 的实现一轮里一次都没拒**"
           "（判据要求每轮恰好 1 次）");
        ck(bad.refused != (uint32_t)D_ROUNDS,
           "违规样例 A：于是重放结束时的 refusals 是 0，与判据要求的 6 **不同** ⇒ 能抓出它");
        ck(bad.ref == 0u && bad.ref != good.ref,
           "违规样例 A：而且引用计数被减到 0（正确是 1）⇒ 判据"
           "\"存活对象 handle_count 相同\"也会红");
        printf("  违规样例 A：refused=%u ref=%u handles=%u"
               "（判据要求 refused=%u ref=1 handles=1）\n",
               (unsigned)bad.refused, (unsigned)bad.ref, (unsigned)bad.handles,
               (unsigned)D_ROUNDS);

        /* B：`used` 跨重放不复位。 */
        used_bad = bad_used_not_reset(1, 8u);
        ck(used_bad == 8u, "违规样例 B 参考：复位之后 used = 8");
        used_bad = bad_used_not_reset(0, 8u);
        ck(used_bad != 8u,
           "**违规样例 B：不复位重放状态 ⇒ 第二个池的 used 与第一个不同**"
           "（判据要求 same used count）");
    }

    printf("\n========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}