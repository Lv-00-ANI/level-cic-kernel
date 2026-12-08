/* test_obj_reuse.c - reusing released slots must stay cheap AND correct (R298)
 *
 * ## Why a criterion
 *
 * `work/probe_reuse_ab.c` measured the cliff: re-declaring 20 000 already-used cids took 435 ms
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

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    lz2_handle h = LZ2_HANDLE_NONE, stale = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE;
    uint32_t i;
    clock_t t0;
    double ms;
    int all_ok = 1, all_found = 1;

    printf("LevelZero kernel v2 - reusing released slots (cheap and correct)\n");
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

    printf("\n==============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}