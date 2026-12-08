/* test_obj_counts_determinism.c - OBJECT-MODEL section 12's Q-5, made checkable (R327)
 *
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

    printf("LevelZero kernel v2 - the two counters are DETERMINISTIC (OBJECT-MODEL Q-5)\n");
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
    printf("\n========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}