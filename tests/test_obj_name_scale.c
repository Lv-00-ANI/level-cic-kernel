/* test_obj_name_scale.c - naming stays cheap and stays SOUND at scale (R293)
 *
 * ## Why a timing assertion in the suite
 *
 * The naming path was Theta(N^2) per build (4000 names took 146 ms, 8000 took 546; a million
 * would have taken ~21 hours). After the name table it is Theta(N) (8000 in 2 ms). A geometry
 * check cannot see that, and a 20 000-name fixture hides it (it is fast enough there to pass).
 *
 * So the criterion is a **generous absolute bound on a small N**, with a 25x margin over the
 * measured 2 ms:
 *
 *     building 4000 names must take < 50 ms     (before the table: ~146 ms for 2000)
 *
 * and, because a fast index that has become UNSOUND would also be fast, the same test re-checks
 * the oracle at that size:
 *
 *     a duplicate name is still refused
 *     an existing name still locates to its object
 *     an absent name still reports no conflict
 *     the last name written is still findable (no later write destroyed it)
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>
#include <time.h>

#define SCALE_N 4000u
#define SCALE_CAP (SCALE_N + 8u)

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[1 << 20];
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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    lz2_handle h = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE, conf = LZ2_HANDLE_NONE;
    lz2_term names[SCALE_N];
    uint32_t i;
    clock_t t0;
    double ms;

    printf("LevelZero kernel v2 - naming is cheap and sound at scale\n");
    printf("======================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ty = srt(1u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, SCALE_CAP) == LZ_OK,
       "setup: pool");

    {
        int setup_ok = 1;

        for (i = 0u; i < SCALE_N; i += 1u) {
            names[i] = srt((lz2_level)(i + 2u));     /* distinct, built OUTSIDE the timing */
            if (lz2_obj_declare(&g_a, p, i + 1u, ty, LZ2_TERM_NONE, 0, 0u,
                                (uint8_t)LZ2_OBJ_INFO_NAME, &h) != LZ_OK) {
                setup_ok = 0;
                break;
            }
        }
        ck(setup_ok, "setup: all declarations");
        ck(i == SCALE_N, "setup: the loop ran to completion");
    }

    t0 = clock();
    for (i = 0u; i < SCALE_N; i += 1u) {
        lz2_handle hh = LZ2_HANDLE_NONE;

        if (lz2_obj_find(p, i + 1u, &hh) != LZ_OK ||
            lz2_obj_set_name(&g_a, p, hh, names[i]) != LZ_OK) {
            printf("  FAIL  naming failed at %u\n", (unsigned)i);
            return 1;
        }
    }
    ms = 1000.0 * (double)(clock() - t0) / (double)CLOCKS_PER_SEC;

    ck(ms < 50.0, "**building 4000 names is cheap** (criterion < 50 ms; Theta(N) gives ~2 ms)");
    printf("  measured: %.2f ms for %u names\n", ms, (unsigned)SCALE_N);

    /* ---- the oracle at scale: fast must not mean unsound ---- */
    ck(lz2_obj_locate(&g_a, p, names[SCALE_N / 2u], LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf != LZ2_HANDLE_NONE, "a name in the middle still locates to an object");

    ck(lz2_obj_locate(&g_a, p, names[SCALE_N - 1u], LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf != LZ2_HANDLE_NONE, "**the last name written is still findable**");

    {
        lz2_handle dup = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, SCALE_N + 1u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &dup) == LZ_OK, "a fresh object");
        ck(lz2_obj_set_name(&g_a, p, dup, names[7]) == LZ_E_OBJ_BAD_NAME,
           "**a duplicate name is still REFUSED at scale** (the index must not make locate blind)");
    }

    ck(lz2_obj_locate(&g_a, p, srt(90000u), LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf == LZ2_HANDLE_NONE, "an absent name reports no conflict");
    ck(lz2_obj_invariant(p) == LZ_OK, "the invariant holds at scale");
    (void)found;

    printf("\n======================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}