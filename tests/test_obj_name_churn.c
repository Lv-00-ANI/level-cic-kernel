/* test_obj_name_churn.c - the removal discipline: overwriting and dying must REMOVE the key
 *
 * ## Why this is the sharp test
 *
 * The bucket table's danger is a STALE KEY: if a name is overwritten or its object dies and the
 * key stays, a later `locate` probes a slot whose name no longer matches, concludes "absent",
 * and **accepts a duplicate**. So the assertions here are the two directions of exact removal:
 *
 *     X named A, then X renamed to B
 *         => A is FREE again: a NEW object may take A          (the old key was removed)
 *         => B is TAKEN:    a new object may NOT take B        (the new key is present)
 *
 * plus the death case:
 *
 *     X named C, then X undeclared
 *         => C is FREE again
 *
 * and a churn loop that repeats all three 2000 times, so a leak or a stale key shows up as a
 * wrong verdict rather than as a slow test.
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define CHURN_CAP 64u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 18];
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

static int name_free(lz2_obj_pool *p, lz2_term n)
{
    lz2_handle conf = LZ2_HANDLE_NONE;

    return (lz2_obj_locate(&g_a, p, n, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
            conf == LZ2_HANDLE_NONE) ? 1 : 0;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_term a = 0, b = 0, c = 0;
    uint32_t i;
    int all_free = 1, all_taken = 1, all_dups_refused = 1, all_dead_free = 1;

    printf("LevelZero kernel v2 - naming: overwrite and death REMOVE the key\n");
    printf("=============================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    ty = srt(1u);
    a = srt(2u);
    b = srt(3u);
    c = srt(4u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, CHURN_CAP) == LZ_OK,
       "setup: pool");

    /* ---- 1: overwrite frees the OLD name and takes the NEW one ---- */
    ck(lz2_obj_declare(&g_a, p, 1u, ty, LZ2_TERM_NONE, 0, 0u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK, "1: declare");
    ck(lz2_obj_set_name(&g_a, p, h, a) == LZ_OK, "1: name it A");
    ck(!name_free(p, a), "1: A is taken");
    ck(lz2_obj_set_name(&g_a, p, h, b) == LZ_OK, "1: rename it to B");
    ck(name_free(p, a), "1: **A is FREE again** (the overwritten key was removed)");
    ck(!name_free(p, b), "1: **B is taken** (the new key is present)");

    /* and the two directions through the WRITER, not just the reader */
    {
        lz2_handle h2 = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 2u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &h2) == LZ_OK, "1: a second object");
        ck(lz2_obj_set_name(&g_a, p, h2, a) == LZ_OK,
           "1: **a NEW object may take A** (it was freed by the rename)");
        ck(lz2_obj_set_name(&g_a, p, h2, b) == LZ_E_OBJ_BAD_NAME,
           "1: **but B is refused** (the live name)");
        ck(lz2_obj_unref(p, h2) == LZ_OK, "1: cleanup the second object");
        ck(name_free(p, a), "1: and A is free again after its object died");
    }

    /* ---- 2: death frees the name ---- */
    ck(lz2_obj_set_name(&g_a, p, h, c) == LZ_OK, "2: rename to C");
    ck(!name_free(p, c), "2: C is taken");
    ck(lz2_obj_unref(p, h) == LZ_OK, "2: the object dies");
    ck(name_free(p, c), "2: **C is FREE again** (the key was removed on release)");

    /* ---- 3: churn 2000 rounds; every round must keep both directions true ---- */
    for (i = 0u; i < 2000u; i += 1u) {
        lz2_handle x = LZ2_HANDLE_NONE;
        lz2_handle y = LZ2_HANDLE_NONE;
        lz2_term na = srt((lz2_level)(1000u + (i % 500u) * 2u));
        lz2_term nb = srt((lz2_level)(1001u + (i % 500u) * 2u));

        if (lz2_obj_declare(&g_a, p, 10u + i, ty, LZ2_TERM_NONE, 0, 0u,
                            (uint8_t)LZ2_OBJ_INFO_NAME, &x) != LZ_OK) break;
        if (lz2_obj_set_name(&g_a, p, x, na) != LZ_OK) break;
        if (lz2_obj_set_name(&g_a, p, x, nb) != LZ_OK) break;
        if (!name_free(p, na)) all_free = 0;          /* the overwritten one */
        if (name_free(p, nb)) all_taken = 0;          /* the live one */

        /* a second object must not be able to take the live name */
        if (lz2_obj_declare(&g_a, p, 5000u + i, ty, LZ2_TERM_NONE, 0, 0u,
                            (uint8_t)LZ2_OBJ_INFO_NAME, &y) != LZ_OK) break;
        if (lz2_obj_set_name(&g_a, p, y, nb) != LZ_E_OBJ_BAD_NAME) all_dups_refused = 0;
        (void)lz2_obj_unref(p, y);

        (void)lz2_obj_unref(p, x);
        /* both names must be free once the object is gone */
        if (!name_free(p, nb)) all_dead_free = 0;
    }

    ck(i == 2000u, "3: the churn loop ran 2000 rounds");
    ck(all_free, "3: **every overwritten name stayed free** across the churn");
    ck(all_taken, "3: **every live name stayed taken** across the churn");
    ck(all_dups_refused, "3: **no duplicate was ever accepted** during the churn");
    ck(all_dead_free, "3: every name was freed when its object died");
    ck(lz2_obj_invariant(p) == LZ_OK, "3: the invariant holds after the churn");
    ck(lz2_obj_count(p) == 0u, "3: nothing is left live");

    printf("\n=============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}