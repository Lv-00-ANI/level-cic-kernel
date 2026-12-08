/* test_obj_kind_retire.c - audit #45's D1+D2: retirement must WORK, and a fresh pool must be clean
 *
 * D1: `find` + `unref` on a KIND handle IS a public release path (the audit measured it), so the
 *     retirement bit must actually be set. Before R350 it never was: the release branch required
 *     `type_id == KIND && held_kind != 0`, but `held_kind` is read from `flags` and only a DECL puts a
 *     kind number there -- the conjunction was always false.
 * D2: `retired_mask` was never initialised, so a dirty control block made a FRESH pool believe kinds
 *     were already retired.
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define CAP 32u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_s1[1 << 16];
static _Alignas(8) unsigned char g_c1[4096];
static _Alignas(8) unsigned char g_s2[1 << 16];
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

int main(void)
{
    lz2_obj_pool *p, *p2;
    lz2_handle kh = LZ2_HANDLE_NONE;
    lz2_kind_type before, after;

    printf("LevelZero kernel v2 - kind retirement works, and a fresh pool is clean\n");
    printf("====================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");

    /* ---------- D2: a DIRTY control block must not leak retirement into a fresh pool ---------- */
    memset(g_c2, 0xFF, sizeof g_c2);
    p2 = lz2_obj_pool_placement_new(g_c2);
    ck(p2 != NULL && lz2_obj_pool_init(p2, g_s2, sizeof g_s2, CAP) == LZ_OK,
       "D2 setup: a pool over a 0xFF-filled control block initialises");
    ck(lz2_obj_kind_register_defaults(p2) == LZ_OK,
       "**D2: a fresh pool installs the defaults (no phantom retirement)**");
    ck(lz2_obj_invariant(p2) == LZ_OK, "D2: and satisfies the invariant");

    /* ---------- D1: release a KIND, then the same number must be RETIRED ---------- */
    p = lz2_obj_pool_placement_new(g_c1);
    ck(p != NULL && lz2_obj_pool_init(p, g_s1, sizeof g_s1, CAP) == LZ_OK, "setup: pool");
    ck(lz2_obj_kind_register_defaults(p) == LZ_OK, "setup: defaults");

    ck(lz2_obj_kind_get(p, LZ2_KIND_INDUCTIVE, &before) == LZ_OK, "D1 setup: read INDUCTIVE");
    ck(lz2_obj_find(p, (uint32_t)LZ2_KIND_INDUCTIVE, &kh) == LZ_OK,
       "**D1: a KIND record is reachable by `find` (the public release path exists)**");
    ck(lz2_obj_unref(p, kh) == LZ_OK, "D1: and can be released with `unref`");
    ck(lz2_obj_kind_get(p, LZ2_KIND_INDUCTIVE, &after) == LZ_E_OBJ_NOT_FOUND,
       "D1: the record is gone");

    /* a DIFFERENT but LEGAL record: take another kind's record and only change the number.
     * (Mutating a field by hand can violate the five cross-constraints, which kind_validate checks
     * BEFORE the retirement check -- the first version of this fixture did exactly that and got 74.) */
    ck(lz2_obj_kind_get(p, LZ2_KIND_ABBREV, &after) == LZ_OK, "D1 setup: read ABBREV as a legal record");
    after.k = LZ2_KIND_INDUCTIVE;
    {
        lz2_err e1 = lz2_obj_kind_register(p, &after, &kh);

        printf("  [debug] register(different record, same number) -> %d (want %d)\n",
               (int)e1, (int)LZ_E_OM_KIND_RETIRED);
        ck(e1 == LZ_E_OM_KIND_RETIRED,
           "**D1: re-registering the released number => E-OM-KIND-RETIRED (75)**");
    }
    ck(lz2_obj_kind_register(p, &before, &kh) == LZ_E_OM_KIND_RETIRED,
       "D1: and the original record cannot come back either (the NUMBER is retired)");

    ck(lz2_obj_invariant(p) == LZ_OK && lz2_obj_invariant(p2) == LZ_OK,
       "both pools satisfy the invariant");

    printf("\n====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}