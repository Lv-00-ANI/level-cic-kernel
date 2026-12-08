/* test_obj_index_limits.c - the index must stay sound at its edges (R299, audit #24's D1/D2)
 *
 * ## D1: keys must be REMOVED, or the index silently saturates
 *
 * Audit #24: `idx_remove_cid(p, e->cid, slot)` ran AFTER `e->cid = 0u`, so the argument was always
 * 0 and the removal was a no-op. The key count therefore grew with the number of DISTINCT cids
 * ever declared, and at `2 * cap` the table was full: `idx_insert_cid` silently dropped the key of
 * a brand-new LIVE object, after which `find`, `undeclare`, `decl_type`, ... all reported
 * NOT_FOUND for an object that was alive. Reproduced at cap = 8 with 17 distinct cids.
 *
 * So the criterion is: **after more distinct cids than `2*cap` have been declared and released, a
 * freshly declared cid must still be findable** -- and the whole chain of cid readers must agree.
 *
 * ## D2: the removal sentinel must not collide with a real key
 *
 * The name hash is an arbitrary 32-bit value and the tombstone was 0xFFFFFFFF. A `Sort` node with
 * level 0xCCF4AD79 hashes to exactly that, so `locate` treated a LIVE name as a tombstone, skipped
 * it, and reported "free" -- accepting a duplicate. The criterion: that crafted name is still an
 * effective duplicate.
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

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

/* ---- D1: saturate the index with HISTORY, then require the live cid to be visible ---- */
static void churn_limits(void)
{
    const uint32_t CAP = 8u;
    lz2_obj_pool *p;
    lz2_term ty;
    lz2_handle h = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE;
    lz2_term hit = LZ2_TERM_NONE;
    uint32_t i;
    int ok = 1, all_visible = 1;

    ty = srt(1u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, CAP) == LZ_OK,
       "D1 setup: a pool of 8 slots");

    /* 4 * cap distinct cids, each declared and released: more history than the table can hold */
    for (i = 0u; i < 4u * CAP; i += 1u) {
        if (lz2_obj_declare(&g_a, p, 1000u + i, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) != LZ_OK) {
            ok = 0;
            break;
        }
        if (lz2_obj_undeclare(p, 1000u + i) != LZ_OK) {
            ok = 0;
            break;
        }
    }
    ck(ok, "D1: 32 distinct cids were declared and released");
    ck(lz2_obj_count(p) == 0u, "D1: nothing live");
    ck(lz2_obj_room(p) == CAP, "D1: capacity returned in full");

    /* a BRAND-NEW cid on a live object: every cid reader must see it */
    ck(lz2_obj_declare(&g_a, p, 7u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
       "D1: a fresh cid is declared on a live object");
    ck(lz2_obj_count(p) == 1u, "D1: and the object is live");
    if (lz2_obj_find(p, 7u, &found) != LZ_OK) all_visible = 0;
    if (found != h) all_visible = 0;
    if (lz2_obj_decl_type(p, 7u, &hit) != LZ_OK) all_visible = 0;
    if (lz2_obj_undeclare(p, 7u) != LZ_OK) all_visible = 0;
    ck(all_visible, "D1: **a fresh cid stays VISIBLE after 4*cap history**"
                    " (find / decl_type / undeclare)");
    ck(lz2_obj_count(p) == 0u, "D1: and it could be released by cid");
    ck(lz2_obj_invariant(p) == LZ_OK, "D1: the invariant holds");
}

/* ---- D2: the crafted name whose hash collides with the removal sentinel ---- */
static void sentinel_alias(void)
{
    lz2_obj_pool *p;
    lz2_term ty, crafted = 0;
    lz2_handle a = LZ2_HANDLE_NONE, b = LZ2_HANDLE_NONE;
    uint32_t i;

    ty = srt(1u);
    crafted = srt((lz2_level)0xCCF4AD79u);   /* audit #24's solution for hash == 0xFFFFFFFF */
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, 16u) == LZ_OK,
       "D2 setup: a pool of 16 slots");

    for (i = 0u; i < 2u; i += 1u) {
        lz2_handle hh = LZ2_HANDLE_NONE;

        (void)lz2_obj_declare(&g_a, p, 60u + i, ty, LZ2_TERM_NONE, 0, 0u,
                              (uint8_t)LZ2_OBJ_INFO_NAME, &hh);
        if (i == 0u) a = hh; else b = hh;
    }
    ck(lz2_obj_set_name(&g_a, p, a, crafted) == LZ_OK, "D2: the crafted name is accepted once");
    ck(lz2_obj_set_name(&g_a, p, b, crafted) == LZ_E_OBJ_BAD_NAME,
       "D2: **and REFUSED as a duplicate** (the sentinel must not swallow a real key)");
    ck(lz2_obj_invariant(p) == LZ_OK, "D2: the invariant holds");
    (void)lz2_obj_unref(p, a);
    (void)lz2_obj_unref(p, b);
}

int main(void)
{
    printf("LevelZero kernel v2 - the index at its edges (history saturation, sentinel alias)\n");
    printf("=================================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    churn_limits();
    sentinel_alias();

    printf("\n=================================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}