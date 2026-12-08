/* test_obj_theta_closed.c - three criteria from audit #26 (D1, D2, D4)
 *
 * D1  a cid may never be the tombstone sentinel (0xFFFFFFFF): it used to share a bucket with a
 *     normal cid and make a LIVE object invisible -- and let the same cid be declared twice.
 * D2  `load` must index the NAME it restores, otherwise a loaded name is invisible to `locate`
 *     and a duplicate can be built over it.
 * D4  `lz2_term_is_closed` must treat a closed APPLICATION as closed, and the Theta push must
 *     then store the domain **by identity**: for a CLOSED T, `lookup(0)` is T itself (no lift
 *     happened); for an OPEN T it is `lift(T,1)` (a different handle, structurally equal).
 */
#include "obj.h"
#include "subst.h"
#include "term.h"
#include "theta.h"

#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 18];
static _Alignas(8) unsigned char g_slots2[1 << 18];
static _Alignas(8) unsigned char g_ctl[4096];
static _Alignas(8) unsigned char g_ctl2[4096];
static _Alignas(8) unsigned char g_thbuf[LZ2_THETA_MAX_BYTES];
static lz2_term g_types[64];
static uint32_t g_names_tbl[64];
static unsigned char g_stream[1 << 16];
static size_t g_len = 0u, g_pos = 0u;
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
static lz2_term var_(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }
static lz2_term app_(lz2_term f, lz2_term x) { lz2_term t = 0; (void)lz2_app(&g_a, f, x, &t); return t; }

static int sink(void *ctx, const void *buf, size_t n)
{
    (void)ctx;
    if (g_len + n > sizeof g_stream) return 0;
    memcpy(g_stream + g_len, buf, n);
    g_len += n;
    return (int)n;
}

static int read_(void *ctx, void *buf, size_t n)
{
    (void)ctx;
    if (g_pos + n > g_len) return 0;
    memcpy(buf, g_stream + g_pos, n);
    g_pos += n;
    return (int)n;
}

static lz2_term g_one[2];   /* [0] the type, [1] the name */

static int term_id(void *ctx, lz2_term t, uint32_t *out)
{
    (void)ctx;
    if (t == g_one[0]) { *out = 1u; return 0; }
    if (t == g_one[1]) { *out = 2u; return 0; }
    return 1;
}

static int term_of(void *ctx, uint32_t id, lz2_term *out)
{
    (void)ctx;
    if (id == 1u) { *out = g_one[0]; return 0; }
    if (id == 2u) { *out = g_one[1]; return 0; }
    return 1;
}

int main(void)
{
    lz2_term s0;

    printf("LevelZero kernel v2 - Theta + the two index edges (audit #26 criteria)\n");
    printf("====================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    s0 = srt(0u);

    /* ---- D1: the tombstone sentinel is not a legal cid ---- */
    {
        lz2_obj_pool *p;
        lz2_handle h = LZ2_HANDLE_NONE;

        p = lz2_obj_pool_placement_new(g_ctl);
        ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, 8u) == LZ_OK,
           "D1 setup: a pool of 8 slots");
        ck(lz2_obj_declare(&g_a, p, 0xFFFFFFFFu, s0, LZ2_TERM_NONE, 0, 0u, 0u, &h)
           == LZ_E_BAD_REF,
           "D1: **a cid equal to the tombstone sentinel is refused** (it used to hide a live object)");
        ck(lz2_obj_declare(&g_a, p, 31u, s0, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
           "D1: a normal cid in the same bucket still works");
        ck(lz2_obj_find(p, 31u, &h) == LZ_OK, "D1: and it is findable");
    }

    /* ---- D2: a loaded NAME is visible ---- */
    {
        lz2_obj_pool *src, *dst;
        lz2_obj_io io;
        lz2_term nm = 0;
        lz2_handle h = LZ2_HANDLE_NONE, conf = LZ2_HANDLE_NONE;

        g_one[0] = srt(1u);
        nm = srt(9u);
        g_one[1] = nm;
        src = lz2_obj_pool_placement_new(g_ctl);
        ck(src != NULL && lz2_obj_pool_init(src, g_slots, sizeof g_slots, 16u) == LZ_OK,
           "D2 setup: the source pool");
        ck(lz2_obj_declare(&g_a, src, 1u, g_one[0], LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK, "D2: declare");
        ck(lz2_obj_set_name(&g_a, src, h, nm) == LZ_OK, "D2: name it");

        memset(&io, 0, sizeof io);
        io.write = sink;
        io.term_id = term_id;
        io.arena = &g_a;
        ck(lz2_obj_save(src, &io) == LZ_OK, "D2: save");

        dst = lz2_obj_pool_placement_new(g_ctl2);
        ck(dst != NULL && lz2_obj_pool_init(dst, g_slots2, sizeof g_slots2, 16u) == LZ_OK,
           "D2 setup: the destination pool");
        memset(&io, 0, sizeof io);
        io.read = read_;
        io.term_of = term_of;
        io.arena = &g_a;
        g_pos = 0u;
        ck(lz2_obj_load(dst, &io) == LZ_OK, "D2: load");

        ck(lz2_obj_locate(&g_a, dst, nm, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
           conf != LZ2_HANDLE_NONE,
           "D2: **the loaded name is VISIBLE to locate** (it used to be reported free)");

        {
            lz2_handle d2 = LZ2_HANDLE_NONE;

            ck(lz2_obj_declare(&g_a, dst, 5u, g_one[0], LZ2_TERM_NONE, 0, 0u,
                               (uint8_t)LZ2_OBJ_INFO_NAME, &d2) == LZ_OK, "D2: a new object");
            ck(lz2_obj_set_name(&g_a, dst, d2, nm) == LZ_E_OBJ_BAD_NAME,
               "D2: **a duplicate over a loaded name is REFUSED**");
        }
    }

    /* ---- D4: Theta stores a CLOSED application by identity ---- */
    {
        lz2_theta *th = lz2_theta_placement_new(g_thbuf);
        lz2_term closed_app = app_(s0, s0);
        lz2_term open_t = var_(0u);
        lz2_term got = LZ2_TERM_NONE, lifted = LZ2_TERM_NONE;
        uint32_t depth = 0u;

        ck(th != NULL && lz2_theta_init(th, g_types, g_names_tbl, 8u) == LZ_OK,
           "D4 setup: theta");
        ck(lz2_term_is_closed(&g_a, closed_app, 0u, &(uint32_t){ 4096u }) == 1,
           "D4: **a closed application IS closed** (it used to be 'not proven')");

        ck(lz2_theta_push_ex(&g_a, th, closed_app, 0u, &depth) == LZ_OK, "D4: push the closed app");
        ck(lz2_theta_lookup_ex(&g_a, th, 0u, &got) == LZ_OK, "D4: lookup(0)");
        ck(got == closed_app, "D4: **the closed domain is stored by IDENTITY** (no lift, no copy)");

        ck(lz2_theta_push_ex(&g_a, th, open_t, 1u, &depth) == LZ_OK, "D4: push the open Var");
        ck(lz2_theta_lookup_ex(&g_a, th, 0u, &got) == LZ_OK, "D4: lookup(0) again");
        ck(got != open_t, "D4: **the open domain is lifted** (a different handle)");
        /* lift allocates a fresh node per call, so compare STRUCTURE, not the handle. */
        ck(lz2_lift(&g_a, open_t, 1u, &lifted) == LZ_OK && lz2_struct_eq(&g_a, got, lifted),
           "D4: and it is STRUCTURALLY lift(T,1) (the Theta invariant)");
    }

    printf("\n====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}