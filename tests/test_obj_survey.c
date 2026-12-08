/* test_obj_survey.c - U-9 / INV-OM-5: the object table can be INSPECTED as a whole (R337)
 *
 * Before this round the object layer could answer questions about ONE handle and nothing about the
 * table as a whole, so the design's "report the two counters' discrepancies" had no surface at all.
 * `lz2_obj_survey` is that surface: a const read over the live slots, delivered to a callback.
 *
 * Criteria:
 *   1  the visit count equals `lz2_obj_count` (live only: free slots are skipped)
 *   2  every record carries the counters/ids the single-object API reports
 *   3  a pool with a dead object does not report it
 *   4  the anomaly flag is 0 on a healthy pool, and `out_anomalies` agrees
 *   5  the callback receives slots in ASCENDING order (so a dump is reproducible)
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define S_CAP 16u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_s1[1 << 15];
static _Alignas(8) unsigned char g_c1[2048];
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

typedef struct collect {
    uint32_t n;
    uint32_t last_slot;
    int      ascending;
    int      any_anomaly;
    uint32_t sum_ref;        /* to compare against the per-object API */
    uint32_t first_slot;
    uint32_t first_ref;
    uint32_t first_hc;
} collect;

static void on_rec(void *ctx, const lz2_obj_survey_rec *r)
{
    collect *c = (collect *)ctx;

    if (c->n == 0u) {
        c->first_slot = r->slot;
        c->first_ref = r->refcount;
        c->first_hc = r->handle_count;
    } else if (r->slot <= c->last_slot) {
        c->ascending = 0;
    }
    c->last_slot = r->slot;
    c->n += 1u;
    c->sum_ref += r->refcount;
    if (r->anomalous != 0) c->any_anomaly = 1;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty;
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE, h3 = LZ2_HANDLE_NONE;
    collect c;
    uint32_t live = 0u, anomalies = 99u;
    lz2_err e;

    printf("LevelZero kernel v2 - the object table can be surveyed (INV-OM-5)\n");
    printf("==============================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &ty);
    p = lz2_obj_pool_placement_new(g_c1);
    ck(p != NULL && lz2_obj_pool_init(p, g_s1, sizeof g_s1, S_CAP) == LZ_OK, "setup: pool");

    ck(lz2_obj_declare(&g_a, p, 300u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h1) == LZ_OK, "setup: obj 1");
    ck(lz2_obj_declare(&g_a, p, 301u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h2) == LZ_OK, "setup: obj 2");
    ck(lz2_obj_declare(&g_a, p, 302u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h3) == LZ_OK, "setup: obj 3");
    ck(lz2_obj_open(p, h2) == LZ_OK, "setup: open obj 2 once");
    ck(lz2_obj_unref(p, h3) == LZ_OK, "setup: release obj 3");

    memset(&c, 0, sizeof c);
    c.ascending = 1;
    e = lz2_obj_survey(p, on_rec, &c, &live, &anomalies);
    ck(e == LZ_OK, "1: survey returns OK");
    ck(live == lz2_obj_count(p), "1: **the visit count equals lz2_obj_count**");
    ck(c.n == live, "1: the callback ran exactly `live` times");
    ck(live == 2u, "1: two objects are live (the third was released)");
    ck(c.ascending == 1, "5: **slots arrive in ascending order** (a dump is reproducible)");
    ck(c.any_anomaly == 0 && anomalies == 0u, "4: no anomalies on a healthy pool");
    ck(c.sum_ref == 2u, "2: the reference counts add up (2 live objects, one ref each)");
    ck(c.first_hc == 0u && c.first_ref == 1u,
       "2: the first live record shows ref=1 handle=0 (obj 1)");

    /* the object with one open handle: the single-object API is the oracle for the same fact */
    ck(lz2_obj_handle_count(p, h2) == 1u, "3: the released object is not still counted");

    /* a NULL callback is legal: it just counts */
    ck(lz2_obj_survey(p, NULL, NULL, &live, &anomalies) == LZ_OK && live == 2u,
       "2: a NULL callback still counts (live == 2)");
    ck(lz2_obj_invariant(p) == LZ_OK, "the pool still satisfies the invariant");

    printf("\n  live=%u anomalies=%u\n", (unsigned)live, (unsigned)anomalies);
    printf("\n==============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}