/* test_obj_io_scale.c - the stream's size is a FORMAT property, and it must survive at scale
 *
 * Measured at 200 000 and 1 000 000 (`work/probe_1m_io.c`):
 *
 *     200000 -> 12 800 028 bytes      = 28 + 64 * 200000
 *     1000000 -> 64 000 028 bytes     = 28 + 64 * 1000000
 *
 * i.e. a 28-byte header (v3 since R352: 7 u32, one is retired_mask) plus exactly 64 bytes per
 * decode (0.270 us) are LINEAR. A format change that doubled the stream, or an encoder that
 * started writing the index tables, would not fail any behavioural test -- only a size assertion
 * would notice. That is what this test is for.
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define IO_N 20000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 22];
static _Alignas(8) unsigned char g_slots2[1 << 22];
static _Alignas(8) unsigned char g_ctl[4096];
static _Alignas(8) unsigned char g_ctl2[4096];
static unsigned char *g_buf = NULL;
static size_t g_cap = 0u, g_len = 0u, g_pos = 0u;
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

static int sink(void *ctx, const void *buf, size_t n)
{
    (void)ctx;
    if (g_len + n > g_cap) return 0;
    memcpy(g_buf + g_len, buf, n);
    g_len += n;
    return (int)n;
}

static int src_read(void *ctx, void *buf, size_t n)
{
    (void)ctx;
    if (g_pos + n > g_len) return 0;
    memcpy(buf, g_buf + g_pos, n);
    g_pos += n;
    return (int)n;
}

static lz2_term g_ids[1];

static int term_id(void *ctx, lz2_term t, uint32_t *out)
{
    (void)ctx;
    if (t == g_ids[0]) { *out = 1u; return 0; }
    return 1;
}

static int term_of(void *ctx, uint32_t id, lz2_term *out)
{
    (void)ctx;
    if (id != 1u) return 1;
    *out = g_ids[0];
    return 0;
}

int main(void)
{
    lz2_obj_pool *p, *q;
    lz2_obj_io io;
    lz2_handle h = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE;
    uint32_t i, hits = 0u;
    size_t need;

    printf("LevelZero kernel v2 - the object stream at scale\n");
    printf("===============================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &g_ids[0]);
    need = lz2_obj_pool_bytes(IO_N);
    g_cap = need + 4096u;
    g_buf = (unsigned char *)malloc(g_cap);
    ck(g_buf != NULL, "setup: the stream buffer");

    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, IO_N) == LZ_OK,
       "setup: the source pool");
    for (i = 0u; i < IO_N; i += 1u) {
        if (lz2_obj_declare(&g_a, p, i + 1u, g_ids[0], LZ2_TERM_NONE, 0, 0u, 0u, &h) != LZ_OK) {
            printf("  FAIL  declare at %u\n", (unsigned)i);
            return 1;
        }
    }

    memset(&io, 0, sizeof io);
    io.write = sink;
    io.term_id = term_id;
    io.arena = &g_a;
    ck(lz2_obj_save(p, &io) == LZ_OK, "save succeeds");

    /* the FORMAT: 24-byte header + 64 bytes per declaration (measured at 200k and 1M) */
    printf("  measured: %zu bytes for %u declarations (%.2f B/object)\n", g_len,
           (unsigned)IO_N, (double)g_len / (double)IO_N);
    /* the FORMAT (v3): 28-byte header + 64 bytes per declaration (measured at 200k and 1M).
     * R352 (audit #45's D3): the header grew 24 -> 28 for `retired_mask`, which is TABLE state --
     * without it a loaded pool could reuse a retired number, a silent semantic strengthening. */
    ck(g_len == 28u + 64u * (size_t)IO_N,
       "**the stream is exactly 28 + 64*n bytes** (v3: 24-byte header + retired_mask)");

    q = lz2_obj_pool_placement_new(g_ctl2);
    ck(q != NULL && lz2_obj_pool_init(q, g_slots2, sizeof g_slots2, IO_N) == LZ_OK,
       "setup: the destination pool");
    memset(&io, 0, sizeof io);
    io.read = src_read;
    io.term_of = term_of;
    io.arena = &g_a;
    g_pos = 0u;
    ck(lz2_obj_load(q, &io) == LZ_OK, "load succeeds");
    ck(lz2_obj_count(q) == IO_N, "**every declaration came back** (20000)");

    for (i = 0u; i < IO_N; i += 1u) {
        if (lz2_obj_find(q, i + 1u, &found) == LZ_OK) hits += 1u;
    }
    ck(hits == IO_N, "**every cid is findable in the loaded pool**");
    ck(lz2_obj_invariant(q) == LZ_OK, "the invariant holds after load");

    free(g_buf);
    printf("\n===============================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}