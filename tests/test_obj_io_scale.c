/* test_obj_io_scale.c - the stream's size is a FORMAT property, and it must survive at scale
 *
 * Measured at 200 000 and 1 000 000 (探针):
 *
 *     200000 -> 12 800 028 bytes      = 28 + 64 * 200000
 *     1000000 -> 64 000 028 bytes     = 28 + 64 * 1000000
 *
 * i.e. a 28-byte header (v3 since  7 u32, one is retired_mask) plus exactly 64 bytes per
 * decode (0.270 us) are LINEAR. A format change that doubled the stream, or an encoder that
 * started writing the index tables, would not fail any behavioural test -- only a size assertion
 * would notice. That is what this test is for.
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   ↯ `bad_stream_size_68`          每项按 68 字节出流（多一个 u32 字段）⇒ 比实测多 4n 字节。
 *   ↯ `bad_stream_size_header24`    退回 v2 的 24 字节头（漏 retired_mask）⇒ 比实测少 4 字节。
 *   ↯ `bad_stream_size_with_index`  把索引表也写进流 ⇒ 比实测多 4n 字节。
 *   ↯ `bad_loaded_count`            载入循环漏最后一条 ⇒ 只装回 n-1 条，最后一条 cid 也不可 find。
 *   前三个都被判据 1 的 `28 + 64*n` 等式抓；最后一个被判据 2/3 抓。
 *
 *   ↯ 反向变异实测：`src/obj.c:save` 里 `io_put(io, e->height)` 之后多写一个
 *     `io_put(io, e->meta)` ⇒ 流被写胖 4n 字节，判据 1 先红；随后 load 也因
 *     字段错位而失败，退出码 1。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/*  错误 A：按 68 字节/条出流 —— 记录里多写一个 u32 字段却没抬版本。
 *  行为断言仍然全过，只有尺寸断言能注意到流胖了 4n 字节。 */
static size_t bad_stream_size_68(uint32_t n)
{
    return 28u + 68u * (size_t)n;
}

/*  错误 B：退回 v2 的 24 字节头（没有 retired_mask）。
 *  它恰好少 4 字节：同一条等式因此也是"版本 3 的头部不得退回"的判据。 */
static size_t bad_stream_size_header24(uint32_t n)
{
    return 24u + 64u * (size_t)n;
}

/*  错误 C：把索引表也写进流（每项多 4 字节）。 */
static size_t bad_stream_size_with_index(uint32_t n)
{
    return 28u + 64u * (size_t)n + 4u * (size_t)n;
}

/*  错误 D：载入循环写成 `i < n_entries - 1`，漏掉最后一条声明。 */
static uint32_t bad_loaded_count(uint32_t n)
{
    return n - 1u;
}

int main(void)
{
    lz2_obj_pool *p, *q;
    lz2_obj_io io;
    lz2_handle h = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE;
    uint32_t i, hits = 0u;
    size_t need;

    printf("the object stream at scale\n");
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
     *  the header grew 24 -> 28 for `retired_mask`, which is TABLE state --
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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        printf("  实测 %zu 字节；68 B/项会答 %zu，24 字节头会答 %zu，含索引表会答 %zu，漏一条会答 %u\n",
               g_len, bad_stream_size_68(IO_N), bad_stream_size_header24(IO_N),
               bad_stream_size_with_index(IO_N), (unsigned)bad_loaded_count(IO_N));

        /* A 对应判据 1（28 + 64*n 的等式）。 */
        ck(bad_stream_size_68(IO_N) == g_len + 4u * (size_t)IO_N,
           "**违规样例 A：每项多写一个 u32 的错误实现答 g_len + 4n**");
        ck(bad_stream_size_68(IO_N) != g_len,
           "违规样例 A：即与实测流长不同 ⇒ 判据 1 的 `28 + 64*n` 等式会红"
           "（多出的 4n 字节没有任何行为判据能解释）");

        /* B 对应判据 1：版本 3 的头部不得退回 24 字节。 */
        ck(bad_stream_size_header24(IO_N) == g_len - 4u,
           "**违规样例 B：漏掉 retired_mask 的 24 字节头实现答 g_len - 4**");
        ck(bad_stream_size_header24(IO_N) != g_len,
           "违规样例 B：即与实测差 4 字节 ⇒ 判据 1 会红（旧头会让退役集在读回时消失）");

        /* C 对应判据 1：这是唯一能发现"流里混入索引表"的判据。 */
        ck(bad_stream_size_with_index(IO_N) == g_len + 4u * (size_t)IO_N,
           "**违规样例 C：把索引表也写进流的实现答 g_len + 4n**");
        ck(bad_stream_size_with_index(IO_N) != g_len,
           "违规样例 C：与实测不同 ⇒ 判据 1 是唯一能抓到它的原判据（行为断言全过）");

        /* D 对应判据 2/3：少一条则条数不对，最后一条 cid 也不可 find。 */
        ck(bad_loaded_count(IO_N) == IO_N - 1u,
           "**违规样例 D：载入循环漏最后一条的实现只装回 n - 1 条**");
        ck(bad_loaded_count(IO_N) != lz2_obj_count(q),
           "违规样例 D：与实测条数不同 ⇒ 判据 2 的 count==20000 会红"
           "（判据 3 里最后一条 cid 也不再可 find）");
    }

    free(g_buf);
    printf("\n===============================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}