/* test_level_clone.c -- P1 clone/copy of level regions, Sort flags retention,
 * structural level hash, mark/rewind_ex, and old concrete clone compatibility.
 */
#include "level.h"
#include "term.h"

#include <stdio.h>

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) g_pass += 1;
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

#define BUF_BYTES 131072u

static union { uint64_t align; unsigned char b[BUF_BYTES]; } g_src_buf;
static union { uint64_t align; unsigned char b[BUF_BYTES]; } g_dst_buf;
static unsigned char g_wsbuf[32768];

int main(void)
{
    lz2_arena src, dst;
    lz2_lvl_ws ws;
    lz2_lscope sc;
    lz2_term s1 = 0u, s2 = 0u, s3 = 0u;
    lz2_lvl p0, p1, p0b, mx1, mx2, lv1 = 0u, lv2 = 0u;
    uint32_t list_a = 0u, list_b = 0u, nx = 0u;
    struct lz2_arena_mark m;
    lz2_verdict vd;

    printf("level-clone 测试\n");
    printf("==============================\n\n");

    ck(lz2_arena_init_ex(&src, g_src_buf.b, BUF_BYTES, 256u, 128u, 16u) == LZ_OK,
       "source arena init_ex");
    ck(lz2_lvl_ws_init(&ws, g_wsbuf, sizeof g_wsbuf) == LZ_OK, "workspace init");
    sc.n_params = 4u;

    p0 = 0u;
    ck(lz2_level_param(&src, 0u, &p0) == LZ_OK, "param 0");
    /* a second, independently allocated but structurally identical level tree */
    ck(lz2_level_param(&src, 0u, &p0b) == LZ_OK, "duplicate param 0");
    ck(lz2_level_max_ex(&src, p0, p0b, &mx1) == LZ_OK, "max of duplicate params");
    ck(lz2_level_succ_ex(&src, mx1, &lv1) == LZ_OK, "symbolic level lv1");
    ck(lz2_level_param(&src, 1u, &p1) == LZ_OK, "param 1");
    ck(lz2_level_max_ex(&src, p1, p0, &mx2) == LZ_OK, "max p1 p0");
    lv2 = mx2;

    ck(lz2_sort(&src, lv1, &s1) == LZ_OK, "Sort 1 with symbolic level");
    ck(lz2_sort(&src, lv1, &s2) == LZ_OK, "Sort 2 same symbolic level");
    ck(lz2_sort(&src, lv2, &s3) == LZ_OK, "Sort 3 another symbolic level");

    /* 1. Sort flags and accessors */
    printf("[1] Sort flags / accessors]\n");
    ck(LZ2_LVL_IS_HANDLE(lz2_sort_level(&src, s1)), "sort accessor returns handle");
    ck(lz2_try_sort_level(&src, s1, &lv1) == LZ_OK && LZ2_LVL_IS_HANDLE(lv1),
       "try_sort_level returns handle");
    ck(lz2_try_sort_level(&src, s3, &lv2) == LZ_OK &&
       LZ2_LVL_HANDLE(lv1) != LZ2_LVL_HANDLE(lv2),
       "distinct symbolic sorts expose distinct handles");
    ck(((const struct lz2_tnode *)lz2_get(&src, s1))->flags == (uint8_t)LZ2_F_SORT_LVL,
       "Sort flag bit is set, not concrete mode");

    /* 2. structural equality and hash ignore handle identity */
    printf("\n[2] 结构相等与结构哈希不依赖句柄号]\n");
    ck(lz2_struct_eq(&src, s1, s2), "same level tree at two handles is structurally equal");
    ck(!lz2_struct_eq(&src, s1, s3), "different level trees are not structurally equal");
    uint32_t lh1 = 0u, lh2 = 0u;
    lz2_lvl lv1_a = 0u, lv1_b = 0u;
    {
        uint32_t h_a = 0u, h_b = 0u, h_c = 0u;
        ck(lz2_try_sort_level(&src, s1, &lv1_a) == LZ_OK, "read level a");
        ck(lz2_try_sort_level(&src, s2, &lv1_b) == LZ_OK, "read level b");
        ck(lz2_level_hash(&src, lv1_a, &h_a) && lz2_level_hash(&src, lv1_b, &h_b),
           "structural level hash succeeds");
        ck(h_a == h_b, "structurally equal levels hash equally (not by handle)");
        ck(lz2_level_hash(&src, lv2, &h_c) && h_c != h_a,
           "different level trees hash differently here");
        ck(lz2_level_hash(&src, 7u, &h_c) == 1 &&
           lz2_level_hash(&src, 7u, &h_b) == 1 && h_c == h_b,
           "concrete hash is stable");
    }
    /* reverse control: clearing the Sort flag makes the accessor read concrete
     * low bits; the criteria above would go red.  Verify the flag is needed. */
    {
        lz2_term t = 0u;
        ck(lz2_sort(&src, lv1, &t) == LZ_OK, "Sort for reverse-control check");
        ((struct lz2_tnode *)lz2_get(&src, t))->flags = 0u;
        ck(!LZ2_LVL_IS_HANDLE(lz2_sort_level(&src, t)),
           "reverse control: dropping flags loses the handle mode");
        ck(!lz2_struct_eq(&src, s1, t),
           "reverse control: dropped flags are structurally unequal");
    }

    /* 3. level argument list region and clone */
    printf("\n[3] clone 复制 level 节点区与实参链表区]\n");
    ck(lz2_lvlist_cons(&src, lv1, 0u, &list_a) == LZ_OK, "list node a");
    ck(lz2_lvlist_cons(&src, lv2, list_a, &list_b) == LZ_OK, "list node b");
    ck(lz2_arena_clone(&dst, g_dst_buf.b, BUF_BYTES, &src) == LZ_OK,
       "arena clone succeeds");
    ck(lz2_arena_invariant(&src) == LZ_OK, "source invariant OK");
    ck(lz2_arena_invariant(&dst) == LZ_OK, "cloned arena invariant OK");
    ck(dst.nlevels == src.nlevels && dst.nlvls == src.nlvls &&
       dst.nterms == src.nterms && dst.ntbl == src.ntbl,
       "clone copied every live region length");
    ck(lz2_try_sort_level(&dst, s1, &lv1) == LZ_OK && LZ2_LVL_IS_HANDLE(lv1),
       "cloned Sort still has handle mode");
    ck(lz2_struct_eq(&dst, s1, s1), "cloned term handles remain readable");
    ck(lz2_level_hash(&dst, lv1_a, &lh1) == 1, "cloned level hashes");
    ck(lz2_level_hash(&src, lv1_a, &lh2) == 1 && lh1 == lh2,
       "clone preserves structural level hash");
    ck(lz2_lvlist_get(&dst, list_b, &lv2, &nx) == LZ_OK &&
       LZ2_LVL_IS_HANDLE(lv2) && nx == list_a,
       "cloned list head points at the same next index");
    ck(lz2_lvlist_get(&dst, list_a, &lv1, &nx) == LZ_OK &&
       LZ2_LVL_IS_HANDLE(lv1) && nx == 0u, "cloned list tail readable");
    {
        lz2_verdict cv;
        ck(lz2_level_equiv_ex(&dst, &ws, sc,
                              lz2_sort_level(&dst, s1),
                              lz2_sort_level(&dst, s2), &cv) == LZ_OK &&
           lz2_v_is_yes(cv), "cloned symbolic levels compare equal in target");
        ck(lz2_level_equiv_ex(&dst, &ws, sc,
                              lz2_sort_level(&dst, s1),
                              lz2_sort_level(&dst, s3), &cv) == LZ_OK &&
           lz2_v_is_no(cv), "cloned distinct levels are still distinct");
    }
    ck(lz2_level_equiv_ex(&dst, &ws, sc, 2u, 2u, &vd) == LZ_OK &&
       lz2_v_is_yes(vd), "cloned arena accepts workspace decisions");

    /* 4. mark / rewind_ex and old rewind */
    printf("\n[4] mark / rewind_ex]\n");
    lz2_arena_mark(&src, &m);
    {
        lz2_lvl extra = 0u;
        lz2_term t = 0u;
        uint32_t before_nl = src.nlevels, before_nt = src.nterms;
        ck(lz2_level_param(&src, 2u, &extra) == LZ_OK, "extra level after mark");
        ck(lz2_sort(&src, extra, &t) == LZ_OK, "extra term after mark");
        ck(src.nlevels == before_nl + 1u && src.nterms == before_nt + 1u,
           "counters advanced");
        lz2_arena_rewind_ex(&src, m);
        ck(src.nlevels == before_nl && src.nterms == before_nt &&
           src.nlvls == m.nlvls && src.ntbl == m.ntbl,
           "rewind_ex restores all four counters");
        ck(lz2_arena_invariant(&src) == LZ_OK, "rewound arena invariant OK");
    }
    {
        uint32_t before_nl = src.nlevels;
        lz2_lvl extra = 0u;
        ck(lz2_level_param(&src, 2u, &extra) == LZ_OK, "extra level for old rewind");
        lz2_arena_rewind(&src, m.nterms, m.ntbl);
        ck(src.nlevels == before_nl + 1u,
           "old rewind only touches terms/tables, not levels");
    }

    /* 5. old init clone compatibility */
    printf("\n[5] 旧 init（纯具体）的 clone]\n");
    {
        lz2_arena old_src, old_dst;
        union { uint64_t u; unsigned char b[65536]; } a, b;
        lz2_term ts = 0u;
        lz2_lvl got = 0u;
        ck(lz2_arena_init(&old_src, a.b, sizeof a.b, 64u) == LZ_OK,
           "old source init");
        ck(lz2_sort(&old_src, 5u, &ts) == LZ_OK, "old concrete Sort");
        ck(lz2_arena_clone(&old_dst, b.b, sizeof b.b, &old_src) == LZ_OK,
           "old arena clone");
        ck(lz2_try_sort_level(&old_dst, ts, &got) == LZ_OK && got == 5u,
           "old concrete level survives clone");
        ck(old_dst.nlevels == 0u && old_dst.nlvls == 0u,
           "old clone carries zero level capacity");
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
