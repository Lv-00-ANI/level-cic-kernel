/* test_level_expr.c -- P1/P2 representation, expression constructors, scope,
 * overflow and arena-invariant criteria (design 7.2 items 1, 2, 3, 8).
 */
#include "level.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) g_pass += 1;
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

_Static_assert(sizeof(lz2_lvl) == 8u, "lz2_lvl must be 64-bit");
_Static_assert(sizeof(struct lz2_tnode) == 20u, "term node stays 20 bytes");
_Static_assert(sizeof(struct lz2_lnode) == 24u, "level node is 24 bytes");
_Static_assert(sizeof(struct lz2_lvlist) == 16u, "level list node is 16 bytes");

#define BUF_BYTES 65536u

static union {
    uint64_t align;
    unsigned char b[BUF_BYTES];
} g_buf;

static lz2_arena g_a;
static lz2_lvl_ws g_ws;
static unsigned char g_wsbuf[8192];

static void setup(uint32_t tcap, uint32_t lcap, uint32_t vcap)
{
    lz2_err e = lz2_arena_init_ex(&g_a, g_buf.b, BUF_BYTES, tcap, lcap, vcap);
    ck(e == LZ_OK, "arena_init_ex succeeds");
    ck(lz2_lvl_ws_init(&g_ws, g_wsbuf, sizeof g_wsbuf) == LZ_OK,
       "workspace init succeeds");
}

static lz2_lvl P(uint32_t i)
{
    lz2_lvl l = 0u;
    lz2_err e = lz2_level_param(&g_a, i, &l);
    ck(e == LZ_OK, "param constructed");
    return l;
}

static lz2_lvl S(lz2_lvl l)
{
    lz2_lvl o = 0u;
    ck(lz2_level_succ_ex(&g_a, l, &o) == LZ_OK, "succ_ex constructed");
    return o;
}

static lz2_lvl MX(lz2_lvl u, lz2_lvl v)
{
    lz2_lvl o = 0u;
    ck(lz2_level_max_ex(&g_a, u, v, &o) == LZ_OK, "max_ex constructed");
    return o;
}

static lz2_lvl IM(lz2_lvl u, lz2_lvl v)
{
    lz2_lvl o = 0u;
    ck(lz2_level_imax_ex(&g_a, u, v, &o) == LZ_OK, "imax_ex constructed");
    return o;
}

/* Structural comparison of two level values through Sort wrappers. */
static int same_level(lz2_lvl x, lz2_lvl y)
{
    lz2_term tx = 0u, ty = 0u;
    if (lz2_sort(&g_a, x, &tx) != LZ_OK) return 0;
    if (lz2_sort(&g_a, y, &ty) != LZ_OK) return 0;
    return lz2_struct_eq(&g_a, tx, ty);
}

int main(void)
{
    printf("level-expr 测试\n");
    printf("==============================\n\n");

    /* ---------------- 1. concrete values and representation ---------------- */
    printf("[1] 64 位表示与具体层级]\n");
    {
        setup(64u, 32u, 8u);
        ck(LZ2_LVL_IS_CONCRETE((lz2_lvl)0u), "0 is concrete Prop");
        ck(LZ2_LVL_IS_CONCRETE((lz2_lvl)LZ2_LVL_MAX), "MAX is a concrete value");
        ck(LZ2_LVL_IS_CONCRETE((lz2_lvl)0x12345678u), "32-bit concrete survives");
        ck(!LZ2_LVL_IS_HANDLE((lz2_lvl)7u), "concrete is not a handle");
        {
            lz2_lvl h = 0u;
            ck(lz2_level_param(&g_a, 0u, &h) == LZ_OK, "param handle allocated");
            ck(LZ2_LVL_IS_HANDLE(h), "symbolic level has handle tag");
            ck(LZ2_LVL_HANDLE(h) == 1u, "first level node is handle 1");
            ck((h & 0xFFFFFFFFu) == 1u && (h >> 32u) == 1u,
               "handle layout is (1 << 32) | 1");
        }
        /* concrete Sort keeps the old numeric value */
        {
            lz2_term t = 0u;
            lz2_lvl lv = 0u;
            ck(lz2_sort(&g_a, LZ2_LVL_MAX, &t) == LZ_OK, "Sort MAX constructed");
            ck(lz2_try_sort_level(&g_a, t, &lv) == LZ_OK, "Sort MAX readable");
            ck(lv == LZ2_LVL_MAX, "Sort MAX reads back as MAX");
            ck(lz2_sort_level(&g_a, t) == LZ2_LVL_MAX, "accessor returns MAX");
        }
        /* old Pi and new imax agree on a 96x96 grid of concrete values */
        {
            unsigned d, c;
            int same = 1;
            for (d = 0u; d < 96u; d += 1u) {
                for (c = 0u; c < 96u; c += 1u) {
                    lz2_lvl o = 0u;
                    if (lz2_level_imax_ex(&g_a, (lz2_lvl)d, (lz2_lvl)c, &o) != LZ_OK)
                        same = 0;
                    if (o != lz2_level_of_pi((lz2_lvl)d, (lz2_lvl)c)) same = 0;
                }
            }
            ck(same, "96x96 concrete Pi grid: old Pi == imax_ex");
        }
        /* to_offset keeps the old concrete decomposition */
        {
            lz2_lvl base = 99u;
            unsigned k = 999u;
            lz2_to_offset(7u, &base, &k);
            ck(base == 0u && k == 7u, "to_offset(concrete) = (0, l)");
        }
    }

    /* ---------------- 2. invalid shapes and scope ---------------- */
    printf("\n[2] 非法句柄 / tag / scope / 区域越界]\n");
    {
        setup(64u, 8u, 4u);
        lz2_lvl bad = LZ2_LVL_MAKE_HANDLE(0u);
        lz2_lvl o = 0u;
        ck(lz2_level_succ_ex(&g_a, bad, &o) == LZ_E_BAD_REF,
           "0 handle rejected");
        ck(lz2_level_succ_ex(&g_a, LZ2_LVL_MAKE_HANDLE(999u), &o) == LZ_E_BAD_REF,
           "out-of-range handle rejected");
        ck(lz2_level_node_new(&g_a, (lz2_lv_tag)77, 0u, 0u, &o) == LZ_E_BAD_REF,
           "invalid level tag rejected");
        {
            lz2_lvl p = P(1u);
            lz2_term t = 0u;
            lz2_lscope sc;
            lz2_verdict v;
            sc.n_params = 1u;
            ck(lz2_sort_scoped(&g_a, sc, p, &t) == LZ_E_BAD_REF,
               "param 1 rejected under scope n_params=1");
            t = 0u;
            ck(lz2_sort(&g_a, p, &t) == LZ_OK, "unscoped Sort accepts param 1");
            ck(lz2_sort_scoped(&g_a, sc, p, &t) == LZ_E_BAD_REF,
               "sort_scoped rejects the same level");
            v = lz2_v_yes();
            ck(lz2_level_equiv_ex(&g_a, &g_ws, sc, p, p, &v) == LZ_E_BAD_REF,
               "equiv_ex rejects out-of-scope parameter");
            ck(lz2_v_is_yes(v), "verdict left untouched on structural error");
        }
        /* region limits: level nodes */
        {
            lz2_arena a2;
            union { uint64_t u; unsigned char b[BUF_BYTES]; } store;
            lz2_lvl x = 0u;
            lz2_err e = lz2_arena_init_ex(&a2, store.b, BUF_BYTES, 32u, 2u, 2u);
            ck(e == LZ_OK, "small level arena init");
            ck(lz2_level_param(&a2, 0u, &x) == LZ_OK, "level node 1");
            ck(lz2_level_param(&a2, 1u, &x) == LZ_OK, "level node 2");
            ck(lz2_level_param(&a2, 2u, &x) == LZ_E_ARENA_FULL,
               "level-node region overflow reports ARENA_FULL");
            {
                uint32_t lh = 0u;
                ck(lz2_lvlist_cons(&a2, 0u, 0u, &lh) == LZ_OK, "list node 1");
                ck(lz2_lvlist_cons(&a2, 0u, 0u, &lh) == LZ_OK, "list node 2");
                ck(lz2_lvlist_cons(&a2, 0u, 0u, &lh) == LZ_E_ARENA_FULL,
                   "list-node region overflow reports ARENA_FULL");
            }
        }
        /* compatibility init: concrete only */
        {
            lz2_arena a3;
            union { uint64_t u; unsigned char b[BUF_BYTES]; } store;
            lz2_term t = 0u;
            lz2_lvl lv = 0u, x = 0u;
            ck(lz2_arena_init(&a3, store.b, BUF_BYTES, 64u) == LZ_OK,
               "old init still succeeds");
            ck(lz2_sort(&a3, 5u, &t) == LZ_OK, "old init stores concrete Sort");
            ck(lz2_try_sort_level(&a3, t, &lv) == LZ_OK && lv == 5u,
               "old init reads concrete level back");
            ck(lz2_level_param(&a3, 0u, &x) == LZ_E_ARENA_FULL,
               "old init has no level region: symbolic build fails");
        }
    }

    /* ---------------- 3. invariant catches corruption ---------------- */
    printf("\n[3] arena_invariant 的标记与引用检查]\n");
    {
        lz2_lvl p = 0u;
        lz2_term t = 0u;
        setup(64u, 16u, 8u);
        p = P(0u);
        ck(lz2_sort(&g_a, p, &t) == LZ_OK, "symbolic Sort built");
        ck(lz2_arena_invariant(&g_a) == LZ_OK, "fresh symbolic arena invariant OK");
        /* flag exclusivity: concrete+handle flags together */
        {
            uint8_t saved = g_a.terms[t - 1u].flags;
            g_a.terms[t - 1u].flags = (uint8_t)(LZ2_F_SORT_LVL | LZ2_F_HDR);
            ck(lz2_arena_invariant(&g_a) != LZ_OK,
               "invariant rejects Sort with mixed flags");
            g_a.terms[t - 1u].flags = saved;
        }
        /* handle out of range in Sort */
        {
            uint32_t saved = g_a.terms[t - 1u].a;
            g_a.terms[t - 1u].a = 999u;
            ck(lz2_arena_invariant(&g_a) != LZ_OK,
               "invariant rejects Sort handle out of range");
            g_a.terms[t - 1u].a = saved;
        }
        /* level node tag */
        {
            uint8_t saved = g_a.levels[0].tag;
            g_a.levels[0].tag = 99u;
            ck(lz2_arena_invariant(&g_a) != LZ_OK,
               "invariant rejects invalid level tag");
            g_a.levels[0].tag = saved;
        }
        /* forward/self reference in a level node */
        {
            lz2_lvl h = 0u, self;
            lz2_err e = lz2_level_node_new(&g_a, LZ2_LV_MAX, p, p, &h);
            ck(e == LZ_OK, "max node built");
            self = LZ2_LVL_MAKE_HANDLE(LZ2_LVL_HANDLE(h));
            g_a.levels[LZ2_LVL_HANDLE(h) - 1u].a = self;
            ck(lz2_arena_invariant(&g_a) != LZ_OK,
               "invariant rejects level self-reference");
            g_a.levels[LZ2_LVL_HANDLE(h) - 1u].a = p;
        }
        /* lvlist cycle */
        {
            uint32_t lh = 0u;
            ck(lz2_lvlist_cons(&g_a, p, 0u, &lh) == LZ_OK, "list built");
            g_a.lvls[lh - 1u].next = lh;
            ck(lz2_arena_invariant(&g_a) != LZ_OK,
               "invariant rejects lvlist cycle");
            g_a.lvls[lh - 1u].next = 0u;
        }
        ck(lz2_arena_invariant(&g_a) == LZ_OK, "restored arena invariant OK");
    }

    /* ---------------- 4. expression constructors ---------------- */
    printf("\n[4] 构造器：具体/符号、幂等、交换、结合、succ 计数]\n");
    {
        setup(192u, 128u, 16u);
        lz2_lvl u = P(0u), v = P(1u), w = P(2u);
        lz2_lvl su = S(u), ssu = S(su);
        ck(MX(u, u) == u, "max u u is structurally u");
        ck(MX(u, 0u) == u && MX(0u, u) == u, "max u 0 = u");
        ck(MX(3u, 5u) == 5u, "max concrete numbers");
        ck(IM(u, 0u) == 0u, "imax u 0 = 0");
        ck(IM(2u, 9u) == 9u, "imax concrete computes max");
        ck(IM(u, u) == u, "imax u u = u");
        ck(same_level(IM(u, su), MX(u, su)), "imax u (succ u) = max u (succ u)");
        {
            lz2_verdict e1, e2;
            lz2_lscope sc;
            sc.n_params = 3u;
            ck(lz2_level_equiv_ex(&g_a, &g_ws, sc,
                                  MX(MX(u, v), w), MX(u, MX(v, w)), &e1) == LZ_OK &&
               lz2_v_is_yes(e1), "max is associative");
            ck(lz2_level_equiv_ex(&g_a, &g_ws, sc,
                                  MX(u, v), MX(v, u), &e2) == LZ_OK &&
               lz2_v_is_yes(e2), "max is commutative");
        }
        ck(S(ssu) != su, "successor changes the level");
        /* succ flattening: succ(succ u) has one SUCC node with count 2 */
        {
            lz2_lvl h = LZ2_LVL_HANDLE(ssu);
            ck(h != 0u && g_a.levels[h - 1u].tag == (uint8_t)LZ2_LV_SUCC,
               "succ node tag");
            ck(g_a.levels[h - 1u].b == 2u, "succ counts are folded");
        }
    }

    /* ---------------- 5. overflow ---------------- */
    printf("\n[5] 溢出必须报错、不得回绕]\n");
    {
        lz2_lvl out = 0u;
        lz2_verdict vd;
        lz2_lscope sc;
        setup(128u, 128u, 8u);
        ck(lz2_level_succ_ex(&g_a, LZ2_LVL_MAX, &out) == LZ2_E_LEVEL_OVERFLOW,
           "succ_ex(MAX) = LEVEL_OVERFLOW");
        ck(strcmp(lz2_err_name(LZ2_E_LEVEL_OVERFLOW), "LEVEL_OVERFLOW") == 0,
           "LEVEL_OVERFLOW has a name");
        {
            lz2_lvl p = P(0u), s = 0u, s2 = 0u;
            ck(lz2_level_node_new(&g_a, LZ2_LV_SUCC, p, LZ2_LVL_MAX, &s) == LZ_OK,
               "succ^MAX(param) node is representable");
            ck(lz2_level_succ_ex(&g_a, s, &out) == LZ2_E_LEVEL_OVERFLOW,
               "succ of succ^MAX(param) overflows the offset");
            ck(lz2_level_node_new(&g_a, LZ2_LV_SUCC, s, 1u, &s2) == LZ_OK,
               "nested succ node built for normalizer test");
            ck(lz2_level_normalize_ex(&g_a, &g_ws, (lz2_lscope){1u}, s2, &out) ==
               LZ2_E_LEVEL_OVERFLOW,
               "normalizer surfaces offset overflow");
            sc.n_params = 1u;
            ck(lz2_level_equiv_ex(&g_a, &g_ws, sc, s2, p, &vd) == LZ_OK,
               "equiv over overflowing level returns");
            ck(lz2_v_is_inc(vd) && vd.cut == LZ2_CUT_LEVEL,
               "overflow becomes INC/CUT_LEVEL, not NO");
            ck(!lz2_v_is_no(vd), "overflow is not silently NO");
        }
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
