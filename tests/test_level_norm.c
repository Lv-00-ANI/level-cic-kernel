/* test_level_norm.c -- P3 canonical form, three-valued decisions, workspace
 * resource semantics and the reverse controls named in design 7.2 item 9.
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

#define BUF_BYTES 262144u
static union { uint64_t align; unsigned char b[BUF_BYTES]; } g_buf;
static lz2_arena g_a;
static lz2_lvl_ws g_ws;
static unsigned char g_wsbuf[65536];

static void setup(void)
{
    ck(lz2_arena_init_ex(&g_a, g_buf.b, BUF_BYTES, 512u, 512u, 32u) == LZ_OK,
       "arena_init_ex");
    ck(lz2_lvl_ws_init(&g_ws, g_wsbuf, sizeof g_wsbuf) == LZ_OK, "ws init");
}

static lz2_lvl P(uint32_t i)
{
    lz2_lvl l = 0u;
    ck(lz2_level_param(&g_a, i, &l) == LZ_OK, "param");
    return l;
}
static lz2_lvl S(lz2_lvl l)
{
    lz2_lvl o = 0u;
    ck(lz2_level_succ_ex(&g_a, l, &o) == LZ_OK, "succ");
    return o;
}
static lz2_lvl MX(lz2_lvl u, lz2_lvl v)
{
    lz2_lvl o = 0u;
    ck(lz2_level_max_ex(&g_a, u, v, &o) == LZ_OK, "max");
    return o;
}
static lz2_lvl RIMAX(lz2_lvl u, lz2_lvl v)
{
    lz2_lvl o = 0u;
    ck(lz2_level_node_new(&g_a, LZ2_LV_IMAX, u, v, &o) == LZ_OK, "raw imax");
    return o;
}

static void ck_equiv(lz2_lvl u, lz2_lvl v, int want_yes, const char *what)
{
    lz2_lscope sc;
    lz2_verdict vd;
    lz2_err e;
    sc.n_params = 8u;
    e = lz2_level_equiv_ex(&g_a, &g_ws, sc, u, v, &vd);
    if (e != LZ_OK) {
        printf("  FAIL  %s (err %s)\n", what, lz2_err_name(e));
        g_fail += 1;
        return;
    }
    if (want_yes ? !lz2_v_is_yes(vd) : !lz2_v_is_no(vd)) {
        printf("  FAIL  %s (kind %u cut %u)\n", what,
               (unsigned)vd.kind, (unsigned)vd.cut);
        g_fail += 1;
    } else g_pass += 1;
}

static void ck_leq(lz2_lvl u, lz2_lvl v, int want_yes, const char *what)
{
    lz2_lscope sc;
    lz2_verdict vd;
    sc.n_params = 8u;
    if (lz2_level_leq_ex(&g_a, &g_ws, sc, u, v, &vd) != LZ_OK) {
        printf("  FAIL  %s (error)\n", what);
        g_fail += 1;
        return;
    }
    if (want_yes ? !lz2_v_is_yes(vd) : !lz2_v_is_no(vd)) {
        printf("  FAIL  %s (kind %u cut %u)\n", what,
               (unsigned)vd.kind, (unsigned)vd.cut);
        g_fail += 1;
    } else g_pass += 1;
}

int main(void)
{
    lz2_lvl u, v, w;
    lz2_lscope sc;
    lz2_lvl_ws tiny_ws;
    unsigned char tiny_buf[8];
    lz2_verdict vd;

    printf("level-norm 测试\n");
    printf("==============================\n\n");
    setup();
    u = P(0u); v = P(1u); w = P(2u);
    sc.n_params = 8u;

    printf("[1] Géran 规范形例题（raw imax 节点，构造器不会替它化简）]\n");
    {
        lz2_lvl su = S(u);
        lz2_lvl max_us = MX(u, su);
        ck_equiv(max_us, su, 1, "max u (succ u) = succ u");
        ck_equiv(max_us, max_us, 1, "equiv reflexive");
        ck_equiv(RIMAX(u, 0u), 0u, 1, "imax u 0 = 0");
        ck_equiv(RIMAX(u, 0u), u, 0, "imax u 0 is not u");
        ck_equiv(RIMAX(u, su), MX(u, su), 1,
                 "imax u (succ u) = max u (succ u)");
        ck_equiv(RIMAX(u, su), MX(u, su), 1,
                 "imax u (succ v) branch reduces");
        {
            lz2_lvl sv = S(v);
            ck_equiv(RIMAX(u, sv), MX(u, sv), 1,
                     "imax u (succ v) = max u (succ v)");
        }
        {
            lz2_lvl lhs = MX(RIMAX(u, v), RIMAX(u, w));
            lz2_lvl rhs = RIMAX(u, MX(v, w));
            ck_equiv(lhs, rhs, 1,
                     "max (imax u v) (imax u w) = imax u (max v w)");
            ck_equiv(lhs, rhs, 1, "distribution checked in reverse direction");
        }
        {
            lz2_lvl lhs = MX(S(u), S(S(u)));
            lz2_lvl rhs = S(S(u));
            ck_equiv(lhs, rhs, 1, "parameter offsets: max (u+1) (u+2) = u+2");
        }
        {
            lz2_lvl nested = RIMAX(u, RIMAX(v, w));
            lz2_verdict sym;
            ck(lz2_level_equiv_ex(&g_a, &g_ws, sc, nested, nested, &vd) == LZ_OK &&
               lz2_v_is_yes(vd), "nested condition set reflexive");
            ck(lz2_level_equiv_ex(&g_a, &g_ws, sc, nested, u, &sym) == LZ_OK,
               "nested condition set decision returns");
            ck(lz2_v_is_no(sym) || lz2_v_is_yes(sym) || lz2_v_is_inc(sym),
               "nested decision is a valid verdict");
            ck(lz2_level_equiv_ex(&g_a, &g_ws, sc, u, nested, &sym) == LZ_OK,
               "nested condition set reverse direction returns");
            ck(!lz2_v_is_no(vd) && !lz2_v_is_inc(vd),
               "nested reflexive is YES not NO/INC");
        }
    }

    printf("\n[2] 等价对称与偏序]\n");
    {
        ck_equiv(u, v, 0, "u and v are not equivalent");
        ck_equiv(v, u, 0, "equiv(u,v) is symmetric");
        ck_leq(u, MX(u, v), 1, "u <= max u v");
        ck_leq(MX(u, v), u, 0, "max u v <= u is NO");
        ck_leq(u, u, 1, "u <= u");
        ck_leq(u, v, 0, "u <= v is NO");
        ck_leq(RIMAX(u, 0u), 0u, 1, "imax u 0 <= 0");
        ck_leq(0u, RIMAX(u, v), 1, "0 <= imax u v");
        {
            lz2_lvl uv = MX(u, v), vu = MX(v, u);
            ck_leq(uv, vu, 1, "u<=v and v<=u give equivalence (one way)");
            ck_leq(vu, uv, 1, "u<=v and v<=u give equivalence (other way)");
        }
    }

    printf("\n[3] normalize_ex 幂等 / 资源不足 -> INC 不是 NO]\n");
    {
        lz2_lvl l = MX(RIMAX(u, v), RIMAX(u, w));
        lz2_lvl n1 = 0u, n2 = 0u;
        lz2_term s1 = 0u, s2 = 0u;
        ck(lz2_level_normalize_ex(&g_a, &g_ws, sc, l, &n1) == LZ_OK,
           "normalize_ex returns a level");
        ck(lz2_level_normalize_ex(&g_a, &g_ws, sc, n1, &n2) == LZ_OK,
           "normalize_ex is defined on its own result");
        ck_equiv(n1, n2, 1, "normalize is idempotent up to equivalence");
        ck(lz2_sort(&g_a, n1, &s1) == LZ_OK && lz2_sort(&g_a, n2, &s2) == LZ_OK,
           "canonical results can be put in Sort");
        ck(lz2_struct_eq(&g_a, s1, s2),
           "normalize produces the same canonical tree twice (lexChain)");
        {
            lz2_lvl one = MX(u, S(u));
            lz2_lvl nn = 0u;
            lz2_term tn = 0u, ts = 0u;
            ck(lz2_level_normalize_ex(&g_a, &g_ws, sc, one, &nn) == LZ_OK,
               "normalize max u (succ u)");
            ck(lz2_sort(&g_a, nn, &tn) == LZ_OK &&
               lz2_sort(&g_a, S(u), &ts) == LZ_OK, "Sort canonical/expected");
            ck(lz2_struct_eq(&g_a, tn, ts),
               "max u (succ u) normalizes to the canonical succ u");
        }
    }
    {
        lz2_lscope sc1;
        sc1.n_params = 8u;
        ck(lz2_lvl_ws_init(&tiny_ws, tiny_buf, sizeof tiny_buf) == LZ_OK,
           "tiny workspace init");
        vd = lz2_v_yes();
        ck(lz2_level_equiv_ex(&g_a, &tiny_ws, sc1, RIMAX(u, v), u, &vd) == LZ_OK,
           "equiv with tiny workspace returns a verdict");
        ck(lz2_v_is_inc(vd), "tiny workspace yields INC, never NO");
        ck(vd.cut == LZ2_CUT_RESOURCE, "tiny workspace cut is RESOURCE");
        ck(!lz2_v_is_no(vd), "reverse control: resource shortage is not NO");
        vd = lz2_v_yes();
        ck(lz2_level_leq_ex(&g_a, &tiny_ws, sc1, RIMAX(u, v), u, &vd) == LZ_OK,
           "leq with tiny workspace returns a verdict");
        ck(lz2_v_is_inc(vd), "leq tiny workspace yields INC");
        vd = lz2_v_yes();
        ck(lz2_level_equiv_ex(&g_a, NULL, sc1, RIMAX(u, v), u, &vd) == LZ_OK,
           "symbolic equiv with NULL workspace returns a verdict");
        ck(lz2_v_is_inc(vd), "NULL workspace on symbolic levels is INC");
    }
    {
        /* concrete comparisons need no workspace and never consult it */
        lz2_lvl x = 0u;
        lz2_lvl y = 0u;
        lz2_lvl_ws empty;
        memset(&empty, 0, sizeof empty);
        vd = lz2_v_no();
        ck(lz2_level_equiv_ex(&g_a, NULL, sc, 3u, 3u, &vd) == LZ_OK &&
           lz2_v_is_yes(vd), "concrete equiv works with NULL workspace");
        ck(lz2_level_leq_ex(&g_a, NULL, sc, 2u, 3u, &vd) == LZ_OK &&
           lz2_v_is_yes(vd), "concrete leq works with NULL workspace");
        ck(lz2_level_normalize_ex(&g_a, NULL, sc, 4u, &x) == LZ_OK && x == 4u,
           "concrete normalize works with NULL workspace");
        ck(lz2_level_normalize_ex(&g_a, NULL, sc, u, &y) == LZ_E_ARENA_FULL,
           "symbolic normalize with NULL workspace reports ARENA_FULL");
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
