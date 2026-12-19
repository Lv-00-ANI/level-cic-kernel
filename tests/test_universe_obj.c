/* test_universe_obj.c -- P4: object-layer level metadata, env_adapter wiring,
 * and versioned serialization compatibility.
 */
#include "env_adapter.h"
#include "infer.h"
#include "level.h"
#include "obj.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"

#include <stdio.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;
static void ck(int c, const char *w)
{
    if (c) g_pass += 1;
    else { printf("  FAIL  %s\n", w); g_fail += 1; }
}

#define BUF_BYTES 262144u
static union { uint64_t align; unsigned char b[BUF_BYTES]; } g_buf;
static lz2_arena g_a;
static unsigned char g_thbuf[LZ2_THETA_MAX_BYTES];

_Alignas(8) static unsigned char g_ctl1[65536];
_Alignas(8) static unsigned char g_slots1[131072];
_Alignas(8) static unsigned char g_ctl2[65536];
_Alignas(8) static unsigned char g_slots2[131072];
_Alignas(8) static unsigned char g_ctl3[65536];
_Alignas(8) static unsigned char g_slots3[131072];

static unsigned char g_stream[65536];
static unsigned char g_stream4[65536];
static size_t g_wr, g_rd;

static int io_write(void *ctx, const void *buf, size_t n)
{
    (void)ctx;
    if (g_wr + n > sizeof g_stream) return -1;
    memcpy(g_stream + g_wr, buf, n);
    g_wr += n;
    return (int)n;
}
static int io_read(void *ctx, void *buf, size_t n)
{
    (void)ctx;
    if (g_rd + n > g_wr) return -1;
    memcpy(buf, g_stream4 + g_rd, n);
    g_rd += n;
    return (int)n;
}
static int io_tid(void *ctx, lz2_term t, uint32_t *id)
{
    (void)ctx;
    if (t == LZ2_TERM_NONE) { *id = 0u; return 0; }
    *id = (uint32_t)t;
    return 0;
}
static int io_tof(void *ctx, uint32_t id, lz2_term *out)
{
    lz2_arena *a = (lz2_arena *)ctx;
    if (id == 0u || id > a->nterms) return -1;
    *out = (lz2_term)id;
    return 0;
}

static lz2_term MkSort(lz2_lvl l)
{
    lz2_term t = 0u;
    ck(lz2_sort(&g_a, l, &t) == LZ_OK, "sort");
    return t;
}
static lz2_term MkPi(lz2_term d, lz2_term c)
{
    lz2_term t = 0u;
    ck(lz2_pi(&g_a, d, c, 0u, &t) == LZ_OK, "pi");
    return t;
}
static lz2_term MkConst(uint32_t obj, const lz2_lvl *args, uint32_t n)
{
    lz2_term t = 0u;
    ck(lz2_const_lvls(&g_a, (lz2_lscope){0xFFFFFFFFu}, obj, args, n, &t) == LZ_OK,
       "const_lvls");
    return t;
}

int main(void)
{
    lz2_theta *th;
    lz2_obj_pool *p1, *p2, *p3;
    lz2_env_obj_ctx ec;
    lz2_env env;
    lz2_lvl p0, p1v, s_p0;
    lz2_term type1, body1, type2, sort1, sort0, names;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_verdict v;
    lz2_term out = 0u;
    uint32_t arity = 99u;

    printf("universe-obj 测试\n");
    printf("==============================\n\n");

    ck(lz2_arena_init_ex(&g_a, g_buf.b, BUF_BYTES, 4096u, 1024u, 128u) == LZ_OK,
       "arena init_ex");
    th = lz2_theta_placement_new(g_thbuf);
    ck(th != NULL, "theta placement new");

    p0 = 0u;
    ck(lz2_level_param(&g_a, 0u, &p0) == LZ_OK, "param 0");
    p1v = 0u;
    ck(lz2_level_param(&g_a, 1u, &p1v) == LZ_OK, "param 1");
    s_p0 = 0u;
    ck(lz2_level_succ_ex(&g_a, p0, &s_p0) == LZ_OK, "succ param0");
    sort1 = MkSort(1u);
    sort0 = MkSort(0u);
    type1 = MkSort(s_p0);                   /* Sort (succ param0) */
    body1 = sort0;                           /* ignores universe */
    {
        lz2_term d = MkSort(p0), c = MkSort(p1v);
        type2 = MkPi(d, c);                 /* Pi(A:Sort a). Sort b */
    }
    names = sort0;

    p1 = lz2_obj_pool_placement_new(g_ctl1);
    ck(p1 != NULL, "pool 1 placement new");
    ck(lz2_obj_pool_init(p1, g_slots1, sizeof g_slots1, 16u) == LZ_OK,
       "pool 1 init");
    ck(lz2_obj_declare(&g_a, p1, 10u, type1, body1, 1, 0u, 0u, &h) == LZ_OK,
       "declare obj 10");
    ck(lz2_obj_declare(&g_a, p1, 11u, type2, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
       "declare obj 11");
    ck(lz2_obj_declare(&g_a, p1, 12u, sort1, sort0, 1, 0u, 0u, &h) == LZ_OK,
       "declare obj 12");
    ck(lz2_obj_set_decl_level_arity(p1, 10u, 1u) == LZ_OK, "set arity obj10");
    ck(lz2_obj_set_decl_level_arity(p1, 11u, 2u) == LZ_OK, "set arity obj11");
    ck(lz2_obj_set_decl_level_names(p1, 10u, names) == LZ_OK,
       "set level names obj10");

    printf("[1] 对象层 level_arity / level_names 元数据]\n");
    ck(lz2_obj_decl_level_arity(p1, 10u, &arity) == LZ_OK && arity == 1u,
       "arity obj10 = 1");
    ck(lz2_obj_decl_level_arity(p1, 11u, &arity) == LZ_OK && arity == 2u,
       "arity obj11 = 2");
    ck(lz2_obj_decl_level_arity(p1, 12u, &arity) == LZ_OK && arity == 0u,
       "undeclared arity defaults to 0");
    ck(lz2_obj_decl_level_arity(p1, 99u, &arity) == LZ_E_OBJ_NOT_FOUND,
       "unknown cid has no arity");
    {
        lz2_term names_out = LZ2_TERM_NONE;
        ck(lz2_obj_decl_level_names(p1, 10u, &names_out) == LZ_OK &&
           names_out == names, "level_names roundtrip in memory");
        ck(lz2_obj_decl_level_name(p1, 10u, &names_out) == LZ_OK &&
           names_out == names, "level_name alias");
        ck(lz2_obj_decl_level_names(p1, 11u, &names_out) == LZ_E_OBJ_NOT_FOUND,
           "absent level_names reports not found");
    }

    printf("\n[2] env_adapter 的 get_level_arity 与 infer/whnf]\n");
    lz2_env_obj_ctx_init(&ec, p1, &g_a);
    lz2_env_from_obj(&ec, &env);
    ck(env.get_level_arity != NULL, "adapter supplies get_level_arity");
    ck(env.get_level_arity(env.ctx, 10u, &arity) == LZ2_LOOKUP_OK &&
       arity == 1u, "adapter returns arity 1");
    ck(env.get_level_arity(env.ctx, 12u, &arity) == LZ2_LOOKUP_OK &&
       arity == 0u, "adapter returns explicit arity 0");
    ck(env.get_level_arity(env.ctx, 99u, &arity) == LZ2_LOOKUP_MISSING,
       "adapter returns MISSING for unknown object");
    {
        lz2_delta d;
        uint32_t db[32];
        lz2_term c = MkConst(10u, (lz2_lvl[]){0u}, 1u);
        lz2_term c2 = MkConst(10u, (lz2_lvl[]){1u}, 1u);
        lz2_term c_missing = (lz2_term)0u;
        lz2_delta_init(&d, db, 32u);
        v = lz2_infer(&g_a, &env, th, &d, lz2_fuel_default(), c, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out) &&
           lz2_sort_level(&g_a, out) == 1u,
           "infer via env_adapter: obj10@{0} : Sort 1");
        lz2_delta_init(&d, db, 32u);
        v = lz2_infer(&g_a, &env, th, &d, lz2_fuel_default(),
                      c2, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out) &&
           lz2_sort_level(&g_a, out) == 2u,
           "infer via env_adapter: obj10@{1} : Sort 2");
        lz2_delta_init(&d, db, 32u);
        v = lz2_whnf_conv(&g_a, &env, &d, lz2_fuel_default(), c2, &out, NULL);
        ck(lz2_v_is_yes(v) && lz2_is_sort(&g_a, out) &&
           lz2_sort_level(&g_a, out) == 0u,
           "whnf via env_adapter unfolds obj10@{1} body to Sort 0");
        ck(lz2_const(&g_a, 10u, &c_missing) == LZ_OK, "missing-args Const built");
        lz2_delta_init(&d, db, 32u);
        v = lz2_infer(&g_a, &env, th, &d, lz2_fuel_default(),
                      c_missing, &out, NULL);
        ck(!lz2_v_is_yes(v), "env_adapter arity 1 rejects missing arguments");
    }

    printf("\n[3] 对象池 I/O v5 往返与 v4 兼容读取]\n");
    {
        lz2_obj_io io;
        memset(&io, 0, sizeof io);
        io.write = io_write; io.read = io_read;
        io.term_id = io_tid; io.term_of = io_tof;
        io.arena = &g_a; io.ctx = &g_a;
        g_wr = 0u; g_rd = 0u;
        ck(lz2_obj_save(p1, &io) == LZ_OK, "save v5 pool");
        memcpy(g_stream4, g_stream, g_wr);
        p2 = lz2_obj_pool_placement_new(g_ctl2);
        ck(p2 != NULL && lz2_obj_pool_init(p2, g_slots2, sizeof g_slots2, 16u) == LZ_OK,
           "pool 2 init");
        g_rd = 0u;
        {
            lz2_err le = lz2_obj_load(p2, &io);
            ck(le == LZ_OK, "load v5 pool");
        }
        ck(lz2_obj_decl_level_arity(p2, 10u, &arity) == LZ_OK && arity == 1u,
           "v5 load preserves arity 1");
        ck(lz2_obj_decl_level_arity(p2, 11u, &arity) == LZ_OK && arity == 2u,
           "v5 load preserves arity 2");
        {
            lz2_term names_out = LZ2_TERM_NONE;
            ck(lz2_obj_decl_level_names(p2, 10u, &names_out) == LZ_OK &&
               names_out == names, "v5 load preserves level_names");
        }
        /* Build a v4 stream from the v5 encoding: same header except version,
         * and drop the two appended words from each entry. */
        {
            uint32_t nent = 0u;
            size_t off, dst = 28u;
            uint32_t i;
            memcpy(g_stream4, g_stream, 28u);
            g_stream4[4] = 4u; g_stream4[5] = 0u;
            g_stream4[6] = 0u; g_stream4[7] = 0u;
            nent = (uint32_t)g_stream[20] | ((uint32_t)g_stream[21] << 8) |
                   ((uint32_t)g_stream[22] << 16) | ((uint32_t)g_stream[23] << 24);
            off = 28u;
            for (i = 0u; i < nent; i += 1u) {
                memcpy(g_stream4 + dst, g_stream + off, 64u);
                dst += 64u;
                off += 72u;
            }
            g_wr = dst;
            p3 = lz2_obj_pool_placement_new(g_ctl3);
            ck(p3 != NULL && lz2_obj_pool_init(p3, g_slots3, sizeof g_slots3, 16u) == LZ_OK,
               "pool 3 init");
            g_rd = 0u;
            ck(lz2_obj_load(p3, &io) == LZ_OK, "load v4 stream (compat)");
            ck(lz2_obj_decl_level_arity(p3, 10u, &arity) == LZ_OK && arity == 0u,
               "v4 load defaults arity to 0");
            {
                lz2_term names_out = LZ2_TERM_NONE;
                ck(lz2_obj_decl_level_names(p3, 10u, &names_out) ==
                   LZ_E_OBJ_NOT_FOUND, "v4 load has no level_names");
            }
        }
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
