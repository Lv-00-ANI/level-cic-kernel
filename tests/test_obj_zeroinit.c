/* test_obj_zeroinit.c - pool reuse / dirty buffers / freed slots must not leak state
 *
 * ## The defect this pins (audit R183, D1 + D6 + D7 -- all introduced by R180-R182)
 *
 * `lz2_obj_ent` grew fields (`ty`, `height`, `flags`, `meta`, `info_scalar[]`,
 * `info_termv[]`) but only `create` cleared them. Both other allocation paths
 * left garbage behind:
 *
 *     lz2_obj_pool_init   only cleared the 7 old fields
 *     lz2_obj_bind_const  only wrote type_id/refcount/payload/cid/info_mask
 *
 * Measured consequences:
 *
 *     init -> declare(100) -> unref -> init      (obj.h says pools are REUSABLE)
 *       -> bind_const(200)
 *       -> decl_type(200) == OK, out = the OLD declaration's type
 *       -> infer(Const 200) == **YES**            <- a false success
 *
 *     a slot carrying an uninitialised `meta`
 *       -> is_instance(binding) == 1
 *       -> unref(binding) **decrements an unrelated object's refcount** and kills it
 *
 * ## What is pinned
 *
 *   1  pool reuse: after init, a binding record is NOT a declaration
 *   2  a fresh pool's slots are fully zero (a 0xFF-filled slot buffer is scrubbed)
 *   3  a binding created in a reused pool never looks like an instance
 *   4  releasing an object that carried headers/type/instance leaves a CLEAN slot
 *      (the invariant enforces "free slots are all-zero")
 *   5  instance_type on an instance whose type has been stolen away => BAD_REF,
 *      never OK with a dead handle
 */
#include "env_adapter.h"
#include "obj.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 21];
static _Alignas(8) unsigned char g_ctlbuf[4096];
static _Alignas(8) unsigned char g_slots[8192];
static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

static lz2_term lam(lz2_term d, lz2_term b)
{
    lz2_term t = 0;
    (void)lz2_lam(&g_a, d, b, 0u, &t);
    return t;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_handle h = 0, hb = 0, ty = 0, inst = 0, got = 0;
    lz2_term s0 = 0, s1 = 0, body = 0, outt = 0;
    lz2_env env;
    size_t k;

    printf("LevelZero kernel v2 - pool reuse / dirty slots must not leak state\n");
    printf("==================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u) == LZ_OK, "setup: arena");
    p = lz2_obj_pool_placement_new(g_ctlbuf);
    ck(p != NULL, "setup: pool placement");
    if (p == NULL) { printf("PASS 0/1\n"); return 1; }

    s0 = srt(0u);
    s1 = srt(1u);
    body = lam(s0, s0);

    /* ---- 1/2: 0xFF-dirty slot buffer must be scrubbed by init ---- */
    for (k = 0u; k < sizeof g_slots; k += 1u) g_slots[k] = 0xFFu;
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, 16u) == LZ_OK,
       "1: init over a 0xFF-filled slot buffer");
    ck(lz2_obj_invariant(p) == LZ_OK,
       "2: **a freshly initialised pool is clean even if the buffer was dirty**");
    ck(lz2_obj_count(p) == 0u, "2: no live objects");

    /* ---- 1: declare, release, REUSE the pool ---- */
    ck(lz2_obj_declare(&g_a, p, 100u, s0, body, 1, 7u, 0u, &h) == LZ_OK,
       "1: declare(100) in generation 1");
    ck(lz2_obj_unref(p, h) == LZ_OK, "1: release it");
    ck(lz2_obj_invariant(p) == LZ_OK,
       "4: **the released slot is fully clean (invariant checks ty/height/meta/info_*)**");

    /* obj.h explicitly says a pool may be reused */
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, 16u) == LZ_OK,
       "1: reuse the pool (generation 2)");
    ck(lz2_obj_bind_const(&g_a, p, 200u, s1, &hb) == LZ_OK, "1: bind_const(200)");
    outt = 0;
    ck(lz2_obj_decl_type(p, 200u, &outt) == LZ_E_OBJ_NOT_FOUND,
       "1: **a binding in a reused pool is NOT a declaration**"
       " (before: OK + the OLD declaration's type)");
    ck(lz2_obj_is_instance(p, hb) == 0,
       "3: **a binding never looks like an instance**"
       " (before: an uninitialised meta made it one)");
    ck(lz2_obj_invariant(p) == LZ_OK, "1: invariant after bind_const");

    /* the kernel-level env must not answer for it either */
    { lz2_env_obj_ctx _ctx; lz2_env_obj_ctx_init(&_ctx, p, &g_a); lz2_env_from_obj(&_ctx, &env); };
    got = LZ2_HANDLE_NONE;
    ck(env.get_type(env.ctx, 200u, &outt) == LZ2_LOOKUP_MISSING,
       "1: **env.get_type(200) == MISSING** (before: OK with the stale type)");

    /* ---- 4: an object carrying headers + instance link leaves a clean slot ---- */
    ck(lz2_obj_create_type(p, 0u, &ty) == LZ_OK, "4: create a type object");
    ck(lz2_obj_create(p, 20u, (uint8_t)LZ2_OBJ_INFO_CREATOR, &inst) == LZ_OK,
       "4: create an instance");
    ck(lz2_obj_set_info_scalar(p, inst, (uint8_t)LZ2_OBJ_INFO_CREATOR, 7u) == LZ_OK,
       "4: give it a CREATOR value");
    ck(lz2_obj_bind_instance(p, inst, ty) == LZ_OK, "4: bind it to the type");
    ck(lz2_obj_unref(p, inst) == LZ_OK, "4: release the instance");
    ck(lz2_obj_invariant(p) == LZ_OK,
       "4: **its slot is clean afterwards** (no residual info_*/meta)");

    /* ---- 5: instance whose type was stolen away ---- */
    ck(lz2_obj_create(p, 21u, 0u, &inst) == LZ_OK, "5: create another instance");
    ck(lz2_obj_bind_instance(p, inst, ty) == LZ_OK, "5: bind it");
    ck(lz2_obj_unref(p, ty) == LZ_OK, "5: creator drops the type");
    ck(lz2_obj_unref(p, ty) == LZ_OK,
       "5: a second (out-of-band) release steals the instance's reference");
    ck(lz2_obj_is_type(p, ty) == 0, "5: the type is now dead");
    ck(lz2_obj_instance_type(p, inst, &got) == LZ_E_BAD_REF,
       "5: **instance_type must refuse a dead type** (before: OK + a dead handle)");
    ck(lz2_obj_invariant(p) == LZ_E_INTERNAL,
       "5: and the invariant reports the dangling link (INTERNAL, not OK)");

    
    /* ---- R191 (audit #10 D2): reuse must NOT reissue handles ---- */
    {
        lz2_handle h1b = 0, h2b = 0;
        lz2_obj_pool *q;
        _Alignas(8) unsigned char cb2[512];
        _Alignas(8) unsigned char sb2[4096];

        q = lz2_obj_pool_placement_new(cb2);
        ck(q != NULL, "D2: fresh control block");
        ck(lz2_obj_pool_init(q, sb2, sizeof sb2, 8u) == LZ_OK, "D2: init #1");
        ck(lz2_obj_create(q, 40u, 0u, &h1b) == LZ_OK, "D2: create h1");
        ck(lz2_obj_count(q) == 1u, "D2: one live");

        /* reuse with a LIVE object must be refused */
        ck(lz2_obj_pool_init(q, sb2, sizeof sb2, 8u) == LZ_E_BAD_REF,
           "D2: **reuse with a live object => BAD_REF** (no silent orphaning)");

        ck(lz2_obj_unref(q, h1b) == LZ_OK, "D2: release it");
        ck(lz2_obj_count(q) == 0u, "D2: zero live");
        ck(lz2_obj_pool_init(q, sb2, sizeof sb2, 8u) == LZ_OK,
           "D2: reuse now allowed");

        ck(lz2_obj_type(q, h1b) == 0u, "D2: stale handle reads nothing");
        ck(lz2_obj_unref(q, h1b) == LZ_E_BAD_REF, "D2: **stale handle cannot unref**");

        ck(lz2_obj_create(q, 41u, 0u, &h2b) == LZ_OK, "D2: create h2");
        ck(h2b != h1b, "D2: **the new object gets a NEW handle** (was: same value => ABA)");
        ck(lz2_obj_refcount(q, h2b) == 1u, "D2: h2 owns exactly one reference");
        ck(lz2_obj_unref(q, h1b) == LZ_E_BAD_REF,
           "D2: **a stale unref still cannot touch h2**");
        ck(lz2_obj_refcount(q, h2b) == 1u, "D2: h2's refcount is untouched");
        ck(lz2_obj_unref(q, h2b) == LZ_OK, "D2: clean up");
        ck(lz2_obj_invariant(q) == LZ_OK, "D2: invariant holds");
    }


    /* ---- R198 (audit #11 D5): an exhausted pool says so AT INIT ---- */
    {
        _Alignas(8) unsigned char cb5[512];      /* OWN control block: g_ctlbuf is in use */
        _Alignas(8) unsigned char sb5[4096];
        lz2_obj_pool *q5 = lz2_obj_pool_placement_new(cb5);
        lz2_err e5 = LZ_OK;
        uint32_t n5 = 0u, k5;

        ck(q5 != NULL && lz2_obj_pool_init(q5, sb5, sizeof sb5, 4u) == LZ_OK,
           "R198: pool with cap=4");
        /* ★ **R255（审核 #18 的 D4/D5）**：有回收之后，"历史数量上限"不再限制创建。
         * 旧断言（建满 cap 个后 `pool_init` 报 ARENA_FULL）钉的是无回收的年代。
         * 现在的真相是反过来的：一个 cap=4 的池能建**远超 4 个**（每次释放都被回收）。 */
        for (k5 = 0u; k5 < 100u; k5 += 1u) {
            lz2_handle t5 = 0;

            if (lz2_obj_create(q5, 20u, 0u, &t5) == LZ_OK) {
                n5 += 1u;
                (void)lz2_obj_unref(q5, t5);
            } else {
                break;
            }
            e5 = lz2_obj_pool_init(q5, sb5, sizeof sb5, 4u);
        }
        ck(n5 == 100u,
           "R198: **a cap=4 pool yields 100 creates** -- recycling, not a history cap");
        ck(e5 == LZ_OK, "R198: and init on a recyclable pool keeps succeeding");
    }

printf("\n==================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}