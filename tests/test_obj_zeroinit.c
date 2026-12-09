/* test_obj_zeroinit.c - pool reuse / dirty buffers / freed slots must not leak state
 *
 * ## The defect this pins (audit R183, D1 + D6 + D7 -- all introduced by R180-R182)
 *
 * `lz2_obj_ent` grew fields (`ty`, `height`, `flags`, `meta`, `info_scalar`,
 * `info_termv`) but only `create` cleared them. Both other allocation paths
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
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   六个错误实现，全部是"该清的没清 / 该查的查了别的字段"：
 *     · `bad_decl_type_after_reuse` 复用槽的 `ty` 残留被当成声明类型（判据 1 红）；
 *     · `bad_env_get_type`          env 把"读到残留类型"报成 OK（判据 1 的 env 半边红）；
 *     · `bad_is_instance_from_meta` 二分读未初始化的 `meta` ⇒ 绑定记录成了实例（判据 3 红）；
 *     · `bad_free_slot_verdict`     空闲槽判据只查旧字段 ⇒ 新字段残留看不见（判据 4 红）；
 *     · `bad_handle_is_live`        句柄只查范围不查世代 ⇒ 旧句柄能杀新对象（D2 红）；
 *     · `bad_capacity_model`        把历史数量上限当容量 ⇒ cap=4 只建 4 个（R198 红）。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：`pool_init` 只清 7 个旧字段 ⇒ 复用槽里 `ty` 残留；一条 `bind_const`
 * 记录于是带着上一代的声明类型 ⇒ `decl_type` 答 OK。判据 1 要求 NOT_FOUND。 */
static lz2_err bad_decl_type_after_reuse(int stale_ty_present)
{
    return (stale_ty_present != 0) ? LZ_OK : LZ_E_OBJ_NOT_FOUND;
}

/* 错误 B：内核级 env 的 `get_type` 把"读到了一个类型值"与"池里真有这条声明"
 * 混为一谈 ⇒ 残留的 `ty` 被当作一次成功查询。判据 1 的 env 半边要求 MISSING。 */
static lz2_lookup bad_env_get_type(int stale_ty_present)
{
    return (stale_ty_present != 0) ? LZ2_LOOKUP_OK : LZ2_LOOKUP_MISSING;
}

/* 错误 C：判断"是不是实例"读的是 `meta`（`bind_const` 路径上根本没初始化的字段）
 * ⇒ 一条绑定记录被当成某个类型的实例。判据 3 要求 0。 */
static int bad_is_instance_from_meta(uint32_t meta)
{
    return (meta != 0u) ? 1 : 0;                 /* 缺陷：问错了字段 */
}

/* 错误 D：空闲槽判据只查 4 个旧字段 ⇒ 残留只落在 `ty`/`height`/`meta`/`info_*`
 * 的空闲槽被当作干净。判据 4 要求 invariant 对残留报 INTERNAL。 */
static lz2_err bad_free_slot_verdict(int residual_legacy, int residual_new)
{
    (void)residual_new;                          /* 缺陷：新字段不在判据里 */
    return (residual_legacy != 0) ? LZ_E_INTERNAL : LZ_OK;
}

/* 错误 E：句柄校验只查索引是否在范围内，不查世代 ⇒ 池复用之后旧句柄能读到新对象，
 * 旧的 `unref` 还能杀掉它。判据 D2 要求旧句柄读不到、unref 报 BAD_REF。 */
static int bad_handle_is_live(int idx_in_range, int gen_matches)
{
    (void)gen_matches;                           /* 缺陷：世代没被比 */
    return (idx_in_range != 0) ? 1 : 0;
}

/* 错误 F：把"历史数量上限"当容量（回收之前的模型）⇒ cap=4 的池只肯建 4 个。
 * 判据 R198 在同一个池上实测出 100 个。 */
static uint32_t bad_capacity_model(uint32_t cap)
{
    return cap;                                  /* 缺陷：每次释放回收的槽被忽略 */
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_handle h = 0, hb = 0, ty = 0, inst = 0, got = 0;
    lz2_term s0 = 0, s1 = 0, body = 0, outt = 0;
    lz2_env env;
    size_t k;

    printf("pool reuse / dirty slots must not leak state\n");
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

    
    /* ----  reuse must NOT reissue handles ---- */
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


    /* ----  an exhausted pool says so AT INIT ---- */
    {
        _Alignas(8) unsigned char cb5[512];      /* OWN control block: g_ctlbuf is in use */
        _Alignas(8) unsigned char sb5[4096];
        lz2_obj_pool *q5 = lz2_obj_pool_placement_new(cb5);
        lz2_err e5 = LZ_OK;
        uint32_t n5 = 0u, k5;

        ck(q5 != NULL && lz2_obj_pool_init(q5, sb5, sizeof sb5, 4u) == LZ_OK,
           "R198: pool with cap=4");
        /*  有回收之后，"历史数量上限"不再限制创建。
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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A/B：判据 1 —— 复用池里的绑定记录不是声明。 */
        ck(bad_decl_type_after_reuse(1) == LZ_OK,
           "**违规样例 A：残留的 ty 让 decl_type 对一条 bind_const 记录答 OK**"
           "（判据 1 要求 NOT_FOUND）");
        ck(bad_decl_type_after_reuse(1) != LZ_E_OBJ_NOT_FOUND,
           "违规样例 A：即与实测的 NOT_FOUND 不同 ⇒ 判定层会拿到上一代的类型");
        ck(bad_decl_type_after_reuse(0) == LZ_E_OBJ_NOT_FOUND,
           "违规样例 A 非恒真：没有残留时它答 NOT_FOUND（这一半是对的）");
        ck(bad_env_get_type(1) == LZ2_LOOKUP_OK,
           "**违规样例 B：env.get_type 把残留的 ty 当作一次成功查询**"
           "（判据 1 要求 MISSING）");
        ck(bad_env_get_type(1) != LZ2_LOOKUP_MISSING,
           "违规样例 B：即与实测的 MISSING 不同 ⇒ infer(Const) 会假 YES");

        /* C：判据 3 —— 绑定记录永远不像实例。 */
        ck(bad_is_instance_from_meta(0xFFFFFFFFu) == 1,
           "**违规样例 C：读未初始化 meta 的二分把绑定记录答成实例**（判据 3 要求 0）");
        ck(bad_is_instance_from_meta(0xFFFFFFFFu) != 0,
           "违规样例 C：即与实测的 0 不同 ⇒ 释放它会扣掉别人一个引用");
        ck(bad_is_instance_from_meta(0u) == 0,
           "违规样例 C 的对照：读到 0 时答 0 —— 对类型对象是对的，对未绑定的普通对象就错");

        /* D：判据 4 —— 释放之后空槽必须干净。 */
        ck(bad_free_slot_verdict(0, 1) == LZ_OK,
           "**违规样例 D：只查旧字段的空闲槽判据看不见新字段残留**"
           "（判据 4 要求 INTERNAL）");
        ck(bad_free_slot_verdict(0, 1) != LZ_E_INTERNAL,
           "违规样例 D：即与判据 4 要求的 INTERNAL 不同");
        ck(bad_free_slot_verdict(1, 0) == LZ_E_INTERNAL,
           "违规样例 D 非恒真：旧字段的残留它仍然抓（这一半是对的）");

        /* E：D2 —— 复用不得让旧句柄复活。 */
        ck(bad_handle_is_live(1, 0) == 1,
           "**违规样例 E：只查范围的句柄校验把旧世代的句柄当成活的**（D2 要求读不到）");
        ck(bad_handle_is_live(1, 0) != 0,
           "违规样例 E：即与实测的 0 不同 ⇒ 旧 unref 能杀掉新对象（ABA）");
        ck(bad_handle_is_live(0, 1) == 0,
           "违规样例 E 非恒真：越界句柄仍被拒（这一半是对的）");

        /* F：R198 —— 回收，而不是历史上限。 */
        ck(bad_capacity_model(4u) == 4u,
           "**违规样例 F：把历史数量上限当容量 ⇒ cap=4 只建 4 个**"
           "（R198 在同一个池上实测出 100 个）");
        ck(bad_capacity_model(4u) != 100u,
           "违规样例 F：即与 R198 实测的 100 不同 ⇒ 池会在释放之后提前\"满\"");
    }

printf("\n==================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}