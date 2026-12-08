/* test_obj_cid_unique.c - audit #21's four holes, each with a criterion
 *
 * ## 四个洞（审核实测，现有测试全都看不见）
 *
 *   D1  \u5199\u8def\u5f84\u628a"\u672a\u5165\u7d22\u5f15\u7684 cid"\u5f53**\u6743\u5a01\u4e0d\u5b58\u5728**\uff0c\u800c `kind_register`/`bind_const` \u5efa\u4e86 cid \u5374
 *       **\u4e0d\u5165\u7d22\u5f15** \u21d2 \u540c\u4e00 cid \u4e24\u4e2a\u6d3b\u8bb0\u5f55\u3001\u8bfb\u63a5\u53e3\u4e92\u76f8\u77db\u76fe\u3001`invariant` \u5931\u660e\u3002
 *   D3  `load` \u53ea\u67e5 flags \u7684 bit7\uff0c\u4e8e\u662f\u6d41\u91cc\u7684 `mod=3`\u3001`kind=15` \u88ab\u539f\u6837\u88c5\u8fdb\u6765\u3002
 *   D4  `ea_epoch_ok` \u53ea\u6bd4"\u4e24\u8fb9\u90fd\u8bb0\u5f55\u8fc7\u7684" (arena, gen)\uff0c\u540c\u4e00 arena \u91cd\u65b0 init \u540e\u9648\u65e7 ctx \u4ecd\u4f5c\u7b54\u3002
 *   D5  `invariant` \u7684 `ref==0 \u2227 handle>0` \u68c0\u67e5\u662f**\u6b7b\u4ee3\u7801**\uff08\u5728 `refcount != 0` \u5206\u652f\u91cc\uff09\u3002
 *
 * ## \u5224\u636e
 *
 *   1  \u4e24\u6b21 `kind_register(2)` **\u4e2d\u95f4\u4e0d\u8bfb** \u21d2 \u7b2c\u4e8c\u6b21 KIND_FIELD\uff08\u4fee\u524d\u8fd4 OK\uff09
 *   2  `bind_const(200)` \u540e **\u4e0d\u8bfb** \u5c31 `declare(200)` \u21d2 \u62d2\u7edd\uff08\u4fee\u524d OK\uff0c\u4e14\u4e24\u6761\u6d3b\u8bb0\u5f55\uff09
 *   3  kind \u6d3b\u7740\u65f6 `declare(cid = k)` \u21d2 \u62d2\u7edd\uff08\u4fee\u524d OK\uff09
 *   4  \u6d41\u91cc\u7684 flags=0x06\uff08mod=3\uff09\u21d2 load BAD_REF\uff08\u4fee\u524d OK\uff09
 *   5  \u540c\u4e00 arena \u91cd\u65b0 init \u540e\uff0c\u9648\u65e7 ctx \u7684 `lz2_env_obj_kind` \u21d2 OBJ_NOT_FOUND\uff08\u4fee\u524d OK\uff09
 *   6  \u5b64\u513f\u72b6\u6001\uff08ref=0 \u2227 handle>0\uff09\u7ecf API \u53ef\u8fbe\uff0c\u4e14 `invariant` **\u62a5** INTERNAL\uff08\u4fee\u524d OK\uff09
 */
#include "env_adapter.h"
#include "infer.h"
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define CCAP 16u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 18];
static _Alignas(8) unsigned char g_ctl[4096];
static _Alignas(8) unsigned char g_stream[1 << 16];
static size_t g_pos = 0u, g_len = 0u;
static lz2_term g_terms[16];
static uint32_t g_nterms = 0u;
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

static int w_mem(void *ctx, const void *b, size_t n)
{
    (void)ctx;
    if (g_pos + n > sizeof g_stream) return 0;
    memcpy(g_stream + g_pos, b, n);
    g_pos += n;
    if (g_pos > g_len) g_len = g_pos;
    return (int)n;
}

static int r_mem(void *ctx, void *b, size_t n)
{
    (void)ctx;
    if (g_pos + n > g_len) return 0;
    memcpy(b, g_stream + g_pos, n);
    g_pos += n;
    return (int)n;
}

static int t_id(void *ctx, lz2_term t, uint32_t *out)
{
    uint32_t i;

    (void)ctx;
    for (i = 0u; i < g_nterms; i += 1u) {
        if (g_terms[i] == t) {
            *out = i + 1u;
            return 0;
        }
    }
    if (g_nterms >= 16u) return -1;
    g_terms[g_nterms] = t;
    g_nterms += 1u;
    *out = g_nterms;
    return 0;
}

static int t_of(void *ctx, uint32_t id, lz2_term *out)
{
    (void)ctx;
    if (id == 0u || id > g_nterms) return -1;
    *out = g_terms[id - 1u];
    return 0;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0, ind = 0;
    lz2_obj_io io;
    memset(&io, 0, sizeof io);
    io.read = r_mem;
    io.term_of = t_of;
    io.arena = &g_a;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_kind_type kt;

    printf("LevelZero kernel v2 - audit #21: four holes with criteria\n");
    printf("=========================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &ty);
    (void)lz2_sort(&g_a, 2u, &ind);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, CCAP) == LZ_OK,
       "setup: pool");

    /* ---- 1: duplicate kind WITHOUT an intervening read (D1) ---- */
    {
        lz2_kind_type k1 = {0}, k2 = {0};

        k1.k = LZ2_KIND_DEF;
        k1.has_body = 1;
        k1.sig_visible = 0;
        k1.delta_vis = LZ2_DVIS_FULL;
        k1.conv = LZ2_KCONV_YES;
        k1.prop = LZ2_PROP_YES;
        k1.down = LZ2_DOWN_YES;
        k1.trust = LZ2_TRUST_NONE;
        k1.elim = LZ2_ELIM_NA;
        k2 = k1;
        k2.delta_vis = LZ2_DVIS_SIG;

        ck(lz2_obj_kind_register(p, &k1, &h) == LZ_OK, "1: first register(def)");
        ck(lz2_obj_kind_register(p, &k2, &h) == LZ_E_OM_KIND_FIELD,
           "1: **the second register is refused WITHOUT any read in between**");
        ck(lz2_obj_used(p) == 1u, "1: and only one slot was consumed");
        ck(lz2_obj_kind_get(p, LZ2_KIND_DEF, &kt) == LZ_OK &&
           kt.delta_vis == LZ2_DVIS_FULL, "1: the first record is the one that answers");
    }

    /* ---- 2/3: a cid owned by a binding or a kind (D1) ---- */
    {
        lz2_handle bh = LZ2_HANDLE_NONE, dh = LZ2_HANDLE_NONE;

        ck(lz2_obj_bind_const(&g_a, p, 200u, ind, &bh) == LZ_OK, "2: bind_const(200)");
        ck(lz2_obj_declare(&g_a, p, 200u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &dh) != LZ_OK,
           "2: **declare(200) is refused without any read in between**");
        ck(lz2_obj_declare(&g_a, p, (uint32_t)LZ2_KIND_DEF, ty, LZ2_TERM_NONE, 0, 0u, 0u,
                           &dh) != LZ_OK,
           "3: **declare(cid = a live kind) is refused**");
    }

    /* ---- 4: a stream with mod=3 (D3) ---- */
    {
        lz2_obj_pool *q = lz2_obj_pool_placement_new(g_ctl);
        lz2_handle qh = LZ2_HANDLE_NONE;
        lz2_obj_io w;

        ck(q != NULL && lz2_obj_pool_init(q, g_slots, sizeof g_slots, CCAP) == LZ_OK,
           "4: a second pool");
        ck(lz2_obj_declare(&g_a, q, 700u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &qh) == LZ_OK,
           "4: declare");
        memset(&w, 0, sizeof w);
        w.write = w_mem;
        w.read = r_mem;
        w.term_id = t_id;
        w.term_of = t_of;
        w.arena = &g_a;
        g_pos = 0u;
        g_len = 0u;
        ck(lz2_obj_save(q, &w) == LZ_OK, "4: save");
        /* entry starts at 28 (v3 header: 7 u32, R352); flags is the 6th u32 of the entry
         * => offset 28 + 20 = 48. (v2 had 24 + 20 = 44; the header grew for `retired_mask`.) */
        ck(g_len > 48u, "4: the stream is long enough");
        g_stream[48] = 0x06u;    /* mod = 3 */
        g_stream[49] = 0x00u;
        g_stream[50] = 0x00u;
        g_stream[51] = 0x00u;
        {
            lz2_obj_pool *r = lz2_obj_pool_placement_new(g_ctl);
            static _Alignas(8) unsigned char slots_r[1 << 18];

            ck(r != NULL && lz2_obj_pool_init(r, slots_r, sizeof slots_r, CCAP) == LZ_OK,
               "4: a third pool");
            g_pos = 0u;
            ck(lz2_obj_load(r, &w) == LZ_E_BAD_REF,
               "4: **load refuses mod = 3** (was: accepted, and the writer refuses it)");
        }
    }

    /* ---- 5: a stale ctx after the same arena is re-initialised (D4) ---- */
    {
        static _Alignas(8) unsigned char slots2[1 << 18];
        static _Alignas(8) unsigned char ctl2[4096];
        lz2_obj_pool *s = lz2_obj_pool_placement_new(ctl2);
        lz2_handle sh = LZ2_HANDLE_NONE;
        lz2_env_obj_ctx ctx;
        lz2_env e;
        lz2_kind kk = LZ2_KIND_NONE;

        ck(s != NULL && lz2_obj_pool_init(s, slots2, sizeof slots2, CCAP) == LZ_OK,
           "5: a pool on the shared arena");
        ck(lz2_obj_declare(&g_a, s, 800u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &sh) == LZ_OK,
           "5: declare");
        lz2_env_obj_ctx_init(&ctx, s, &g_a);
        lz2_env_from_obj(&ctx, &e);
        ck(lz2_env_obj_kind(&ctx, 800u, &kk) != LZ_OK ||
           kk == LZ2_KIND_NONE, "5: before the reset the adapter answers");
        /* the SAME arena, re-initialised => a new generation */
        ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "5: arena reset");
        kk = LZ2_KIND_NONE;
        ck(lz2_env_obj_kind(&ctx, 800u, &kk) == LZ_E_OBJ_NOT_FOUND,
           "5: **a stale ctx is MISSING after the arena reset** (was: it answered)");
        (void)e;
    }

    /* ---- 6: the orphan state is reachable through the tmeta path (D5) ----
     *
     * `open(type)` then `bind_instance(inst, type)` then `unref(type)` (ref 2 -> 1) then
     * `unref(inst)`: the instance dies and its type reference is dropped, so the type
     * reaches ref 0 **while a handle is still open** -- the illegal INV-OM-4 state.
     * The kernel cannot refuse that (the instance's unref is legitimate), so the honest
     * contract is: the state is DETECTED, not hidden. Before R274 `invariant` returned OK
     * for it, because the check sat inside `if (refcount != 0)`. */
    {
        static _Alignas(8) unsigned char slots3[1 << 18];
        static _Alignas(8) unsigned char ctl3[4096];
        lz2_obj_pool *o = lz2_obj_pool_placement_new(ctl3);
        lz2_handle th = LZ2_HANDLE_NONE, ih = LZ2_HANDLE_NONE;

        ck(o != NULL && lz2_obj_pool_init(o, slots3, sizeof slots3, CCAP) == LZ_OK,
           "6: a pool for the orphan case");
        ck(lz2_obj_create_type(o, 0u, &th) == LZ_OK, "6: a type object");
        ck(lz2_obj_open(o, th) == LZ_OK, "6: open it (handle_count == 1)");
        ck(lz2_obj_create(o, 40u, 0u, &ih) == LZ_OK, "6: an instance");
        ck(lz2_obj_bind_instance(o, ih, th) == LZ_OK, "6: bind it (the type now has 2 refs)");
        ck(lz2_obj_unref(o, th) == LZ_OK, "6: drop one reference (2 -> 1)");
        ck(lz2_obj_unref(o, ih) == LZ_OK, "6: drop the instance (the type goes to 0)");
        /* ★ **R278**：修了一层 —— 旧行为是"静默地变成孤儿"，R274 改成"检测到"，
         * R278 再改成**不让它发生**：实例之死带走了类型的最后一个引用时，
         * 若类型还有打开的句柄，那些句柄反正也指不到东西了 ⇒ 先清零计数再释放。
         * ⇒ 现在该判据断言的是**更强**的一件事：池仍然合法，而旧句柄已死。 */
        ck(lz2_obj_invariant(o) == LZ_OK,
           "6: **the orphan state is PREVENTED now** (invariant stays OK)");
        ck(lz2_obj_close(o, th) == LZ_E_BAD_REF,
           "6: and the old type handle is dead -- closing it reports BAD_REF");
    }

    printf("\n=========================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}