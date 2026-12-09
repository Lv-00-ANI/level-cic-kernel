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
 *
 * ## 违规样例（末尾 `bad_*`）
 *
 *   四个错误实现，各自对应一条判据的"修前"形态：
 *     · `bad_dup_from_index`   写路径只查索引 ⇒ 建了 cid 却未入索引的记录"不存在"
 *                              （判据 1/2/3 要求第二次注册/声明被拒）；
 *     · `bad_load_accepts`     `load` 只否掉 flags 的 bit7 ⇒ `mod=3` 被装进来
 *                              （判据 4 要求 BAD_REF）；
 *     · `bad_epoch_ok`         世代守卫不问 arena **当前**的 gen ⇒ 陈旧 ctx 仍作答
 *                              （判据 5 要求 OBJ_NOT_FOUND）；
 *     · `bad_type_release_old` 类型降到 0 引用时不清 handle_count ⇒ 孤儿状态
 *                              （判据 6 要求它被**阻止**）。
 *
 *   ↯ 反向变异实测：`src/obj.c:lz2_obj_bind_const` 去掉 `idx_insert_cid(...)`，
 *     且 `find_cid` 把"探到空槽"无条件当作权威不存在 ⇒ 判据 2 红，退出码 1。
 *   ↯ 反向变异实测：`src/obj.c:load_body` 删掉 mod / kind 的两条域检查
 *     （`(((uint32_t)fl & 0x06u) >> 1) > 2u` 与 `0x78u` 那条）⇒ 判据 4 红。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* D1 的形态：一条活的 cid 记录 + 一张**可能漏记**的索引。 */
typedef struct bad_rec {
    uint32_t cid;
    int      live;
} bad_rec;

typedef struct bad_idx {
    uint32_t key[4];
    int      n;
} bad_idx;

/* 条目数组权威 —— 判据 1/2/3 要求的那条规则。 */
static int bad_dup_from_entries(const bad_rec *r, int n, uint32_t cid)
{
    int i;

    for (i = 0; i < n; i += 1) {
        if (r[i].live != 0 && r[i].cid == cid) return 1;
    }
    return 0;
}

/* 错误：写路径**只查索引**。建了 cid 却不入索引的写者（`bind_const` /
 * `kind_register`）因此对写路径"不存在" ⇒ 同一个 cid 两条活记录。 */
static int bad_dup_from_index(const bad_idx *ix, uint32_t cid)
{
    int i;

    for (i = 0; i < ix->n; i += 1) {
        if (ix->key[i] == cid) return 1;      /* 缺陷：没有回表核对 */
    }
    return 0;
}

/* D3 的形态：`load` 只否掉 flags 的 bit7。 */
static int bad_load_accepts(uint32_t flags)
{
    return (flags & 0x80u) == 0u;             /* 缺陷：只查 bit 7 */
}

/* 判据 4 要求的那条域检查：`mod = (flags & 0x06) >> 1` 必须 ≤ 2。 */
static int bad_mod_domain_ok(uint32_t flags)
{
    return (((flags & 0x06u) >> 1) <= 2u) ? 1 : 0;
}

/* D4 的形态：世代守卫只比"两边都记录过的" (arena, gen)，**不问 arena 当前**的 gen。 */
static int bad_epoch_ok(int same_arena, uint32_t current_gen, uint32_t ctx_gen,
                        uint32_t decl_gen)
{
    (void)current_gen;                        /* 缺陷：当前世代根本没被问 */
    return (same_arena != 0 && ctx_gen == decl_gen) ? 1 : 0;
}

/* D5 的形态：类型降到 0 引用时不清 `handle_count` ⇒ `ref == 0 ∧ handle > 0` 的孤儿。 */
typedef struct bad_type_state {
    uint32_t refcount;
    uint32_t handles;
} bad_type_state;

static bad_type_state bad_type_release_old(bad_type_state s)
{
    s.refcount = 0u;                          /* 缺陷：handles 没跟着清零 */
    return s;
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

    printf("audit #21: four holes with criteria\n");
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
        /*  修了一层 —— 旧行为是"静默地变成孤儿"，R274 改成"检测到"，
         * R278 再改成**不让它发生**：实例之死带走了类型的最后一个引用时，
         * 若类型还有打开的句柄，那些句柄反正也指不到东西了 ⇒ 先清零计数再释放。
         * ⇒ 现在该判据断言的是**更强**的一件事：池仍然合法，而旧句柄已死。 */
        ck(lz2_obj_invariant(o) == LZ_OK,
           "6: **the orphan state is PREVENTED now** (invariant stays OK)");
        ck(lz2_obj_close(o, th) == LZ_E_BAD_REF,
           "6: and the old type handle is dead -- closing it reports BAD_REF");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 1/2/3：`bind_const(200)` 建了记录却没入索引（`bad_idx` 是空的），
         * 于是"只查索引"的写路径认为 cid=200 不存在 ⇒ 第二次写入被放行。 */
        bad_rec recs[1];
        bad_idx ix;
        int by_entries, by_index;

        recs[0].cid = 200u;
        recs[0].live = 1;
        ix.n = 0;
        by_entries = bad_dup_from_entries(recs, 1, 200u);
        by_index = bad_dup_from_index(&ix, 200u);
        ck(by_entries == 1,
           "违规样例 A 参考：条目数组权威 ⇒ cid=200 **是**重复（判据 2 要的答案）");
        ck(by_index == 0,
           "**违规样例 A：只查索引的写路径认为 cid=200 不存在 ⇒ 放行第二次写入**"
           "（判据 2 要求拒绝）");
        ck(by_index != by_entries,
           "违规样例 A：即错误答案 0 与正确答案 1 **不同** ⇒ 判据 2 能抓出它");
        printf("  违规样例 A：entries=%d, index=%d（判据 2 要求\"重复\"）\n",
               by_entries, by_index);

        /* B 对应判据 4：flags = 0x06（mod=3）。 */
        ck(bad_load_accepts(0x00u) == 1,
           "违规样例 B 夹具：合法 flags(0x00) 被接受（错误实现不是\"一律拒绝\"）");
        ck(bad_load_accepts(0x06u) == 1,
           "**违规样例 B：只查 bit7 的 load 把 mod=3 的条目装进来**（判据 4 要求 BAD_REF）");
        ck(bad_mod_domain_ok(0x06u) == 0,
           "违规样例 B：判据 4 要求的域检查（mod ≤ 2）拒绝 0x06 ⇒ 两者答案不同");
        ck(bad_load_accepts(0x06u) != 0 && bad_mod_domain_ok(0x06u) == 0,
           "违规样例 B：即\"接受\"与\"拒绝\"在这一位上分岔 ⇒ 判据 4 能抓出它");

        /* C 对应判据 5：同一个 arena 重新 init 之后（当前 gen = 2），陈旧 ctx 记的是
         * gen = 1，声明记的也是 gen = 1。 */
        ck(bad_epoch_ok(1, 2u, 1u, 1u) == 1,
           "**违规样例 C：不问当前世代的守卫在 arena 重置之后仍然作答**"
           "（判据 5 要求 OBJ_NOT_FOUND）");
        ck(bad_epoch_ok(1, 2u, 1u, 1u) != 0,
           "违规样例 C：即与判据 5 要求的\"拒绝\"**不同** ⇒ 判据 5 能抓出它");

        /* D 对应判据 6：类型的最后一个引用随实例之死消失，而句柄还开着。 */
        {
            bad_type_state st;
            bad_type_state after;

            st.refcount = 1u;
            st.handles = 1u;
            after = bad_type_release_old(st);
            ck(after.refcount == 0u && after.handles == 1u,
               "**违规样例 D：旧的类型释放留下 `ref==0 ∧ handle>0` 的孤儿状态**"
               "（判据 6 要求它被阻止）");
            ck(after.handles != 0u,
               "违规样例 D：即旧行为与判据 6 要求的\"句柄先清零\"不同 ⇒ 判据 6 能抓出它");
            printf("  违规样例 D：旧释放之后 ref=%u handles=%u（判据 6 要求 handles=0）\n",
                   (unsigned)after.refcount, (unsigned)after.handles);
        }
    }

    printf("\n=========================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}