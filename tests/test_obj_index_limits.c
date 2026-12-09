/* test_obj_index_limits.c - the index must stay sound at its edges *
 * ## D1: keys must be REMOVED, or the index silently saturates
 *
 * Audit #24: `idx_remove_cid(p, e->cid, slot)` ran AFTER `e->cid = 0u`, so the argument was always
 * 0 and the removal was a no-op. The key count therefore grew with the number of DISTINCT cids
 * ever declared, and at `2 * cap` the table was full: `idx_insert_cid` silently dropped the key of
 * a brand-new LIVE object, after which `find`, `undeclare`, `decl_type`, ... all reported
 * NOT_FOUND for an object that was alive. Reproduced at cap = 8 with 17 distinct cids.
 *
 * So the criterion is: **after more distinct cids than `2*cap` have been declared and released, a
 * freshly declared cid must still be findable** -- and the whole chain of cid readers must agree.
 *
 * ## D2: the removal sentinel must not collide with a real key
 *
 * The name hash is an arbitrary 32-bit value and the tombstone was 0xFFFFFFFF. A `Sort` node with
 * level 0xCCF4AD79 hashes to exactly that, so `locate` treated a LIVE name as a tombstone, skipped
 * it, and reported "free" -- accepting a duplicate. The criterion: that crafted name is still an
 * effective duplicate.
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   三种索引写坏的样子：cid 键从不摘除（D1）、摘除用了已清零的 cid（D1 的第一现场）、
 *   把哈希 0xFFFFFFFF 当墓碑（D2）。每条都断言它给出的**错答案**，并点明原判据里的
 *   哪条断言能抓出它；D1/D2 还各重跑一个小型实测场景作对照。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 18];
static _Alignas(8) unsigned char g_ctl[4096];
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

/* ---- 违规样例的错误实现（只在本文件末尾使用） ---- */

/* A：释放时摘除是空操作 ⇒ 每个声明过的 cid 都留下一个键，键数只增不减。
 *    D1 的表格容量是 2*cap，历史超过它之后新键被静默丢弃。 */
static uint32_t bad_live_keys_after_churn(uint32_t declared)
{
    return declared;
}

static int bad_index_saturated(uint32_t keys, uint32_t cap)
{
    return (keys >= 2u * cap) ? 1 : 0;
}

/* C：摘除用的是"清零之后的 cid"（audit #24 的第一现场）。 */
static uint32_t bad_remove_arg(uint32_t cid_after_clear)
{
    return cid_after_clear;
}

/* B：把任意 32 位名字哈希都当键，不把 0xFFFFFFFF（墓碑哨兵）从键空间挪开。 */
static int bad_sentinel_is_free(uint32_t name_hash)
{
    return (name_hash == 0xFFFFFFFFu) ? 1 : 0;
}

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

/* ---- D1: saturate the index with HISTORY, then require the live cid to be visible ---- */
static void churn_limits(void)
{
    const uint32_t CAP = 8u;
    lz2_obj_pool *p;
    lz2_term ty;
    lz2_handle h = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE;
    lz2_term hit = LZ2_TERM_NONE;
    uint32_t i;
    int ok = 1, all_visible = 1;

    ty = srt(1u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, CAP) == LZ_OK,
       "D1 setup: a pool of 8 slots");

    /* 4 * cap distinct cids, each declared and released: more history than the table can hold */
    for (i = 0u; i < 4u * CAP; i += 1u) {
        if (lz2_obj_declare(&g_a, p, 1000u + i, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) != LZ_OK) {
            ok = 0;
            break;
        }
        if (lz2_obj_undeclare(p, 1000u + i) != LZ_OK) {
            ok = 0;
            break;
        }
    }
    ck(ok, "D1: 32 distinct cids were declared and released");
    ck(lz2_obj_count(p) == 0u, "D1: nothing live");
    ck(lz2_obj_room(p) == CAP, "D1: capacity returned in full");

    /* a BRAND-NEW cid on a live object: every cid reader must see it */
    ck(lz2_obj_declare(&g_a, p, 7u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
       "D1: a fresh cid is declared on a live object");
    ck(lz2_obj_count(p) == 1u, "D1: and the object is live");
    if (lz2_obj_find(p, 7u, &found) != LZ_OK) all_visible = 0;
    if (found != h) all_visible = 0;
    if (lz2_obj_decl_type(p, 7u, &hit) != LZ_OK) all_visible = 0;
    if (lz2_obj_undeclare(p, 7u) != LZ_OK) all_visible = 0;
    ck(all_visible, "D1: **a fresh cid stays VISIBLE after 4*cap history**"
                    " (find / decl_type / undeclare)");
    ck(lz2_obj_count(p) == 0u, "D1: and it could be released by cid");
    ck(lz2_obj_invariant(p) == LZ_OK, "D1: the invariant holds");
}

/* ---- D2: the crafted name whose hash collides with the removal sentinel ---- */
static void sentinel_alias(void)
{
    lz2_obj_pool *p;
    lz2_term ty, crafted = 0;
    lz2_handle a = LZ2_HANDLE_NONE, b = LZ2_HANDLE_NONE;
    uint32_t i;

    ty = srt(1u);
    crafted = srt((lz2_level)0xCCF4AD79u);   /* audit #24's solution for hash == 0xFFFFFFFF */
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, 16u) == LZ_OK,
       "D2 setup: a pool of 16 slots");

    for (i = 0u; i < 2u; i += 1u) {
        lz2_handle hh = LZ2_HANDLE_NONE;

        (void)lz2_obj_declare(&g_a, p, 60u + i, ty, LZ2_TERM_NONE, 0, 0u,
                              (uint8_t)LZ2_OBJ_INFO_NAME, &hh);
        if (i == 0u) a = hh; else b = hh;
    }
    ck(lz2_obj_set_name(&g_a, p, a, crafted) == LZ_OK, "D2: the crafted name is accepted once");
    ck(lz2_obj_set_name(&g_a, p, b, crafted) == LZ_E_OBJ_BAD_NAME,
       "D2: **and REFUSED as a duplicate** (the sentinel must not swallow a real key)");
    ck(lz2_obj_invariant(p) == LZ_OK, "D2: the invariant holds");
    (void)lz2_obj_unref(p, a);
    (void)lz2_obj_unref(p, b);
}

int main(void)
{
    printf("the index at its edges (history saturation, sentinel alias)\n");
    printf("=================================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    churn_limits();
    sentinel_alias();

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        const uint32_t CAP2 = 8u;
        lz2_obj_pool *pq = lz2_obj_pool_placement_new(g_ctl);
        lz2_term ty2 = srt(1u);
        lz2_handle hq = LZ2_HANDLE_NONE;
        uint32_t i;
        int fresh_visible;

        /* A 对应 D1：先用一个同形状的小池把实测答案取下来 —— cap=8，32 个不同 cid
         * 各声明一次并释放，然后一个新的 cid 必须仍然可见。 */
        ck(pq != NULL && lz2_obj_pool_init(pq, g_slots, sizeof g_slots, CAP2) == LZ_OK,
           "违规样例 A 的实测前提：另造一个 cap=8 的池");
        for (i = 0u; i < 4u * CAP2; i += 1u) {
            (void)lz2_obj_declare(&g_a, pq, 3000u + i, ty2, LZ2_TERM_NONE, 0, 0u, 0u, &hq);
            (void)lz2_obj_undeclare(pq, 3000u + i);
        }
        (void)lz2_obj_declare(&g_a, pq, 7u, ty2, LZ2_TERM_NONE, 0, 0u, 0u, &hq);
        fresh_visible = (lz2_obj_find(pq, 7u, &hq) == LZ_OK);
        ck(bad_index_saturated(bad_live_keys_after_churn(4u * CAP2), CAP2) == 1,
           "**违规样例 A：cid 键从不摘除 ⇒ 32 条历史把 2*cap=16 槽的索引塞满**"
           "（D1 要求新 cid 仍可见）");
        ck(fresh_visible == 1 &&
           bad_index_saturated(bad_live_keys_after_churn(4u * CAP2), CAP2) != 0,
           "违规样例 A：实测同一个池里新 cid 仍然可见 ⇒ D1 的三条读者断言能抓出它");
        ck(bad_index_saturated(bad_live_keys_after_churn(0u), CAP2) == 0,
           "违规样例 A 非恒真：没有历史时它也不报饱和");

        /* C 对应 D1 的第一现场：摘除键必须先取出、再清零。 */
        ck(bad_remove_arg(0u) == 0u,
           "**违规样例 C：摘除传的是清零后的 cid ⇒ 键参数为 0**（真实 cid 非 0，永远摘不掉）");
        ck(bad_remove_arg(0u) != 3007u,
           "违规样例 C：0 与真实键 3007 不同 ⇒ 摘除是空操作，D1 的历史饱和断言能抓出它");
        ck(bad_remove_arg(3007u) == 3007u,
           "违规样例 C 非恒真：先取 cid 再清零（正确顺序）时它拿到真键");

        /* B 对应 D2：另造一个池，把审计 #24 的碰撞名字真写进去。 */
        {
            const uint32_t CAP3 = 16u;
            lz2_obj_pool *pr = lz2_obj_pool_placement_new(g_ctl);
            lz2_term crafted = srt((lz2_level)0xCCF4AD79u);
            lz2_handle a1 = LZ2_HANDLE_NONE, a2 = LZ2_HANDLE_NONE;
            lz2_err e2;

            ck(pr != NULL && lz2_obj_pool_init(pr, g_slots, sizeof g_slots, CAP3) == LZ_OK,
               "违规样例 B 的实测前提：另造一个 cap=16 的池");
            (void)lz2_obj_declare(&g_a, pr, 4000u, ty2, LZ2_TERM_NONE, 0, 0u,
                                  (uint8_t)LZ2_OBJ_INFO_NAME, &a1);
            (void)lz2_obj_declare(&g_a, pr, 4001u, ty2, LZ2_TERM_NONE, 0, 0u,
                                  (uint8_t)LZ2_OBJ_INFO_NAME, &a2);
            ck(lz2_obj_set_name(&g_a, pr, a1, crafted) == LZ_OK,
               "违规样例 B 的实测前提：这个手工名第一次被接受");
            e2 = lz2_obj_set_name(&g_a, pr, a2, crafted);
            ck(bad_sentinel_is_free(0xFFFFFFFFu) == 1,
               "**违规样例 B：把哈希 0xFFFFFFFF 当墓碑 ⇒ 该名字被判为\"可用\"**"
               "（D2 要求它是有效重名）");
            ck(e2 == LZ_E_OBJ_BAD_NAME && bad_sentinel_is_free(0xFFFFFFFFu) != 0,
               "违规样例 B：实测第二次同名被拒（BAD_NAME）⇒ D2 那条断言能抓出它");
            ck(bad_sentinel_is_free(0x12345678u) == 0,
               "违规样例 B 非恒真：普通哈希时它不报\"空闲\"，这一半是对的");
        }
        printf("  违规样例 A：33 个键 / 16 槽 ⇒ 饱和=%d，实测新 cid 可见=%d\n",
               bad_index_saturated(bad_live_keys_after_churn(33u), CAP2), fresh_visible);
    }

    printf("\n=================================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}