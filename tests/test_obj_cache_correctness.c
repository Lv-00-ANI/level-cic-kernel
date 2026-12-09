/* test_obj_cache_correctness.c - the lookup cache must never serve a stale entry
 *
 * ## 为什么需要*
 * `obj.c` 的 `find_cid_c` 现在带一个**直接映射缓存**（16 槽，128 字节，放在槽区前部），
 * 为的是把 `Const` 展开的内环从 **850 ns/次**（线性扫描 2000 条）降到 O(1)
 * 实测 170 ms -> 1.0 ms`。
 *
 * 缓存**没有**删除记账：命中时**必须校验** `refcount != 0 && cid 匹配`。这条校验
 * 是不变量 —— 一旦去掉（或用错字段），一个**已释放**且**被重新声明**的 `cid`
 * 会拿到旧条目 ⇒ 返回**上一个对象**的类型/体。
 *
 * ## 判据
 *
 *   1  declare cid=7(type=S1) => 查 cid=7 得 S1（并**预热**缓存）
 *   2  unref 掉它（refcount=0，槽位空）
 *   3  用**同一个 cid=7** 重新声明，但 type=S2（不同）
 *   4  查 cid=7 => **必须是 S2**（陈旧命中会给 S1）
 *   5  再 unref、再声明 type=S3 => 查得 S3（再来一次，排除"只错一次"）
 *   6  已释放的 cid 不得被查到（OBJ_NOT_FOUND）
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   缓存命中的那条**校验**（`refcount != 0 && cid 匹配`）是本文件唯一在意的东西，
 *   所以两个错误实现都只在这条校验上做错：
 *     · `bad_lookup_cached` 命中只比缓存项的 key，不回表核对 ⇒ 返回**旧**类型 S1；
 *     · `bad_scan_ignore_refcount` 扫描时不看 `refcount` ⇒ 已释放的 cid 被"复活"。
 *   判据 4 要 S2、判据 6 要 NOT_FOUND，两者都与错误实现的答案不同。
 *
 *   ↯ 反向变异实测：`src/obj.c:ent_release` 去掉 `idx_remove_cid(p, dead_cid, slot)`
 *     （缓存没有删除记账）＋ `idx_insert_cid` 对已存在的键不再刷新其 slot ⇒ 陈旧的
 *     索引项一直指向诱饵槽，`decl_type(7)` 答成 NOT_FOUND ⇒ 判据 4 红，退出码 1。
 *   ↯ 反向变异实测：`src/obj.c:lz2_obj_declare` 的 `ent->ty = (uint32_t)type;` 改成
 *     写 `body`（"用错字段"）⇒ 判据 1/4 红，退出码 1。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define CCAP 64u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[32768];  /* >= pool_bytes(CCAP) */
static _Alignas(8) unsigned char g_ctl[4096];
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现：一个**不核对条目**的直接映射缓存              */
/* ------------------------------------------------------------------ */

/* 直接映射缓存的一个槽：键是 cid，值是当时缓存下来的类型/体。
 * 真实的错误实现就是这样记的（缓存的是**答案**，不是索引）。 */
typedef struct bad_cache {
    uint32_t key;   /* 缓存下来的 cid */
    uint32_t ty;    /* 当时缓存下来的类型 */
} bad_cache;

/* 错误一：命中只比缓存项里的 key，**不回表核对** `refcount != 0 && cid 匹配`。
 * 一个已释放、又被重新声明的 cid 因此拿到**上一个对象**的类型。 */
static int bad_lookup_cached(const bad_cache *c, uint32_t cid, uint32_t *out)
{
    if (c->key == cid) {          /* 缺陷：key 相同就算命中 */
        *out = c->ty;
        return 1;
    }
    return 0;
}

/* 错误二：不走缓存、直接扫描条目，但**不看 refcount** ⇒ 已释放的条目仍然作数，
 * 于是判据 6 说的"已释放的 cid ⇒ NOT_FOUND"被答成"查到了旧类型"。 */
typedef struct bad_ent {
    uint32_t cid;
    uint32_t ty;
    uint32_t refcount;
} bad_ent;

static int bad_scan_ignore_refcount(const bad_ent *ents, uint32_t n,
                                    uint32_t cid, uint32_t *out)
{
    uint32_t i;

    for (i = 0u; i < n; i += 1u) {
        if (ents[i].cid == cid) { /* 缺陷：没有 `refcount != 0` 这一半 */
            *out = ents[i].ty;
            return 1;
        }
    }
    return 0;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term s1, s2, s3, got = LZ2_TERM_NONE;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err e;

    printf("the object lookup cache must never serve a stale entry\n");
    printf("==========================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(CCAP) <= sizeof g_slots, "setup: slots big enough");
    s1 = srt(1u);
    s2 = srt(2u);
    s3 = srt(3u);

    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "setup: pool placement new");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, CCAP) == LZ_OK, "setup: pool init");

    /* 1: declare cid 7 with type S1 */
    e = lz2_obj_declare(&g_a, p, 7u, s1, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e == LZ_OK, "1: declare cid=7 type=S1");
    got = LZ2_TERM_NONE;
    ck(lz2_obj_decl_type(p, 7u, &got) == LZ_OK && got == s1,
       "1: lookup cid=7 => S1 (this warms the cache)");

    /* 2: release it */
    ck(lz2_obj_unref(p, h) == LZ_OK, "2: unref it (the slot becomes free)");

    /* 2b: OCCUPY the slot that just became free, with a DIFFERENT cid.
     *
     *  没有这一步，“陈旧命中”是**不可观测的**：
     *   `create_impl` 会把刚释放的槽位再分给同一个 cid，
     *   于是陈旧缓存项恰好指向新条目（结果也对）。
     *   放一个诱饵 cid=100 先占住那个槽 ⇒ 陈旧项指向的是**别的 cid**，
     *   此时不校验 cid 的命中就会返回错型。 */
    {
        lz2_handle hd = LZ2_HANDLE_NONE;

        e = lz2_obj_declare(&g_a, p, 100u, s3, LZ2_TERM_NONE, 0, 0u, 0u, &hd);
        ck(e == LZ_OK, "2b: declare a decoy cid=100 (it takes the freed slot)");
        ck(hd != LZ2_HANDLE_NONE, "2b: and it got a handle");
    }

    /* 3: declare the SAME cid again, with a DIFFERENT type */
    h = LZ2_HANDLE_NONE;
    e = lz2_obj_declare(&g_a, p, 7u, s2, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e == LZ_OK, "3: re-declare cid=7 with type=S2");

    /* 4: the critical assertion -- a stale hit would return S1 here */
    got = LZ2_TERM_NONE;
    e = lz2_obj_decl_type(p, 7u, &got);
    ck(e == LZ_OK && got == s2,
       "4: **lookup cid=7 => S2** (a stale cache hit would return S1)");

    /* 5: once more, to rule out "it only goes wrong once" */
    ck(lz2_obj_unref(p, h) == LZ_OK, "5: unref the second entry");
    h = LZ2_HANDLE_NONE;
    e = lz2_obj_declare(&g_a, p, 7u, s3, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e == LZ_OK, "5: re-declare cid=7 with type=S3");
    got = LZ2_TERM_NONE;
    ck(lz2_obj_decl_type(p, 7u, &got) == LZ_OK && got == s3,
       "5: lookup cid=7 => S3");

    /* 6: a released cid must not be found at all */
    ck(lz2_obj_unref(p, h) == LZ_OK, "6: unref the third entry");
    got = LZ2_TERM_NONE;
    ck(lz2_obj_decl_type(p, 7u, &got) == LZ_E_OBJ_NOT_FOUND,
       "6: **a released cid is NOT_FOUND** (the cache must not resurrect it)");

    /* 7: a cid that was NEVER declared is not found either */
    ck(lz2_obj_decl_type(p, 999u, &got) == LZ_E_OBJ_NOT_FOUND,
       "7: an undeclared cid is NOT_FOUND");

    /* 8: the pool invariant still holds after all that churn */
    ck(lz2_obj_invariant(p) == LZ_OK, "8: pool invariant holds after declare/unref churn");

    /* ==================================================================== */
    /* 违规样例：不校验的命中必须给出**错误答案**                            */
    /* ==================================================================== */
    {
        bad_cache bc;
        bad_ent ents[3];
        uint32_t out_ty = 0u;

        /* 缓存项是判据 1 那次查询留下的：cid 7 ⇒ S1。此后这个 cid 被释放、又被
         * 以 type=S2 重新声明 —— 缓存项**没有**被作废。 */
        bc.key = 7u;
        bc.ty = s1;

        ck(bad_lookup_cached(&bc, 7u, &out_ty) == 1,
           "**违规样例 1：不校验的缓存对 cid=7 命中**（判据 4 要求查到 S2）");
        ck(out_ty == s1,
           "**违规样例 1：而且给的是**旧**类型 S1**（判据 4 的正确答案是 S2）");
        ck(out_ty != s2,
           "违规样例 1：即错误答案 S1 与判据 4 要求的 S2 **不同** ⇒ 判据 4 能抓出它");

        /* 错误二：扫描时漏掉 refcount。条目 0 是已释放的 cid 7（refcount = 0），
         * 判据 6 要求它 NOT_FOUND；错误实现会答"查到 S3"。 */
        ents[0].cid = 7u;   ents[0].ty = s3; ents[0].refcount = 0u;
        ents[1].cid = 100u; ents[1].ty = s1; ents[1].refcount = 1u;
        ents[2].cid = 555u; ents[2].ty = s2; ents[2].refcount = 1u;
        out_ty = 0u;
        ck(bad_scan_ignore_refcount(ents, 3u, 7u, &out_ty) == 1,
           "**违规样例 2：不看 refcount 的扫描把已释放的 cid=7 复活**"
           "（判据 6 要求 NOT_FOUND）");
        ck(out_ty == s3 && out_ty != LZ2_TERM_NONE,
           "违规样例 2：并给出旧类型 S3 ⇒ 与判据 6 要求的\"查不到\"不同 ⇒ 判据 6 能抓出它");
        printf("  违规样例 2：已释放 cid=7 被答成 ty=%u（判据 6 的正确答案是 NOT_FOUND）\n",
               (unsigned)out_ty);
    }

    printf("\n==========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}