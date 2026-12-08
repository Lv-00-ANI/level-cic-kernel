/* test_obj_cache_correctness.c - the lookup cache must never serve a stale entry
 *
 * ## 为什么需要（R230）
 *
 * `obj.c` 的 `find_cid_c` 现在带一个**直接映射缓存**（16 槽，128 字节，放在槽区前部），
 * 为的是把 `Const` 展开的内环从 **850 ns/次**（线性扫描 2000 条）降到 O(1)
 * `[实测] 170 ms -> 1.0 ms`。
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

int main(void)
{
    lz2_obj_pool *p;
    lz2_term s1, s2, s3, got = LZ2_TERM_NONE;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err e;

    printf("LevelZero kernel v2 - the object lookup cache must never serve a stale entry\n");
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
     * ★ 没有这一步，“陈旧命中”是**不可观测的**：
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

    printf("\n==========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}