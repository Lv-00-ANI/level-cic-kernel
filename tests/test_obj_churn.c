/* test_obj_churn.c - capacity is recycled, and a stale handle is REJECTED
 *
 * ## 为什么需要*
 * `` cap=64 \u7684\u6c60\u5728"create+delete" \u5faa\u73af\u4e0b**\u7b2c 65 \u6b21\u5c31\u6b7b**\uff08\u5bb9\u91cf\u6c38\u4e0d\u56de\u6536\uff09\u3002
 * \u90a3\u662f"\u89c4\u6a21\u4e00\u5927\u5b8c\u5168\u4e0d\u53ef\u7528"\u7684\u76f4\u63a5\u539f\u56e0\uff1a\u4e00\u4e2a\u524d\u7aef\u7684"\u88c5\u8f7d\u2192\u62a5\u9519\u2192\u4fee\u2192\u91cd\u88c5"\u5faa\u73af\u4f1a\u628a\u6c60\u6c38\u4e45\u8017\u5c3d\u3002
 *
 * Stage B \u628a\u69fd\u4f4d\u56de\u6536\uff08free-list\uff09\uff0c\u5e76\u628a**\u4e16\u4ee3\u53f7**\u653e\u8fdb\u53e5\u67c4\uff08`gen:8 | idx:24`\uff09\uff1a
 *   \u00b7 \u91ca\u653e\u65f6 `gen+1` \u21d2 \u521a\u624d\u7528\u6765\u91ca\u653e\u7684\u53e5\u67c4**\u7acb\u5373\u5931\u6548**\uff1b
 *   \u00b7 \u91cd\u7528\u4e0d\u9700\u8981 bump \u21d2 \u6ca1\u6709"\u987a\u5e8f" bug\uff1b
 *   \u00b7 `gen` \u8f6e\u56de\u5230 255 \u7684\u69fd**\u9000\u5f79** \u21d2 ABA \u4e0d\u53ef\u80fd\u3002
 *
 * ## \u5224\u636e
 *
 *   1  \u957f\u5faa\u73af\uff1a\u6bcf\u8f6e declare+unref\uff0c**\u6bcf\u8f6e**\u90fd\u65ad\u8a00 `live == 0`\u3001`room` \u4e0d\u90c1\u79ef
 *   2  \u5bb9\u91cf\uff1a`room` \u5728\u91ca\u653e\u540e +1\u3001\u5728\u91cd\u7528\u540e -1
 *   3  \u9648\u65e7\u53e5\u67c4\uff1a\u7b2c 0 \u8f6e\u7684\u53e5\u67c4 \u21d2 `type()==0` \u4e14 `unref` \u62a5\u5177\u540d\u9519\u8bef
 *   3  陈旧句柄：第 0 轮的句柄 ⇒ `type()==0` 且 `unref` 报具名错误
 *   3b **世代推进**：新对象占住同一个槽时，旧句柄仍须失效（3 只在池已空之后检查，
 *      那里 `refcount==0` 就足以拒绝，证明不了"世代进了句柄"）
 *   4  寻址：每轮都能用 cid 找到刚声明的那个对象
 *
 * ## \u8fdd\u89c4\u6837\u4f8b\uff08\u672b\u5c3e `bad_*`\uff09
 *
 *   \u4e24\u4e2a\u9519\u8bef\u5b9e\u73b0\u5206\u522b\u5bf9\u5e94 Stage B \u4fee\u590d\u7684\u4e24\u534a\uff1a
 *     \u00b7 `bad_flat_create/bad_flat_release`  \u91ca\u653e\u4e0d\u56de\u6536\u5bb9\u91cf\uff08\u6ca1\u6709 free-list\uff09
 *       \u21d2 `room` \u7b2c 513 \u6b21\u5c31\u5f52 0\uff0c\u5224\u636e 1/2 \u7ea2\uff1b
 *     \u00b7 `bad_reuse_*`                 \u56de\u6536\u4e86\u69fd\u4f4d\u4f46\u91ca\u653e\u65f6**\u4e0d\u63a8\u8fdb\u4e16\u4ee3**
 *       \u21d2 \u7b2c 0 \u8f6e\u7684\u53e5\u67c4\u5728\u590d\u7528\u4e4b\u540e\u4ecd\u7136\u201c\u6d3b\u7740\u201d\uff0c\u5224\u636e 3 \u7ea2\u3002
 *
 *   \u21af \u53cd\u5411\u53d8\u5f02\u5b9e\u6d4b\uff1a`src/obj.c:ent_release` \u7684
 *       `e->gen = (uint16_t)(e->gen + 1u);` \u5220\u6389 \u21d2 \u672c\u5224\u636e\u9000\u51fa\u7801 1\uff08\u5224\u636e 3 \u7ea2\uff09\u3002
 *   \u21af \u53cd\u5411\u53d8\u5f02\u5b9e\u6d4b\uff1a`src/obj.c:lz2_obj_pool_init` \u91cd\u5efa free-list \u7684\u90a3\u4e2a
 *       `for (i = p->used; i > 0u; i -= 1u) { ... free_count += 1u; }` \u5faa\u73af\u5220\u6389
 *       \u21d2 \u590d\u7528\u540e `room` \u6c38\u4e45\u4e22\u6389\u90a3\u4e9b\u7a7a\u95f2\u69fd \u21d2 \u672c\u5224\u636e\u9000\u51fa\u7801 1\uff08\u5224\u636e 1/2 \u7ea2\uff09\u3002
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define CCAP 512u
#define ROUNDS 20000u   /* 512 slots x 256 generations >> ROUNDS */

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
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
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：**容量不回收**。释放只把对象标死，槽不进空闲链。
 *
 * 这就是 Stage B 之前的行为：cap 个"create+delete"之后池永久满。判据 1 的
 * `used < CCAP` 与判据 2 的 `room > 0` 都是为它写的。 */
typedef struct bad_flat {
    int used;   /* 只增 */
    int cap;
} bad_flat;

static uint32_t bad_flat_create(bad_flat *b)
{
    if (b->used >= b->cap) return LZ2_HANDLE_NONE;   /* 满：ARENA_FULL */

    b->used += 1;
    return (uint32_t)b->used;                        /* 句柄 1..cap，永不复用 */
}

static void bad_flat_release(bad_flat *b)
{
    (void)b;   /* 缺陷：释放什么都不做 —— 容量永不回收 */
}

/* 错误 B：槽位回收了，但释放时**不推进世代**。
 *
 * 于是第 0 轮的句柄在槽被复用之后仍然通过世代检查 ⇒ 它读到的是**新**对象的类型，
 * 而 `unref` 会静默地杀掉新对象。判据 3 要求：读到 `type == 0`、`unref` 报具名错误。 */
typedef struct bad_reuse {
    uint32_t gen;
    uint32_t type_id;
    int      live;
    uint32_t first_handle;
} bad_reuse;

static uint32_t bad_reuse_create(bad_reuse *b, uint32_t ty)
{
    uint32_t h;

    if (b->live) return LZ2_HANDLE_NONE;
    b->type_id = ty;
    b->live = 1;
    h = (b->gen << 24) | 1u;                  /* 同一个槽 ⇒ 槽号恒为 1 */
    if (b->first_handle == LZ2_HANDLE_NONE) b->first_handle = h;
    return h;
}

static void bad_reuse_release(bad_reuse *b)
{
    b->type_id = 0u;
    b->live = 0;
    /* 缺陷：`b->gen` 没有 +1 ⇒ 下一次分配的句柄与上一次相同 */
}

static uint32_t bad_reuse_type(const bad_reuse *b, uint32_t h)
{
    if (!b->live) return 0u;
    if ((h >> 24) != b->gen) return 0u;
    return b->type_id;
}

static int bad_reuse_unref(bad_reuse *b, uint32_t h)   /* 1 = 成功，0 = 该拒 */
{
    if (!b->live) return 0;
    if ((h >> 24) != b->gen) return 0;
    bad_reuse_release(b);
    return 1;
}

int main(void)
{
    static _Alignas(8) unsigned char slots[1u << 22];
    static _Alignas(8) unsigned char ctl[4096];
    lz2_obj_pool *p;
    lz2_term ty, o = LZ2_TERM_NONE;
    lz2_handle h = LZ2_HANDLE_NONE, first = LZ2_HANDLE_NONE;
    uint32_t i;
    int all_live_zero = 1;
    int all_findable = 1;

    printf("capacity is recycled and stale handles are rejected\n");
    printf("=========================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ty = srt(1u);
    p = lz2_obj_pool_placement_new(ctl);
    ck(p != NULL, "setup: placement new");
    ck(lz2_obj_pool_init(p, slots, sizeof slots, CCAP) == LZ_OK, "setup: pool init");
    ck(lz2_obj_room(p) == CCAP, "setup: room == cap on a fresh pool");

    for (i = 0u; i < ROUNDS; i += 1u) {
        lz2_err e = lz2_obj_declare(&g_a, p, 1u + (i % 8u), ty, LZ2_TERM_NONE, 0, 0u, 0u, &h);

        if (e != LZ_OK) {
            printf("  FAIL  round %u: declare => %s (live=%u used=%u room=%u)\n",
                   (unsigned)i, lz2_err_name(e), (unsigned)lz2_obj_count(p),
                   (unsigned)lz2_obj_used(p), (unsigned)lz2_obj_room(p));
            g_fail += 1;
            break;
        }
        if (i == 0u) first = h;
        if (lz2_obj_count(p) != 1u) all_live_zero = 0;
        {
            lz2_handle f = LZ2_HANDLE_NONE;

            if (lz2_obj_find(p, 1u + (i % 8u), &f) != LZ_OK) all_findable = 0;
        }
        if (lz2_obj_unref(p, h) != LZ_OK) {
            printf("  FAIL  round %u: unref\n", (unsigned)i);
            g_fail += 1;
            break;
        }
        if (lz2_obj_count(p) != 0u) all_live_zero = 0;
    }

    ck(all_live_zero, "1: **live returns to 0 on EVERY round** (no leak, no accumulation)");
    ck(all_findable, "4: the object is findable by cid on every round");
    ck(lz2_obj_used(p) < CCAP,
       "1: **`used` stayed below cap** -- capacity was recycled, not exhausted");
    ck(lz2_obj_room(p) > 0u, "2: room is positive after the churn");
    ck(lz2_obj_count(p) == 0u, "2: and nothing is live");

    /* 3: a handle from the first generation must be rejected */
    ck(lz2_obj_type(p, first) == 0u, "3: **the round-0 handle reads as dead**");
    ck(lz2_obj_unref(p, first) == LZ_E_BAD_REF,
       "3: **and unref on it reports a named error** (never silently succeeds)");
    ck(lz2_obj_decl_type(p, 1u, &o) == LZ_E_OBJ_NOT_FOUND,
       "3: and its cid is not found (the object really is gone)");

    /* 3b: 世代推进的可观测形态 —— 旧句柄失效时**新对象还活着**。
     *
     * 3 的三条断言都发生在"池已空"之后：那时即使实现根本不推进世代，`refcount == 0`
     * 也足以让旧句柄被拒。所以 3 单独并不能证明"世代进了句柄"。要让这一点可观测，
     * 必须让新对象占住同一个槽，再问旧句柄。 */
    {
        lz2_handle g0 = LZ2_HANDLE_NONE, g1 = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 42u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &g0) == LZ_OK,
           "3b 夹具：declare(cid=42)");
        ck(lz2_obj_unref(p, g0) == LZ_OK, "3b 夹具：释放它（槽回到空闲链头部）");
        ck(lz2_obj_declare(&g_a, p, 42u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &g1) == LZ_OK,
           "3b 夹具：再声明同一个 cid（于是复用同一个槽）");
        ck(g1 != g0, "**3b: 复用同一个槽，但句柄必须不同（世代推进）**");
        ck(lz2_obj_type(p, g0) == 0u,
           "**3b: 旧句柄在**新对象活着**时读到 0**（不是新对象的 type）");
        ck(lz2_obj_unref(p, g0) == LZ_E_BAD_REF,
           "3b: 旧句柄的 unref 报 BAD_REF（**不得静默杀掉新对象**）");
        ck(lz2_obj_type(p, g1) != 0u && lz2_obj_refcount(p, g1) == 1u,
           "3b: 新对象仍然活着，引用计数仍是 1");
        ck(lz2_obj_unref(p, g1) == LZ_OK, "3b 清理：释放新对象");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：容量不回收。判据 1 要求 20000 轮之后 `used < CCAP`；错误实现在
         * 第 CCAP 次之后就拿不到对象了。 */
        bad_flat bf;
        int n = 0;

        bf.used = 0;
        bf.cap = (int)CCAP;
        while (bad_flat_create(&bf) != LZ2_HANDLE_NONE && n < 100000) {
            bad_flat_release(&bf);
            n += 1;
        }
        ck(n == (int)CCAP,
           "**违规样例 A：容量不回收的实现只能 churn cap 次（512）**");
        ck(bf.used == bf.cap,
           "**违规样例 A：而且 used 停在 cap 上**（判据 1 要求 `used < CCAP`）");
        ck(n < (int)ROUNDS,
           "违规样例 A：即它远达不到 20000 轮 ⇒ 与判据 1/2 的要求不同 ⇒ 能抓出它");
        printf("  违规样例 A：不回收容量 ⇒ %d 次后 used=%d/cap=%d（判据 1 要求 used < %u）\n",
               n, bf.used, bf.cap, (unsigned)CCAP);

        /* B：世代不推进。判据 3 要求第 0 轮的句柄 type == 0、unref 报错。 */
        {
            static bad_reuse br;
            uint32_t h0, h1;

            h0 = bad_reuse_create(&br, 20u);
            ck(h0 != LZ2_HANDLE_NONE, "违规样例 B 夹具：错误实现拿到第 0 轮句柄");
            bad_reuse_release(&br);                    /* 第 0 轮释放 */
            h1 = bad_reuse_create(&br, 77u);
            ck(h1 == h0,
               "**违规样例 B：释放不推进世代 ⇒ 下一轮复用同一个句柄**");
            ck(bad_reuse_type(&br, br.first_handle) == 77u,
               "**违规样例 B：第 0 轮的句柄读到的是新对象的类型 77**（判据 3 要求 0）");
            ck(bad_reuse_type(&br, br.first_handle) != 0u,
               "违规样例 B：即与判据 3 要求的 `type == 0` **不同** ⇒ 判据 3 能抓出它");
            ck(bad_reuse_unref(&br, br.first_handle) == 1,
               "**违规样例 B：第 0 轮的句柄 unref 静默成功 ⇒ 新对象被杀**"
               "（判据 3 要求具名的 BAD_REF）");
            ck(bad_reuse_type(&br, h1) == 0u,
               "违规样例 B：新对象确实死了 —— 这正是判据 3 要防的后果");
        }
    }

    printf("\n=========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}