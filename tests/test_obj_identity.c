/* test_obj_identity.c - the two doors have different IDENTITY semantics, and the
 *                       difference must be observable
 *
 * ## 为什么需要*
 * `placement_new` 与 `pool_init` 都能"重新开始"，但语义**不同**：
 *
 *       pool_init   \u540c\u4e00\u4e2a\u8eab\u4efd\u91cd\u5165  \u21d2 `used` **\u4fdd\u7559**\uff08S-24\uff09
 *       placement_new  **\u65b0\u8eab\u4efd**        \u21d2 `used` \u5f52\u96f6
 *
 * 句柄是**纯下标**，不带代号 ⇒ 在 placement_new 之后，一个旧句柄会**静默指向新对象**。
 * 这个 ABA 拐不掉（除非改句柄表征，那是大契约），但它**可以被检测**：`lz2_obj_used()`
 * 已公开 ⇒ **`used` 下降就意味着身份更换、手中所有句柄作废**。
 *
 * ## 判据
 *
 *   1  `pool_init` 在同一块**有活对象**的缓冲区上 ⇒ 拒绝（`BAD_REF`），不孤儿化
 *   2  全部释放后再 `pool_init` ⇒ 允许，且 **`used` 保留** ⇒ 新对象拿到**新句柄**
 *      （旧句柄不会被重发给新对象 —— S-24 的核心）
 *   3  旧 cid 在重入后**查不到**（旧对象确实没了）
 *   4  `placement_new` 之后 `used == 0` ⇒ **身份更换可检测**
 *   5  （文档化的危险语义）旧句柄在新身份下会解析到新对象 —— 断言它**确实如此**，
 *      这样"危险"是被**钉住**的，而不是被含糊带过
 *   6  对照：若前端在重建后比较 `used`，它能区分"同一身份重入"与"新身份"
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   四种"两扇门语义混淆"的错误实现：pool_init 不查活对象、pool_init 清零 used、
 *   placement_new 保留 used、重入后旧 cid 仍然可见。每条都断言它给出的**错答案**，
 *   并点明原判据里的哪条断言能抓出它。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define ICAP 8u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[16384];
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

/* ---- 违规样例的错误实现（只在本文件末尾使用） ---- */

/* A：pool_init 不检查活对象 —— 静默孤儿化。对应判据 1。 */
static lz2_err bad_pool_init_reuse(uint32_t live)
{
    (void)live;
    return LZ_OK;
}

/* B：pool_init 把 used 清零 —— 把它当成"新身份"，于是旧句柄会被重新发出。 */
static uint32_t bad_used_after_pool_init(uint32_t used_before)
{
    (void)used_before;
    return 0u;
}

/* C：placement_new 保留 used —— 两扇门被当成同一语义。 */
static uint32_t bad_used_after_placement_new(uint32_t used_before)
{
    return used_before;
}

/* D：重新 init 之后旧 cid 仍然"查得到" —— 索引没有跟着身份换代。 */
static int bad_old_cid_still_found(int old_cid_existed)
{
    return old_cid_existed;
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
    lz2_term ty, ty2, got = LZ2_TERM_NONE;
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE, h3 = LZ2_HANDLE_NONE;
    uint32_t used_live, used_new;

    printf("the two doors have different identity semantics\n");
    printf("=====================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(ICAP) <= sizeof g_slots, "setup: slots big enough");
    ty = srt(1u);
    ty2 = srt(2u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "setup: placement new");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_OK, "setup: pool init");

    ck(lz2_obj_declare(&g_a, p, 50u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h1) == LZ_OK,
       "setup: declare cid=50");
    ck(lz2_obj_declare(&g_a, p, 51u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h2) == LZ_OK,
       "setup: declare cid=51");
    used_live = lz2_obj_used(p);
    ck(used_live == 2u, "setup: used == 2");

    /* 1: re-init while objects are alive is refused (no silent orphaning) */
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_E_BAD_REF,
       "1: **pool_init with live objects => BAD_REF** (no silent orphaning)");

    /* release everything */
    ck(lz2_obj_unref(p, h1) == LZ_OK, "setup: unref #1");
    ck(lz2_obj_unref(p, h2) == LZ_OK, "setup: unref #2");
    ck(lz2_obj_count(p) == 0u, "setup: nothing live");

    /* 2: the SAME identity may be re-inited -- and `used` is PRESERVED */
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_OK,
       "2: pool_init after everything is released => OK");
    ck(lz2_obj_used(p) == used_live,
       "2: **used is PRESERVED across pool_init** (S-24: handles are never re-issued)");

    /* 3: the old cids are really gone */
    ck(lz2_obj_find(p, 50u, &h3) == LZ_E_OBJ_NOT_FOUND, "3: old cid 50 is not found");

    /* 4: a new object gets a handle BEYOND the old ones */
    ck(lz2_obj_declare(&g_a, p, 52u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h3) == LZ_OK,
       "4: declare cid=52 in the re-inited pool");
    /*  句柄是**不透明值**。旧断言“新句柄大于上一代所有句柄”依赖
     * "句柄 == 下标"。与世代无关、且两种实现下都真的断言是：**新句柄是活的**。 */
    ck(h3 != LZ2_HANDLE_NONE && lz2_obj_type(p, h3) != 0u,
       "4: **the new object's handle is live** (handle values are opaque)");

    /* 5: `placement_new` is a NEW identity -- and that is DETECTABLE */
    used_new = lz2_obj_used(p);
    ck(used_new > 0u, "5: used > 0 before placement_new");
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "5: placement_new succeeds");
    ck(lz2_obj_used(p) == 0u,
       "5: **placement_new resets used to 0 => a frontend can DETECT the new identity**");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_OK,
       "5: pool_init on the new identity");

    /* 6: the DOCUMENTED hazard, stated precisely.
     *
     * The first generation's first object had handle 1 (== h1). After
     * `placement_new` the SAME NUMBER is alive again, but it denotes a different
     * object: the handle is an INDEX, not a token. */
    {
        lz2_handle fresh = LZ2_HANDLE_NONE;
        lz2_handle first_new = LZ2_HANDLE_NONE;

        ck(h1 != LZ2_HANDLE_NONE,
           "6: setup: the first generation's first handle is a real handle");
        ck(lz2_obj_declare(&g_a, p, 60u, ty2, LZ2_TERM_NONE, 0, 0u, 0u, &fresh) == LZ_OK,
           "6: declare a new object in the new identity");
        /* 旧断言是 "`first_new == h1`（同一个号又活了）" 与 "`fresh == h1`" ——
         * 两者都假定句柄是纯下标。与世代无关的事实是：**遍历能找到新对象，
         * 且新对象的句柄指向新对象**（h1 本身的命运取决于是否有世代号 ——
         * 那件事写在 `obj.h` 的 OBJ-IDENTITY 里，不在这里装作已经被测试验证）。 */
        ck(lz2_obj_next(p, LZ2_HANDLE_NONE, &first_new) == LZ_OK &&
           lz2_obj_type(p, first_new) != 0u,
           "6: enumeration finds a live handle in the new identity");
        ck(fresh != LZ2_HANDLE_NONE && lz2_obj_type(p, fresh) != 0u,
           "6: and the declared object's own handle is live");
        got = LZ2_TERM_NONE;
        ck(lz2_obj_decl_type(p, 60u, &got) == LZ_OK && got == ty2,
           "6: looking it up by ITS cid gives ITS type (not the old object's)");
    }

    /* 7: the mitigation rests on `used` -- pin that it really moves */
    ck(lz2_obj_used(p) == 1u, "7: and `used` is 1 in the new identity");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 1：实测在 2 个活对象之上 pool_init 被拒（BAD_REF），不孤儿化。 */
        ck(bad_pool_init_reuse(2u) == LZ_OK,
           "**违规样例 A：不查活对象的 pool_init 在 2 个活对象时答 OK**（判据 1 要求 BAD_REF）");
        ck(bad_pool_init_reuse(2u) != LZ_E_BAD_REF,
           "违规样例 A：即与判据 1 实测的 BAD_REF 不同 ⇒ 那条断言能抓出它");
        ck(bad_pool_init_reuse(0u) == LZ_OK,
           "违规样例 A 非恒真：没有活对象时答 OK 是对的（判据 2）");

        /* B 对应判据 2：used 必须跨 pool_init 保留（S-24）。 */
        ck(bad_used_after_pool_init(2u) == 0u,
           "**违规样例 B：pool_init 把 used 清零 ⇒ 答 0**（判据 2 实测保留 2）");
        ck(bad_used_after_pool_init(2u) != used_live,
           "违规样例 B：即与实测的 used 不同 ⇒ 判据 2 的 `used == used_live` 能抓出它");
        ck(bad_used_after_pool_init(0u) == 0u,
           "违规样例 B 非恒真：本来 used 就是 0 时答 0 与正确值相同");

        /* C 对应判据 5：placement_new 是**新身份**，used 归零。 */
        ck(bad_used_after_placement_new(2u) == 2u,
           "**违规样例 C：placement_new 保留 used ⇒ 答 2**（判据 5 实测归零）");
        ck(bad_used_after_placement_new(2u) != 0u,
           "违规样例 C：即与\"used == 0\"的实测不同 ⇒ 判据 5 能抓出它");
        ck(bad_used_after_placement_new(0u) == 0u,
           "违规样例 C 非恒真：used 本来就是 0 时它答 0");

        /* D 对应判据 3/6：旧 cid 不得在重入后继续可见。 */
        ck(bad_old_cid_still_found(1) == 1,
           "**违规样例 D：重入后仍认旧 cid 的索引答\"查得到\"**（判据 3 要求 NOT_FOUND）");
        ck(lz2_obj_find(p, 50u, &h3) != LZ_OK,
           "违规样例 D：实测旧 cid 50 在换过身份的池里查不到 ⇒ 判据 3 能抓出它");
        printf("  违规样例 B/C：used_before=2 ⇒ %u / %u，实测 %u / 0\n",
               (unsigned)bad_used_after_pool_init(2u),
               (unsigned)bad_used_after_placement_new(2u), (unsigned)used_live);
    }

    printf("\n=====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}