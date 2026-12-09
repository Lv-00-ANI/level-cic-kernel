/* test_obj_name_churn.c - the removal discipline: overwriting and dying must REMOVE the key
 *
 * ## Why this is the sharp test
 *
 * The bucket table's danger is a STALE KEY: if a name is overwritten or its object dies and the
 * key stays, a later `locate` probes a slot whose name no longer matches, concludes "absent",
 * and **accepts a duplicate**. So the assertions here are the two directions of exact removal:
 *
 *     X named A, then X renamed to B
 *         => A is FREE again: a NEW object may take A          (the old key was removed)
 *         => B is TAKEN:    a new object may NOT take B        (the new key is present)
 *
 * plus the death case:
 *
 *     X named C, then X undeclared
 *         => C is FREE again
 *
 * and a churn loop that repeats all three 2000 times, so a leak or a stale key shows up as a
 * wrong verdict rather than as a slow test.
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   · `bad_rename_leaves_stored_term` —— 改名只动索引、不动条目里存着的项 ⇒ 旧名字仍能
 *     定位（判据 1 的 "A is FREE again" 抓它）；
 *   · `bad_release_leaves_name` —— 释放只减引用计数、不清名字项（定位也不跳过已释放
 *     条目）⇒ 死名字仍能定位（判据 2 的 "C is FREE again" 抓它）；
 *   · `bad_set_name_self_only` —— 写入点只比"是不是改自己"，不做 locate 预检 ⇒ 重名被
 *     接受（判据 1/3 抓它）；
 *   · `bad_count_after_release` —— 释放不更新活对象数 ⇒ 2000 轮后 count 仍答 2000
 *     （判据 3 的 "nothing is left live" 抓它）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define CHURN_CAP 64u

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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

static int name_free(lz2_obj_pool *p, lz2_term n)
{
    lz2_handle conf = LZ2_HANDLE_NONE;

    return (lz2_obj_locate(&g_a, p, n, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
            conf == LZ2_HANDLE_NONE) ? 1 : 0;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：改名只动名字索引、不动条目里存着的项（写错槽 / 漏写）⇒ 旧名字仍然匹配。
 * 返回"旧名字是否自由"（1 = 自由，0 = 仍能定位）。 */
static int bad_rename_leaves_stored_term(int entry_term_updated)
{
    return (entry_term_updated != 0) ? 1 : 0;
}

/* 错误 B：释放只把 refcount 减到 0、不清条目里存着的名字项（`ent_release` 漏清），
 * 而定位只按项匹配、不跳过已释放条目 ⇒ 死名字仍能定位。返回"名字是否自由"。 */
static int bad_release_leaves_name(int name_cleared_on_release)
{
    return (name_cleared_on_release != 0) ? 1 : 0;
}

/* 错误 C：写入点只比"这个名字是不是已经在自己身上"，不做 `locate` 预检 ⇒
 * 另一个对象占着的名字被接受（不部分生效的纪律也没了）。 */
static lz2_err bad_set_name_self_only(int conflict_other, int self_same)
{
    (void)conflict_other;
    return (self_same != 0) ? LZ_E_OBJ_BAD_NAME : LZ_OK;
}

/* 错误 D：释放不更新活对象数（`count` 仍报建立时的数量）。 */
static uint32_t bad_count_after_release(uint32_t live_before)
{
    return live_before;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_term a = 0, b = 0, c = 0;
    uint32_t i;
    int all_free = 1, all_taken = 1, all_dups_refused = 1, all_dead_free = 1;

    printf("naming: overwrite and death REMOVE the key\n");
    printf("=============================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    ty = srt(1u);
    a = srt(2u);
    b = srt(3u);
    c = srt(4u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, CHURN_CAP) == LZ_OK,
       "setup: pool");

    /* ---- 1: overwrite frees the OLD name and takes the NEW one ---- */
    ck(lz2_obj_declare(&g_a, p, 1u, ty, LZ2_TERM_NONE, 0, 0u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK, "1: declare");
    ck(lz2_obj_set_name(&g_a, p, h, a) == LZ_OK, "1: name it A");
    ck(!name_free(p, a), "1: A is taken");
    ck(lz2_obj_set_name(&g_a, p, h, b) == LZ_OK, "1: rename it to B");
    ck(name_free(p, a), "1: **A is FREE again** (the overwritten key was removed)");
    ck(!name_free(p, b), "1: **B is taken** (the new key is present)");

    /* and the two directions through the WRITER, not just the reader */
    {
        lz2_handle h2 = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 2u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &h2) == LZ_OK, "1: a second object");
        ck(lz2_obj_set_name(&g_a, p, h2, a) == LZ_OK,
           "1: **a NEW object may take A** (it was freed by the rename)");
        ck(lz2_obj_set_name(&g_a, p, h2, b) == LZ_E_OBJ_BAD_NAME,
           "1: **but B is refused** (the live name)");
        ck(lz2_obj_unref(p, h2) == LZ_OK, "1: cleanup the second object");
        ck(name_free(p, a), "1: and A is free again after its object died");
    }

    /* ---- 2: death frees the name ---- */
    ck(lz2_obj_set_name(&g_a, p, h, c) == LZ_OK, "2: rename to C");
    ck(!name_free(p, c), "2: C is taken");
    ck(lz2_obj_unref(p, h) == LZ_OK, "2: the object dies");
    ck(name_free(p, c), "2: **C is FREE again** (the key was removed on release)");

    /* ---- 3: churn 2000 rounds; every round must keep both directions true ---- */
    for (i = 0u; i < 2000u; i += 1u) {
        lz2_handle x = LZ2_HANDLE_NONE;
        lz2_handle y = LZ2_HANDLE_NONE;
        lz2_term na = srt((lz2_level)(1000u + (i % 500u) * 2u));
        lz2_term nb = srt((lz2_level)(1001u + (i % 500u) * 2u));

        if (lz2_obj_declare(&g_a, p, 10u + i, ty, LZ2_TERM_NONE, 0, 0u,
                            (uint8_t)LZ2_OBJ_INFO_NAME, &x) != LZ_OK) break;
        if (lz2_obj_set_name(&g_a, p, x, na) != LZ_OK) break;
        if (lz2_obj_set_name(&g_a, p, x, nb) != LZ_OK) break;
        if (!name_free(p, na)) all_free = 0;          /* the overwritten one */
        if (name_free(p, nb)) all_taken = 0;          /* the live one */

        /* a second object must not be able to take the live name */
        if (lz2_obj_declare(&g_a, p, 5000u + i, ty, LZ2_TERM_NONE, 0, 0u,
                            (uint8_t)LZ2_OBJ_INFO_NAME, &y) != LZ_OK) break;
        if (lz2_obj_set_name(&g_a, p, y, nb) != LZ_E_OBJ_BAD_NAME) all_dups_refused = 0;
        (void)lz2_obj_unref(p, y);

        (void)lz2_obj_unref(p, x);
        /* both names must be free once the object is gone */
        if (!name_free(p, nb)) all_dead_free = 0;
    }

    ck(i == 2000u, "3: the churn loop ran 2000 rounds");
    ck(all_free, "3: **every overwritten name stayed free** across the churn");
    ck(all_taken, "3: **every live name stayed taken** across the churn");
    ck(all_dups_refused, "3: **no duplicate was ever accepted** during the churn");
    ck(all_dead_free, "3: every name was freed when its object died");
    ck(lz2_obj_invariant(p) == LZ_OK, "3: the invariant holds after the churn");
    ck(lz2_obj_count(p) == 0u, "3: nothing is left live");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* D：判据 3 的 "nothing is left live"（2000 轮 churn 后 count == 0）。 */
        ck(bad_count_after_release(2000u) == 2000u,
           "**违规样例 D：释放不记账的 count 在 2000 轮 churn 之后仍答 2000**"
           "（判据 3 要求 0）");
        ck(lz2_obj_count(p) == 0u && bad_count_after_release(2000u) != 0u,
           "违规样例 D：实测 count 是 0，与错误实现的 2000 **不同** ⇒ 判据 3 能抓出它");

        {
            lz2_handle hx = LZ2_HANDLE_NONE;
            lz2_err es;

            ck(lz2_obj_declare(&g_a, p, 9001u, ty, LZ2_TERM_NONE, 0, 0u,
                               (uint8_t)LZ2_OBJ_INFO_NAME, &hx) == LZ_OK,
               "违规样例 setup: 一个带 NAME 的新对象");

            /* A：判据 1 —— 改名 A ⇒ B 之后旧名字必须真的失效（条目里的项要更新）。 */
            ck(lz2_obj_set_name(&g_a, p, hx, a) == LZ_OK &&
               lz2_obj_set_name(&g_a, p, hx, b) == LZ_OK,
               "违规样例 setup: 名字 A 改写为 B");
            ck(name_free(p, a) == 1 && bad_rename_leaves_stored_term(0) == 0,
               "**违规样例 A：改名不更新条目里的项的实现在旧名字 A 上答\"不自由\"(0)，"
               "实测 A 已自由(1)**（判据 1 的 'A is FREE again' 抓它）");
            ck(bad_rename_leaves_stored_term(1) == 1,
               "违规样例 A 非恒真：真更新了项就答自由(1)");

            /* C：判据 1/3 —— B 已被 hx 占着，第二个对象来写 B 必须被拒。 */
            {
                lz2_handle hy = LZ2_HANDLE_NONE;

                ck(lz2_obj_declare(&g_a, p, 9002u, ty, LZ2_TERM_NONE, 0, 0u,
                                   (uint8_t)LZ2_OBJ_INFO_NAME, &hy) == LZ_OK,
                   "违规样例 setup: 第二个对象");
                es = lz2_obj_set_name(&g_a, p, hy, b);
                ck(es == LZ_E_OBJ_BAD_NAME && bad_set_name_self_only(1, 0) == LZ_OK,
                   "**违规样例 C：不做 locate 预检的写入点把重名答成 OK，实测是 BAD_NAME**"
                   "（判据 1 的 'but B is refused' 抓它）");
                ck(bad_set_name_self_only(0, 0) == LZ_OK,
                   "违规样例 C 非恒真：没有冲突时它也答 OK（这一半是对的）");
                ck(lz2_obj_unref(p, hy) == LZ_OK, "违规样例 cleanup: 第二个对象");

                /* B：判据 2 —— 死亡必须让名字失效（条目里的项要清）。 */
                ck(lz2_obj_unref(p, hx) == LZ_OK, "违规样例 cleanup: 第一个对象死亡");
                ck(name_free(p, b) == 1 && bad_release_leaves_name(0) == 0,
                   "**违规样例 B：释放不清名字项的实现在 B 上答\"不自由\"(0)，"
                   "实测 B 已自由(1)**（判据 2 的 'C is FREE again' 抓它）");
                ck(bad_release_leaves_name(1) == 1,
                   "违规样例 B 非恒真：真清了项就答自由(1)");
            }
        }
        ck(lz2_obj_count(p) == 0u && lz2_obj_invariant(p) == LZ_OK,
           "违规样例 cleanup: 池回到空的、一致的状态");
    }

    printf("\n=============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}