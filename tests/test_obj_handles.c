/* test_obj_handles.c - two counters, independent (OBJECT-MODEL §4.4 / INV-OM-4, R267)
 *
 * ## 设计条文
 *
 *     ref_count     被需要的根数      —— 对象因"被依赖"而活
 *     handle_count  未结束的 open 数  —— 对象因"被寻址"而可访问
 *
 *     INV-OM-4：ref>0 & handle=0 合法（审计任务）；
 *               ref>0 & handle>0 合法（正常）；
 *               二者皆 0         合法（可回收）；
 *               **ref=0 & handle>0 非法**（E-OM-ORPHAN-HANDLE）。
 *
 * 本实现里 `unref` 在 refcount→0 时回收，所以**还有 open 时拒绝**那次 unref
 * —— 非法状态因此经 API 不可达，`invariant` 仍检查它（深度防御）。
 *
 * ## 判据
 *
 *   1  open 可嵌套，`handle_count` 逐次反映；close 逐次回退
 *   2  **有 open 时 unref 被拒绝**，对象仍活着、计数不变（INV-OM-4 保住）
 *   3  全部 close 之后 unref 成功
 *   4  close 到 0 之后再来一次 ⇒ BAD_REF
 *   5  死句柄上的 open/close ⇒ BAD_REF；`handle_count` 对死句柄读 0
 *   6  不开句柄就 unref（旧用法）照旧工作 —— 没有把既有契约改坏
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   四种"两个计数器写坏"的实现：漏掉孤儿句柄守卫、open 不记账、close 在 0 上
 *   无符号回绕、把 handle_count 读成 refcount。每条都断言它给出的**错答案**，
 *   并点明原判据里的哪条断言能抓出它。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define HCAP 8u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[1 << 16];
static _Alignas(8) unsigned char g_ctl[4096];
static int g_pass = 0;
static int g_fail = 0;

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

/* A：漏掉"还有 open 时拒绝 unref"的守卫 ⇒ refcount 降到 0 而句柄还开着。 */
static lz2_err bad_unref_guard(uint32_t refcount, uint32_t handle_count)
{
    (void)refcount;
    (void)handle_count;
    return LZ_OK;
}

/* B：open 只做存在性检查、不记账（"句柄是布尔量"的错误模型）。 */
static uint32_t bad_open_ignores_count(uint32_t cur)
{
    return cur;
}

/* C：close 在 0 上减一 —— 无符号回绕，于是空关闭被接受。 */
static lz2_err bad_close_underflow(uint32_t cur, uint32_t *after)
{
    *after = cur - 1u;
    return LZ_OK;
}

/* D：把两个计数器合成一个（handle_count 读成 refcount）。 */
static uint32_t bad_single_counter(uint32_t refcount)
{
    return refcount;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    lz2_handle h = LZ2_HANDLE_NONE;

    printf("two counters (OBJECT-MODEL section 4.4)\n");
    printf("=============================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &ty);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, HCAP) == LZ_OK,
       "setup: pool");
    ck(lz2_obj_declare(&g_a, p, 11u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
       "setup: declare");

    /* ---- 1: nesting ---- */
    ck(lz2_obj_handle_count(p, h) == 0u, "1: a fresh object has no open handles");
    ck(lz2_obj_open(p, h) == LZ_OK, "1: open #1");
    ck(lz2_obj_handle_count(p, h) == 1u, "1: count == 1");
    ck(lz2_obj_open(p, h) == LZ_OK, "1: open #2 (nesting is allowed)");
    ck(lz2_obj_handle_count(p, h) == 2u, "1: **count == 2** (opens nest)");

    /* ---- 2: an open handle blocks the free -- INV-OM-4 stays true ---- */
    ck(lz2_obj_unref(p, h) == LZ_E_OM_ORPHAN_HANDLE,
       "2: **unref is REFUSED with E-OM-ORPHAN-HANDLE** (ref=0 & handle>0 would be illegal)");
    ck(lz2_obj_refcount(p, h) == 1u, "2: the reference count did not move");
    ck(lz2_obj_type(p, h) != 0u, "2: **and the object is still alive**");
    ck(lz2_obj_handle_count(p, h) == 2u, "2: the handle count did not move either");
    ck(lz2_obj_invariant(p) == LZ_OK, "2: the invariant holds");

    /* ---- 1b: close unwinds one at a time ---- */
    ck(lz2_obj_close(p, h) == LZ_OK, "1b: close #1");
    ck(lz2_obj_handle_count(p, h) == 1u, "1b: count == 1");
    ck(lz2_obj_close(p, h) == LZ_OK, "1b: close #2");
    ck(lz2_obj_handle_count(p, h) == 0u, "1b: count == 0");

    /* ---- 3: with every handle closed the free goes through ---- */
    ck(lz2_obj_unref(p, h) == LZ_OK, "3: **unref succeeds once every handle is closed**");
    ck(lz2_obj_count(p) == 0u, "3: and the object is gone");

    /* ---- 4 / 5: errors on a dead handle and on an over-close ---- */
    ck(lz2_obj_close(p, h) == LZ_E_BAD_REF, "4: close on a dead handle => BAD_REF");
    ck(lz2_obj_open(p, h) == LZ_E_BAD_REF, "5: open on a dead handle => BAD_REF");
    ck(lz2_obj_handle_count(p, h) == 0u, "5: handle_count on a dead handle reads 0");

    /* ---- 4b: over-close on a live object ---- */
    {
        lz2_handle g = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 12u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &g) == LZ_OK,
           "4b: another declaration");
        ck(lz2_obj_close(p, g) == LZ_E_BAD_REF,
           "4b: **over-close is refused** (count is 0)");
    }

    /* ---- 6: the old usage still works (no open at all) ---- */
    {
        lz2_handle g = LZ2_HANDLE_NONE;
        lz2_handle f = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 13u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &g) == LZ_OK,
           "6: declare");
        ck(lz2_obj_unref(p, g) == LZ_OK, "6: **unref without any open still works**");
        ck(lz2_obj_find(p, 12u, &f) == LZ_OK, "6: and the other object is untouched");
    }

        /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 2：实测 refcount==1 且 handle_count==2 时 unref 被拒
         * （E-OM-ORPHAN-HANDLE），refcount 与句柄数都不动。 */
        ck(bad_unref_guard(1u, 2u) == LZ_OK,
           "**违规样例 A：漏掉孤儿句柄守卫 ⇒ 还有 2 个 open 时 unref 答 OK**"
           "（判据 2 要求 E-OM-ORPHAN-HANDLE）");
        ck(bad_unref_guard(1u, 2u) != LZ_E_OM_ORPHAN_HANDLE,
           "违规样例 A：即与判据 2 实测的错误码不同 ⇒ 那条断言能抓出它");
        ck(bad_unref_guard(1u, 0u) == LZ_OK,
           "违规样例 A 非恒真：没有 open 时答 OK 是对的（判据 6）");

        /* B 对应判据 1：open 可嵌套，两次 open 之后实测 count == 2。 */
        ck(bad_open_ignores_count(0u) == 0u,
           "**违规样例 B：不记账的 open 让\"两次 open 后 count\"仍然答 0**（判据 1 要求 2）");
        ck(bad_open_ignores_count(0u) != 2u,
           "违规样例 B：即与判据 1 实测的 2 不同 ⇒ 那条断言能抓出它");
        ck(bad_open_ignores_count(2u) == 2u,
           "违规样例 B 非恒真：已经记到 2 时它原样返回 2（与正确值相同）");

        /* C 对应判据 4b：在 0 上 close 必须被拒。 */
        {
            uint32_t after = 0u;
            lz2_err ec = bad_close_underflow(0u, &after);
            lz2_handle g2 = LZ2_HANDLE_NONE;

            ck(ec == LZ_OK,
               "**违规样例 C：在 0 上 close 仍答 OK ⇒ 空关闭被接受**（判据 4b 要求 BAD_REF）");
            ck(after == 0xFFFFFFFFu,
               "违规样例 C：而且计数回绕到 0xFFFFFFFF（实测 close 后仍是 0）");
            ck(lz2_obj_declare(&g_a, p, 14u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &g2) == LZ_OK,
               "违规样例 C：另取一个活对象来实测");
            ck(lz2_obj_close(p, g2) == LZ_E_BAD_REF && lz2_obj_handle_count(p, g2) == 0u,
               "违规样例 C：实测空关闭被拒且计数保持 0 ⇒ 判据 4b 能抓出它");
            (void)lz2_obj_unref(p, g2);
        }

        /* D 对应判据 1 / INV-OM-4：两个计数器独立。实测两次 open 后
         * handle_count==2 而 refcount==1。 */
        ck(bad_single_counter(1u) == 1u,
           "**违规样例 D：把 handle_count 读成 refcount ⇒ 两次 open 之后答 1**（判据 1 要求 2）");
        ck(bad_single_counter(1u) != 2u,
           "违规样例 D：即与判据 1 实测的 2 不同 ⇒ 那条断言能抓出它");
        ck(bad_single_counter(0u) == 0u,
           "违规样例 D 非恒真：refcount 为 0 时它答 0，与正确值相同");
    }

    printf("\n=============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}