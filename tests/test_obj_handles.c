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

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    lz2_handle h = LZ2_HANDLE_NONE;

    printf("LevelZero kernel v2 - two counters (OBJECT-MODEL section 4.4)\n");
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

    printf("\n=============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}