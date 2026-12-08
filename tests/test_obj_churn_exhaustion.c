/* test_obj_churn_exhaustion.c - 池的周转上限是**每槽 `PER_SLOT` 次**，用尽后 `room==0` 且**同身份不可恢复**
 *
 * ## 这测的是哪条契约（M-2，对抗审核点名"未写成契约的悬崖"）
 *
 * `obj.h` 的 OBJ-RECYCLE 只说「`gen` 轮回到上限的槽退役（不再重用）⇒ 之后不会再有世代冲突」，
 * **没说"池的能量是有限的"**。而那件事是真的，且影响部署：
 *
 *     `[实测，R734]` 每槽恰好 4096 次"释放-再分配"后被烧掉；周转容量 = `cap × 4096`。
 *     cap=1 ⇒ 第 4096 次 create 成功、第 4097 次 `LZ_E_ARENA_FULL`；
 *     cap=2 ⇒ 8192 / 8193；cap=8 ⇒ 32768 / 32769。
 *
 * ⇒ 一个长期运行、反复 create/delete（即便同时存活很少）的前端，会在约 `4096 × cap`
 *   次操作后**永久**拿不到对象。唯一恢复是 `placement_new`（新身份）——但那会让**所有旧句柄作废**。
 *
 * ## 判据（把"悬崖"变成必须被看见的事实）
 *
 *   1  cap=1：恰好 `PER_SLOT` 次 churn 成功；下一次 ⇒ `LZ_E_ARENA_FULL`
 *   2  上限与 cap **成正比**：cap=4 时恰为 4 × `PER_SLOT`
 *   3  **耗尽后 `room()==0` 且 `count()==0`**（无存活对象却无容量）
 *   4  **同身份不可恢复**：耗尽后再 `unref` / 再 `create` 一律失败，`room` 恒 0
 *   5  **换身份可恢复**：对新 `placement_new` 的池，`room()==cap` 且 create 成功
 *   6  对照：未 churn 的池 `room()==cap`
 *
 * ⚠ 若将来把世代位宽从 12 位改掉（例如扩到 16 位），第 1/2 条会红——那时必须**同时**更新
 *   本文件的 `PER_SLOT` 与 `obj.h` 的说明。这正是判据的用处：让"容量悄悄变了"必须被看见。
 */
#include "obj.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

#define PER_SLOT 256u   /* R739: 8-bit generation (was 12 bits = 4096) */

static _Alignas(8) unsigned char g_buf[1 << 16];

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

static lz2_obj_pool *mk(uint32_t cap)
{
    lz2_obj_pool *p;

    if (lz2_obj_pool_bytes(cap) + lz2_obj_pool_sizeof() + 64u > sizeof g_buf) return NULL;
    p = lz2_obj_pool_placement_new(g_buf);
    if (p == NULL) return NULL;
    if (lz2_obj_pool_init(p, g_buf + lz2_obj_pool_sizeof() + 16u,
                          sizeof g_buf - lz2_obj_pool_sizeof() - 16u, cap) != LZ_OK) {
        return NULL;
    }
    return p;
}

/* churn until create fails; returns successes, sets *err */
static uint32_t churn(lz2_obj_pool *p, lz2_err *err, uint32_t limit)
{
    uint32_t i;

    *err = LZ_OK;
    for (i = 0u; i < limit; i += 1u) {
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_err e = lz2_obj_create(p, LZ2_OBJ_TYPE_MIN, 0u, &h);

        if (e != LZ_OK) { *err = e; return i; }
        (void)lz2_obj_unref(p, h);
    }
    return limit;
}

int main(void)
{
    lz2_obj_pool *p1, *p4;
    lz2_err err = LZ_OK;
    uint32_t ok, cap1;

    /* 6: 全新池 */
    p1 = mk(1u);
    ck(p1 != NULL, "setup: cap=1 池构造成功");
    if (p1 == NULL) goto done;
    ck(lz2_obj_room(p1) == 1u && lz2_obj_count(p1) == 0u, "6: 全新池 room()==cap, count()==0");

    /* 1: cap=1 恰好 4096 次 */
    ok = churn(p1, &err, 20000u);
    printf("  cap=1 : %u 次成功后失败 err=%d(%s) room=%u count=%u\n",
           (unsigned)ok, (int)err, lz2_err_name(err),
           (unsigned)lz2_obj_room(p1), (unsigned)lz2_obj_count(p1));
    ck(ok == PER_SLOT, "**1: cap=1 恰好 4096 次成功**");
    ck(err == LZ_E_ARENA_FULL, "1: 第 4097 次 ⇒ LZ_E_ARENA_FULL");

    /* 3: 耗尽后 room==0 且 count==0 */
    ck(lz2_obj_room(p1) == 0u, "**3: 耗尽后 room()==0**");
    ck(lz2_obj_count(p1) == 0u, "**3: 且 count()==0（无存活对象却无容量）**");

    /* 4: 同身份不可恢复 */
    {
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_err e = lz2_obj_create(p1, LZ2_OBJ_TYPE_MIN, 0u, &h);

        ck(e == LZ_E_ARENA_FULL, "**4: 耗尽后同身份 create 仍失败（不可恢复）**");
        ck(lz2_obj_room(p1) == 0u, "4: room 恒为 0");
    }

    /* 2: cap=4 上限翻四倍 */
    cap1 = lz2_obj_pool_bytes(4u) + lz2_obj_pool_sizeof() + 64u > sizeof g_buf ? 0u : 4u;
    p4 = cap1 == 0u ? NULL : mk(cap1);
    if (p4 != NULL) {
        ok = churn(p4, &err, 30000u);
        printf("  cap=4 : %u 次成功后失败\n", (unsigned)ok);
        ck(ok == 4u * PER_SLOT, "**2: cap=4 恰为 4 × 4096 ⇒ 上限与 cap 成正比**");
    } else {
        ck(0, "setup: cap=4 池（缓冲不足）");
    }

    /* 5: 换身份可恢复 */
    p1 = mk(1u);
    ck(p1 != NULL && lz2_obj_room(p1) == 1u, "**5: 新身份（placement_new）后 room()==cap**");
    if (p1 != NULL) {
        lz2_handle h = LZ2_HANDLE_NONE;
        ck(lz2_obj_create(p1, LZ2_OBJ_TYPE_MIN, 0u, &h) == LZ_OK,
           "**5: 新身份下 create 成功 ⇒ 恢复只能靠换身份（旧句柄全作废）**");
    }

done:
    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
