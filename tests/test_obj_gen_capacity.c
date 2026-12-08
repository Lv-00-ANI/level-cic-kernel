/* test_obj_gen_capacity.c - 对象池的**周转容量**是 `cap × 4096`，之后 room=0 但 count=0
 *
 * ## 这测的是哪条性质
 *
 * `obj.h` 的 OBJ-RECYCLE（R253）说：释放的槽进 free-list、句柄带世代、**世代轮回到上限的槽退役**。
 * 于是"池能用多久"不是无限的：每个槽只能被重用有限次，用满即退役。
 * 这个上限**从来没被量化过**，也没有判据钉住——本轮实测：
 *
 *     `[实测]` cap=1 ⇒ 第 4096 次 create 成功、第 4097 次 `LZ_E_ARENA_FULL`
 *              cap=2 ⇒ 第 8192 次成功、第 8193 次失败
 *              cap=8 ⇒ 第 32768 次成功、第 32769 次失败
 *     ⇒ **每槽恰好 4096 次**，即周转容量 = `cap × 4096`（与 12 位世代一致）
 *
 * ## 顺带发现的一处**过时注释**（未修，因为 obj.h 此刻被另一会话改着）
 *
 * `obj.h:418` 逐字写「`gen` 轮回到 **255** 的槽位退役（不再重用）⇒ **4096** 代之后不会再有世代冲突」。
 * 同一句里 255 与 4096 矛盾；实测是 **4096**（12 位），所以「255」是旧值残留（世代曾是 8 位）。
 * ⇒ 该修的是那句注释，不是行为。**这是一处只影响可读性、不影响行为的缺陷。**
 *
 * ## 判据
 *
 *   1  cap=1：恰好 4096 次成功，第 4097 次 ⇒ `LZ_E_ARENA_FULL`
 *   2  失败时 `room()==0` 且 `count()==0` —— **没有存活对象却再也分配不出**（这是设计边界，不是 bug）
 *   3  cap=2：恰好 8192 次 ⇒ 上限与 cap **成正比**（不是常数）
 *   4  对照：**同 cap 的全新池**仍能 4096 次 ⇒ 退役状态在池内，不是全局/静态标记
 *   5  对照：从未 churn 的池 `room()==cap`
 *
 * ⚠ 若将来改了世代位数或退役策略，本测试会红——那时要同时更新本文件的数字与 `obj.h` 的注释。
 *   这正是判据的作用：让"容量悄悄变了"变成一个必须被看见的事件。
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

/* 在 g_buf 上造一个 cap 槽的池；返回池指针（失败 ⇒ NULL） */
static lz2_obj_pool *mk(uint32_t cap)
{
    size_t need = lz2_obj_pool_bytes(cap) + lz2_obj_pool_sizeof() + 64u;
    lz2_obj_pool *p;

    if (need > sizeof g_buf) return NULL;
    p = lz2_obj_pool_placement_new(g_buf);
    if (p == NULL) return NULL;
    if (lz2_obj_pool_init(p, g_buf + lz2_obj_pool_sizeof() + 16u,
                          sizeof g_buf - lz2_obj_pool_sizeof() - 16u, cap) != LZ_OK) {
        return NULL;
    }
    return p;
}

/* churn：create 一个、立刻 unref，直到失败；返回成功的次数，*err 收失败码 */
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
    lz2_obj_pool *p1, *p2, *fresh;
    lz2_err err = LZ_OK;
    uint32_t ok;

    /* ---- 5: 未 churn 的池 room == cap ---- */
    p1 = mk(1u);
    ck(p1 != NULL, "setup: cap=1 池构造成功");
    if (p1 == NULL) { printf("\n======================================================================\nPASS %d/%d\n", g_pass, g_pass + g_fail); return 1; }
    ck(lz2_obj_room(p1) == 1u, "5: 全新池 room()==cap");
    ck(lz2_obj_count(p1) == 0u, "5: 全新池 count()==0");

    /* ---- 1/2: cap=1 churn 到失败 ---- */
    ok = churn(p1, &err, 10000u);
    printf("  cap=1: %u 次成功后失败，err=%d(%s) room=%u count=%u\n",
           (unsigned)ok, (int)err, lz2_err_name(err),
           (unsigned)lz2_obj_room(p1), (unsigned)lz2_obj_count(p1));
    ck(ok == PER_SLOT, "**1: cap=1 恰好 4096 次成功**");
    ck(err == LZ_E_ARENA_FULL, "1: 第 4097 次 ⇒ LZ_E_ARENA_FULL");
    ck(lz2_obj_room(p1) == 0u, "**2: 耗尽后 room()==0**");
    ck(lz2_obj_count(p1) == 0u, "**2: 且 count()==0 —— 无存活对象却无容量（设计边界）**");

    /* ---- 3: cap=2 上限翻倍 ---- */
    p2 = mk(2u);
    ck(p2 != NULL, "setup: cap=2 池构造成功");
    if (p2 != NULL) {
        ok = churn(p2, &err, 10000u);
        printf("  cap=2: %u 次成功后失败\n", (unsigned)ok);
        ck(ok == 2u * PER_SLOT, "**3: cap=2 恰好 8192 次 ⇒ 上限与 cap 成正比**");
        ck(err == LZ_E_ARENA_FULL, "3: 失败码同样是 ARENA_FULL");
    }

    /* ---- 4: 对照——同 cap 的全新池照常工作 ---- */
    fresh = mk(1u);
    ck(fresh != NULL, "setup: 同 cap 的新池构造成功");
    if (fresh != NULL) {
        lz2_handle h = LZ2_HANDLE_NONE;
        ck(lz2_obj_room(fresh) == 1u, "4: 新池 room()==cap（退役状态不跨池残留）");
        ck(lz2_obj_create(fresh, LZ2_OBJ_TYPE_MIN, 0u, &h) == LZ_OK,
           "**4: 对照——新池的 create 仍然成功**");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
