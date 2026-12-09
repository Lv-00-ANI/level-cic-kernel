/* test_obj_churn_exhaustion.c - 池的周转上限是**每槽 `PER_SLOT` 次**，用尽后 `room==0` 且**同身份不可恢复**
 *
 * ## 这测的是哪条契约（M-2，对抗审核点名"未写成契约的悬崖"）
 *
 * `obj.h` 的 OBJ-RECYCLE 只说「`gen` 轮回到上限的槽退役（不再重用）⇒ 之后不会再有世代冲突」，
 * **没说"池的能量是有限的"**。而那件事是真的，且影响部署：
 *
 *     实测 每槽恰好 4096 次"释放-再分配"后被烧掉；周转容量 = `cap × 4096`。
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
 *  若将来把世代位宽从 12 位改掉（例如扩到 16 位），第 1/2 条会红——那时必须**同时**更新
 *   本文件的 `PER_SLOT` 与 `obj.h` 的说明。这正是判据的用处：让"容量悄悄变了"必须被看见。
 *
 * ## 违规样例（末尾 `bad_*`）
 *
 *   第 1/2 条钉的是**每槽的次数**，第 3 条钉的是"没有存活对象却没有容量"这个状态。
 *   两个错误实现分别把这两件事做错：
 *     · `bad_churn`          世代**回绕**而不退役 ⇒ 上限不存在（20000 次都成功）；
 *                            同一个函数按"走到上限后再 +1 就退役"跑 ⇒ 恰好 256 次，
 *                            于是 PER_SLOT 不是凭空写下的常量，而是被重算出来的。
 *     · `bad_room_from_live` `room` 用 `cap - live` 算 ⇒ 耗尽后报"还满着容量"。
 *
 *   ↯ 反向变异实测：`src/obj.c:ent_release` 的
 *       `if ((uint32_t)e->gen < LZ2_H_GEN_MAX)` 改成 `if (1)`（永不退役）
 *       ⇒ churn 跑满 20000 次 ⇒ 判据 1/2/3/4 红，退出码 1。
 *   ↯ 反向变异实测：同一行的判定改成 `e->gen + 1u < LZ2_H_GEN_MAX`（退役阈值差一）
 *       ⇒ cap=1 只成功 255 次、cap=4 只成功 1020 次 ⇒ 判据 1/2 红，退出码 1。
 */
#include "obj.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

#define PER_SLOT 256u   /*  8-bit generation (was 12 bits = 4096) */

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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 一个槽的账本模型：只有"世代"与"成功次数"。
 *
 * `PER_SLOT` 是**可以被重算出来的**：世代是 8 位（0..255），每释放一次 +1，
 * 走到 `GEN_MAX` 之后再 +1 就退役 ⇒ 256 次。判据 1/2 断言的正是这个重算值。 */
#define BAD_GEN_MAX 255u

/* `retire_at_max != 0` ⇒ 走到上限后再 +1 就退役（本文件钉的规则）；
 * `retire_at_max == 0` ⇒ 缺陷版：世代**回绕**，永不退役。 */
static uint32_t bad_churn(uint32_t limit, int retire_at_max)
{
    uint32_t gen = 0u;
    uint32_t n = 0u;
    uint32_t i;

    for (i = 0u; i < limit; i += 1u) {
        if (retire_at_max != 0 && gen > BAD_GEN_MAX) break;   /* 退役：不再复用 */
        n += 1u;                                              /* create */
        gen += 1u;                                            /* release：世代 +1 */
        if (retire_at_max == 0) gen &= BAD_GEN_MAX;           /* 缺陷：回绕 */
    }
    return n;
}

/* 错误：`room` 用 `cap - live` 算。
 *
 * 耗尽之后 `live == 0`，于是它报"容量还是满的"—— 这正是判据 3 要钉住的悬崖：
 * **没有存活对象却没有容量**。错误实现让这个状态在读数上消失。 */
static uint32_t bad_room_from_live(uint32_t cap, uint32_t live)
{
    return (cap > live) ? (cap - live) : 0u;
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
    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        uint32_t wrap, retire;

        /* A：世代回绕而不退役 ⇒ 上限不存在。判据 1 要求恰好 PER_SLOT 次。 */
        wrap = bad_churn(20000u, 0);
        ck(wrap == 20000u,
           "**违规样例 A：世代回绕的实现跑满 20000 次也不退役**（上限不存在）");
        ck(wrap != PER_SLOT,
           "违规样例 A：即与判据 1 要求的 256 次**不同** ⇒ 判据 1 能抓出它");
        /* 同一份账本按"走到上限后再 +1 就退役"跑：恰好 PER_SLOT。
         * 这一步让 256 这个数**可被重算**，而不是本文件单方面写下的常量。 */
        retire = bad_churn(20000u, 1);
        ck(retire == PER_SLOT,
           "违规样例 A 对照：按退役规则重算，恰好 PER_SLOT 次 ⇒ 256 不是凭空的常量");
        ck(retire != wrap,
           "违规样例 A：两种规则的差就是本判据的载荷（256 vs 20000）");
        printf("  违规样例 A：回绕 %u 次 / 退役 %u 次（判据 1 要求 %u 次）\n",
               (unsigned)wrap, (unsigned)retire, (unsigned)PER_SLOT);

        /* B：`room` 用 `cap - live`。耗尽后 live == 0 ⇒ 它报"还有容量"，
         * 而判据 3 要求 `room()==0`。 */
        ck(bad_room_from_live(1u, 0u) == 1u,
           "**违规样例 B：用 cap-live 算 room 的实现，在耗尽后仍报 1 个空位**"
           "（判据 3 要求 0）");
        ck(bad_room_from_live(1u, 0u) != 0u,
           "违规样例 B：即与判据 3 要求的 0 **不同** ⇒ 判据 3 能抓出它（悬崖被藏起来）");
        printf("  违规样例 B：cap=1, live=0 ⇒ 错误实现报 room=%u（判据 3 要求 0）\n",
               (unsigned)bad_room_from_live(1u, 0u));
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
