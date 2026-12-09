/* test_obj_name_arena_epoch.c - 项类头必须绑定 (arena, epoch)：arena 重新 init 之后不得再回答
 *
 * *
 * `create` 出来的对象存一个 NAME 项之后，条目的 `arena_id` 仍是 0，而
 * `set_info_term` / `get_info_term` / `locate` 三处的世代守卫都写成
 *
 *     if (e->arena_id != 0u && (e->arena_id != (uintptr_t)a || e->epoch != lz2_arena_gen(a)))
 *
 * ⇒ 对 `arena_id == 0` 的条目**整条跳过**。于是 `lz2_arena_init` 重新初始化同一个 arena 之后，
 * 存着的那个句柄在新世代里指向**另一个项**，而 `get_info_term` 照样返回 `OK`。
 *
 * 实测 `create(NAME)` + `set(Sort(5))` + `arena_init` 重初始化（gen 1→2）
 * ⇒ `get` 返回 **OK**、`out = 1`（指向 re-init 之后另一个项）。`declare` 路径同场景正确返回 `BAD_REF`。
 *
 * 修法：**写入项的同时记录 `(arena_id, epoch)`** —— 从存项那一刻起，条目就有 arena 可比了。
 *
 * ## 判据
 *
 *   1  同一世代内：`set` 成功，`get` 返回**同一个**句柄
 *   2  同一世代内**再次** `set`（同 arena 同世代）仍成功 —— 守卫不得过度拒绝
 *   3  **arena 重新 init 之后：`get` 必须 `LZ_E_BAD_REF`**（这就是 H-1）
 *   4  对照：从未存过项的 `create` 对象 ⇒ `LZ_E_OBJ_NOT_FOUND`（不是 BAD_REF）
 *   5  对照：`set` 之后用**另一个 arena** 去 `get` ⇒ `LZ_E_BAD_REF`（句柄是 arena 相对的）
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   · `bad_guard_skips_unrecorded` —— H-1 修前的守卫：`arena_id == 0` 的条目整条跳过
 *     世代比较（旧实现也不在写入时记录 arena/世代）⇒ 对 re-init 之后的陈旧句柄答
 *     `LZ_OK`（判据 3 抓它）；
 *   · `bad_guard_arena_only` —— 只比 arena 指针、忘比 epoch ⇒ 同一 arena 的新世代仍被
 *     放行（判据 3 抓它；判据 5 的"换 arena"抓不到它）；
 *   · `bad_unset_returns_bad_ref` —— "从未存过项"也报 `BAD_REF` ⇒ 判据 4 要求的
 *     `OBJ_NOT_FOUND` 被抹掉。
 */
#include "obj.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(4000u)];
static _Alignas(16) unsigned char g_bbuf[LZ2_ARENA_MIN(4000u)];
static _Alignas(8) unsigned char g_pbuf[1 << 14];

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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：H-1 修前的守卫。条目 `arena_id == 0` 时整条跳过比较；而修前的写者也不在
 * 写入项时记录 (arena_id, epoch)。返回值就是 `get_info_term` 的判决。 */
static lz2_err bad_guard_skips_unrecorded(uintptr_t entry_arena, uint32_t entry_epoch,
                                          uintptr_t cur_arena, uint32_t cur_gen)
{
    if (entry_arena != 0u &&
        (entry_arena != cur_arena || entry_epoch != cur_gen)) {
        return LZ_E_BAD_REF;
    }
    return LZ_OK;
}

/* 错误 B：守卫只比 arena 指针、忘比 epoch ⇒ 同一个 arena 重新 init（gen 1→2）之后
 * 仍然放行那个陈旧句柄。 */
static lz2_err bad_guard_arena_only(uintptr_t entry_arena, uint32_t entry_epoch,
                                    uintptr_t cur_arena, uint32_t cur_gen)
{
    (void)entry_epoch;
    (void)cur_gen;
    return (entry_arena != 0u && entry_arena != cur_arena) ? LZ_E_BAD_REF : LZ_OK;
}

/* 错误 C：把"从未存过项"也报成 `BAD_REF` ⇒ 判据 4 要求的 NOT_FOUND / BAD_REF
 * 区分消失（调用者分不清"头没设置"与"句柄悬空"）。 */
static lz2_err bad_unset_returns_bad_ref(int has_value)
{
    return (has_value != 0) ? LZ_OK : LZ_E_BAD_REF;
}

int main(void)
{
    lz2_arena a, b;
    lz2_obj_pool *p;
    lz2_handle h = LZ2_HANDLE_NONE, hbare = LZ2_HANDLE_NONE;
    lz2_term s5 = 0, s7 = 0, got = 0;
    lz2_err e;
    uint32_t gen1, gen2;

    if (lz2_arena_init(&a, g_abuf, sizeof g_abuf, 4000u) != LZ_OK) return 2;
    if (lz2_arena_init(&b, g_bbuf, sizeof g_bbuf, 4000u) != LZ_OK) return 2;
    gen1 = lz2_arena_gen(&a);
    p = lz2_obj_pool_placement_new(g_pbuf);
    if (p == NULL || lz2_obj_pool_init(p, g_pbuf + lz2_obj_pool_sizeof() + 16u,
                                       sizeof g_pbuf - lz2_obj_pool_sizeof() - 16u, 16u) != LZ_OK) {
        return 2;
    }

    (void)lz2_sort(&a, 5u, &s5);
    (void)lz2_sort(&a, 7u, &s7);

    /* 一个纯 create 的对象（这正是 H-1 的路径） */
    ck(lz2_obj_create(p, LZ2_OBJ_TYPE_MIN, (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK,
       "setup: create(NAME)");
    ck(lz2_obj_set_info_term(&a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, s5) == LZ_OK,
       "setup: set NAME = Sort(5)");

    /* 1: 同世代读回同一个句柄 */
    got = 0;
    e = lz2_obj_get_info_term(&a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got);
    ck(e == LZ_OK && got == s5, "**1: 同一世代内 get 返回同一个句柄**");

    /* 2: 同世代再 set 一次仍然成功（守卫不得过度拒绝） */
    ck(lz2_obj_set_info_term(&a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, s7) == LZ_OK,
       "**2: 同 arena 同世代再次 set 仍成功**（未过度拒绝）");
    got = 0;
    e = lz2_obj_get_info_term(&a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got);
    ck(e == LZ_OK && got == s7, "2: 覆盖后读回新句柄");

    /* 5: 用另一个 arena 读 ⇒ BAD_REF（句柄是 arena 相对的） */
    got = 0;
    e = lz2_obj_get_info_term(&b, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got);
    ck(e == LZ_E_BAD_REF, "**5: 换一个 arena 去 get ⇒ BAD_REF**");

    /* 4: 从未存过项的 create 对象 ⇒ NOT_FOUND（不是 BAD_REF） */
    ck(lz2_obj_create(p, LZ2_OBJ_TYPE_MIN, (uint8_t)LZ2_OBJ_INFO_NAME, &hbare) == LZ_OK,
       "setup: create 一个没存项的");
    got = 0;
    e = lz2_obj_get_info_term(&a, p, hbare, (uint8_t)LZ2_OBJ_INFO_NAME, &got);
    ck(e == LZ_E_OBJ_NOT_FOUND, "**4: 没存过项 ⇒ OBJ_NOT_FOUND（不是 BAD_REF）**");

    /* 3: arena 重新 init 之后 ⇒ 必须 BAD_REF（H-1 本体） */
    if (lz2_arena_init(&a, g_abuf, sizeof g_abuf, 4000u) != LZ_OK) return 2;
    gen2 = lz2_arena_gen(&a);
    printf("  arena re-init: gen %u -> %u\n", (unsigned)gen1, (unsigned)gen2);
    ck(gen2 != gen1, "setup: re-init 确实推进了世代");
    {
        /* 造一些无关的项，让陈旧句柄在新世代里指向别的东西 */
        lz2_term x = 0;
        unsigned i;
        (void)lz2_sort(&a, 0u, &x);
        for (i = 0u; i < 40u; i += 1u) (void)lz2_sort(&a, (uint32_t)(i % 4u), &x);
    }
    got = 0;
    e = lz2_obj_get_info_term(&a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got);
    printf("  after re-init: err=%d(%s) out=%u\n", (int)e, lz2_err_name(e), (unsigned)got);
    ck(e == LZ_E_BAD_REF, "**3: arena 重新 init 之后 get ⇒ BAD_REF（H-1 已修）**");
    ck(got == 0, "3: 被拒时不给出任何项（宁报错不给错）");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：判据 3 / H-1 本体。条目是 `create(NAME)` 之后由旧写者写入的，
         * 旧写者不记录 arena/世代 ⇒ 守卫看到 `arena_id == 0` 就整条跳过。 */
        ck(bad_guard_skips_unrecorded(0u, 0u, (uintptr_t)&a, gen2) == LZ_OK,
           "**违规样例 A：跳过未记录条目的守卫在 re-init 之后仍答 LZ_OK**"
           "（判据 3 要求 BAD_REF）");
        ck(bad_guard_skips_unrecorded(0u, 0u, (uintptr_t)&a, gen2) != e,
           "违规样例 A：该错答案与实测的 BAD_REF **不同** ⇒ 判据 3 能抓出它");
        ck(bad_guard_skips_unrecorded((uintptr_t)&a, gen1, (uintptr_t)&a, gen2) == LZ_E_BAD_REF,
           "违规样例 A 非恒真：记录过 arena 的条目在同一 arena 的新世代仍被拒"
           "（判据 5 那一半是对的）");

        /* B：判据 3 —— 只比 arena、不比 epoch。 */
        ck(bad_guard_arena_only((uintptr_t)&a, gen1, (uintptr_t)&a, gen2) == LZ_OK,
           "**违规样例 B：只比 arena 指针的守卫在 gen 变化后仍答 LZ_OK**（判据 3 抓它）");
        ck(bad_guard_arena_only((uintptr_t)&a, gen1, (uintptr_t)&a, gen2) != e,
           "违规样例 B：与实测的 BAD_REF **不同** ⇒ 判据 3 能抓出它");
        ck(bad_guard_arena_only((uintptr_t)&a, gen1, (uintptr_t)&b, gen1) == LZ_E_BAD_REF,
           "违规样例 B 非恒真：arena 指针不同时仍答 BAD_REF ⇒ 判据 5 的换 arena 抓不到 B");

        /* C：判据 4 —— NOT_FOUND 与 BAD_REF 的区分。 */
        ck(bad_unset_returns_bad_ref(0) == LZ_E_BAD_REF,
           "**违规样例 C：从未存过项被答成 BAD_REF**（判据 4 要求 OBJ_NOT_FOUND）");
        ck(bad_unset_returns_bad_ref(0) != LZ_E_OBJ_NOT_FOUND,
           "违规样例 C：与判据 4 要求的 OBJ_NOT_FOUND **不同** ⇒ 判据 4 能抓出它");
        ck(bad_unset_returns_bad_ref(1) == LZ_OK,
           "违规样例 C 非恒真：存过项的读取依然答 LZ_OK");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
