/* test_obj_name_arena_epoch.c - 项类头必须绑定 (arena, epoch)：arena 重新 init 之后不得再回答
 *
 * ## 缺陷（对抗审核 H-1，高严重度，R730 修）
 *
 * `create` 出来的对象存一个 NAME 项之后，条目的 `arena_id` 仍是 0，而
 * `set_info_term` / `get_info_term` / `locate` 三处的世代守卫都写成
 *
 *     if (e->arena_id != 0u && (e->arena_id != (uintptr_t)a || e->epoch != lz2_arena_gen(a)))
 *
 * ⇒ 对 `arena_id == 0` 的条目**整条跳过**。于是 `lz2_arena_init` 重新初始化同一个 arena 之后，
 * 存着的那个句柄在新世代里指向**另一个项**，而 `get_info_term` 照样返回 `OK`。
 *
 * `[实测，修前]` `create(NAME)` + `set(Sort(5))` + `arena_init` 重初始化（gen 1→2）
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

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
