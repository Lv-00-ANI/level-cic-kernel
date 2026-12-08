/* test_obj_is_record.c - the two predicates that had NO caller and NO criterion
 *
 * ## 为什么有这个文件（R689，对象层 API 覆盖矩阵）
 *
 * 把 `obj.h` 的 **64** 个公开 `lz2_obj_*` 函数逐个对 `tests/` 做覆盖扫描，结果是 **62 covered / 2 uncovered**：
 *
 *     lz2_obj_is_record
 *     lz2_obj_is_registry_record
 *
 * 两者既**没有任何测试**，也**在 `src/` 里没有任何调用者** —— 也就是说它们是**零判据的公开面**。
 * 公开函数没有判据，等于把"它到底怎么判"交给下一个人去猜；而这两个的名字本身就是一次踩坑记录
 * （R236：`is_record` 会被读成"CIC 的 record 类型"，实际问的是**登记记录** = `cid != 0`，BIND 也算）。
 *
 * ⇒ 本文件把它们的语义钉住，并额外钉住**别名与本体必须永远一致**（R236 的契约："纯加性，契约不变"）。
 *
 * ## 判据
 *
 *   1  声明（DECL，`cid != 0`）⇒ `is_registry_record == 1` 且 `is_record == 1`
 *   2  用户对象（`create`，`cid == 0`）⇒ 两者都 **0**
 *   3  已死句柄（unref 到 0）⇒ 两者都 **0**
 *   4  `LZ2_HANDLE_NONE` 与**越界句柄** ⇒ 两者都 **0**（谓词对垃圾输入必须给安全默认，不崩）
 *   5  **别名一致**：在上面每一个形状上 `is_registry_record(h) == is_record(h)`
 *   6  谓词不改状态：调用前后 `count / used / invariant` 不变
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define RCAP 16u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 16];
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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;

    (void)lz2_sort(&g_a, l, &t);
    return t;
}

int main(void)
{
    lz2_obj_pool *p;
    size_t need = lz2_obj_pool_bytes(RCAP);
    lz2_term ty;
    lz2_handle h_decl = LZ2_HANDLE_NONE;
    lz2_handle h_obj = LZ2_HANDLE_NONE;
    lz2_handle h_dead = LZ2_HANDLE_NONE;
    uint32_t used_before, count_before;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;
    ty = srt(1u);

    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, need, RCAP) == LZ_OK, "setup: pool");
    if (p == NULL) return 1;

    /* 1: a DECL has a cid => it is a "registry record" */
    ck(lz2_obj_declare(&g_a, p, 7u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h_decl) == LZ_OK,
       "setup: declare cid=7");
    ck(lz2_obj_is_registry_record(p, h_decl) == 1,
       "1: a declaration IS a registry record (cid != 0)");
    ck(lz2_obj_is_record(p, h_decl) == 1, "1: and the legacy name agrees");

    /* 2: a created user object has cid == 0 => NOT a registry record */
    ck(lz2_obj_create(p, 24u, 0u, &h_obj) == LZ_OK,
       "setup: create a user object (type_id 24 >= LZ2_OBJ_TYPE_MIN)");
    ck(lz2_obj_is_registry_record(p, h_obj) == 0,
       "2: a user object is NOT a registry record (cid == 0)");
    ck(lz2_obj_is_record(p, h_obj) == 0, "2: and the legacy name agrees");

    /* 3: a dead handle answers 0 from both */
    ck(lz2_obj_create(p, 25u, 0u, &h_dead) == LZ_OK,
       "setup: create a second user object");
    ck(lz2_obj_unref(p, h_dead) == LZ_OK, "setup: unref it to death");
    ck(lz2_obj_is_registry_record(p, h_dead) == 0, "3: a dead handle => 0");
    ck(lz2_obj_is_record(p, h_dead) == 0, "3: legacy name agrees");

    /* 4: junk handles must answer 0, not crash */
    ck(lz2_obj_is_registry_record(p, LZ2_HANDLE_NONE) == 0, "4: HANDLE_NONE => 0");
    ck(lz2_obj_is_record(p, LZ2_HANDLE_NONE) == 0, "4: legacy name agrees");
    ck(lz2_obj_is_registry_record(p, (lz2_handle)0x00FFFFFFu) == 0, "4: out-of-range handle => 0");
    ck(lz2_obj_is_record(p, (lz2_handle)0x00FFFFFFu) == 0, "4: legacy name agrees on the oob handle");

    /* 5: the alias is the SAME predicate on every shape (R236's contract) */
    {
        lz2_handle shapes[4];
        int same = 1;
        uint32_t i;

        shapes[0] = h_decl;
        shapes[1] = h_obj;
        shapes[2] = h_dead;
        shapes[3] = (lz2_handle)0x00FFFFFFu;
        for (i = 0u; i < 4u; i += 1u) {
            same = same && (lz2_obj_is_registry_record(p, shapes[i]) == lz2_obj_is_record(p, shapes[i]));
        }
        ck(same, "5: **is_registry_record == is_record on every shape** (the alias contract)");
    }

    /* 6: predicates do not mutate */
    used_before = lz2_obj_used(p);
    count_before = lz2_obj_count(p);
    (void)lz2_obj_is_registry_record(p, h_decl);
    (void)lz2_obj_is_record(p, h_obj);
    (void)lz2_obj_is_registry_record(p, h_dead);
    ck(lz2_obj_used(p) == used_before && lz2_obj_count(p) == count_before,
       "6: the predicates do not change used/count");
    ck(lz2_obj_invariant(p) == LZ_OK, "6: invariant still holds after the queries");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}