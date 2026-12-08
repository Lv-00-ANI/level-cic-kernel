/* test_obj_isolation.c - META / BIND / DECL isolation
 *
 * ## 这份文件的来历（必须写明）
 *
 * 它在 R272 被**误覆盖**（未跟踪文件、git 无副本）。原内容从它的编译产物
 * `work/audit-r189obj/test_obj_isolation.exe` 里恢复的**断言消息**重建
 * （见 `work/recovered-test-obj-isolation-messages.txt`）。
 * 覆盖我的那份新测试已改名为 `test_obj_no_semantic_heads.c`（主题不同）。
 *
 * ## 主题
 *
 * 三种对象（META 类型对象 / BIND 常量绑定 / DECL 声明）必须**互不串台**：
 * 在 R183 之前它们共用 `type_id == 16` 的形态，于是"一个绑定会被 `decl_type` 当成声明"、
 * "一个声明会被 `resolve_const` 当成绑定"。
 *
 * ## 判据（逐条重建自原有断言消息）
 *
 *   1  声明：不是类型、不是实例、`type_id == DECL(18)`
 *   2  绑定：不是类型、`type_id == BIND(17)`
 *   3  绑定上的 `decl_type` ⇒ OBJ_NOT_FOUND；它自己的 `resolve_const` 仍然工作
 *   4  声明上的 `resolve_const` ⇒ OBJ_NOT_FOUND，且 `*out` 被复位
 *   5  `bind_instance(I, 一个声明)` ⇒ BAD_REF，且它没有变成实例
 *   6  声明**可以**带 NAME 值（mask 不再被硬编码为 0），`locate` 能看到它
 *   7  未知 const_id ⇒ OBJ_NOT_FOUND；const_id == 0 ⇒ BAD_REF
 *   8  三类同时存在时 `invariant` 成立
 *   D2 声明用不存在的类型/体 ⇒ BAD_REF；无 arena ⇒ INTERNAL
 *   R187 bind_const 用不存在的 ind ⇒ BAD_REF；无 arena ⇒ INTERNAL
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define MCAP 16u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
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
    lz2_term ty = 0, bod = 0, ind = 0;
    lz2_handle h = LZ2_HANDLE_NONE, bind = LZ2_HANDLE_NONE;
    lz2_handle inst = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE;
    lz2_term out_term = 0;

    printf("LevelZero kernel v2 - META / BIND / DECL isolation\n");
    printf("=================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &ty);
    (void)lz2_sort(&g_a, 2u, &bod);
    (void)lz2_sort(&g_a, 1u, &ind);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, MCAP) == LZ_OK,
       "setup: pool");

    /* ---- 1: a declaration is not a type and not an instance ---- */
    ck(lz2_obj_declare(&g_a, p, 100u, ty, bod, 0, 3u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK,
       "1: declare with a NAME header (mask is no longer hardcoded to 0)");
    ck(!lz2_obj_is_type(p, h), "1: **a declaration is NOT a type**");
    ck(!lz2_obj_is_instance(p, h), "1: and not an instance");
    ck(lz2_obj_type(p, h) == (uint32_t)LZ2_OBJ_TYPE_DECL, "1: its type_id is DECL (18)");

    /* ---- 2: a binding is not a type either ---- */
    ck(lz2_obj_bind_const(&g_a, p, 200u, ind, &bind) == LZ_OK, "2: bind_const(200)");
    ck(!lz2_obj_is_type(p, bind), "2: **a binding is NOT a type**");
    ck(lz2_obj_type(p, bind) == (uint32_t)LZ2_OBJ_TYPE_BIND, "2: its type_id is BIND (17)");

    /* ---- 3: the two read surfaces do not cross ---- */
    ck(lz2_obj_decl_type(p, 200u, &out_term) == LZ_E_OBJ_NOT_FOUND,
       "3: **decl_type on a BINDING => OBJ_NOT_FOUND**");
    out_term = LZ2_TERM_NONE;
    ck(lz2_obj_resolve_const(p, 200u, &out_term) == LZ_OK && out_term == ind,
       "3: resolve_const on the binding still works");

    /* ---- 4: and the other direction ---- */
    {
        lz2_term t2 = 12345;

        ck(lz2_obj_resolve_const(p, 100u, &t2) == LZ_E_OBJ_NOT_FOUND,
           "4: **resolve_const on a DECLARATION => OBJ_NOT_FOUND**");
        ck(t2 == LZ2_TERM_NONE, "4: and *out was reset");
    }

    /* ---- 5: an instance must not be bound to a declaration as its type ---- */
    ck(lz2_obj_create(p, 30u, 0u, &inst) == LZ_OK, "5: create an ordinary object");
    ck(lz2_obj_bind_instance(p, inst, h) == LZ_E_BAD_REF,
       "5: **bind_instance(I, a DECLARATION) => BAD_REF**");
    /* `is_instance` is defined as "not a type, not a registry record", so a plain object
     * IS an instance by that definition. The real content of the original assertion is
     * that **no type got bound to it**. */
    {
        lz2_term it = 0;

        ck(lz2_obj_instance_type(p, inst, &it) == LZ_E_OBJ_NOT_FOUND,
           "5: and no type got bound to it (instance_type => OBJ_NOT_FOUND)");
    }

    /* ---- 6: a declaration CAN carry a name, and locate sees it ---- */
    ck(lz2_obj_set_name(&g_a, p, h, ty) == LZ_OK, "6: a declaration CAN carry a NAME value");
    ck(lz2_obj_locate(&g_a, p, ty, LZ2_HANDLE_NONE, &found) == LZ_OK && found == h,
       "6: **locate sees the declaration**");

    /* ---- 7: the cid rules ---- */
    ck(lz2_obj_find(p, 9999u, &found) == LZ_E_OBJ_NOT_FOUND, "7: unknown const_id => OBJ_NOT_FOUND");
    ck(lz2_obj_bind_const(&g_a, p, 0u, ind, &bind) == LZ_E_BAD_REF, "7: const_id == 0 => BAD_REF");

    /* ---- 8: all three shapes coexist ---- */
    {
        lz2_handle th = LZ2_HANDLE_NONE;

        ck(lz2_obj_create_type(p, 0u, &th) == LZ_OK, "8: a type object");
        ck(lz2_obj_invariant(p) == LZ_OK, "8: invariant holds with all three kinds present");
    }

    /* ---- D2: declare verifies its inputs ---- */
    {
        lz2_handle dh = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 300u, (lz2_term)99999, LZ2_TERM_NONE, 0, 0u, 0u, &dh) ==
           LZ_E_BAD_REF, "D2: **declare with a NON-EXISTENT type => BAD_REF**");
        ck(lz2_obj_declare(&g_a, p, 301u, ty, (lz2_term)99999, 0, 0u, 0u, &dh) ==
           LZ_E_BAD_REF, "D2: declare with a NON-EXISTENT body => BAD_REF");
        ck(lz2_obj_declare(NULL, p, 302u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &dh) ==
           LZ_E_INTERNAL, "D2: no arena => INTERNAL (cannot verify => do not declare)");
    }

    /* ---- R187: bind_const verifies its input too ---- */
    {
        lz2_handle bh = LZ2_HANDLE_NONE;

        ck(lz2_obj_bind_const(&g_a, p, 400u, (lz2_term)99999, &bh) == LZ_E_BAD_REF,
           "R187: **bind_const with a NON-EXISTENT ind => BAD_REF**");
        ck(lz2_obj_bind_const(NULL, p, 401u, ind, &bh) == LZ_E_INTERNAL,
           "R187: no arena => INTERNAL (cannot verify => do not bind)");
    }

    printf("\n=================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}