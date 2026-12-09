/* test_obj_isolation.c - META / BIND / DECL isolation
 *
 * ## 这份文件的来历（必须写明）
 *
 * 它在 R272 被**误覆盖**（未跟踪文件、git 无副本）。原内容从它的编译产物
 * 探针 里恢复的**断言消息**重建
 * （见 探针）。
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
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节的 `bad_*`）
 *
 *   六个错误实现，全部是"读错字段 / 少验一次形状"这一类**串台**缺陷：
 *     · `bad_decl_type`        只按 cid 找条目、不验 DECL ⇒ 判据 3 的绑定读成 OK；
 *     · `bad_resolve_const`    不验 BIND ⇒ 判据 4 的声明被解出声明的体；
 *     · `bad_bind_instance_ok` 把 DECL 当成可绑定类型 ⇒ 判据 5 的 BAD_REF 变 OK；
 *     · `bad_is_type_by_layer` 用 `type_id >= OBJ_TYPE_MIN` 判类型 ⇒ 判据 1、2 串台；
 *     · `bad_name_allowed`     名字只许写在普通对象上 ⇒ 判据 6 的声明不许起名；
 *     · `bad_no_arena_rc`      缺 arena 时跳过校验 ⇒ D2/R187 的 INTERNAL 变 OK。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：`decl_type` 只按 cid 找到条目、不验"它是 DECL"⇒ 绑定被当成声明读出来
 * （答 OK、type = 0）。判据 3 的 OBJ_NOT_FOUND 变成承诺。 */
static lz2_err bad_decl_type(int found, uint32_t ty, lz2_term *out)
{
    if (!found) return LZ_E_OBJ_NOT_FOUND;
    *out = (lz2_term)ty;
    return LZ_OK;                       /* 缺陷：没有看条目形状 */
}

/* 错误 B：`resolve_const` 只按 cid 找到条目就返回它的 payload，不验"它是 BIND"
 * ⇒ 声明被当成绑定解出来（返回声明的**体**）。判据 4 的 OBJ_NOT_FOUND 变成承诺，
 * 而判定层会把一个体当成常量映射。 */
static lz2_err bad_resolve_const(int found, uint32_t payload, lz2_term *out)
{
    if (!found) return LZ_E_OBJ_NOT_FOUND;
    *out = (lz2_term)payload;
    return LZ_OK;                       /* 缺陷：没有看条目形状 */
}

/* 错误 C：`bind_instance` 只问"目标 type_id >= OBJ_TYPE_MIN"（把 DECL/BIND 也当成
 * 可绑定的类型）⇒ 声明被绑成实例的类型。判据 5 的 BAD_REF 变成 OK。 */
static int bad_bind_instance_ok(uint32_t target_type_id, int inst_is_plain)
{
    (void)inst_is_plain;                /* 缺陷：实例形状也没验 */
    return (target_type_id >= (uint32_t)LZ2_OBJ_TYPE_MIN) ? 1 : 0;
}

/* 错误 D：`is_type` 用"type_id >= OBJ_TYPE_MIN"判定——把保留形状（DECL 18 / BIND 17）
 * 都当成类型。R183 之前它们共用 type_id 16，这正是要防的串台。 */
static int bad_is_type_by_layer(uint32_t type_id)
{
    return (type_id >= (uint32_t)LZ2_OBJ_TYPE_MIN) ? 1 : 0;
}

/* 错误 E：名字只许写在普通对象上——声明一律拒（mask 被硬编码为 0 的旧形态）。
 * 判据 6 钉的是"声明也可以带 NAME，locate 看得见"。 */
static int bad_name_allowed(int is_plain_object)
{
    return (is_plain_object != 0) ? 1 : 0;   /* 缺陷：声明永远不许起名 */
}

/* 错误 G：arena 缺失时"跳过校验"（乐观）⇒ D2/R187 的 INTERNAL 变成承诺：一个无法
 * 验项的声明/绑定被照写进池，此后每次读取都在用一个没验过的句柄。 */
static lz2_err bad_no_arena_rc(void)
{
    return LZ_OK;                       /* 缺陷：不能验 ⇒ 照写 */
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0, bod = 0, ind = 0;
    lz2_handle h = LZ2_HANDLE_NONE, bind = LZ2_HANDLE_NONE;
    lz2_handle inst = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE;
    lz2_term out_term = 0;

    printf("META / BIND / DECL isolation\n");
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

    /* ----  bind_const verifies its input too ---- */
    {
        lz2_handle bh = LZ2_HANDLE_NONE;

        ck(lz2_obj_bind_const(&g_a, p, 400u, (lz2_term)99999, &bh) == LZ_E_BAD_REF,
           "R187: **bind_const with a NON-EXISTENT ind => BAD_REF**");
        ck(lz2_obj_bind_const(NULL, p, 401u, ind, &bh) == LZ_E_INTERNAL,
           "R187: no arena => INTERNAL (cannot verify => do not bind)");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**（于是本判据能被证伪）    */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");

    /* A 对应判据 3：cid 200 是绑定（BIND），不是声明。 */
    out_term = 12345;
    ck(bad_decl_type(1, 0u, &out_term) == LZ_OK && out_term == LZ2_TERM_NONE,
       "**违规样例 A（decl_type 不验 DECL）：绑定被当成声明读出来——答 OK、type = 0**——"
       "判据 3 要求 OBJ_NOT_FOUND（\"没这条声明\"与\"声明类型是 0\"是两件事）");
    out_term = 0;
    ck(bad_decl_type(1, 0u, &out_term) != LZ_E_OBJ_NOT_FOUND &&
       lz2_obj_decl_type(p, 200u, &out_term) == LZ_E_OBJ_NOT_FOUND &&
       bad_decl_type(0, 0u, &out_term) == LZ_E_OBJ_NOT_FOUND,
       "违规样例 A：与实测**不同** —— 实测绑定上的 decl_type 是 OBJ_NOT_FOUND"
       "（非恒真的是 cid 不存在时它答 NOT_FOUND）⇒ 判据 3 会红");

    /* B 对应判据 4：cid 100 是声明，它的 payload 是声明的**体**。 */
    out_term = 12345;
    ck(bad_resolve_const(1, (uint32_t)bod, &out_term) == LZ_OK && out_term == bod,
       "**违规样例 B（resolve_const 不验 BIND）：声明被解成\"ind = 声明的体\"并答 OK**——"
       "判据 4 要求 OBJ_NOT_FOUND（否则判定层会把一个体当成常量映射）");
    out_term = 12345;
    ck(bad_resolve_const(1, (uint32_t)bod, &out_term) != LZ_E_OBJ_NOT_FOUND &&
       lz2_obj_resolve_const(p, 100u, &out_term) == LZ_E_OBJ_NOT_FOUND &&
       out_term == LZ2_TERM_NONE &&
       bad_resolve_const(0, 0u, &out_term) == LZ_E_OBJ_NOT_FOUND,
       "违规样例 B：与实测**不同** —— 实测声明上的 resolve_const 是 OBJ_NOT_FOUND 且"
       " *out 被复位（非恒真的是 cid 不存在时它答 NOT_FOUND）⇒ 判据 4 会红");

    /* C 对应判据 5：h 是声明，不能当实例的类型。 */
    ck(bad_bind_instance_ok((uint32_t)LZ2_OBJ_TYPE_DECL, 1) == 1,
       "**违规样例 C（把 DECL 当可绑定类型）：bind_instance(实例, 声明) 被放行**——"
       "判据 5 要求 BAD_REF，否则\"被登记\"与\"是某类型的实例\"叠在同一个槽上");
    {
        lz2_term it = 0;

        ck(bad_bind_instance_ok((uint32_t)LZ2_OBJ_TYPE_DECL, 1) == 1 &&
           lz2_obj_bind_instance(p, inst, h) == LZ_E_BAD_REF &&
           lz2_obj_instance_type(p, inst, &it) == LZ_E_OBJ_NOT_FOUND &&
           bad_bind_instance_ok((uint32_t)LZ2_OBJ_TYPE_META, 1) == 1,
           "违规样例 C：与实测**不同** —— 实测 BAD_REF，且实例没有拿到任何类型"
           "（非恒真的是真正的类型对象要放行）⇒ 判据 5 会红");
    }

    /* D 对应判据 1、2：DECL / BIND 都不是类型。 */
    ck(bad_is_type_by_layer((uint32_t)LZ2_OBJ_TYPE_DECL) == 1 &&
       lz2_obj_is_type(p, h) == 0,
       "**违规样例 D（按层号判类型）：声明的 type_id 18 >= 16 被答成\"是类型\"**——"
       "判据 1 要求 0（保留形状不是类型）");
    ck(bad_is_type_by_layer((uint32_t)LZ2_OBJ_TYPE_BIND) == 1 &&
       lz2_obj_is_type(p, bind) == 0 &&
       bad_is_type_by_layer((uint32_t)LZ2_OBJ_TYPE_META) == 1,
       "违规样例 D：与实测**不同** —— 实测绑定也不是类型"
       "（非恒真的是真正的类型对象 META 答 1）⇒ 判据 2 会红");

    /* E 对应判据 6：h 是声明，且可以带 NAME。 */
    ck(bad_name_allowed(0) == 0,
       "**违规样例 E（名字只许写在普通对象上）：声明被拒绝起名**——"
       "判据 6 要求 set_name 返回 LZ_OK（mask 不再硬编码为 0）");
    found = LZ2_HANDLE_NONE;
    ck(bad_name_allowed(0) == 0 &&
       lz2_obj_set_name(&g_a, p, h, ty) == LZ_OK &&
       lz2_obj_locate(&g_a, p, ty, LZ2_HANDLE_NONE, &found) == LZ_OK && found == h &&
       bad_name_allowed(1) == 1,
       "违规样例 E：与实测**不同** —— 实测声明可以带 NAME，且 locate 看得见它"
       "（非恒真的是普通对象可以起名）⇒ 判据 6 会红");

    /* G 对应 D2 / R187：没有 arena 就无法验项，"不能验 ⇒ 不写"。 */
    ck(bad_no_arena_rc() == LZ_OK,
       "**违规样例 G（缺 arena 时跳过校验）：不能验也照写——答 OK**——"
       "D2/R187 要求 INTERNAL（一个没验过的项句柄不该被写进池）");
    found = LZ2_HANDLE_NONE;
    ck(bad_no_arena_rc() != LZ_E_INTERNAL &&
       lz2_obj_bind_const(NULL, p, 402u, ind, &found) == LZ_E_INTERNAL &&
       lz2_obj_declare(NULL, p, 303u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &found) ==
       LZ_E_INTERNAL,
       "违规样例 G：与实测**不同** —— 实测 bind_const / declare 在没有 arena 时都是"
       " INTERNAL ⇒ D2/R187 会红");

    printf("\n=================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}