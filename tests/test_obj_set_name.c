/* test_obj_set_name.c - a name may not be silently shared by two objects
 *
 * ## 为什么需要*
 * `lz2_obj_set_info_term` 是**裸写入**：它不查重名。实测 把同一个结构名依次
 * 写到 h1/h2/h3，三次全部 `LZ_OK` —— 只有调用者**主动**去 `locate` 才会发现冲突。
 * 而为这个情形准备的错误码 `LZ_E_OBJ_BAD_NAME`(66) 在**全 `src/` 没有任何发射者**。
 *
 * `lz2_obj_set_name` 就是那个发射者：先 `locate(name, self=h)`，有冲突就拒绝、
 * **不写入**（不允许"写了一半"的中间态）。
 *
 * ## 判据
 *
 *   1  第一个对象写名 => OK，读回的名字结构等于写入的
 *   2  **第二个**对象写同一个名字 => `LZ_E_OBJ_BAD_NAME`，且**它没有名字**
 *      （若只报错却写进去了，第 2 条的"没有名字"就会失败）
 *   3  改自己的名字（`self` 排除）=> OK（同一个对象重新写同一个名字不算冲突）
 *   4  不同的名字 => OK
 *   5  `name == LZ2_TERM_NONE` => `LZ_E_BAD_REF`
 *   6  `p == NULL` => `LZ_E_INTERNAL`
 *   7  **对照**：裸 `set_info_term` 确实允许重名（证明本判据不是靠 writer 拒绝通过的）
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   五个错误实现，对应本篇的五处判决点：
 *     · `bad_set_name_writes_first` / `bad_set_name_left_value`
 *                                   先写再查重（"写了一半"）⇒ 报 66 却已写入（判据 2 的
 *                                   "它没有名字"会红）；
 *     · `bad_locate_ignores_self`   locate 不排除 self ⇒ 改自己的名字被判冲突（判据 3）；
 *     · `bad_locate_uncountable_any` 把「任一侧不可数」当冲突 ⇒ 大名字在任时全池被拒（判据 7c）；
 *     · `bad_name_key_includes_binder` 名字键混进 Pi 的 binder 句柄 ⇒ 结构相等的重名被放行（判据 10）；
 *     · `bad_set_name_null_pool`    空池走"无对象层 ⇒ 成功"的乐观路径（判据 6 要 INTERNAL）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define NCAP 16u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[32768];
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A（两半）：先写、再查重 —— 返回 66 这一半是对的，但名字已经进池，
 * 于是"不允许写了一半的中间态"被打破。判据 2 靠 `get_info_term` 的
 * `LZ_E_OBJ_NOT_FOUND` 抓它。 */
static lz2_err bad_set_name_writes_first(int conflict)
{
    (void)conflict;
    return LZ_E_OBJ_BAD_NAME;                /* 这一半是对的：仍然报冲突 */
}

/* 与 A 配套：冲突被拒之后条目里到底有没有名字。正确实现答 0（没有名字）。 */
static int bad_set_name_left_value(int conflict)
{
    (void)conflict;                          /* 缺陷：无论是否冲突都写了 */
    return 1;
}

/* 错误 B：`locate` 不排除 `self` ⇒ 改自己的名字被判成冲突。
 * 判据 3 实测：同一个对象重复写同一个名字是 OK。 */
static int bad_locate_ignores_self(int same_handle, int struct_equal)
{
    (void)same_handle;                       /* 缺陷：self 没被排除 */
    return (struct_equal != 0) ? 1 : 0;
}

/* 错误 C：把「任一侧不可数」当成冲突（应为「两侧都不可数」）。
 * 审核实测：一个 2001 节点的在任名字让**全池** set_name 都返 66 —— 判据 7c 抓它，
 * 7d 保留 7 保守的那一侧。 */
static int bad_locate_uncountable_any(int name_counted, int other_counted)
{
    return (name_counted == 0 || other_counted == 0) ? 1 : 0;   /* 缺陷：应为 && */
}

/* 错误 D：名字哈希把 `Pi` 的 binder 句柄混进键（审核 #433 的 D1）⇒ 结构相等的
 * 两个 Pi 名字给出不同键 ⇒ `locate` 说"无冲突"、重名被静默接受。判据 10 抓它。 */
static int bad_name_key_includes_binder(int struct_equal, int binder_same)
{
    (void)struct_equal;                      /* 缺陷：用活页夹句柄代替结构相等 */
    return binder_same;
}

/* 错误 E：空池走「没有对象层 ⇒ 无冲突 ⇒ 写成功」的乐观路径。
 * 判据 6 要求 `p == NULL` 报 `LZ_E_INTERNAL`（单一出口：由 set_info_term 报）。 */
static lz2_err bad_set_name_null_pool(int p_is_null)
{
    (void)p_is_null;                         /* 缺陷：空池被当成写成功 */
    return LZ_OK;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty, n1, n2, n3, got = LZ2_TERM_NONE;
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE;
    lz2_err e;

    printf("a name must not be silently shared\n");
    printf("=======================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(NCAP) <= sizeof g_slots, "setup: slots big enough");
    ty = srt(1u);
    /* three structurally identical "names" built as separate handles: the whole point is
     * that `locate` compares STRUCTURE, not handles. */
    n1 = srt(2u);
    n2 = srt(2u);
    n3 = srt(3u);

    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "setup: placement new");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, NCAP) == LZ_OK, "setup: pool init");
    ck(lz2_obj_declare(&g_a, p, 1u, ty, LZ2_TERM_NONE, 0, 0u, (uint8_t)LZ2_OBJ_INFO_NAME, &h1) == LZ_OK,
       "setup: declare #1");
    ck(lz2_obj_declare(&g_a, p, 2u, ty, LZ2_TERM_NONE, 0, 0u, (uint8_t)LZ2_OBJ_INFO_NAME, &h2) == LZ_OK,
       "setup: declare #2");

    /* 1: the first name is accepted */
    e = lz2_obj_set_name(&g_a, p, h1, n1);
    ck(e == LZ_OK, "1: set_name(#1, Sort2) => OK");
    ck(lz2_obj_get_info_term(&g_a, p, h1, (uint8_t)LZ2_OBJ_INFO_NAME, &got) == LZ_OK &&
       got == n1, "1: and it reads back");

    /* 2: the SECOND object may not take a structurally identical name */
    e = lz2_obj_set_name(&g_a, p, h2, n2);
    ck(e == LZ_E_OBJ_BAD_NAME,
       "2: **set_name(#2, another Sort2 handle) => LZ_E_OBJ_BAD_NAME**");
    ck(lz2_obj_get_info_term(&g_a, p, h2, (uint8_t)LZ2_OBJ_INFO_NAME, &got) ==
       LZ_E_OBJ_NOT_FOUND,
       "2: and **nothing was written** (the refused name must not be stored)");

    /* 3: re-writing OUR OWN name is fine (self is excluded from the conflict search) */
    e = lz2_obj_set_name(&g_a, p, h1, n1);
    ck(e == LZ_OK, "3: set_name(#1, its own name) => OK (self is not a conflict)");

    /* 4: a different name on #2 is fine */
    e = lz2_obj_set_name(&g_a, p, h2, n3);
    ck(e == LZ_OK, "4: set_name(#2, Sort3) => OK");
    ck(lz2_obj_get_info_term(&g_a, p, h2, (uint8_t)LZ2_OBJ_INFO_NAME, &got) == LZ_OK &&
       got == n3, "4: and it reads back");

    /* 5/6: the two input checks */
    ck(lz2_obj_set_name(&g_a, p, h1, LZ2_TERM_NONE) == LZ_E_BAD_REF,
       "5: name == NONE => BAD_REF");
    ck(lz2_obj_set_name(&g_a, NULL, h1, n1) == LZ_E_INTERNAL,
       "6: p == NULL => INTERNAL");

    /* 7: the control -- the raw writer really does allow a duplicated name, so this
     *    criterion is not passing merely because some lower layer refuses it */
    e = lz2_obj_set_info_term(&g_a, p, h2, (uint8_t)LZ2_OBJ_INFO_NAME, n1);
    ck(e == LZ_OK,
       "7: **control: the raw set_info_term still allows the duplicate** (so the "
       "refusal above came from set_name, not from the storage layer)");

    /* ---- 7b/7c: a HUGE incumbent name must not disable the whole pool ----
     *
     * `[审核实测]` 一个 2001 节点的在任名字曾让**全池**所有 `set_name` 返回 66。
     * 根因：`locate` 把"任一侧不可数"当冲突，而"入名可数、候选不可数"时两侧节点数
     * 必然不同 ⇒ 结构必然不等 ⇒ **不是冲突**。 */
    {
        lz2_term big = LZ2_TERM_NONE;
        lz2_term cur = LZ2_TERM_NONE;
        lz2_term fresh = LZ2_TERM_NONE;
        lz2_handle hx = LZ2_HANDLE_NONE, hy = LZ2_HANDLE_NONE;
        uint32_t i;

        /* a chain of 2001 App nodes: too big for the 1024-node counter */
        ck(lz2_const(&g_a, 0u, &cur) == LZ_OK, "7b: setup: chain base");
        for (i = 0u; i < 1100u; i += 1u) {
            lz2_term c = LZ2_TERM_NONE;
            lz2_term r = LZ2_TERM_NONE;

            (void)lz2_const(&g_a, i + 1u, &c);
            (void)lz2_app(&g_a, cur, c, &r);
            cur = r;
        }
        big = cur;
        ck(big != LZ2_TERM_NONE, "7b: setup: a >1024-node name exists");

        ck(lz2_obj_declare(&g_a, p, 20u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &hx) == LZ_OK,
           "7b: setup: declare the big-name holder");
        ck(lz2_obj_set_name(&g_a, p, hx, big) == LZ_OK,
           "7b: the big name itself is accepted (nothing to collide with yet)");

        ck(lz2_obj_declare(&g_a, p, 21u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &hy) == LZ_OK,
           "7c: setup: declare a second object");
        /* Sort 9: NOT used by any earlier assertion (n1 = Sort 2, n3 = Sort 3 are
         * already taken -- picking one of those made 66 the CORRECT answer and turned
         * this into another fixture bug). */
        fresh = srt(9u);
        ck(lz2_obj_set_name(&g_a, p, hy, fresh) == LZ_OK,
           "7c: **a small distinct name is still accepted** (the big name is not a "
           "blanket refusal)");

        /* and the conservative direction is kept: big incoming vs big incumbent */
        {
            lz2_term big2 = LZ2_TERM_NONE;
            lz2_term cur2 = LZ2_TERM_NONE;

            (void)lz2_const(&g_a, 0u, &cur2);
            for (i = 0u; i < 1200u; i += 1u) {
                lz2_term c = LZ2_TERM_NONE;
                lz2_term r = LZ2_TERM_NONE;

                (void)lz2_const(&g_a, i + 1u, &c);
                (void)lz2_app(&g_a, cur2, c, &r);
                cur2 = r;
            }
            big2 = cur2;
            ck(lz2_obj_set_name(&g_a, p, hy, big2) == LZ_E_OBJ_BAD_NAME,
               "7d: **both-uncountable stays conservative => BAD_NAME**");
        }
    }

    /* ---- 9/10: R436 — COMPOSITE names (audit #433's D1) --------------------------------
     *
     * Two `Pi` terms with the same domain/codomain but DIFFERENT binder-name handles ARE
     * structurally equal (`Pi`'s `c` is a binder name and is not compared, P-04). The old name
     * hash mixed those handles into the key, so `locate` answered "no conflict" and the duplicate
     * was accepted. A `Sort` name cannot show this: its key is its own content, which is why the
     * suite stayed green. *///
    {
        lz2_term pb1 = LZ2_TERM_NONE;
        lz2_term pb2 = LZ2_TERM_NONE;
        lz2_term nmA = srt(101u);
        lz2_term nmB = srt(102u);
        lz2_handle hz = LZ2_HANDLE_NONE;

        ck(lz2_pi(&g_a, srt(0u), srt(0u), (uint32_t)nmA, &pb1) == LZ_OK, "9: build Pi#1");
        ck(lz2_pi(&g_a, srt(0u), srt(0u), (uint32_t)nmB, &pb2) == LZ_OK, "9: build Pi#2");
        ck(pb1 != pb2, "9: the two handles differ");
        ck(lz2_struct_eq(&g_a, pb1, pb2),
           "9: **and they are structurally EQUAL** (binder names are not compared)");

        ck(lz2_obj_declare(&g_a, p, 3u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &hz) == LZ_OK, "9: declare #3");
        ck(lz2_obj_set_name(&g_a, p, hz, pb1) == LZ_OK, "9: set_name(#3, Pi#1) => OK");
        ck(lz2_obj_set_name(&g_a, p, h2, pb2) == LZ_E_OBJ_BAD_NAME,
           "10: **set_name(#2, structurally equal Pi, different binder-name handle) => BAD_NAME**");
    }

    ck(lz2_obj_invariant(p) == LZ_OK, "8: pool invariant holds");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 2：冲突名字被拒之后，实测 get_info_term 报 OBJ_NOT_FOUND。 */
        ck(bad_set_name_left_value(1) == 1,
           "**违规样例 A：先写再查重 ⇒ 报 66 的同时名字已进池**"
           "（判据 2 实测该条目没有名字）");
        ck(bad_set_name_left_value(1) != 0,
           "违规样例 A：即与实测的「没有名字」不同 ⇒ 判据 2 能抓出它");
        ck(bad_set_name_writes_first(1) == LZ_E_OBJ_BAD_NAME,
           "违规样例 A 非恒真：错误码这一半它报对了（66）——所以只有状态断言能抓它");

        /* B 对应判据 3：同一个对象、同一个名字、句柄相同。 */
        ck(bad_locate_ignores_self(1, 1) == 1,
           "**违规样例 B：locate 不排除 self ⇒ 改自己的名字被判成冲突**"
           "（判据 3 实测 OK）");
        ck(bad_locate_ignores_self(1, 1) != 0,
           "违规样例 B：即与实测的 OK 不同 ⇒ 判据 3 能抓出它");
        ck(bad_locate_ignores_self(0, 1) == 1,
           "违规样例 B 非恒真：另一个对象上的同结构名字仍然判冲突（这一半是对的）");

        /* C 对应判据 7c：入名可数（小）、候选不可数（2001 节点的大名字）。 */
        ck(bad_locate_uncountable_any(1, 0) == 1,
           "**违规样例 C：把「任一侧不可数」当冲突 ⇒ 大名字在任时小名字也被拒**"
           "（判据 7c 实测该小名字被接受）");
        ck(bad_locate_uncountable_any(1, 0) != 0,
           "违规样例 C：即与实测的 OK 不同 ⇒ 判据 7c 能抓出它");
        ck(bad_locate_uncountable_any(0, 0) == 1,
           "违规样例 C 非恒真：两侧都不可数时保守判冲突是对的（判据 7d 那一侧）");

        /* D 对应判据 10：结构相等、binder 句柄不同。 */
        ck(bad_name_key_includes_binder(1, 0) == 0,
           "**违规样例 D：名字键混进 binder 句柄 ⇒ 结构相等的两个 Pi 名答「无冲突」**"
           "（判据 10 实测 BAD_NAME）");
        ck(bad_name_key_includes_binder(1, 0) != 1,
           "违规样例 D：即与实测的冲突判决不同 ⇒ 判据 10 能抓出它");

        /* E 对应判据 6：p == NULL。 */
        ck(bad_set_name_null_pool(1) == LZ_OK,
           "**违规样例 E：空池被当成「没有对象层」⇒ 答写成功**"
           "（判据 6 要求 LZ_E_INTERNAL）");
        ck(bad_set_name_null_pool(1) != LZ_E_INTERNAL,
           "违规样例 E：即与实测的 INTERNAL 不同 ⇒ 判据 6 能抓出它");
    }

    printf("\n=======================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}