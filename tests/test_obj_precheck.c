/* test_obj_precheck.c - `declare_check` must AGREE with `declare`, and capacity must be
 *                        visible before it is exhausted
 *
 * ## 为什么需要*
 * 前端装载 N 条声明，第 k 条坏了 ⇒ 前 k-1 条已在池里；而 `unref` **不退还容量**
 * （S-24：`used` 只增）⇒ "装载→报错→改→重装" 这个最普通的循环会把池**永久耗尽**。
 * 实测 cap=6，三轮（2 成 + 1 坏 + 回滚）后 `live = 0`，第五次的**第一条**
 * `declare` 就是 `ARENA_FULL`。
 *
 * `lz2_obj_count` 回答的是**活对象数**，不是"还能放多少" ⇒ `count()==0` 可以与
 * `ARENA_FULL` 共存。
 *
 * ## 判据的不变量（这才是关键）
 *
 *   **`declare_check` 与 `declare` 必须给出同一个错误码。**
 *   两份校验逻辑就是"预检说可以、真实声明却拒绝"的来源，而那种不一致比没有预检
 *   更坏 —— 所以本篇把它作为**首要**断言，且逐个错误分支验证。
 *
 *   其余：预检**不分配**（`used` 不变）；`capacity - used` 在耗尽前可见；`unref`
 *   不退还 `used`（这是 S-24 的契约，不是缺陷）。
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   四个错误实现，全部是"预检与真实声明分叉"的典型来源：
 *     · `bad_check_ignores_capacity`  预检漏掉容量条款 ⇒ 满池时答 OK
 *                                     （判据 14b 要它和 declare 同为 ARENA_FULL）；
 *     · `bad_room_used_only`          `room` 只算 `cap - used`、漏掉 free-list
 *                                     ⇒ 判据 14a 的 `room == 1` 变成 0；
 *     · `bad_check_skips_duplicate`   预检不查重名（"declare 会抓到"）⇒ 判据 9 分叉；
 *     · `bad_check_reserves_used`     预检在通过那一步顺手占槽 ⇒ 判据 7 的 `used == 0` 变成 1。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define PCAP 8u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[16384];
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

/* 错误 A：预检只校验声明**内容**，漏掉容量条款（R237/F4 的那个缺陷）。
 * 池满时它答 OK，而 `declare` 答 ARENA_FULL ⇒ "预检 OK ⇒ 单条 declare OK"
 * 这条契约被打破，前端会基于一份错的预检结论放弃回滚手段。 */
static lz2_err bad_check_ignores_capacity(uint32_t room)
{
    (void)room;                              /* 缺陷：容量这个入参没被问 */
    return LZ_OK;
}

/* 错误 B：`room` 只算 `cap - used`，忘了 free-list 上的回收槽。
 * 三个实参是判据 14a 那一刻的**真实状态**：cap=8、used=8、一个刚被 `unref`
 * 的槽挂在 free-list 上 —— 实测 `room == 1`。 */
static uint32_t bad_room_used_only(uint32_t cap, uint32_t used, uint32_t free_count)
{
    (void)free_count;                        /* 缺陷：回收槽没被计入 */
    return (cap > used) ? (cap - used) : 0u;
}

/* 错误 C：预检不查重名，理由是"真正的 declare 会抓到"——于是预检答 OK、
 * declare 答 BAD_REF，两份校验逻辑当场分叉（判据 9 钉的正是这个分叉）。 */
static lz2_err bad_check_skips_duplicate(int cid_taken)
{
    (void)cid_taken;                         /* 缺陷：重名没被查 */
    return LZ_OK;
}

/* 错误 D：预检在**通过**的那一步顺手把槽位占掉（失败路径不占、也从不归还）。
 * 判据 1..6 六次预检里只有第 1 条（合法声明）通过 ⇒ 六次之后它会自报 used == 1，
 * 而判据 7 要求 used 仍是 0。 */
static uint32_t bad_check_reserves_used(const int *pass_flags, uint32_t n)
{
    uint32_t i, used = 0u;

    for (i = 0u; i < n; i += 1u) {
        if (pass_flags[i] != 0) used += 1u;      /* 缺陷：预检也分配了槽 */
    }
    return used;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term s1, s2, dang;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err e_check, e_decl;
    uint32_t used0;

    printf("declare_check must agree with declare\n");
    printf("===========================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(PCAP) <= sizeof g_slots, "setup: slots big enough");
    s1 = srt(1u);
    s2 = srt(2u);
    dang = (lz2_term)999999u;   /* a handle that does not exist */

    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "setup: placement new");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, PCAP) == LZ_OK, "setup: pool init");
    ck(lz2_obj_capacity(p) == PCAP, "setup: capacity() == the cap we asked for");
    ck(lz2_obj_used(p) == 0u, "setup: used() == 0 on a fresh pool");

    /* ---------------- the agreement invariant, per error branch ---------------- */

    /* 1: valid */
    e_check = lz2_obj_declare_check(&g_a, p, 7u, s1, LZ2_TERM_NONE, 0);
    ck(e_check == LZ_OK, "1: check(valid) => OK");

    /* 2: cid == 0 */
    e_check = lz2_obj_declare_check(&g_a, p, 0u, s1, LZ2_TERM_NONE, 0);
    e_decl = lz2_obj_declare(&g_a, p, 0u, s1, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e_check == LZ_E_BAD_REF && e_decl == e_check,
       "2: cid==0 => BAD_REF, and declare agrees");

    /* 3: type is NONE */
    e_check = lz2_obj_declare_check(&g_a, p, 8u, LZ2_TERM_NONE, LZ2_TERM_NONE, 0);
    e_decl = lz2_obj_declare(&g_a, p, 8u, LZ2_TERM_NONE, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e_check == LZ_E_BAD_REF && e_decl == e_check,
       "3: type==NONE => BAD_REF, and declare agrees");

    /* 4: dangling type handle */
    e_check = lz2_obj_declare_check(&g_a, p, 9u, dang, LZ2_TERM_NONE, 0);
    e_decl = lz2_obj_declare(&g_a, p, 9u, dang, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e_check == LZ_E_BAD_REF && e_decl == e_check,
       "4: dangling type => BAD_REF, and declare agrees");

    /* 5: transparent without a body */
    e_check = lz2_obj_declare_check(&g_a, p, 10u, s1, LZ2_TERM_NONE, 1);
    e_decl = lz2_obj_declare(&g_a, p, 10u, s1, LZ2_TERM_NONE, 1, 0u, 0u, &h);
    ck(e_check == LZ_E_BAD_REF && e_decl == e_check,
       "5: transparent without body => BAD_REF, and declare agrees");

    /* 6: no arena */
    e_check = lz2_obj_declare_check(NULL, p, 11u, s1, LZ2_TERM_NONE, 0);
    e_decl = lz2_obj_declare(NULL, p, 11u, s1, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e_check == LZ_E_INTERNAL && e_decl == e_check,
       "6: a==NULL => INTERNAL, and declare agrees");

    /* 7: the check must NOT allocate */
    used0 = lz2_obj_used(p);
    ck(used0 == 0u, "7: **no check above allocated a slot** (used still 0)");

    /* ---------------- duplicate detection needs a REAL declaration ---------------- */

    h = LZ2_HANDLE_NONE;
    e_decl = lz2_obj_declare(&g_a, p, 7u, s1, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e_decl == LZ_OK && h != LZ2_HANDLE_NONE, "8: declare cid=7 and keep its handle");
    ck(lz2_obj_used(p) == 1u, "8: used() == 1 after one declaration");

    {
        lz2_handle hdup = LZ2_HANDLE_NONE;

        e_check = lz2_obj_declare_check(&g_a, p, 7u, s2, LZ2_TERM_NONE, 0);
        e_decl = lz2_obj_declare(&g_a, p, 7u, s2, LZ2_TERM_NONE, 0, 0u, 0u, &hdup);
    }
    ck(e_check == LZ_E_BAD_REF && e_decl == e_check,
       "9: **duplicate cid => BAD_REF from BOTH** (the precheck catches it too)");

    /* ---------------- capacity is visible before exhaustion ---------------- */

    {
        uint32_t i;
        int all_ok = 1;

        for (i = 1u; i < PCAP; i += 1u) {
            lz2_handle hh = LZ2_HANDLE_NONE;

            if (lz2_obj_room(p) == 0u) all_ok = 0;
            if (lz2_obj_declare(&g_a, p, 100u + i, s1, LZ2_TERM_NONE, 0, 0u, 0u,
                                &hh) != LZ_OK) {
                all_ok = 0;
            }
        }
        ck(all_ok, "10: **`capacity - used` stayed positive until the last slot**");
        ck(lz2_obj_room(p) == 0u, "11: and room reaches 0 exactly at cap");
        ck(lz2_obj_count(p) == PCAP, "12: count() == cap here (all objects still live)");
    }

    /* 13: unref does NOT return capacity -- that is the S-24 contract, not a defect */
    {
        uint32_t before = lz2_obj_used(p);

        ck(lz2_obj_unref(p, h) == LZ_OK, "13: unref a declaration");
        ck(lz2_obj_used(p) == before, "13: **used() unchanged** (capacity is not recycled)");
    }

    /* 14: and the pool is exhausted for GOOD, visible through capacity/used */
    /*  有 free-list 之后，"used == cap" **不再等于满"** —— 被释放的槽位可以
     * 回收。契约的正确形式是 **room == 0**（`lz2_obj_room`）。 */
    /*  断言 13 刚释放了一个槽 ⇒ room == 1。先把它**填回去**，
     * 才能真正说"池满"。旧版假设释放不会回收容量。 */
    {
        lz2_handle hfill = LZ2_HANDLE_NONE;

        ck(lz2_obj_room(p) == 1u, "14a: after one unref, room == 1");
        ck(lz2_obj_declare(&g_a, p, 300u, s1, LZ2_TERM_NONE, 0, 0u, 0u, &hfill) == LZ_OK,
           "14a: the freed slot is reusable");
        ck(lz2_obj_room(p) == 0u, "14a: and room is back to 0");
    }
    ck(lz2_obj_room(p) == 0u, "14: with room == 0, the pool is full");
    e_check = lz2_obj_declare_check(&g_a, p, 200u, s1, LZ2_TERM_NONE, 0);
    e_decl = lz2_obj_declare(&g_a, p, 200u, s1, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e_decl == LZ_E_ARENA_FULL, "14: with room == 0, declare => ARENA_FULL");
    ck(e_check == e_decl,
       "14b: **and declare_check AGREES on a full pool** (R237/F4: it used to say OK)");
    ck(lz2_obj_room(p) == 0u,
       "14c: **and the frontend could have known BEFORE trying**");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 14/14b：那一刻的实测状态是 room == 0、declare 答 ARENA_FULL。 */
        ck(bad_check_ignores_capacity(0u) == LZ_OK,
           "**违规样例 A：预检漏掉容量条款 ⇒ 满池时答 OK**"
           "（判据 14b 要求它必须与 declare 同为 ARENA_FULL）");
        ck(bad_check_ignores_capacity(0u) != e_decl,
           "违规样例 A：即与实测的 declare 答案不同 ⇒ 判据 14b 能抓出它");
        printf("  违规样例 A：room=0 ⇒ 错误预检答 %d，declare 实测 %d\n",
               (int)bad_check_ignores_capacity(0u), (int)e_decl);

        /* B 对应判据 14a：cap=8、used=8、一个槽可回收 ⇒ 实测 room == 1。 */
        ck(bad_room_used_only(PCAP, PCAP, 1u) == 0u,
           "**违规样例 B：`room` 漏算 free-list ⇒ 刚释放一个槽时答 0**"
           "（判据 14a 实测 room == 1）");
        ck(bad_room_used_only(PCAP, PCAP, 1u) != 1u,
           "违规样例 B：即与实测的 room == 1 不同 ⇒ 判据 14a 能抓出它");
        ck(bad_room_used_only(PCAP, 0u, 0u) == PCAP,
           "违规样例 B 非恒真：空池上两种口径一致（room == cap），这一半是对的");

        /* C 对应判据 9：cid 7 已在池里。 */
        ck(bad_check_skips_duplicate(1) == LZ_OK,
           "**违规样例 C：预检不查重名 ⇒ 重复 cid 答 OK**"
           "（判据 9 要求预检与 declare 都 BAD_REF）");
        ck(bad_check_skips_duplicate(1) != LZ_E_BAD_REF,
           "违规样例 C：即与实测的两个 BAD_REF 不同 ⇒ 判据 9 能抓出它");
        ck(bad_check_skips_duplicate(0) == LZ_OK,
           "违规样例 C 非恒真：全新的 cid 上答 OK 是对的");

        /* D 对应判据 7：六次预检（1..6）里只有第 1 条合法，其余 5 条被拒。 */
        {
            const int pass_flags[6] = {1, 0, 0, 0, 0, 0};

            ck(bad_check_reserves_used(pass_flags, 6u) == 1u,
               "**违规样例 D：预检在通过的那一步顺手占槽 ⇒ 六次预检后自报 used == 1**"
               "（判据 7 要求 used 仍为 0）");
            ck(bad_check_reserves_used(pass_flags, 6u) != used0,
               "违规样例 D：即与实测的 used0（0）不同 ⇒ 判据 7 能抓出它");
            printf("  违规样例 D：六次预检（1 次通过）⇒ 错误 used = %u，实测 used = %u\n",
                   (unsigned)bad_check_reserves_used(pass_flags, 6u), (unsigned)used0);
        }
    }

    printf("\n===========================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}