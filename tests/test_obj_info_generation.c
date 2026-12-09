/* test_obj_info_generation.c - an info term belongs to ONE arena generation
 *
 * ## 为什么需要*
 * `set_info_term` 存的是**裸句柄**。一次 `lz2_arena_init` 会让世代前进，于是那个句柄
 * 悄悄指向**另一个项**。审核实测：`set_name` 的判决随之翻转 —— gen1 里被拒的名字
 * 在 gen2 变成空闲、gen1 里存的名字在 gen2 变成"已占用"，而**唯一性静默失效**。
 *
 * `declare` 早就在记 `(arena_id, gen)`。本条把同一纪律扩展到
 * info 项。
 *
 * ## 语义（本文件钉住它）
 *
 *   · 同一世代内：写、读、判重都正常
 *   · 世代变了：`get_info_term` **硬报 BAD_REF**（那个句柄不是当年写进去的项）
 *   · 世代变了：`locate` **跳过**陈旧名字（死名字不是名字）⇒ 新世代里同名可用
 *   · 未记录 arena 的条目（纯 `create`）**豁免**：它们从来没有 arena 可比
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节的 `bad_*`）
 *
 *   本判据的每一条都对应"世代守卫少了哪一半"的一类缺陷；四个错误实现各删一半：
 *     · `bad_gen_guard_rc`     只比 arena、不比 epoch ⇒ 判据 3 的跨世代读变 OK；
 *     · `bad_name_occupied`    只问"名字的句柄还活着吗" ⇒ 判据 5 的陈旧名字继续占位；
 *     · `bad_set_name_rc`      忘了先问 `locate` ⇒ 判据 6 的同世代重名被静默接受；
 *     · `bad_set_term_rc`      写入路径没有世代守卫 ⇒ 判据 4 的 BAD_REF 变 OK。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define GCAP 16u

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

/* 错误 A：世代守卫只比 arena 指针、不比 epoch（`e->epoch != lz2_arena_gen(a)` 这一半
 * 被删掉）⇒ 同一 arena 的新世代里，旧句柄照旧被读出来：它已经指向另一个项了。
 * 判据 3 的 BAD_REF 因此变成 OK。 */
static lz2_err bad_gen_guard_rc(int same_arena, int same_gen)
{
    (void)same_gen;                     /* 缺陷：epoch 没被比 */
    return (same_arena != 0) ? LZ_OK : LZ_E_BAD_REF;
}

/* 错误 B：`locate` 的候选过滤只问"这个名字的句柄现在还活着吗"，不问它属于哪个世代
 * ⇒ gen1 的死名字在 gen2 里继续占位。判据 5 的 OK 变成 `OBJ_BAD_NAME`。 */
static int bad_name_occupied(int term_alive_now, int same_generation)
{
    (void)same_generation;              /* 缺陷：世代没参与判断 */
    return (term_alive_now != 0) ? 1 : 0;
}

/* 错误 C：`set_name` 忘了先问 `locate`，直接走裸写者 `set_info_term` ⇒ 重名被静默
 * 接受（后写者覆盖先写者）。判据 6 的 `OBJ_BAD_NAME` 变成 OK。 */
static lz2_err bad_set_name_rc(int conflict)
{
    (void)conflict;                     /* 缺陷：冲突没有被检查 */
    return LZ_OK;
}

/* 错误 D：写入路径没有世代守卫（只有读取路径上有）⇒ 旧世代的条目可以被新世代的项
 * 改写：此后 h1 的 NAME 属于 gen2，而读它的调用者以为那是 gen1 写进去的项。
 * 判据 4 的 BAD_REF 变成 OK。 */
static lz2_err bad_set_term_rc(int origin_matches)
{
    (void)origin_matches;               /* 缺陷：来源不匹配也放行 */
    return LZ_OK;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty, n1, got = LZ2_TERM_NONE;
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE;
    uint32_t gen1, gen2;

    printf("an info term belongs to one arena generation\n");
    printf("==================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(GCAP) <= sizeof g_slots, "setup: slots big enough");
    ty = srt(1u);
    n1 = srt(2u);

    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "setup: placement new");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, GCAP) == LZ_OK, "setup: pool init");
    ck(lz2_obj_declare(&g_a, p, 1u, ty, LZ2_TERM_NONE, 0, 0u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h1) == LZ_OK, "setup: declare #1");

    /* ---- 1: same generation -- everything works ---- */
    ck(lz2_obj_set_name(&g_a, p, h1, n1) == LZ_OK, "1: set_name in gen1 => OK");
    ck(lz2_obj_get_info_term(&g_a, p, h1, (uint8_t)LZ2_OBJ_INFO_NAME, &got) == LZ_OK &&
       got == n1, "1: and it reads back");

    /* `n1` was written into the store; remember its HANDLE so we can make that very
     * handle alive again in the next generation (otherwise assertion 3 would pass for
     * the wrong reason: D7 already rejects a handle that simply does not exist). */
    {
        lz2_handle h_n1 = (lz2_handle)n1;

        /* ---- 2: a new arena generation ---- */
        gen1 = lz2_arena_gen(&g_a);
    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK,
       "2: the arena is re-inited");
    gen2 = lz2_arena_gen(&g_a);
    ck(gen2 != gen1, "2: and the generation really advanced");

        /* make the OLD handle alive again in gen2, denoting a DIFFERENT term */
        ty = srt(1u);
        {
            uint32_t guard = 0u;

            while (lz2_get(&g_a, (lz2_term)h_n1) == NULL && guard < 8u) {
                (void)srt((lz2_level)(guard + 1u));
                guard += 1u;
            }
        }
        ck(lz2_get(&g_a, (lz2_term)h_n1) != NULL,
           "3a: **the old NAME handle is alive again in gen2** (so the epoch is the only "
           "thing that can reject it)");

        /* 3: reading the old name must be a HARD error -- it is NOT that term */
        got = 999;
        ck(lz2_obj_get_info_term(&g_a, p, h1, (uint8_t)LZ2_OBJ_INFO_NAME,
                                 &got) == LZ_E_BAD_REF,
           "3: **get_info_term across generations => BAD_REF** (never the re-pointed "
           "handle)");

        /* 4: writing a NEW name into the stale entry is refused too */
        ck(lz2_obj_set_name(&g_a, p, h1, srt(3u)) == LZ_E_BAD_REF,
           "4: set_name on a stale-generation entry => BAD_REF");
    }

    /* 5: a fresh object in gen2 can be named, and the DEAD name does not block it.
     *
     *  gen1 的句柄（`ty`、`n1`）在 gen2 里**已死** —— `declare` 会正确拒绝它们
     * 。所以下面重建。 */
    ty = srt(1u);
    n1 = srt(2u);
    ck(lz2_obj_declare(&g_a, p, 2u, ty, LZ2_TERM_NONE, 0, 0u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h2) == LZ_OK, "5: declare #2 in gen2");
    ck(lz2_obj_set_name(&g_a, p, h2, n1) == LZ_OK,
       "5: **the SAME name is free again in gen2** (the dead name is not a name)");
    got = LZ2_TERM_NONE;
    ck(lz2_obj_get_info_term(&g_a, p, h2, (uint8_t)LZ2_OBJ_INFO_NAME, &got) == LZ_OK &&
       got == n1, "5: and it reads back");

    /* 6: uniqueness still holds WITHIN the new generation */
    {
        lz2_term n1_copy = srt(2u);   /* a FRESH Sort 2 handle in gen2 */
        lz2_handle h3 = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 3u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &h3) == LZ_OK,
           "6: declare #3 in gen2");
        ck(lz2_obj_set_name(&g_a, p, h3, n1_copy) == LZ_E_OBJ_BAD_NAME,
           "6: **a duplicate name in the SAME generation is still refused**");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**（于是本判据能被证伪）    */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_handle h4 = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, 4u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &h4) == LZ_OK,
           "对照准备：gen2 里再声明一个带 NAME 头的对象 #4");

        /* A 对应判据 3：h1 的 NAME 是在 gen1 写进去的，现在 arena 已经是 gen2。 */
        got = 999u;
        ck(bad_gen_guard_rc(1, 0) == LZ_OK,
           "**违规样例 A（只比 arena）：同一 arena 的新世代里旧句柄仍被答\"可读\"**——"
           "判据 3 的 get_info_term 会拿到 OK 和一个不属于本世代的名字");
        ck(bad_gen_guard_rc(1, 0) != LZ_E_BAD_REF &&
           lz2_obj_get_info_term(&g_a, p, h1, (uint8_t)LZ2_OBJ_INFO_NAME, &got) ==
           LZ_E_BAD_REF && bad_gen_guard_rc(0, 1) == LZ_E_BAD_REF,
           "违规样例 A：与实测**不同** —— 实测跨世代读 h1.NAME 是 BAD_REF；"
           "非恒真的是换了 arena 的那一半也拒 ⇒ 判据 3 会红");

        /* B 对应判据 5：h1 的旧名字句柄在 gen2 里又活了（判据 3a），它不属于本世代。 */
        ck(bad_name_occupied(1, 0) == 1,
           "**违规样例 B（不看世代）：gen1 的死名字在 gen2 里仍被判为占用**——"
           "判据 5 的 set_name 会拿到 OBJ_BAD_NAME 而不是 OK");
        ck(bad_name_occupied(1, 0) == 1 && bad_name_occupied(1, 1) == 1 &&
           lz2_obj_set_name(&g_a, p, h2, n1) == LZ_OK,
           "违规样例 B：与实测**不同** —— 实测 set_name(h2, n1) 仍是 OK"
           "（陈旧条目被世代过滤跳过；非恒真的是同世代占用确实算占用）⇒ 判据 5 会红");

        /* C 对应判据 6：h2 已经持有 n1，h4 再写同一个名字必须被拒。 */
        ck(bad_set_name_rc(1) == LZ_OK,
           "**违规样例 C（忘了 locate）：有冲突时仍答 OK**——判据 6 要求 OBJ_BAD_NAME，"
           "重名会被静默接受、后写者覆盖先写者");
        ck(bad_set_name_rc(1) != LZ_E_OBJ_BAD_NAME &&
           lz2_obj_set_name(&g_a, p, h4, n1) == LZ_E_OBJ_BAD_NAME,
           "违规样例 C：与实测**不同** —— 实测 h4 写 n1 得到 OBJ_BAD_NAME（h2 持有它）"
           "⇒ 判据 6 会红");

        /* D 对应判据 4：h1 的条目记录的是 gen1。 */
        ck(bad_set_term_rc(0) == LZ_OK,
           "**违规样例 D（写入无守卫）：陈旧世代条目上的写入被答 OK**——"
           "判据 4 要求 BAD_REF，否则旧条目会被静默换成一个新世代的项");
        ck(bad_set_term_rc(0) != LZ_E_BAD_REF &&
           lz2_obj_set_name(&g_a, p, h1, srt(3u)) == LZ_E_BAD_REF &&
           bad_set_term_rc(1) == LZ_OK,
           "违规样例 D：与实测**不同** —— 实测 set_name(h1, 新 Sort 3) 是 BAD_REF；"
           "非恒真的是同世代写入要放行（判据 1）⇒ 判据 4 会红");
    }

    printf("\n==================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}