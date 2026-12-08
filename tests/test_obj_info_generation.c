/* test_obj_info_generation.c - an info term belongs to ONE arena generation
 *
 * ## 为什么需要（R240，审核 #16 的 F6）
 *
 * `set_info_term` 存的是**裸句柄**。一次 `lz2_arena_init` 会让世代前进，于是那个句柄
 * 悄悄指向**另一个项**。审核实测：`set_name` 的判决随之翻转 —— gen1 里被拒的名字
 * 在 gen2 变成空闲、gen1 里存的名字在 gen2 变成"已占用"，而**唯一性静默失效**。
 *
 * `declare` 早就在记 `(arena_id, gen)`（R197，为 type 用）。本条把同一纪律扩展到
 * info 项。
 *
 * ## 语义（本文件钉住它）
 *
 *   · 同一世代内：写、读、判重都正常
 *   · 世代变了：`get_info_term` **硬报 BAD_REF**（那个句柄不是当年写进去的项）
 *   · 世代变了：`locate` **跳过**陈旧名字（死名字不是名字）⇒ 新世代里同名可用
 *   · 未记录 arena 的条目（纯 `create`）**豁免**：它们从来没有 arena 可比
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

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty, n1, got = LZ2_TERM_NONE;
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE;
    uint32_t gen1, gen2;

    printf("LevelZero kernel v2 - an info term belongs to one arena generation\n");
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
     * ⚠ gen1 的句柄（`ty`、`n1`）在 gen2 里**已死** —— `declare` 会正确拒绝它们
     * （R197 的规则）。所以下面重建。 */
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

    printf("\n==================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}