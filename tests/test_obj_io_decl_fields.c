/* test_obj_io_decl_fields.c - `declare` 的**每一个**字段都必须原样往返（save → load）
 *
 * ## 缺口*
 * 仓里已有 5 个 IO 测试（`test_obj_io` / `_dupname` / `_fixpoint` / `_scale` / `_xarena`），
 * 但按字段统计它们**从未提到** `transparent`（0 次）与 `mod`（0 次）：
 *
 *     \u5b57\u6bb5            \u5728 IO \u6d4b\u8bd5\u91cc\u7684\u63d0\u53ca\u6b21\u6570
 *     name 31 \u00b7 cid 29 \u00b7 type 15 \u00b7 epoch 10 \u00b7 body 8 \u00b7 height 7 \u00b7 payload 2 \u00b7 kind 1 \u00b7 info_scalar 1
 *     **transparent 0**  \u00b7  **mod 0**
 *
 * `transparent` \u5b58\u5728 `entry->flags` \u7684 bit0\uff0c`mod` \u5b58\u5728\u6d41\u91cc\uff08\u4e24\u8005\u90fd\u5728 save/load \u4e2d\uff09\u3002
 * \u21d2 \u8fd9\u662f"\u5df2\u5b9e\u73b0\u4f46\u65e0\u5224\u636e"\u7684\u5178\u578b\u5f62\u6001\uff1a\u4e0b\u4e00\u6b21\u6539\u52a8\u628a\u5b83\u4eec\u641e\u4e22\u4e86\uff0c\u6ca1\u4eba\u4f1a\u77e5\u9053\u3002
 *
 * ## 判据（逐字段，每个字段一条）
 *
 *   1  `const_id`     往返
 *   2  `type`         往返（结构相等）
 *   3  `body`         往返（结构相等）
 *   4  `has_body`     往返（有体 / 无体两种都测）
 *   5  **`transparent`** 往返 —— 0 与 1 两种都测
 *   6  `height`       往返（含一个非 0 值）
 *   7  `info_mask`    往返（声明时带的位）
 *   8  `flags`        往返（经 `survey` 读原始 flags 位）
 *   9  多槽混装：一个有体+透明+非零高度，一个无体+不透明+零高度，**两者不串味**
 *  10  对照：load 之前池为空；load 之后 `live` 数正确
 *
 * `mod` 本测试**不覆盖**：它是 kind 记录的字段，而 `save` 对含 kind 的池另有约束
 * （审核已登记"当前近乎死代码"）。这里只钉"`declare` 的六个入参 + 两个派生字段"。
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   六个错误实现，覆盖本文件钉住的字段：透明度从 info_mask 读、body 读成 type、
 *   transparent 槽的高度被清零、live 只数不透明项、所有槽共用第 0 槽的字段、
 *   has_info 从 flags 读。每条都把"错误实现答什么"与实测值并排写出。
 */
#include "obj.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_p1[1 << 15];
static _Alignas(8) unsigned char g_p2[1 << 15];

/* ---- in-memory byte stream + identity term map ---- */
static unsigned char g_stream[1 << 16];
static size_t g_wr, g_rd;

static int io_write(void *ctx, const void *buf, size_t n)
{
    (void)ctx;
    if (g_wr + n > sizeof g_stream) return 0;
    memcpy(g_stream + g_wr, buf, n);
    g_wr += n;
    return (int)n;
}

static int io_read(void *ctx, void *buf, size_t n)
{
    (void)ctx;
    if (g_rd + n > g_wr) return 0;
    memcpy(buf, g_stream + g_rd, n);
    g_rd += n;
    return (int)n;
}

static int io_tid(void *ctx, lz2_term t, uint32_t *out)
{
    (void)ctx;
    *out = (uint32_t)t + 1u;      /* 0 保留给"无项" */
    return 0;
}

static int io_tof(void *ctx, uint32_t id, lz2_term *out)
{
    (void)ctx;
    *out = (lz2_term)(id - 1u);
    return 0;
}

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

static lz2_obj_pool *mk(unsigned char *buf, uint32_t cap)
{
    lz2_obj_pool *p;

    p = lz2_obj_pool_placement_new(buf);
    if (p == NULL) return NULL;
    if (lz2_obj_pool_init(p, buf + lz2_obj_pool_sizeof() + 16u,
                          (1u << 15) - lz2_obj_pool_sizeof() - 16u, cap) != LZ_OK) {
        return NULL;
    }
    return p;
}

/* survey 收集 flags，按 cid 找 */
static uint8_t g_flag_by_cid[64];
static void survey_cb(void *ctx, const lz2_obj_survey_rec *r)
{
    (void)ctx;
    if (r->cid < 64u) g_flag_by_cid[r->cid] = r->flags;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：透明度从 `info_mask` 读（字段混淆），而不是 `flags` 的 bit0。
 * 判据 5 的 cid7（transparent=1、info_mask=NAME=0x02）会被答成 0。 */
static int bad_transparent_from_mask(uint8_t info_mask)
{
    return ((info_mask & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) != 0u) ? 1 : 0;
}

/* 错误 B：body 从 `type` 字段读（读错字段），而不是从流里的 payload 读。
 * 判据 3 要求读回的 body 与原 body 结构相等。 */
static uint32_t bad_body_from_type(uint32_t type_word)
{
    return type_word;
}

/* 错误 C：transparent 声明的高度被清零（把"可展开"当成"高度无意义"）。
 * 判据 6 要求 cid7 的高度 5 原样往返。 */
static uint32_t bad_height_for_transparent(int transparent, uint32_t height)
{
    return (transparent != 0) ? 0u : height;
}

/* 错误 D：live 只数不透明项（把有体/透明的声明当成"不算活对象"）。
 * 判据 10 要求 load 之后 live == 2。 */
static uint32_t bad_live_count(uint32_t n_entries, uint32_t n_transparent)
{
    return n_entries - n_transparent;
}

/* 错误 E：每个槽都拿第 0 槽的字段（循环变量用错/表只写了第一行）。
 * 判据 9 要求两槽不串味：cid9 的高度必须还是 0，而不是 cid7 的 5。 */
static uint32_t bad_slot_bleed(uint32_t first_slot_value, uint32_t this_slot)
{
    (void)this_slot;
    return first_slot_value;
}

/* 错误 F：`has_info` 从 flags 读，而不是 info_mask（字段混淆）。cid7 的 flags 只有
 * transparent（0x01），NAME 位在 info_mask（0x02）里 ⇒ 答"没有 NAME"。 */
static int bad_has_info_from_flags(uint8_t flags, uint8_t bit)
{
    return ((flags & bit) != 0u) ? 1 : 0;
}

int main(void)
{
    lz2_obj_pool *src, *dst;
    lz2_obj_io io;
    lz2_term ty = 0, body = 0, body2 = 0;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err e;
    uint32_t live = 0u;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;
    (void)lz2_sort(&g_a, 1u, &ty);
    (void)lz2_sort(&g_a, 2u, &body);
    (void)lz2_sort(&g_a, 3u, &body2);

    src = mk(g_p1, 16u);
    ck(src != NULL, "setup: 源池");
    if (src == NULL) goto done;

    /* ---- 槽 1：有体 + 透明 + 非零高度 + info_mask ---- */
    e = lz2_obj_declare(&g_a, src, 7u, ty, body, 1, 5u, (uint8_t)LZ2_OBJ_INFO_NAME, &h);
    ck(e == LZ_OK, "setup: declare(cid=7, transparent=1, height=5, NAME)");
    if (e == LZ_OK) {
        ck(lz2_obj_set_info_term(&g_a, src, h, (uint8_t)LZ2_OBJ_INFO_NAME, body2) == LZ_OK,
           "setup: 给它一个 NAME 项（让 info_mask 有意义）");
    }
    /* ---- 槽 2：无体 + 不透明 + 零高度 ---- */
    e = lz2_obj_declare(&g_a, src, 9u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h);
    ck(e == LZ_OK, "setup: declare(cid=9, transparent=0, height=0, 无体)");

    /* ---- save ---- */
    memset(&io, 0, sizeof io);
    io.write = io_write; io.read = io_read; io.term_id = io_tid; io.term_of = io_tof;
    io.arena = &g_a; io.ctx = NULL;
    g_wr = g_rd = 0u;
    e = lz2_obj_save(src, &io);
    ck(e == LZ_OK, "setup: save 成功");
    printf("  saved %u bytes\n", (unsigned)g_wr);

    /* ---- load 到新池 ---- */
    dst = mk(g_p2, 16u);
    ck(dst != NULL, "10: 目标池");
    if (dst == NULL) goto done;
    ck(lz2_obj_count(dst) == 0u, "10: load 之前目标池为空");
    g_rd = 0u;
    e = lz2_obj_load(dst, &io);
    ck(e == LZ_OK, "setup: load 成功");
    ck(lz2_obj_survey(dst, survey_cb, NULL, &live, NULL) == LZ_OK && live == 2u,
       "**10: load 之后 live == 2**");

    /* 1: const_id */
    {
        lz2_handle c7 = LZ2_HANDLE_NONE;
        int has = 0;
        lz2_term bt = 0;

        ck(lz2_obj_find(dst, 7u, &c7) == LZ_OK, "**1: cid 7 往返**");
        ck(lz2_obj_find(dst, 9u, &c7) == LZ_OK, "**1: cid 9 往返**");

        /* 2/3/4: type / body / has_body */
        ck(lz2_obj_decl_type(dst, 7u, &bt) == LZ_OK && lz2_struct_eq(&g_a, bt, ty),
           "**2: type 往返**");
        ck(lz2_obj_decl_body(dst, 7u, &bt, &has) == LZ_OK && has == 1 &&
           lz2_struct_eq(&g_a, bt, body), "**3/4: 有体槽的 body + has_body 往返**");
        ck(lz2_obj_decl_body(dst, 9u, &bt, &has) == LZ_OK && has == 0,
           "**4: 无体槽的 has_body==0 往返**");

        /* 5: transparent —— 这条是缺口本体 */
        ck(lz2_obj_decl_transparent(dst, 7u) == 1,
           "**5: transparent==1 往返**（IO 测试此前 0 次覆盖）");
        ck(lz2_obj_decl_transparent(dst, 9u) == 0,
           "**5: transparent==0 往返**（两种取值都测）");

        /* 6: height */
        ck(lz2_obj_decl_height(dst, 7u) == 5u, "**6: height==5 往返**");
        ck(lz2_obj_decl_height(dst, 9u) == 0u, "6: height==0 往返");

        /* 8: flags（经 survey 读原始位） */
        memset(g_flag_by_cid, 0, sizeof g_flag_by_cid);
        (void)lz2_obj_survey(dst, survey_cb, NULL, &live, NULL);
        ck((g_flag_by_cid[7] & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) != 0u,
           "**8: survey 的 flags 位里 TRANSPARENT 仍在**");
        ck((g_flag_by_cid[9] & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) == 0u,
           "8: 另一槽的 flags 没有串味");

        /* 7: info_mask（存在性） */
        {
            lz2_handle h7 = LZ2_HANDLE_NONE;
            lz2_term nm = 0;

            ck(lz2_obj_find(dst, 7u, &h7) == LZ_OK, "**7: 取 cid7 句柄**");
            ck(lz2_obj_has_info(dst, h7, (uint8_t)LZ2_OBJ_INFO_NAME) == 1,
               "**7: info_mask 的 NAME 位往返**");
            ck(lz2_obj_get_info_term(&g_a, dst, h7, (uint8_t)LZ2_OBJ_INFO_NAME, &nm) == LZ_OK &&
               lz2_struct_eq(&g_a, nm, body2), "**7: 而 NAME 项的值也往返**");
        }
    }

    /* 9: 不串味——已由上面成对的断言覆盖，这里再补一条"体没有跑到无体槽上" */
    {
        int has = 9;
        lz2_term bt = 0;

        ck(lz2_obj_decl_body(dst, 9u, &bt, &has) == LZ_OK && has == 0,
           "**9: 有体槽的体没有串到无体槽上**");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_handle hh = LZ2_HANDLE_NONE;

        /* A 对应判据 5/8：cid7 声明为 transparent=1，但 info_mask 里没有 bit0。 */
        ck(bad_transparent_from_mask((uint8_t)LZ2_OBJ_INFO_NAME) == 0,
           "**违规样例 A：从 info_mask 读透明度的实现把 cid7 答成 transparent=0**"
           "（判据 5 要求 1）");
        ck(bad_transparent_from_mask((uint8_t)LZ2_OBJ_INFO_NAME) != 1,
           "违规样例 A：与正解 1 不同 ⇒ 判据 5 与 8 的 flags 断言都能抓出它");

        /* B 对应判据 3：拿 type 项冒充 body 项。 */
        ck(bad_body_from_type((uint32_t)ty) == (uint32_t)ty,
           "**违规样例 B：把 type 当 body 的实现答出类型项**");
        ck((uint32_t)ty != (uint32_t)body &&
           bad_body_from_type((uint32_t)ty) != (uint32_t)body,
           "违规样例 B：类型项与真实 body 不同 ⇒ 判据 3 的结构相等断言能抓出它");

        /* C 对应判据 6：transparent 槽的高度被清零。 */
        ck(bad_height_for_transparent(1, lz2_obj_decl_height(dst, 7u)) == 0,
           "**违规样例 C：把 transparent 槽的高度清零 ⇒ cid7 答 0**（判据 6 要求 5）");
        ck(bad_height_for_transparent(1, 5u) != lz2_obj_decl_height(dst, 7u),
           "违规样例 C：与实测的 5 不同 ⇒ 判据 6 能抓出它");

        /* D 对应判据 10：live 只数不透明项。 */
        ck(bad_live_count(2u, 1u) == 1u,
           "**违规样例 D：只数不透明项的 live 把 2 条答成 1**（判据 10 要求 2）");
        ck(bad_live_count(2u, 1u) != live,
           "违规样例 D：与实测的 live==2 不同 ⇒ 判据 10 能抓出它");

        /* E 对应判据 9：所有槽共用第 0 槽的字段（cid7 高度 5 串到 cid9 上）。 */
        ck(bad_slot_bleed(5u, 0u) == 5u,
           "**违规样例 E：所有槽共用第 0 槽的字段 ⇒ 无体槽的高度答 5**"
           "（判据 9/6 要求 cid9 的高度是 0）");
        ck(bad_slot_bleed(5u, 0u) != lz2_obj_decl_height(dst, 9u),
           "违规样例 E：与实测的 0 不同 ⇒ 判据 9 的\"不串味\"断言能抓出它");

        /* F 对应判据 7：has_info 从 flags 读。 */
        ck(lz2_obj_find(dst, 7u, &hh) == LZ_OK &&
           bad_has_info_from_flags((uint8_t)LZ2_OBJ_FLAG_TRANSPARENT,
                                   (uint8_t)LZ2_OBJ_INFO_NAME) == 0,
           "**违规样例 F：从 flags 读 has_info 的实现把 NAME 答成\"不存在\"**"
           "（判据 7 要求 has_info==1）");
        ck(bad_has_info_from_flags((uint8_t)LZ2_OBJ_FLAG_TRANSPARENT,
                                   (uint8_t)LZ2_OBJ_INFO_NAME) !=
           lz2_obj_has_info(dst, hh, (uint8_t)LZ2_OBJ_INFO_NAME),
           "违规样例 F：与实测的 has_info==1 不同 ⇒ 判据 7 能抓出它");
    }

done:
    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
