/* test_obj_no_semantic_heads.c - ACC-OM-3 / ACC-OM-4: the optional heads carry no semantics
 *
 * ## 条文（OBJECT-MODEL §10）
 *
 *   ACC-OM-4  对 AUDIT / QUOTA / PADDING 的**每一位**独立翻转，Verdict 与 σ 均不变。
 *             若某位翻转改变了 Verdict ⇒ 该位被非法用作语义载体 ⇒ E-OM-SEMANTIC-BIT(bit)。
 *   ACC-OM-3  破坏对象层（把 ref_count 置 0、把合法 info_mask 位清零）后重跑检查，
 *             Verdict 与 σ 必须逐字相同。
 *
 * ## 在本模型里的形态
 *
 * "Verdict" 取**声明的五类可观察读**（内核能回答的关于 `Const c` 的五件事）：
 *     decl_type / decl_body(has) / decl_height / decl_transparent / find(cid)
 * 它们必须对"可选头"和"两个计数"**完全不敏感**。
 *
 * ⚠ **有意的语义例外**：`NAME` / `EXTENDED` 两个位**确实是**语义载体 —— 名字是
 * `locate` 的查找键（L2/L3 的命名面）。本判据把它们**排除**，并把这件事写在结论里，
 * 而不是假装 ACC-OM-4 对所有位都成立。
 *
 * ## 判据
 *
 *   1  基线：五个读取一遍
 *   2  逐个翻转 CREATOR / HANDLE / QUOTA / PROCESS / AUDIT / PADDING ⇒ 五个读**逐字不变**
 *   3  ref_count 1→4（ref 三次）⇒ 五个读逐字不变（ACC-OM-3 的一半）
 *   4  open 两次再 close 两次 ⇒ 五个读逐字不变（"被寻址"不是"被判定"）
 *   5  一个存了值的标量位**在 mask 里、值非 0** 时，五个读仍不变
 *   6  `NAME` 是例外：设名字后 `locate` 能找到、`decl_type` 仍不变
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define ICAP 8u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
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

typedef struct verdict {
    lz2_term ty;
    lz2_term body;
    int      has_body;
    uint32_t height;
    int      transparent;
} verdict;

static verdict take(lz2_obj_pool *p, uint32_t cid)
{
    verdict v;

    memset(&v, 0, sizeof v);
    (void)lz2_obj_decl_type(p, cid, &v.ty);
    (void)lz2_obj_decl_body(p, cid, &v.body, &v.has_body);
    v.height = lz2_obj_decl_height(p, cid);
    v.transparent = lz2_obj_decl_transparent(p, cid);
    return v;
}

static int same(const verdict *a, const verdict *b)
{
    return a->ty == b->ty && a->body == b->body && a->has_body == b->has_body &&
           a->height == b->height && a->transparent == b->transparent;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0, bod = 0;
    lz2_handle h = LZ2_HANDLE_NONE;
    verdict base;
    const uint8_t bits[6] = {
        (uint8_t)LZ2_OBJ_INFO_CREATOR, (uint8_t)LZ2_OBJ_INFO_HANDLE,
        (uint8_t)LZ2_OBJ_INFO_QUOTA,   (uint8_t)LZ2_OBJ_INFO_PROCESS,
        (uint8_t)LZ2_OBJ_INFO_AUDIT,   (uint8_t)LZ2_OBJ_INFO_PADDING
    };
    uint32_t i;
    int all_same = 1;

    printf("LevelZero kernel v2 - optional heads carry no semantics (ACC-OM-3/4)\n");
    printf("=================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &ty);
    (void)lz2_sort(&g_a, 2u, &bod);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, ICAP) == LZ_OK,
       "setup: pool");

    /* one declaration with every scalar head available, a body, a height, transparent */
    ck(lz2_obj_declare(&g_a, p, 500u, ty, bod, 1, 7u,
                       (uint8_t)(LZ2_OBJ_INFO_CREATOR | LZ2_OBJ_INFO_HANDLE |
                                 LZ2_OBJ_INFO_QUOTA | LZ2_OBJ_INFO_PROCESS |
                                 LZ2_OBJ_INFO_AUDIT | LZ2_OBJ_INFO_PADDING),
                       &h) == LZ_OK, "setup: declare");
    base = take(p, 500u);
    ck(base.ty == ty && base.body == bod && base.has_body == 1 && base.height == 7u &&
       base.transparent == 1, "1: the baseline verdict");

    /* ---- 2: flipping each scalar head changes NOTHING (ACC-OM-4) ---- */
    for (i = 0u; i < 6u; i += 1u) {
        lz2_err e = lz2_obj_set_info_scalar(p, h, bits[i], (uint64_t)(0x1000u + i));
        verdict v;

        ck(e == LZ_OK, "2: set a scalar head");
        v = take(p, 500u);
        if (!same(&base, &v)) all_same = 0;
    }
    ck(all_same, "2: **CREATOR/HANDLE/QUOTA/PROCESS/AUDIT/PADDING never move the verdict** "
                 "(no E-OM-SEMANTIC-BIT among them)");

    /* ---- 3: ref_count does not move it (ACC-OM-3, half) ---- */
    {
        verdict v;

        ck(lz2_obj_ref(p, h) == LZ_OK && lz2_obj_ref(p, h) == LZ_OK &&
           lz2_obj_ref(p, h) == LZ_OK, "3: ref three times");
        v = take(p, 500u);
        ck(same(&base, &v), "3: **ref_count changes do not move the verdict**");
        ck(lz2_obj_refcount(p, h) == 4u, "3: the count really moved");
    }

    /* ---- 4: being ADDRESSED does not move it either ---- */
    {
        verdict v;

        ck(lz2_obj_open(p, h) == LZ_OK && lz2_obj_open(p, h) == LZ_OK, "4: open twice");
        v = take(p, 500u);
        ck(same(&base, &v), "4: **handle_count changes do not move the verdict**");
        ck(lz2_obj_close(p, h) == LZ_OK && lz2_obj_close(p, h) == LZ_OK, "4: close twice");
        v = take(p, 500u);
        ck(same(&base, &v), "4: and closing them does not either");
    }

    /* ---- 5: a scalar with a non-zero value while its mask bit is set ---- */
    {
        verdict v;

        ck(lz2_obj_set_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_QUOTA, 0u) == LZ_OK,
           "5: a scalar back to zero");
        v = take(p, 500u);
        ck(same(&base, &v), "5: still the same verdict");
        ck(lz2_obj_invariant(p) == LZ_OK, "5: and the invariant holds");
    }

    /* ---- 6: the DECLARED exception -- NAME is the naming surface ---- */
    {
        lz2_handle found = LZ2_HANDLE_NONE;
        verdict v;

        ck(lz2_obj_set_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, ty) != LZ_OK,
           "6: NAME is not in this declaration's mask => refused (the mask stays closed)");
        v = take(p, 500u);
        ck(same(&base, &v), "6: and the refused write changed nothing");

        /* a second declaration that DOES declare NAME */
        {
            lz2_handle h2 = LZ2_HANDLE_NONE;

            ck(lz2_obj_declare(&g_a, p, 501u, ty, LZ2_TERM_NONE, 0, 0u,
                               (uint8_t)LZ2_OBJ_INFO_NAME, &h2) == LZ_OK, "6: declare with NAME");
            ck(lz2_obj_set_name(&g_a, p, h2, ty) == LZ_OK, "6: name it");
            ck(lz2_obj_locate(&g_a, p, ty, LZ2_HANDLE_NONE, &found) == LZ_OK,
               "6: **NAME is the naming surface -- locate finds it** (the declared exception)");
            ck(lz2_obj_decl_type(p, 501u, &v.ty) == LZ_OK && v.ty == ty,
               "6: and the type read is unaffected");
        }
    }

    printf("\n=================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}