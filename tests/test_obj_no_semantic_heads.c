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
 *  **有意的语义例外**：`NAME` / `EXTENDED` 两个位**确实是**语义载体 —— 名字是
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
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   · `bad_decl_type_from_quota` —— `decl_type` 读成 QUOTA 标量（可选头被当成语义载体）
 *     ⇒ 判据 2 的"翻转 QUOTA 后 verdict 不变"抓它；
 *   · `bad_decl_height_from_refcount` —— 高度读成 ref_count ⇒ 判据 3 的 ref×3 抓它；
 *   · `bad_transparent_from_handle_count` —— 透明度被 handle_count 左右 ⇒ 判据 4 的
 *     open×2 抓它（"被寻址"不是"被判定"）；
 *   · `bad_set_term_ignores_mask` —— 写项时不查声明里的 info_mask ⇒ 判据 6 第一行的
 *     "NAME is not in this declaration's mask => refused" 抓它。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：把可选头 QUOTA 的标量值当成本对象的类型（可选头被用作语义载体）。
 * 返回值是 `decl_type` 的答案：QUOTA 有值时答 QUOTA，否则答真类型。 */
static uint32_t bad_decl_type_from_quota(uint32_t ty, uint32_t quota)
{
    return (quota != 0u) ? quota : ty;
}

/* 错误 B：把 ref_count 当成声明高度。 */
static uint32_t bad_decl_height_from_refcount(uint32_t refcount)
{
    return refcount;
}

/* 错误 C：把"被 open 过"当成不透明 —— 透明度被 handle_count 左右。
 * 返回 `decl_transparent` 的答案：只要还有未结束的 open 就答 0。 */
static int bad_transparent_from_handle_count(int declared_transparent, uint32_t handle_count)
{
    return (handle_count != 0u) ? 0 : declared_transparent;
}

/* 错误 D：写项时不查声明的 info_mask（"没声明的头也能写"）⇒ 判据 6 第一行的
 * "NAME is not in this declaration's mask => refused" 抓它。 */
static lz2_err bad_set_term_ignores_mask(int bit_in_mask)
{
    (void)bit_in_mask;                       /* 缺陷：掩码从不被查 */
    return LZ_OK;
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

    printf("optional heads carry no semantics (ACC-OM-3/4)\n");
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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：判据 2 —— 可选标量头 QUOTA 被当成类型。 */
        ck(bad_decl_type_from_quota(ty, 0x1002u) == 0x1002u,
           "**违规样例 A：读 QUOTA 的 decl_type 把类型答成 0x1002**（判据 2 抓它）");
        {
            lz2_term ot = 0;
            lz2_err ea = lz2_obj_decl_type(p, 500u, &ot);

            ck(ea == LZ_OK && ot == ty &&
               bad_decl_type_from_quota(ty, 0x1002u) != (uint32_t)ty,
               "违规样例 A：实测类型仍是声明里的 ty，错误实现答 QUOTA 的值 ⇒ "
               "判据 2 的 'never move the verdict' 能抓出它");
        }

        /* B：判据 3 —— ref_count 被当成高度（ref×3 之后 refcount == 4）。 */
        ck(bad_decl_height_from_refcount(4u) == 4u,
           "**违规样例 B：读 ref_count 的 height 在 ref×3 之后答 4**（判据 3 抓它）");
        ck(bad_decl_height_from_refcount(4u) != 7u &&
           lz2_obj_decl_height(p, 500u) == 7u,
           "违规样例 B：实测高度仍是 7，错误实现答 4 ⇒ 判据 3 能抓出它");

        /* C：判据 4 —— handle_count 左右透明度（open×2 之后 handle_count == 2）。 */
        ck(bad_transparent_from_handle_count(1, 2u) == 0,
           "**违规样例 C：看 handle_count 的透明度在 open×2 之后把\"可展开\"答成 0**"
           "（判据 4 抓它）");
        ck(lz2_obj_decl_transparent(p, 500u) == 1 &&
           bad_transparent_from_handle_count(1, 2u) != 1,
           "违规样例 C：实测开合两次之后仍 transparent=1，错误实现答 0 ⇒ 判据 4 能抓出它");
        ck(bad_transparent_from_handle_count(1, 0u) == 1,
           "违规样例 C 非恒真：没有被 open 时它答对了（这一半是对的）");

        /* D：判据 6 —— 写入点必须尊重声明里的 info_mask。 */
        ck(bad_set_term_ignores_mask(0) == LZ_OK,
           "**违规样例 D：不查 info_mask 的写者把未声明的 NAME 头答成 OK**"
           "（判据 6 第一行要求拒绝）");
        {
            lz2_err ed = lz2_obj_set_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, ty);

            ck(ed != LZ_OK && bad_set_term_ignores_mask(0) != ed,
               "违规样例 D：实测未声明的 NAME 头被拒（不是 LZ_OK），错误实现答 OK ⇒ "
               "判据 6 能抓出它");
        }
        ck(bad_set_term_ignores_mask(1) == LZ_OK,
           "违规样例 D 非恒真：已声明的位它照样答 OK（这一半是对的）");
    }

    printf("\n=================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}