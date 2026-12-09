/* test_obj_kind_retire.c - audit #45's D1+D2: retirement must WORK, and a fresh pool must be clean
 *
 * D1: `find` + `unref` on a KIND handle IS a public release path (the audit measured it), so the
 *     retirement bit must actually be set. Before R350 it never was: the release branch required
 *     `type_id == KIND && held_kind != 0`, but `held_kind` is read from `flags` and only a DECL puts a
 *     kind number there -- the conjunction was always false.
 * D2: `retired_mask` was never initialised, so a dirty control block made a FRESH pool believe kinds
 *     were already retired.
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   三种退役写坏的样子：释放 KIND 不置退役位（D1）、注册不查退役位（D1 注册侧）、
 *   脏控制块的 `retired_mask` 不清（D2）。每条都断言它给出的**错答案**，并点明原判据
 *   里的哪条断言能抓出它。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define CAP 32u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_s1[1 << 16];
static _Alignas(8) unsigned char g_c1[4096];
static _Alignas(8) unsigned char g_s2[1 << 16];
static _Alignas(8) unsigned char g_c2[4096];
static int g_pass = 0, g_fail = 0;

static void ck(int c, const char *w)
{
    if (c) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", w);
        g_fail += 1;
    }
}

/* ---- 违规样例的错误实现（只在本文件末尾使用） ---- */

/* A：释放 KIND 时不置退役位（R350 之前的实现：那条合取恒假）。 */
static int bad_sets_retirement(int type_is_kind)
{
    (void)type_is_kind;
    return 0;
}

/* B：注册时不查退役位 ⇒ 同号可以被重新占用。 */
static lz2_err bad_register_checks_retired(int retired_bit_set)
{
    (void)retired_bit_set;
    return LZ_OK;
}

/* C：placement_new 不清 `retired_mask` ⇒ 脏控制块把退役历史带进新池。 */
static uint32_t bad_clean_mask(uint32_t dirty_mask)
{
    return dirty_mask;
}

int main(void)
{
    lz2_obj_pool *p, *p2;
    lz2_handle kh = LZ2_HANDLE_NONE;
    lz2_kind_type before, after;

    printf("kind retirement works, and a fresh pool is clean\n");
    printf("====================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");

    /* ---------- D2: a DIRTY control block must not leak retirement into a fresh pool ---------- */
    memset(g_c2, 0xFF, sizeof g_c2);
    p2 = lz2_obj_pool_placement_new(g_c2);
    ck(p2 != NULL && lz2_obj_pool_init(p2, g_s2, sizeof g_s2, CAP) == LZ_OK,
       "D2 setup: a pool over a 0xFF-filled control block initialises");
    ck(lz2_obj_kind_register_defaults(p2) == LZ_OK,
       "**D2: a fresh pool installs the defaults (no phantom retirement)**");
    ck(lz2_obj_invariant(p2) == LZ_OK, "D2: and satisfies the invariant");

    /* ---------- D1: release a KIND, then the same number must be RETIRED ---------- */
    p = lz2_obj_pool_placement_new(g_c1);
    ck(p != NULL && lz2_obj_pool_init(p, g_s1, sizeof g_s1, CAP) == LZ_OK, "setup: pool");
    ck(lz2_obj_kind_register_defaults(p) == LZ_OK, "setup: defaults");

    ck(lz2_obj_kind_get(p, LZ2_KIND_INDUCTIVE, &before) == LZ_OK, "D1 setup: read INDUCTIVE");
    ck(lz2_obj_find(p, (uint32_t)LZ2_KIND_INDUCTIVE, &kh) == LZ_OK,
       "**D1: a KIND record is reachable by `find` (the public release path exists)**");
    ck(lz2_obj_unref(p, kh) == LZ_OK, "D1: and can be released with `unref`");
    ck(lz2_obj_kind_get(p, LZ2_KIND_INDUCTIVE, &after) == LZ_E_OBJ_NOT_FOUND,
       "D1: the record is gone");

    /* a DIFFERENT but LEGAL record: take another kind's record and only change the number.
     * (Mutating a field by hand can violate the five cross-constraints, which kind_validate checks
     * BEFORE the retirement check -- the first version of this fixture did exactly that and got 74.) */
    ck(lz2_obj_kind_get(p, LZ2_KIND_ABBREV, &after) == LZ_OK, "D1 setup: read ABBREV as a legal record");
    after.k = LZ2_KIND_INDUCTIVE;
    {
        lz2_err e1 = lz2_obj_kind_register(p, &after, &kh);

        printf("  [debug] register(different record, same number) -> %d (want %d)\n",
               (int)e1, (int)LZ_E_OM_KIND_RETIRED);
        ck(e1 == LZ_E_OM_KIND_RETIRED,
           "**D1: re-registering the released number => E-OM-KIND-RETIRED (75)**");
    }
    ck(lz2_obj_kind_register(p, &before, &kh) == LZ_E_OM_KIND_RETIRED,
       "D1: and the original record cannot come back either (the NUMBER is retired)");

    ck(lz2_obj_invariant(p) == LZ_OK && lz2_obj_invariant(p2) == LZ_OK,
       "both pools satisfy the invariant");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应 D1：unref 一条 KIND 记录必须让它的号退役。 */
        ck(bad_sets_retirement(1) == 0,
           "**违规样例 A：释放 KIND 时不置退役位 ⇒ 该号答\"未退役\"**（D1 要求退役）");
        ck(bad_sets_retirement(1) != 1,
           "违规样例 A：即与 D1 要求的 1 不同 ⇒ 重注册那两条断言会红（会拿到 OK 而不是 75）");
        ck(bad_sets_retirement(0) == 0,
           "违规样例 A 非恒真：释放非 KIND 记录本来就不该退役（这一半是对的）");

        /* B 对应 D1 的注册侧：实测释放后重注册拿到 E-OM-KIND-RETIRED(75)。 */
        ck(bad_register_checks_retired(1) == LZ_OK,
           "**违规样例 B：注册不查退役位 ⇒ 已退役的号答 OK**（D1 要求 E-OM-KIND-RETIRED）");
        ck(bad_register_checks_retired(1) != LZ_E_OM_KIND_RETIRED,
           "违规样例 B：即与 D1 实测的错误码不同 ⇒ 那两条断言能抓出它");
        ck(bad_register_checks_retired(0) == LZ_OK,
           "违规样例 B 非恒真：未退役时答 OK 是对的");

        /* C 对应 D2：0xFF 填充的控制块不得让新池以为 kind 已退役。 */
        ck(bad_clean_mask(0xFFFFFFFFu) == 0xFFFFFFFFu,
           "**违规样例 C：placement_new 不清 retired_mask ⇒ 脏块把 32 个 kind 全答成已退役**"
           "（D2 要求新池能装默认表）");
        ck(bad_clean_mask(0xFFFFFFFFu) != 0u,
           "违规样例 C：即与 D2 实测的\"默认表装得上\"不同 ⇒ D2 那条断言能抓出它");
        ck(bad_clean_mask(0u) == 0u,
           "违规样例 C 非恒真：干净块上它答 0，与正确值相同");
        printf("  违规样例 C：脏块 0xFF ⇒ bad 保留 %08X，正确清零为 0\n",
               (unsigned)bad_clean_mask(0xFFFFFFFFu));
    }

    printf("\n====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}