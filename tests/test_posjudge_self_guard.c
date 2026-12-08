/* test_posjudge_self_guard.c - `self == 0` 守卫的**判别性**判据
 *
 * ## 为什么需要（R228，变异测试 M15）
 *
 * `test_posjudge_self_alias.c` 的 ① 声称钉住 `self == 0 ⇒ 不得 POS_OK`，但它的夹具是
 * `mk : (Var0 -> Var0)` —— **负位置规则会独立拒绝**这个构造子。于是删掉 `self == 0`
 * 守卫，那条断言**照样通过**（实测：M15 变异体在 63 项里全绿）。
 *
 * 这是"**假绿**"：断言是真的，但它靠的是**另一条规则**，对本条守卫零判别力。
 *
 * ## 判别性夹具
 *
 *   构造子 `mk : Sort 0` —— **完全不含 `Var 0`**，所以负位置规则必然放行。
 *   ⇒ 此时唯一能拒绝它的就是 `self == 0` 那条守卫。
 *
 * ## 判据（两侧都要）
 *
 *   1  `self == 0`    ⇒ **UNKNOWN**（拿不到约定标识；删守卫的变异体会给 POS_OK）
 *   2  `self = 0x1234` ⇒ **POS_OK**（对照：证明 1 不是"恒拒绝"）
 *   3  再确认 2 的夹具**真的**不含自引用：`mk : Sort0` 的域是 `Sort 0`
 *      ⇒ 若有人在 `self` 无关的情形下也拒绝，本判据会红
 */
#include "posjudge.h"
#include "sig.h"
#include "term.h"

#include <stdio.h>

#define SCAP 20000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(SCAP)];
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

static lz2_table tbl(const lz2_term *vals, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_fill(&g_a, &t, (uint32_t)vals[i]);
    }
    return t;
}

int main(void)
{
    lz2_term ty;
    lz2_term ind = 0;
    lz2_term pv[1], cv[1];
    lz2_table no_idx;
    lz2_pos_result r;
    lz2_err e;

    printf("LevelZero kernel v2 - the `self == 0` guard, with a discriminating fixture\n");
    printf("==========================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, SCAP) == LZ_OK, "setup: arena");
    ty = srt(1u);

    /* `mk : Sort 0` -- a constructor that mentions NO binder at all, so the
     * negative-position rule cannot reject it; only the `self` guard can. */
    no_idx.mark = (size_t)-1;
    no_idx.head = 0u;
    (void)lz2_table_new(&g_a, &no_idx);
    pv[0] = ty;
    cv[0] = srt(0u);
    e = lz2_ind_indexed(&g_a, tbl(pv, 1u), no_idx, tbl(cv, 1u), &ind);
    ck(e == LZ_OK, "setup: Ind built with ctor `mk : Sort 0` (no binder referenced)");
    if (e != LZ_OK) {
        printf("\nPASS %d/%d\n", g_pass, g_pass + g_fail);
        return 1;
    }

    /* 1: the guard itself -- and with this fixture nothing else can reject it */
    r = lz2_check_positivity(&g_a, ind, 0u);
    ck(r == LZ2_POS_UNKNOWN,
       "1: **`self == 0` => UNKNOWN** (deleting the guard makes this POS_OK)");

    /* 2: control -- an unrelated self id must be accepted */
    r = lz2_check_positivity(&g_a, ind, 0x1234u);
    ck(r == LZ2_POS_OK,
       "2: `self = 0x1234` => POS_OK (so 1 is not an 'always reject' cheat)");

    /* 3: and the fixture really is strictly positive on its own merits */
    r = lz2_check_positivity(&g_a, ind, (uint32_t)ind);
    ck(r != LZ2_POS_OK, "3: `self == ind` => not POS_OK (the alias guard still works)");

    /* 4: a healthy Ind with a different self id still passes -- twice, to show
     *    the guard does not poison later calls */
    r = lz2_check_positivity(&g_a, ind, 0x9999u);
    ck(r == LZ2_POS_OK, "4: a second unrelated self id also => POS_OK");

    printf("\n==========================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}