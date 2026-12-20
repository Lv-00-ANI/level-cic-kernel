/* test_rewrite_construct_ind.c -- lz2_term_instantiate_levels must rewrite the
 * `Construct.ind` (family reference) field, not only its argument table.
 *
 * Regression: a template `Construct(Const(777)@{p1}, idx, args)` was rewritten
 * only in args; after substituting concrete level arguments the result still
 * carried the old level parameter in `ind`, so a scope-0 check failed.
 */
#include "term.h"
#include "level.h"

#include <stdio.h>
#include <string.h>

static int g_pass = 0, g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) g_pass += 1;
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN_EX(20000u, 4096u, 512u)];

int main(void)
{
    lz2_arena a;
    lz2_lvl p0 = 0u, p1 = 0u, lv = 0u;
    lz2_term s0 = LZ2_TERM_NONE, cind = LZ2_TERM_NONE;
    lz2_term ctor = LZ2_TERM_NONE, out = LZ2_TERM_NONE;
    lz2_term out_ind = LZ2_TERM_NONE, out_arg = LZ2_TERM_NONE;
    lz2_table at = {0u, 0u, NULL}, ot = {0u, 0u, NULL};
    lz2_lvl subs[2];
    lz2_lvl cin[1];
    uint32_t idx = 0u, nargs = 0u;
    lz2_err e;

    e = lz2_arena_init_ex(&a, g_buf, sizeof g_buf, 20000u, 4096u, 512u);
    ck(e == LZ_OK, "arena_init_ex");
    if (e != LZ_OK) return 1;
    ck(lz2_level_param(&a, 0u, &p0) == LZ_OK &&
       lz2_level_param(&a, 1u, &p1) == LZ_OK, "level params p0, p1");
    ck(lz2_sort(&a, p0, &s0) == LZ_OK, "Sort p0 argument");
    cin[0] = p1;
    ck(lz2_const_lvls(&a, (lz2_lscope){2u}, 777u, cin, 1u, &cind) == LZ_OK,
       "Const(777)@{p1} family reference");

    ck(lz2_table_new(&a, &at) == LZ_OK &&
       lz2_fill(&a, &at, (uint32_t)s0) == LZ_OK,
       "Construct args = [Sort p0]");
    ck(lz2_construct(&a, cind, 2u, at, &ctor) == LZ_OK,
       "Construct(Const(777)@{p1}, idx=2, [Sort p0])");

    subs[0] = 3u;
    subs[1] = 4u;
    e = lz2_term_instantiate_levels(&a, NULL, ctor, subs, 2u,
                                    (lz2_lscope){2u}, &out);
    ck(e == LZ_OK, "instantiate Construct template with [3,4]");

    ck(lz2_try_construct_idx(&a, out, &idx) == LZ_OK && idx == 2u,
       "Construct idx=2 is preserved");
    ck(lz2_try_construct_ind(&a, out, &out_ind) == LZ_OK,
       "Construct ind remains present");
    ck(lz2_const_level_count(&a, out_ind) == 1u &&
       lz2_const_level_get(&a, out_ind, 0u, &lv) == LZ_OK && lv == 4u,
       "Construct ind level param p1 -> 4 (the ind field was rewritten)");
    ck(lz2_try_construct_args(&a, out, &ot) == LZ_OK &&
       lz2_table_len_ex(&a, ot, &nargs) == LZ_OK && nargs == 1u &&
       lz2_table_get(&a, ot, 0u, (uint32_t *)&out_arg) == LZ_OK,
       "Construct args table is preserved");
    ck(lz2_try_sort_level(&a, out_arg, &lv) == LZ_OK && lv == 3u,
       "Construct arg Sort p0 -> Sort 3");
    ck(lz2_term_level_scope_check(&a, (lz2_lscope){0u}, out) == LZ_OK,
       "instantiated Construct has no remaining level params (scope 0 OK)");

    printf("rewrite Construct ind: %d passed, %d failed\n", g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
