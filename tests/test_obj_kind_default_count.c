/* test_obj_kind_default_count.c - the default kind table has a fixed, reported size
 *
 * ## Why this exists
 *
 * `lz2_obj_kind_default_count` is the only public function in `obj.h` that no criterion
 * called. It reports how many records the built-in kind table holds, and
 * `lz2_obj_kind_register_defaults` installs exactly that many -- so the number is a
 * contract between two public functions, and nothing was checking it.
 *
 * ## What is pinned
 *
 *   1  the count is positive
 *   2  the count is stable across calls (it is a property of the table, not of a pool)
 *   3  the count matches what `register_defaults` actually installs into a fresh pool
 *   4  registering twice into the same pool is refused rather than silently duplicating
 *
 * Assertion 3 is the one that matters: it ties the reported number to observable
 * behaviour instead of trusting the literal 13.
 */
#include "obj.h"

#include <stdio.h>

#define NCAP 64u

static _Alignas(8) unsigned char g_ctl[16384];
static _Alignas(16) unsigned char g_slots[LZ2_ARENA_MIN(40000u)];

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

int main(void)
{
    lz2_obj_pool *p;
    uint32_t n1, n2;
    uint32_t live_after = 0u;
    uint32_t live_again = 0u;
    lz2_err e1, e2;

    n1 = lz2_obj_kind_default_count();
    n2 = lz2_obj_kind_default_count();
    ck(n1 > 0u, "**1: 默认表非空**");
    ck(n1 == n2, "**2: 计数是表属性，跨调用稳定**");

    p = lz2_obj_pool_placement_new(g_ctl);
    if (p == NULL) return 2;
    if (lz2_obj_pool_init(p, g_slots, sizeof g_slots, NCAP) != LZ_OK) return 2;

    e1 = lz2_obj_kind_register_defaults(p);
    ck(e1 == LZ_OK, "3: 默认表可以装进一个空池");
    (void)lz2_obj_survey(p, NULL, NULL, &live_after, NULL);
    ck(live_after == n1,
       "**3: 实际装进去的条数 == 报出的条数**（不信任字面量 13）");

    e2 = lz2_obj_kind_register_defaults(p);
    ck(e2 != LZ_OK, "**4: 第二次安装被拒，不静默重复**");
    (void)lz2_obj_survey(p, NULL, NULL, &live_again, NULL);
    ck(live_again == live_after, "4: 且池里的对象数没有增加");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
