/* test_obj_create_guards.c - `create` must reject KIND, and both entry points must validate the pool magic
 *                              (audit #708 D4/D5)
 *
 * ## D4\uff08\u4e2d\u4f4e\uff09\uff1a`create(KIND)` \u9020\u51fa**\u6ca1\u6709 kind \u53f7\u7684 kind**
 *
 * `[audit #708 \u5b9e\u6d4b]` `create(p, KIND, 0, &h)` \u21d2 `OK`\uff1b`kind_at` \u8fd4 `NONE`\uff1b`is_instance` \u4e3a\u771f\uff1b\u5e76\u4e14\u8fd8\u80fd `bind_instance`\u3002
 * kind \u53f7\u53ea\u80fd\u7531 `kind_register` \u5206\u914d\uff08\u5b83\u8d70 `allow_reserved`\uff09\u21d2 \u516c\u5f00\u7684 `create` \u62ff\u4e0d\u5230\u53f7\u5c31\u4e0d\u5e94\u9020\u8fd9\u4e2a\u5f62\u72b6\u3002
 *
 * ## D5\uff08\u4e2d\u4f4e\uff09\uff1a`create`/`bind_const` \u4e0d\u9a8c\u6c60\u9b54\u6570
 *
 * `[audit #708 \u5b9e\u6d4b]` \u5728\u4e00\u4e2a**\u4ece\u672a\u6210\u529f init** \u7684\u6c60\u4e0a\uff1a`create` \u8fd4 1\u3001`bind_const` \u8fd4 1\uff0c\u800c
 * `declare` / `kind_register_defaults` \u8fd4 255(INTERNAL)\u3002\u540c\u4e00\u79cd\u574f\u8f93\u5165\u62a5\u4e0d\u540c\u7684\u7801 \u21d2 \u8bfb\u4ee3\u7801\u7684\u4eba\u65e0\u6cd5\u76f8\u4fe1\u4efb\u4f55\u4e00\u4e2a\u3002
 *
 * ## \u5224\u636e
 *
 *   1  `create(p, KIND, ...)` \u21d2 **`LZ_E_BAD_REF`**\uff0c\u4e14 `count()` **\u4e0d\u53d8**\uff08\u62d2\u7edd\u53d1\u751f\u5728\u5206\u914d\u4e4b\u524d\uff0c\u4e0d\u6f0f\u69fd\uff09
 *   2  \u540c\u4e00\u4e2a\u6c60**\u4ecd\u53ef\u7528**\uff1a\u666e\u901a `create(p, 20, ...)` \u6210\u529f\uff0c`invariant` OK
 *   3  \u4ece\u672a init \u7684\u6c60\uff08\u96f6\u63a7\u5236\u5757\uff09\u4e0a `create` \u21d2 **`LZ_E_INTERNAL`**
 *   4  \u540c\u4e00\u4e2a\u574f\u6c60\u4e0a `bind_const` \u21d2 **`LZ_E_INTERNAL`**
 *   5  \u5bf9\u7167\uff1a\u540c\u4e00\u4e2a\u574f\u6c60\u4e0a `declare` \u4e5f\u662f `LZ_E_INTERNAL`\uff08\u5b83\u4e00\u76f4\u662f\u5bf9\u7684 \u2014\u2014 \u73b0\u5728\u4e09\u4e2a\u5165\u53e3\u4e00\u81f4\uff09
 */
#include "obj.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

#define POOL_CAP 16u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 15];
static _Alignas(8) unsigned char g_ctl[4096];
static _Alignas(8) unsigned char g_bad_ctl[4096];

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
    lz2_obj_pool *bad;
    lz2_term ty = 0, ind = 0;
    lz2_handle h = LZ2_HANDLE_NONE;
    uint32_t count_before;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;
    (void)lz2_sort(&g_a, 1u, &ty);
    (void)lz2_sort(&g_a, 2u, &ind);
    p = lz2_obj_pool_placement_new(g_ctl);
    if (p == NULL || lz2_obj_pool_init(p, g_slots, sizeof g_slots, POOL_CAP) != LZ_OK) return 2;

    /* ---- 1: KIND is reserved; `create` must refuse it ---- */
    count_before = lz2_obj_count(p);
    {
        lz2_err e = lz2_obj_create(p, (uint32_t)LZ2_OBJ_TYPE_KIND, 0u, &h);

        printf("  create(KIND): err=%d(%s) count %u -> %u\n", (int)e, lz2_err_name(e),
               (unsigned)count_before, (unsigned)lz2_obj_count(p));
        ck(e == LZ_E_BAD_REF, "**1: create(KIND) is refused with BAD_REF** (before R716 it returned OK)");
        ck(lz2_obj_count(p) == count_before,
           "1: **no slot was allocated** -- the refusal happens before the allocation");
    }

    /* ---- 2: the pool is still usable ---- */
    {
        ck(lz2_obj_create(p, 20u, 0u, &h) == LZ_OK, "2: a normal object can still be created");
        ck(lz2_obj_invariant(p) == LZ_OK, "2: and the invariant holds");
        (void)lz2_obj_unref(p, h);
    }

    /* ---- 3/4/5: a pool that never initialised must be refused by EVERY entry point ---- */
    memset(g_bad_ctl, 0, sizeof g_bad_ctl);
    bad = lz2_obj_pool_placement_new(g_bad_ctl);
    ck(bad != NULL, "setup: a zeroed control block (never successfully initialised)");
    {
        lz2_err ec = lz2_obj_create(bad, 20u, 0u, &h);
        lz2_err eb = lz2_obj_bind_const(&g_a, bad, 7u, ind, &h);
        lz2_err ed = lz2_obj_declare(&g_a, bad, 9u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h);

        printf("  bad pool: create=%d(%s) bind_const=%d(%s) declare=%d(%s)\n",
               (int)ec, lz2_err_name(ec), (int)eb, lz2_err_name(eb), (int)ed, lz2_err_name(ed));
        ck(ec == LZ_E_INTERNAL, "**3: create on a never-initialised pool => INTERNAL** (before R716: ARENA_FULL)");
        ck(eb == LZ_E_INTERNAL, "**4: bind_const on it => INTERNAL** (before R716: ARENA_FULL)");
        ck(ed == LZ_E_INTERNAL, "5: declare on it => INTERNAL (the control -- it was always right)");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}