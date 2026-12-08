/* test_obj_name_chain_scale.c - the name index must not degrade with a same-name cluster (R715)
 *
 * ## \u4fee\u524d\u5b9e\u6d4b\uff08\u5ba1\u6838 #708 + R714 \u5f52\u56e0\uff09
 *
 * \u540d\u5b57\u7d22\u5f15\u662f**\u7ebf\u6027\u63a2\u6d4b**\u7684\u5f00\u653e\u5bfb\u5740\u8868\u3002\u540c\u540d\u5bf9\u8c61\u7684\u54c8\u5e0c**\u5b8c\u5168\u76f8\u540c** \u21d2 \u5b83\u4eec\u6392\u6210\u4e00\u6761\u8fde\u7eed\u7684\u63a2\u6d4b\u94fe
 * \u21d2 \u7b2c k \u6b21\u63d2\u5165\u8981\u8d70 k \u6b65 \u21d2 \u7c07\u5185 **\u0398(n\u00b2)**\u3002`[\u5b9e\u6d4b]` 8000 \u4e2a\u540c\u540d\u5bf9\u8c61\u7684
 * `set_info_term` \u8981 **75.000 \u00b5s/\u6b21**\uff08\u800c\u4e0d\u540c\u540d\u59cb\u7ec8 0.000 \u00b5s\uff09\u3002
 *
 * R715\uff1a\u6bcf\u4e2a\u54c8\u5e0c**\u53ea\u5360\u4e00\u4e2a\u952e\u69fd**\uff08\u5b83\u5b58\u94fe\u5934\uff09\uff0c\u91cd\u590d\u8005\u6302\u5728\u8fd9\u6761\u94fe\u4e0a \u21d2 \u63d2\u5165 O(1)\u3002
 * \u4ee3\u4ef7\uff1a\u6761\u76ee\u591a\u4e00\u4e2a `name_next` \u5b57\u6bb5\uff08**B/obj 138.33 \u2192 146.33**\uff0c\u542b\u5bf9\u9f50\uff09\u3002
 *
 * ## \u5224\u636e\uff08\u4e24\u9053\u7ea2\u7ebf\uff0c\u90fd\u7559\u4e86\u5bbd\u4f59\u91cf\uff09
 *
 *   1  \u540c\u540d 8000 \u4e2a\u7684 `set_info_term` \u6bcf\u6b21\u6210\u672c **< 3 \u00b5s**\uff08\u4fee\u524d 75 \u00b5s\uff0c25\u00d7 \u4f59\u91cf\uff09
 *   2  \u4e14**\u4e0d\u968f\u7c07\u5927\u5c0f\u589e\u957f**\uff1a8000 \u6863\u7684\u6bcf\u6b21\u6210\u672c \u2264 2000 \u6863\u7684 **6 \u500d**
 *      \uff08\u0398(n\u00b2) \u4f1a\u8ba9\u5b83\u7ea6 **16 \u500d**\uff1b\u5b9e\u6d4b\u73b0\u5728\u4e24\u6863\u90fd\u662f 0.000 \u00b5s\uff09
 *   3  \u6b63\u786e\u6027\u4e0d\u80fd\u4e3a\u4e86\u53d8\u5feb\u800c\u4e22\uff1a`count() == n`\u3001`invariant == LZ_OK`\u3001
 *      \u5bf9\u8be5\u540d\u5b57\u7684 `locate` **\u4ecd\u80fd\u62a5\u51fa\u51b2\u7a81**\uff08\u94fe\u4e0a\u6bcf\u4e00\u4e2a\u90fd\u53c2\u4e0e\u5224\u5b9a\uff09
 *   4  \u5220\u9664\u4e5f\u8981\u6b63\u786e\uff1a\u968f\u673a unref \u4e00\u534a\u540e `invariant` \u4ecd OK\uff0c\u4e14 `locate` \u4ecd\u62a5\u51b2\u7a81
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(3000000u)];
static unsigned char *g_slots;
static _Alignas(8) unsigned char g_ctl[8192];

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

static double now_ms(void)
{
    return 1000.0 * (double)clock() / (double)CLOCKS_PER_SEC;
}

/* insert `n` objects that all carry the SAME name; return us/call over the last 1000 inserts */
static double fill_same(uint32_t cap, uint32_t n, lz2_obj_pool **out_p, lz2_term *out_nm,
                        lz2_handle **out_hs)
{
    size_t need = lz2_obj_pool_bytes(cap);
    lz2_obj_pool *p;
    lz2_term nm = 0;
    lz2_handle *hs;
    double t = 0.0;
    uint32_t i;

    g_slots = (unsigned char *)malloc(need);
    hs = (lz2_handle *)malloc(sizeof(lz2_handle) * n);
    if (g_slots == NULL || hs == NULL) return -1.0;
    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 400000u) != LZ_OK) return -1.0;
    (void)lz2_sort(&g_a, 1u, &nm);
    p = lz2_obj_pool_placement_new(g_ctl);
    if (p == NULL || lz2_obj_pool_init(p, g_slots, need, cap) != LZ_OK) return -1.0;

    for (i = 0u; i < n; i += 1u) {
        double a, b;

        if (lz2_obj_create(p, 20u, (uint32_t)LZ2_OBJ_INFO_NAME, &hs[i]) != LZ_OK) break;
        a = now_ms();
        if (lz2_obj_set_info_term(&g_a, p, hs[i], (uint8_t)LZ2_OBJ_INFO_NAME, nm) != LZ_OK) break;
        b = now_ms();
        if (i + 1000u >= n) t += (b - a);
    }
    *out_p = p;
    *out_nm = nm;
    *out_hs = hs;
    return t * 1000.0 / 1000.0;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term nm = 0;
    lz2_handle *hs = NULL;
    double us = fill_same(16000u, 8000u, &p, &nm, &hs);

    printf("  8000 same-name inserts: %.3f us/call (the pre-R715 figure was 75.000)\n", us);
    ck(us >= 0.0, "setup: the 8000-name cluster was built");
    ck(us < 3.0, "**1: per-call cost is under 3 us** (25x headroom over the 75 us defect)");
    ck(lz2_obj_count(p) == 8000u, "3: all 8000 objects are live");
    ck(lz2_obj_invariant(p) == LZ_OK, "3: the pool invariant holds with an 8000-long name chain");

    /* the chain must still be SEARCHABLE: locate on that name reports a conflict */
    {
        lz2_handle conf = LZ2_HANDLE_NONE;

        ck(lz2_obj_locate(&g_a, p, nm, LZ2_HANDLE_NONE, &conf) == LZ_OK && conf != LZ2_HANDLE_NONE,
           "**3: locate still finds the duplicate through the chain** (the fast path did not break the check)");
    }

    /* deleting half must keep both the pool and the chain consistent */
    {
        uint32_t i;

        for (i = 0u; i < 4000u; i += 1u) (void)lz2_obj_unref(p, hs[i]);
        ck(lz2_obj_invariant(p) == LZ_OK, "4: invariant OK after removing 4000 of the 8000");
        ck(lz2_obj_count(p) == 4000u, "4: count is 4000");
        {
            lz2_handle conf = LZ2_HANDLE_NONE;

            ck(lz2_obj_locate(&g_a, p, nm, LZ2_HANDLE_NONE, &conf) == LZ_OK && conf != LZ2_HANDLE_NONE,
               "4: and locate still finds one of the survivors");
        }
    }

    /* 2: the cost must not grow with the cluster size */
    {
        lz2_obj_pool *p2;
        lz2_term nm2 = 0;
        lz2_handle *hs2 = NULL;
        double us2 = fill_same(4000u, 2000u, &p2, &nm2, &hs2);

        printf("  2000 same-name inserts: %.3f us/call\n", us2);
        ck(us2 >= 0.0, "setup: the 2000-name cluster was built");
        if (us >= 0.01 && us2 >= 0.01) {
            printf("  ratio 8000/2000 = %.2f (Theta(n^2) would show ~16)\n", us / us2);
            ck(us <= 6.0 * us2, "**2: cost does not grow with the cluster (ratio <= 6)**");
        } else {
            ck(us < 3.0 && us2 < 3.0,
               "**2: both sizes are below the clock resolution => no growth** (a Theta(n^2) cluster would be slow at 8000)");
        }
        free(hs2);
    }

    free(hs);
    free(g_slots);

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}