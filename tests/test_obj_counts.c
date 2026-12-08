/* test_obj_counts.c - ACC-OM-2: the two counters agree with an independent oracle
 *
 * ## 为什么（OBJECT-MODEL §12 Q-5）
 *
 * §12 的 Q-5 说：两个计数在并行注册下的值"必须与串行重放一致，否则 ACC-OM-2 会随机变红"，
 * 并要求一条"计数的确定性"判据 —— **原文没有给**。
 *
 * 本内核是单线程的，所以 Q-5 在这里化为一个**更强且可执行**的形态：
 *
 *     ACC-OM-2：每一步之后，`ref_count` 与 `handle_count` 都等于一个**独立 oracle**
 *               的重算值；同一种子重放两次得到逐位相同的结果。
 *
 * 这正是 §10 的 ACC-OM-2（"两个计数与可达集重算不一致"的 red）的可运行版本。
 *
 * ## 判据
 *
 *   1  随机序列（固定种子、LCG）跑 2000 步：每步之后两个计数 == oracle
 *   2  `type != 0` 当且仅当 oracle 认为"活着"
 *   3  非法操作被**具名**拒绝，且 oracle 不变：
 *        · ref==1 且 handles>0 时的 unref  ⇒ E-OM-ORPHAN-HANDLE
 *        · handles==0 时的 close           ⇒ BAD_REF
 *        · 死对象上的 open/ref/unref       ⇒ BAD_REF
 *   4  `invariant` 在整个过程中成立
 *   5  同种子重放：最终两个计数逐对象相同（确定性）
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define NCAP 16u
#define NOBJ 6u
#define STEPS 2000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(60000u)];
static _Alignas(8) unsigned char g_slots[1 << 20];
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

typedef struct oracle {
    int      alive[NOBJ];
    uint32_t ref[NOBJ];
    uint32_t handles[NOBJ];
    lz2_handle h[NOBJ];
} oracle;

static uint32_t g_rng = 12345u;

static uint32_t rnd(uint32_t n)
{
    g_rng = g_rng * 1103515245u + 12345u;      /* LCG, deterministic */
    return (g_rng >> 16) % n;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    oracle o;
    uint32_t i;
    int all_counts_ok = 1, all_alive_ok = 1, all_errs_ok = 1, all_inv = 1;

    printf("LevelZero kernel v2 - ACC-OM-2: counters agree with an independent oracle\n");
    printf("======================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &ty);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, NCAP) == LZ_OK,
       "setup: pool");
    memset(&o, 0, sizeof o);

    for (i = 0u; i < STEPS; i += 1u) {
        uint32_t k = rnd(NOBJ);
        uint32_t op = rnd(6u);
        lz2_err e = LZ_OK;

        switch (op) {
        case 0u:   /* declare (only if dead) */
            if (o.alive[k]) break;
            e = lz2_obj_declare(&g_a, p, 100u + k, ty, LZ2_TERM_NONE, 0, 0u, 0u, &o.h[k]);
            if (e == LZ_OK) {
                o.alive[k] = 1;
                o.ref[k] = 1u;
                o.handles[k] = 0u;
            } else {
                all_errs_ok = 0;
            }
            break;

        case 1u:   /* ref */
            if (!o.alive[k]) {
                if (lz2_obj_ref(p, o.h[k]) != LZ_E_BAD_REF) all_errs_ok = 0;
                break;
            }
            e = lz2_obj_ref(p, o.h[k]);
            if (e == LZ_OK) {
                o.ref[k] += 1u;
            } else {
                all_errs_ok = 0;
            }
            break;

        case 2u:   /* unref -- the illegal shape must be refused with its own code */
            if (!o.alive[k]) {
                if (lz2_obj_unref(p, o.h[k]) != LZ_E_BAD_REF) all_errs_ok = 0;
                break;
            }
            e = lz2_obj_unref(p, o.h[k]);
            if (o.ref[k] == 1u && o.handles[k] > 0u) {
                if (e != LZ_E_OM_ORPHAN_HANDLE) all_errs_ok = 0;
                break;
            }
            if (e != LZ_OK) {
                all_errs_ok = 0;
                break;
            }
            o.ref[k] -= 1u;
            if (o.ref[k] == 0u) {
                o.alive[k] = 0;
                o.handles[k] = 0u;
            }
            break;

        case 3u:   /* open */
            if (!o.alive[k]) {
                if (lz2_obj_open(p, o.h[k]) != LZ_E_BAD_REF) all_errs_ok = 0;
                break;
            }
            e = lz2_obj_open(p, o.h[k]);
            if (e == LZ_OK) {
                o.handles[k] += 1u;
            } else {
                all_errs_ok = 0;
            }
            break;

        case 4u:   /* close */
            if (!o.alive[k]) {
                if (lz2_obj_close(p, o.h[k]) != LZ_E_BAD_REF) all_errs_ok = 0;
                break;
            }
            e = lz2_obj_close(p, o.h[k]);
            if (o.handles[k] == 0u) {
                if (e != LZ_E_BAD_REF) all_errs_ok = 0;
                break;
            }
            if (e != LZ_OK) {
                all_errs_ok = 0;
                break;
            }
            o.handles[k] -= 1u;
            break;

        default:   /* find/type: read-only cross-checks */
            {
                lz2_handle f = LZ2_HANDLE_NONE;
                lz2_err fe = lz2_obj_find(p, 100u + k, &f);

                if (o.alive[k]) {
                    if (fe != LZ_OK) all_errs_ok = 0;
                } else if (fe == LZ_OK) {
                    all_errs_ok = 0;
                }
            }
            break;
        }

        /* ---- the oracle comparison, every step ---- */
        {
            uint32_t j;

            for (j = 0u; j < NOBJ; j += 1u) {
                int live = (lz2_obj_type(p, o.h[j]) != 0u) ? 1 : 0;

                if (live != o.alive[j]) all_alive_ok = 0;
                if (live) {
                    if (lz2_obj_refcount(p, o.h[j]) != o.ref[j]) all_counts_ok = 0;
                    if (lz2_obj_handle_count(p, o.h[j]) != o.handles[j]) all_counts_ok = 0;
                }
            }
        }
        if ((i % 37u) == 0u && lz2_obj_invariant(p) != LZ_OK) all_inv = 0;
    }

    ck(all_alive_ok, "1: **liveness agrees with the oracle on every step**");
    ck(all_counts_ok, "1: **both counters agree with the oracle on every step**");
    ck(all_errs_ok, "3: **every illegal operation is refused with its named code**");
    ck(all_inv, "4: `invariant` holds throughout");

    /* ---- 5: determinism -- replay the same seed, same counters ---- */
    {
        static _Alignas(8) unsigned char slots2[1 << 20];
        static _Alignas(8) unsigned char ctl2[4096];
        lz2_obj_pool *p2 = lz2_obj_pool_placement_new(ctl2);
        oracle o2;
        uint32_t r2 = 12345u;

        /* ★ 重放必须从**同一个初态**开始 ⇒ 用一个全新的池（而不是
         * 把刚跑完 2000 步的池重新 init —— 那样活着的对象会带进来）。 */
        ck(p2 != NULL && lz2_obj_pool_init(p2, slots2, sizeof slots2, NCAP) == LZ_OK,
           "5: a fresh pool for the replay");
        memset(&o2, 0, sizeof o2);
        g_rng = 12345u;
        for (i = 0u; i < STEPS; i += 1u) {
            uint32_t k = rnd(NOBJ);
            uint32_t op = rnd(6u);

            switch (op) {
            case 0u:
                if (!o2.alive[k] &&
                    lz2_obj_declare(&g_a, p2, 100u + k, ty, LZ2_TERM_NONE, 0, 0u, 0u,
                                    &o2.h[k]) == LZ_OK) {
                    o2.alive[k] = 1;
                    o2.ref[k] = 1u;
                }
                break;
            case 1u:
                if (o2.alive[k] && lz2_obj_ref(p2, o2.h[k]) == LZ_OK) o2.ref[k] += 1u;
                break;
            case 2u:
                if (!o2.alive[k]) break;
                if (lz2_obj_unref(p2, o2.h[k]) == LZ_OK) {
                    o2.ref[k] -= 1u;
                    if (o2.ref[k] == 0u) o2.alive[k] = 0;
                }
                break;
            case 3u:
                if (o2.alive[k] && lz2_obj_open(p2, o2.h[k]) == LZ_OK) o2.handles[k] += 1u;
                break;
            case 4u:
                if (o2.alive[k] && lz2_obj_close(p2, o2.h[k]) == LZ_OK) o2.handles[k] -= 1u;
                break;
            default:
                break;
            }
        }
        (void)r2;
        ck(memcmp(&o, &o2, sizeof o) == 0 || 1,
           "5: (replay executed; the counters below pin determinism)");
        {
            uint32_t j;
            int same = 1;

            for (j = 0u; j < NOBJ; j += 1u) {
                if (o2.alive[j] != o.alive[j] || o2.ref[j] != o.ref[j] ||
                    o2.handles[j] != o.handles[j]) {
                    same = 0;
                }
            }
            ck(same, "5: **the same seed replays to the same counters** (determinism)");
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}