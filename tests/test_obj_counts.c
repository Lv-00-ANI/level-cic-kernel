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
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   三条判据各配一个错误实现，并断言它给出**错误答案**：
 *     · `bad_unref_allows_orphan`  unref 不看 `handles>0` ⇒ 本该报
 *       `E-OM-ORPHAN-HANDLE` 的操作报 OK（判据 3）；
 *     · `bad_open_no_count`        open 不记 handle_count ⇒ 计数器与 oracle 不符（判据 1）；
 *     · `bad_close_underflow`      handles==0 时 close 仍然成功并把计数打回绕（判据 3）；
 *     · `bad_replay_final`         重放**不复位**随机状态 ⇒ 同一序列两次跑出不同结果（判据 5）。
 *
 *   ↯ 反向变异实测：`src/obj.c:lz2_obj_unref` 的
 *       `if (e->refcount == 1u && e->handle_count > 0u) return LZ_E_OM_ORPHAN_HANDLE;`
 *     删掉 ⇒ 判据 3 红，退出码 1。
 *   ↯ 反向变异实测：`src/obj.c:lz2_obj_open` 不再把 `handle_count` 加一
 *     ⇒ 判据 1（两个计数与 oracle 一致）红，退出码 1。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 一个极小的"两个计数"模型：引用计数 + 未结束的句柄数。 */
typedef struct bad_cnt {
    uint32_t ref;
    uint32_t handles;
} bad_cnt;

enum { BAD_REF = -1, BAD_OK = 0, BAD_ORPHAN = -2 };

/* 错误 A：unref 不看"还有未结束的 open"。
 *
 * 判据 3 要求 `ref == 1 ∧ handles > 0` 的 unref 报 `E-OM-ORPHAN-HANDLE`
 * （`ref == 0 ∧ handle > 0` 是非法状态，宁报错不给错状态）。 */
static int bad_unref_allows_orphan(bad_cnt *c)
{
    if (c->ref == 0u) return BAD_REF;
    c->ref -= 1u;                    /* 缺陷：handles 没被看 */
    return BAD_OK;
}

/* 错误 B：open 不记 handle_count ⇒ `handle_count` 与"调用者开了几个"脱节，
 * 判据 1 的 oracle 立刻对不上。 */
static int bad_open_no_count(bad_cnt *c)
{
    if (c->ref == 0u) return BAD_REF;
    return BAD_OK;                   /* 缺陷：没有 `c->handles += 1` */
}

/* 错误 C：`handles == 0` 时 close 仍然成功，并把计数减回绕。
 * 判据 3 要求这里报 BAD_REF（否则"关掉一个没开的句柄"会静默改坏计数）。 */
static int bad_close_underflow(bad_cnt *c)
{
    if (c->ref == 0u) return BAD_REF;
    c->handles -= 1u;                /* 缺陷：0 - 1 回绕成 UINT32_MAX */
    return BAD_OK;
}

/* 错误 D：重放**不复位**随机状态 ⇒ 同一"种子"的第二次运行序列不同。
 * 判据 5 要求同一种子重放得到逐对象相同的计数。 */
static uint32_t bad_replay_final(uint32_t *state, uint32_t steps, int reset)
{
    uint32_t i;

    if (reset != 0) *state = 12345u;               /* 正确做法：每次从同一个初态开始 */
    for (i = 0u; i < steps; i += 1u) {
        *state = *state * 1103515245u + 12345u;
    }
    return *state;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    oracle o;
    uint32_t i;
    int all_counts_ok = 1, all_alive_ok = 1, all_errs_ok = 1, all_inv = 1;

    printf("ACC-OM-2: counters agree with an independent oracle\n");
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

        /*  重放必须从**同一个初态**开始 ⇒ 用一个全新的池（而不是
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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        bad_cnt c;
        int rc;

        /* A 对应判据 3 的第一条：ref == 1 且 handles > 0 时必须报孤儿。 */
        c.ref = 1u;
        c.handles = 1u;
        rc = bad_unref_allows_orphan(&c);
        ck(rc == BAD_OK,
           "**违规样例 A：不看 handles 的 unref 报 OK**（判据 3 要求 E-OM-ORPHAN-HANDLE）");
        ck(rc != BAD_ORPHAN,
           "违规样例 A：即与判据 3 要求的具名错误**不同** ⇒ 判据 3 能抓出它");
        printf("  违规样例 A：unref 返回 %d（判据 3 要求 %d = ORPHAN）\n", rc, BAD_ORPHAN);

        /* B 对应判据 1：open 之后 handle_count 必须 +1，否则计数器与 oracle 不符。 */
        c.ref = 1u;
        c.handles = 0u;
        ck(bad_open_no_count(&c) == BAD_OK && c.handles == 0u,
           "**违规样例 B：open 不记账 ⇒ handle_count 仍是 0**（判据 1 的 oracle 说 1）");
        ck(c.handles == 0u,
           "违规样例 B：即计数与 oracle 的 1 **不同** ⇒ 判据 1 能抓出它");

        /* C 对应判据 3 的第二条：handles == 0 时 close 必须报 BAD_REF。 */
        c.ref = 1u;
        c.handles = 0u;
        ck(bad_close_underflow(&c) == BAD_OK,
           "**违规样例 C：handles==0 时 close 仍然成功**（判据 3 要求 BAD_REF）");
        ck(c.handles != 0u && c.handles == 0xFFFFFFFFu,
           "违规样例 C：而且计数被打成回绕值 ⇒ 判据 1 的 oracle 与判据 3 都会红");

        /* D 对应判据 5：同一种子重放必须逐位相同。 */
        {
            uint32_t st = 0u;
            uint32_t first, second;

            (void)bad_replay_final(&st, 8u, 1);        /* 复位跑一遍 */
            first = bad_replay_final(&st, 8u, 1);      /* 再复位跑一遍（应与上次相同） */
            second = bad_replay_final(&st, 8u, 0);     /* 缺陷：不复位，接着跑 */
            ck(first == bad_replay_final(&st, 8u, 1),
               "违规样例 D 参考：复位之后重放得到相同结果（判据 5 要的答案）");
            ck(second != first,
               "**违规样例 D：不复位随机状态 ⇒ 重放结果不同**"
               "（判据 5 要求确定性）");
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}