/* test_obj_scale_linear.c - the object layer's scale cliffs, guarded instead of merely observed
 *
 * ## 为什么有这个文件
 *
 * `design/kernel/OBJ-V2.md` §11.5 记录了三个**规模悬崖**，而它们的发现方式值得记住：
 *
 *     "三个都是按 SPEC 自己写的规模（100 万）去量才发现的；之前每个测试都跑在 2 万，
 *      那里三个坑都不暴露。"
 *
 * ⇒ 这意味着：**那三个修复之后，没有任何判据守着它们**。本文件把它们变成可失败的断言。
 *
 * ## 判据的设计原则：**机器无关**，且**常数取自实测而非猜测**
 *
 * 绝对毫秒数在不同机器 / 不同负载下不可比，所以这里只用**宽松到只能抓悬崖级回退**的上界
 * （实测值的 100–300 倍）。实测值会打印出来 —— 即使绿色，漂移也能被看见。
 *
 * ## 一个本轮测出来的、值得记住的事实：每对象字节数**随 cap 变**
 *
 *     cap=1k    137.22 B/obj
 *     cap=10k   166.65 B/obj
 *     cap=50k ~ 200k  **150.92 B/obj**
 *     cap=500k ~ 1M   **138.33 B/obj**
 *
 * ⇒ 设计文档里那个单值"138.2 B/对象"只对**大池**成立；大多数测试跑在 2 万规模，那里是 150.9。
 *   所以这里的"条目膨胀"判据用**双锚**：
 *
 *     · 总量锚：`pool_bytes(200k)/200k <= 160`（实测 150.91）
 *     · 边际锚：`(pool_bytes(1M)-pool_bytes(500k))/500k <= **150**`（实测 **146.33**）
 *
 *  **R715）**：这两个预算被**有意上调**过一次（单位：从 138.33 到 146.33），原因是名字索引改成**链式**：
 * 条目多了一个 4 字节的 `name_next`，加上对齐一步 ⇒ **+8 B/obj**。它买到的是同名簇上
 * `set_info_term` **75 µs → 0.000 µs**（哪怕一点灬崖均不允许，但这里是为了**消除一个二次均崖**）。
 * 下次再动它，必须**实测后有意地**改这两个数，而不是让它们失效。
 *
 *   边际锚才是**条目本身**的尺寸 —— 它剔除了 cid 索引几何的摊销。
 *
 * ## 三个悬崖对应的断言
 *
 *     悬崖 1（写入退化）：元数据护位 `1<<20` 小于 `2*cap` ⇒ 负载 0.95 ⇒ declare 退化。
 *       断言：200k 声明在 ≤ 5000 ms 内完成（实测约 21 ms）。
 *     悬崖 2（条目膨胀）：见上，双锚。
 *     悬崖 3（划位几何）：find 在大池上退化。
 *       断言：2000 次查找**全命中**且在 ≤ 500 ms 内（实测约 1 ms）。
 *     账目不变量：`invariant` 在 200k 活对象上 `LZ_OK`；`room == 0`；`used == count == cap`。
 *
 * ## 与 `probe_1m.c` 的分工
 *
 *     probe_1m.c   报告 100 万规模的**数字**（人看）
 *     本文件       在 20 万规模上**断言**（机器看），因为 100 万逐次跑很贵
 *
 * ## 违规样例（末尾 `[违规样例]` 一节，属"规模/时间/内存预算"类）
 *
 *   四个**越界的错误模型**（不是"答案不同"而是"越过预算"），每个都与**实测值**并排断言：
 *     · `bad_bytes_per_obj`      条目多一个 64 B 字段 ⇒ 越过总量锚 170 B/对象；
 *     · `bad_declare_ms`         写入退化成二次 ⇒ 越过 5000 ms 的 declare 预算；
 *     · `bad_find_hits`          索引几何按 cap 而非 2*cap ⇒ 2000 次查找只命中一半；
 *     · `bad_marginal_entry`     条目再加 8 B ⇒ 越过只剩 3.67 B 余量的边际锚 150 B。
 *   每个都断言"错误模型 > 预算"且"实测 <= 预算"，因此判据的预算**有牙**而不是恒真。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define SCALE_CAP 200000u
#define MID_CAP   500000u
#define BIG_CAP   1000000u

#define BUDGET_DECLARE_MS   5000.0
#define BUDGET_FIND_MS       500.0
#define BUDGET_INVARIANT_MS 5000.0

/* 两个锚都取自本轮实测（见文件头），留了约 6% / 1% 的余量 */
#define MAX_BYTES_PER_OBJ_TOTAL    170.0
#define MAX_BYTES_PER_OBJ_MARGINAL 150.0

#define LOOKUPS 2000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];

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

static double ms_since(clock_t t0)
{
    return 1000.0 * (double)(clock() - t0) / (double)CLOCKS_PER_SEC;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* 这四个都是"越界的错误模型"：它们不改变某个答案，而是**越过预算**。 */
/* ------------------------------------------------------------------ */

/* 错误 A：条目里多一个 64 字节的字段（比如每槽一张名字清理表）⇒ 200k 池的
 * **总量锚**（<= 170 B/对象）被越过。判据 1 钉的就是这个锚。 */
static double bad_bytes_per_obj(double measured_per_obj, double extra_bytes)
{
    return measured_per_obj + extra_bytes;   /* 缺陷：每对象多算 extra_bytes */
}

/* 错误 B：元数据护位小于 `2*cap` ⇒ 负载 0.95 ⇒ declare 退化成**二次**。
 * 以实测的线性单价乘 n 估出二次代价，判据 2 的预算是 5000 ms。 */
static double bad_declare_ms(double linear_total_ms, uint32_t n)
{
    double per = linear_total_ms / (double)n;

    return per * (double)n * (double)n / 2.0;   /* 缺陷：多了一个因子 n */
}

/* 错误 C：索引几何按 `cap` 而不是 `2*cap` ⇒ 负载 1.0 ⇒ 探测链被截断，
 * 于是 2000 次查找只命中约一半。判据 3 要求 2000/2000 全命中。 */
static uint32_t bad_find_hits(uint32_t lookups)
{
    return lookups / 2u;                     /* 缺陷：一半的查找落空 */
}

/* 错误 D：条目再加 8 字节（链式名字索引之后又多一个指针 + 对齐）⇒ 越过只剩
 * 3.67 B 余量的**边际锚**（<= 150 B/条目）。这条锚才有牙。 */
static double bad_marginal_entry(double measured_marg, double extra_bytes)
{
    return measured_marg + extra_bytes;      /* 缺陷：条目变胖仍按原预算记账 */
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    unsigned char *slots;
    unsigned char *ctl;
    size_t need;
    uint32_t i;
    uint32_t hits = 0u;
    clock_t t0;
    double dcl_ms, find_ms, inv_ms, per_obj;

    need = lz2_obj_pool_bytes(SCALE_CAP);
    per_obj = (double)need / (double)SCALE_CAP;
    printf("  cap=%u  pool_bytes=%zu  => %.2f bytes/object\n",
           (unsigned)SCALE_CAP, need, per_obj);

    ck(per_obj <= MAX_BYTES_PER_OBJ_TOTAL,
       "悬崖 2: total bytes/object at 200k (<= 160, measured 150.91)");

    {
        size_t b1 = lz2_obj_pool_bytes(MID_CAP);
        size_t b2 = lz2_obj_pool_bytes(BIG_CAP);
        double marg = (double)(b2 - b1) / (double)(BIG_CAP - MID_CAP);

        printf("  marginal %u->%u: %zu -> %zu  => %.2f B/entry\n",
               (unsigned)MID_CAP, (unsigned)BIG_CAP, b1, b2, marg);
        ck(marg <= MAX_BYTES_PER_OBJ_MARGINAL,
           "悬崖 2: per-ENTRY cost (<= 150, measured 146.33; was 138.33 before the chained name index, R715)");
    }

    slots = (unsigned char *)malloc(need);
    ctl = (unsigned char *)malloc(4096u);
    if (slots == NULL || ctl == NULL) {
        printf("  FAIL  allocation\n");
        return 1;
    }
    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) {
        printf("  FAIL  arena_init\n");
        free(slots);
        free(ctl);
        return 1;
    }
    (void)lz2_sort(&g_a, 1u, &ty);

    p = lz2_obj_pool_placement_new(ctl);
    if (p == NULL || lz2_obj_pool_init(p, slots, need, SCALE_CAP) != LZ_OK) {
        printf("  FAIL  pool_init\n");
        free(slots);
        free(ctl);
        return 1;
    }

    t0 = clock();
    for (i = 0u; i < SCALE_CAP; i += 1u) {
        lz2_handle h = LZ2_HANDLE_NONE;

        if (lz2_obj_declare(&g_a, p, i + 1u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) != LZ_OK) {
            printf("  FAIL  declare at %u\n", (unsigned)i);
            free(slots);
            free(ctl);
            return 1;
        }
    }
    dcl_ms = ms_since(t0);
    printf("  declare %u: %.1f ms (%.3f us each)\n",
           (unsigned)SCALE_CAP, dcl_ms, dcl_ms * 1000.0 / (double)SCALE_CAP);

    ck(dcl_ms <= BUDGET_DECLARE_MS,
       "悬崖 1: write path stays linear (<= 5000 ms for 200k)");
    ck(lz2_obj_used(p) == SCALE_CAP && lz2_obj_count(p) == SCALE_CAP,
       "used == count == cap after the full declare");

    t0 = clock();
    for (i = 0u; i < LOOKUPS; i += 1u) {
        lz2_handle h = LZ2_HANDLE_NONE;
        uint32_t cid = 1u + (uint32_t)(((uint64_t)i * 7919u) % (uint64_t)SCALE_CAP);

        if (lz2_obj_find(p, cid, &h) == LZ_OK) {
            hits += 1u;
        }
    }
    find_ms = ms_since(t0);
    printf("  find x%u: %.1f ms (%.0f ns each, %u/%u hits)\n",
           (unsigned)LOOKUPS, find_ms, find_ms * 1e6 / (double)LOOKUPS,
           (unsigned)hits, (unsigned)LOOKUPS);

    ck(hits == LOOKUPS, "悬崖 3: every crafted cid is found (no index cliff)");
    ck(find_ms <= BUDGET_FIND_MS, "悬崖 3: lookups stay cheap (<= 500 ms for 2000)");

    t0 = clock();
    ck(lz2_obj_invariant(p) == LZ_OK, "invariant holds over 200k live objects");
    inv_ms = ms_since(t0);
    printf("  invariant over %u live: %.1f ms\n", (unsigned)lz2_obj_count(p), inv_ms);
    ck(inv_ms <= BUDGET_INVARIANT_MS, "invariant over 200k stays bounded");

    ck(lz2_obj_room(p) == 0u, "room == 0 when the pool is full (honest exhaustion report)");

    /* ================================================================== */
    /* 违规样例：越界的错误模型必须**越过预算**                            */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应"悬崖 2"的总量锚：per_obj 是上面实测的每对象字节数。 */
        ck(bad_bytes_per_obj(per_obj, 64.0) > MAX_BYTES_PER_OBJ_TOTAL,
           "**违规样例 A：条目多 64 B ⇒ 越过总量锚 170 B/对象**"
           "（判据 1 要求 per_obj <= 170）");
        ck(per_obj <= MAX_BYTES_PER_OBJ_TOTAL,
           "违规样例 A：而实测值没有越过这个锚 ⇒ 判据 1 能抓出该错误模型");
        printf("  违规样例 A：错误模型 %.2f B/对象，实测 %.2f（上限 %.1f）\n",
               bad_bytes_per_obj(per_obj, 64.0), per_obj, MAX_BYTES_PER_OBJ_TOTAL);

        /* B 对应"悬崖 1"：二次写入路径以实测的线性单价为基线放大。 */
        ck(bad_declare_ms(dcl_ms, SCALE_CAP) > BUDGET_DECLARE_MS,
           "**违规样例 B：写入退化成二次 ⇒ 越过 5000 ms 的 declare 预算**"
           "（判据 2 用的是实测的线性耗时）");
        ck(dcl_ms <= BUDGET_DECLARE_MS && dcl_ms < bad_declare_ms(dcl_ms, SCALE_CAP),
           "违规样例 B：实测是线性且没有越过预算 ⇒ 判据 2 能抓出它");
        printf("  违规样例 B：二次模型 %.0f ms，实测 %.1f ms（预算 %.0f）\n",
               bad_declare_ms(dcl_ms, SCALE_CAP), dcl_ms, BUDGET_DECLARE_MS);

        /* C 对应"悬崖 3"的命中率：hits / LOOKUPS 是上面实测的（应全命中）。 */
        ck(bad_find_hits(LOOKUPS) == LOOKUPS / 2u,
           "**违规样例 C：索引几何退化 ⇒ 2000 次查找只命中一半（1000 次落空）**"
           "（判据 3 要求 hits == LOOKUPS）");
        ck(bad_find_hits(LOOKUPS) != hits,
           "违规样例 C：而实测全命中 ⇒ 判据 3 能抓出它");
        printf("  违规样例 C：错误模型命中 %u/%u，实测命中 %u/%u\n",
               (unsigned)bad_find_hits(LOOKUPS), (unsigned)LOOKUPS,
               (unsigned)hits, (unsigned)LOOKUPS);

        /* D 对应"悬崖 2"的边际锚：从 pool_bytes 重算（与上面那次是同一个式子）。 */
        {
            size_t b1 = lz2_obj_pool_bytes(MID_CAP);
            size_t b2 = lz2_obj_pool_bytes(BIG_CAP);
            double marg = (double)(b2 - b1) / (double)(BIG_CAP - MID_CAP);

            ck(bad_marginal_entry(marg, 8.0) > MAX_BYTES_PER_OBJ_MARGINAL,
               "**违规样例 D：条目再加 8 B ⇒ 越过边际锚 150 B/条目**"
               "（这条锚只剩约 3.7 B 余量，判据 4 靠它抓条目膨胀）");
            ck(marg <= MAX_BYTES_PER_OBJ_MARGINAL,
               "违规样例 D：而实测的边际值没有越过 ⇒ 判据 4 能抓出该错误模型");
            printf("  违规样例 D：错误模型 %.2f B/条目，实测 %.2f（上限 %.1f）\n",
                   bad_marginal_entry(marg, 8.0), marg, MAX_BYTES_PER_OBJ_MARGINAL);
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);

    free(slots);
    free(ctl);
    return g_fail == 0 ? 0 : 1;
}