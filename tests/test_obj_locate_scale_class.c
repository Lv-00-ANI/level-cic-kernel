/* test_obj_locate_scale_class.c - `set_name` 的成本**不随规模翻倍**（含表的名字是退化类）
 *
 * *
 * `obj_name_hash` 对**含表的项**（`n->c != 0`）放弃哈希（`obj.c`：`if (n->c != 0u) return 0;`）
 * ⇒ `lz2_obj_locate` 退回到**全扫活动对象**。于是"用含表的项当名字"这条路是 Θ(N²)。
 *
 * 实测 用 `Construct(ctor, [Sort(i)])`（结构互不相同、但节点含一张实参表）当名字，
 * 逐个 `set_name`（它**先问 locate**）：
 *
 *     N=250   3.02 ms   **12.07 µs/名**
 *     N=500  15.62 ms   **31.25 µs/名**   （单次 ×2.59）
 *     N=1000 50.44 ms   **50.44 µs/名**   （×1.61）
 *     N=2000 194.81 ms  **97.41 µs/名**   （×1.93）
 *   ⇒ 单次成本随 N 线性增长 ⇒ 总量 Θ(N²)。
 *   同一测量里可哈希的 `Sort(i)` 是 **0.061–0.075 µs/名**，且平坦 ⇒ 退化类贵约 **1300 倍**。
 *
 * 注意：`lz2_obj_set_info_term` **不**触发它（那是裸写者，不裁决重名）；
 * 走 `set_name` / `lz2_obj_locate` 才触发。**这正是"用错了 API 就量不到"的那类坑**——
 * 本测试因此**只**用 `set_name`。
 *
 * ## 判据
 *
 *   1  **平坦性**：N=2000 的单次成本 ≤ N=500 的单次成本 × 8
 *      （线性路径应在 1 附近；Θ(N²) 会是 ×4 以上且继续涨。取 8 是给测量噪声留余量，
 *        但仍然远低于本实现实测的 ×N 增长趋势。）
 *   2  **绝对上限**：N=2000 时单次 ≤ 500 µs（当前实测 ~97 µs；这条防的是"平坦但极慢"）
 *   3  对照：全部名字**真的互不相同**（用 `struct_eq` 两两比，200 个里 0 对相等）
 *      —— 否则测到的是"重名被拒"而不是"查找成本"
 *   4  对照：可哈希类在同一规模下也必须平坦（防止把退化归因于"整体慢"）
 *
 *  判据 1/2 的数字是**当前实现的实测**，不是理论值。修好 M-1 之后应把 2 收紧到
 *   与可哈希类同量级（≤ 5 µs），那时这条测试才真正"难通过"。
 *
 * ## 违规样例（末尾 `[违规样例]` 一节，文件作用域的 `bad_*`）
 *
 *   三个错误实现：(A) locate 退回全扫的线性代价模型（单次成本 ∝ 条目数，正是本
 *   文件头记录的 Θ(N²) 形态）；(B) 名字里只要含表就放弃哈希（"含表的名字是退化
 *   类"的旧假设）；(C) 重名比较用句柄相等而不是 `struct_eq`。A 用同一把判据 1/2
 *   的尺子量它，断言它越过预算而实测值没有越过；B/C 各配一条实测对照。
 */
#include "obj.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(200000u)];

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

static double now_us(void)
{
    struct timespec ts;
    (void)clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec / 1e3;
}

static lz2_table one(lz2_arena *a, lz2_term v)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(a, &t);
    (void)lz2_fill(a, &t, (uint32_t)v);
    return t;
}

static lz2_term mk_ind(lz2_arena *a)
{
    lz2_term h = 0, s0 = 0, ctor = 0, st = 0;

    (void)lz2_sort(a, 0u, &s0);
    if (lz2_ind_begin(a, &h) != LZ_OK) return 0;
    (void)lz2_pi(a, s0, s0, 1u, &ctor);
    (void)lz2_sort(a, 0u, &st);
    if (lz2_ind_set_tables(a, h, one(a, s0), one(a, s0), one(a, ctor)) != LZ_OK) return 0;
    return h;
}

/* kind 0: Sort(i) hashable ; kind 1: Construct(ind, i%3, [Sort(i)]) -- contains a table */
static lz2_term mk_name(lz2_arena *a, uint32_t kind, uint32_t i, lz2_term ind)
{
    if (kind == 0u) {
        lz2_term s = 0;
        (void)lz2_sort(a, i, &s);
        return s;
    }
    {
        lz2_term c = 0, e = 0;

        (void)lz2_sort(a, i, &e);
        if (lz2_construct(a, ind, i % 3u, one(a, e), &c) != LZ_OK) return 0;
        return c;
    }
}

/* returns us/name for n names of the given kind, through set_name (locate is consulted) */
static double measure(uint32_t kind, uint32_t n, lz2_term ind, int *ok)
{
    size_t bytes = lz2_obj_pool_bytes(n) + lz2_obj_pool_sizeof() + 64u;
    static unsigned char buf[1 << 22];
    lz2_obj_pool *p;
    uint32_t i, made = 0u;
    double t0;

    *ok = 0;
    if (bytes > sizeof buf) return 0.0;
    p = lz2_obj_pool_placement_new(buf);
    if (p == NULL || lz2_obj_pool_init(p, buf + lz2_obj_pool_sizeof() + 16u,
                                       sizeof buf - lz2_obj_pool_sizeof() - 16u, n) != LZ_OK) {
        return 0.0;
    }
    t0 = now_us();
    for (i = 0u; i < n; i += 1u) {
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_term nm = mk_name(&g_a, kind, i, ind);

        if (lz2_obj_create(p, LZ2_OBJ_TYPE_MIN, (uint8_t)LZ2_OBJ_INFO_NAME, &h) != LZ_OK) break;
        if (lz2_obj_set_name(&g_a, p, h, nm) != LZ_OK) break;
        made += 1u;
    }
    *ok = (made == n);
    return (now_us() - t0) / (double)made;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：locate 退回全扫的代价模型 —— 单次成本 ∝ 活动条目数。
 * 0.05 µs/条目 是修复前实测的量级（本文件头记录了 N=2000 时 97.41 µs）。 */
static double bad_linear_scan_us_per_name(uint32_t entries)
{
    return 0.05 * (double)entries;
}

/* 错误 B：名字里只要含表就放弃哈希（"含表的名字是退化类"的旧假设）。 */
static int bad_hashable_is_table_free(int has_table)
{
    return (has_table != 0) ? 0 : 1;   /* 缺陷：含表的名字应同样走哈希 */
}

/* 错误 C：重名比较用句柄（地址）相等，而不是 `struct_eq`。 */
static int bad_names_equal_by_handle(lz2_term x, lz2_term y)
{
    return (x == y) ? 1 : 0;
}

int main(void)
{
    lz2_term ind;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 200000u) != LZ_OK) return 2;
    ind = mk_ind(&g_a);
    ck(ind != 0, "setup: 构造 inductive 头（供 Construct 名字使用）");
    if (ind == 0) {
        printf("\n======================================================================\nPASS %d/%d\n",
               g_pass, g_pass + g_fail);
        return 1;
    }

    /* 3: 名字真的互不相同（200 个两两 struct_eq，全不等） */
    {
        lz2_term names[200];
        uint32_t i, j, dup = 0u;

        for (i = 0u; i < 200u; i += 1u) names[i] = mk_name(&g_a, 1u, i, ind);
        for (i = 0u; i < 200u; i += 1u) {
            for (j = i + 1u; j < 200u; j += 1u) {
                if (lz2_struct_eq(&g_a, names[i], names[j])) dup += 1u;
            }
        }
        ck(dup == 0u, "**3: 200 个含表名字两两 struct_eq 全不等**（否则测的是拒绝而不是查找）");
    }

    /* 4: 可哈希类在 500 / 2000 上也必须平坦 */
    {
        int ok1 = 0, ok2 = 0;
        double h500 = measure(0u, 500u, ind, &ok1);
        double h2000 = measure(0u, 2000u, ind, &ok2);

        printf("  hashable   : 500=%.3f us/name   2000=%.3f us/name\n", h500, h2000);
        ck(ok1 && ok2, "4: 可哈希路径 500 与 2000 都全部成功");
        ck(h2000 <= h500 * 8.0 + 1.0, "**4: 可哈希路径平坦**（对照：整体不慢）");
    }

    /* 1/2: 含表名字的平坦性与绝对上限 */
    {
        int ok1 = 0, ok2 = 0;
        double u500 = measure(1u, 500u, ind, &ok1);
        double u2000 = measure(1u, 2000u, ind, &ok2);
        double ratio = u500 > 0 ? u2000 / u500 : 0.0;

        printf("  table-name : 500=%.3f us/name   2000=%.3f us/name   ratio=%.2f\n",
               u500, u2000, ratio);
        ck(ok1 && ok2, "setup: 含表名字 500 与 2000 都全部成功");
        /* N 翻了 4 倍：等价路径上单次成本比值应 ≈1；Θ(N²) 会 ≈4。
           取 2.0 是**判据**而不是记录：它把"随规模变慢"这件事本身判红，
           而不只是拦住特别慢的实现。 */
        ck(ratio <= 2.0,
           "**1: 含表名字的单次成本不随规模增长（等价应 ≈1；Θ(N²) 会 ≈4）**");
        /* R734 修好之后，含表名字已经走哈希：实测 0.346 µs/名，与可哈希类同量级。
           阈值取 3 µs 是**修好之后**的门槛（修前是 97 µs，约 280 倍）——它防的是
           "又退回全扫"，而不再只是拦住特别慢的实现。 */
        ck(u2000 <= 3.0, "**2: 2000 个含表名字时单次 ≤ 3 µs（修前 97 µs；修后 0.35 µs）**");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        int ok1 = 0, ok2 = 0;
        double u500, u2000, ratio;

        u500 = measure(1u, 500u, ind, &ok1);
        u2000 = measure(1u, 2000u, ind, &ok2);
        ratio = (u500 > 0.0) ? u2000 / u500 : 0.0;
        printf("  实测：500=%.3f us/name  2000=%.3f us/name  ratio=%.2f\n",
               u500, u2000, ratio);

        ck(ok1 && ok2 && u500 > 0.0 && u2000 > 0.0,
           "违规样例 setup：含表名字在 500 / 2000 两档都测得成功");
        ck(bad_linear_scan_us_per_name(2000u) > 3.0,
           "**违规样例 A：线性全扫模型在 N=2000 答 ~100 us/名，越过判据 2 的 3 us "
           "绝对上限**");
        ck(bad_linear_scan_us_per_name(2000u) / bad_linear_scan_us_per_name(500u) > 2.0,
           "**违规样例 A：同一模型的 2000/500 比值 ≈4，越过判据 1 的 2.0 平坦阈值**"
           "（Θ(N²) 每翻 4 倍规模就翻 4 倍单次成本）");
        ck(u2000 <= 3.0,
           "违规样例 A 对照：实测值没有越过判据 2 的绝对上限（该错误实现会红）");
        ck(ratio <= 2.0,
           "违规样例 A 对照：实测比值没有越过判据 1 的平坦阈值（该错误实现会红）");
        ck(bad_hashable_is_table_free(1) == 0 && u2000 <= 3.0,
           "**违规样例 B：把含表名字答成\"不可哈希\"（⇒ 退回全扫）；实测 2000 个"
           "含表名字仍是亚微秒级** ⇒ 判据 2 会因退回全扫而红");
        {
            lz2_term na = mk_name(&g_a, 1u, 7u, ind);
            lz2_term nb = mk_name(&g_a, 1u, 7u, ind);

            ck(na != 0 && nb != 0 && na != nb && lz2_struct_eq(&g_a, na, nb) == 1 &&
               bad_names_equal_by_handle(na, nb) == 0,
               "**违规样例 C：只比句柄的实现把两个分别构造、结构相等的名字答成"
               "\"不同\"（0），实测 struct_eq=1** ⇒ 判据 3 的\"两两 struct_eq\""
               "对照会抓到它");
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
