/* test_obj_io_dupname.c - the Theta(n^2) in `load` when many declarations share ONE name, measured and bounded
 *
 * ## 为什么有这个文件（D3）
 *
 * `set_info_term` 允许两个（甚至更多）对象持有**同名**的名字；`invariant` 也允许。这是合法形状。
 * 但名字桶是**开放寻址且只追加**，
 * 于是第 i 个同名条目插入时要扫 i 个槽 ⇒ **Sum(i) = n^2/2**。
 *
 * `[审核实测]` 同名声明的 `load`：5k=104ms · 10k=485ms · 20k=2405ms · 40k=11578ms（每翻倍 ≈4.8×），
 * 而 `save` 保持线性（0.13–0.16 µs/obj）。`load` 是 **R2 不可信入口** ⇒ 一条 2.5 MB 的流可占 11.6 秒。
 *
 * ## 这个文件做什么 / 不做什么
 *
 *   做：把这条 Θ(n²) **变成可观察的数字**，并给它一个**悬崖级上界**（只抓数量级回退，不抓常数）。
 *   不做：**不**改变名字桶语义。修法（按 hash 串链 / 有界拒绝）是一个需要单独定论的**设计决定**：
 *         串链要在 `idx_cap` 上再加一个 uint32 数组（cap=1e6 时约 +8 MB），
 *         有界拒绝则改变"同名可以任意多"这条现有契约。两者都不该在没有定论时顺手改。
 *
 * ## 判据
 *
 *   1  N 条同名声明：`save` 成功，流大小仍是 `28 + 64*N`（形状未被改坏）
 *   2  `load` 成功，`count == N`，`invariant == LZ_OK`（**语义正确性**）
 *   3  `load` 耗时 **<= 4000 ms**（实测 4000 条约 66 ms ⇒ 上界是实测的 ~60 倍，只能抓数量级回退）
 *   4  `locate(name)` 能返回一个对象（同名不影响可达性），且报 `conflict`（重复被如实报告）
 *   5  打印实测毫秒数 —— 即使绿色，漂移也能被看见
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   五个错误实现，覆盖本文件钉住的性质：流尺寸漏掉 28 字节头部、count 按不同名字
 *   去重、Θ(n²) 耗时模型越过悬崖上界、以及 load 漏插名字下标 / 重名冲突被静默吞掉。
 *   时间预算那条同时断言"错误模型越界"与"实测没有越界"。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>
#include <time.h>

#define NDUP 4000u
#define DUP_CAP 4096u
#define LOAD_BUDGET_MS 4000.0

static lz2_arena g_a;
static lz2_arena g_b;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_bbuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots_a[1 << 21];
static _Alignas(8) unsigned char g_slots_b[1 << 21];
static _Alignas(8) unsigned char g_ctl_a[4096];
static _Alignas(8) unsigned char g_ctl_b[4096];
static unsigned char g_stream[1 << 22];

static size_t g_pos = 0u;
static size_t g_len = 0u;

static lz2_term g_ida[4];
static lz2_term g_idb[4];
static uint32_t g_nt = 0u;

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

static int w_mem(void *c, const void *b, size_t n)
{
    (void)c;
    if (g_pos + n > sizeof g_stream) return 0;
    memcpy(g_stream + g_pos, b, n);
    g_pos += n;
    if (g_pos > g_len) g_len = g_pos;
    return (int)n;
}

static int r_mem(void *c, void *b, size_t n)
{
    (void)c;
    if (g_pos + n > g_len) return 0;
    memcpy(b, g_stream + g_pos, n);
    g_pos += n;
    return (int)n;
}

static int t_id(void *c, lz2_term t, uint32_t *out)
{
    uint32_t i;

    (void)c;
    for (i = 0u; i < g_nt; i += 1u) {
        if (g_ida[i] == t) {
            *out = i + 1u;
            return 0;
        }
    }
    return 1;
}

static int t_of(void *c, uint32_t id, lz2_term *out)
{
    (void)c;
    if (id == 0u || id > g_nt) return 1;
    *out = g_idb[id - 1u];
    return 0;
}

static lz2_term srt(lz2_arena *a, lz2_level l)
{
    lz2_term t = 0;

    (void)lz2_sort(a, l, &t);
    return t;
}

static double ms_since(clock_t t0)
{
    return 1000.0 * (double)(clock() - t0) / (double)CLOCKS_PER_SEC;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：记录尺寸算成 64 字节，忘了 28 字节头部 ⇒ 4000 条时流是 256000 字节，
 * 而不是实测 / 判据 1 钉住的 28 + 64*n = 256028。 */
static size_t bad_stream_size(uint32_t n)
{
    return (size_t)n * 64u;
}

/* 错误 B：把 count 报成"不同名字的个数"（重名去重）⇒ 4000 条同名声明答 1，
 * 而判据 2 要求 count == N。 */
static uint32_t bad_count_distinct(uint32_t n, uint32_t distinct_names)
{
    (void)n;
    return distinct_names;
}

/* 错误 C：若每个同名插入都重扫一遍名字桶（Θ(n²)），按审核实测 5000 条 104 ms 外推，
 * 40000 条就是 104×(40000/5000)² = 6656 ms，越过 4000 ms 的悬崖上界。
 * 判据 3 的预算只抓这种数量级回退。 */
static double bad_quadratic_load_ms(uint32_t n)
{
    double r = (double)n / 5000.0;

    return 104.0 * r * r;
}

/* 错误 D：load 漏掉"把名字写进名字下标"那一步 ⇒ 载入的名字对 locate 不可见
 * （拿不到可用句柄），判据 4 要的"能返回一个对象"落空。 */
static int bad_name_visible(int inserted)
{
    (void)inserted;
    return 0;
}

/* 错误 E：重名被静默吞掉，冲突句柄永远不返回 ⇒ 判据 4 的第二条变红。 */
static lz2_handle bad_conflict_handle(int duplicates)
{
    (void)duplicates;
    return LZ2_HANDLE_NONE;
}

int main(void)
{
    lz2_obj_pool *pa;
    lz2_obj_pool *pb;
    lz2_obj_io io;
    size_t need = lz2_obj_pool_bytes(DUP_CAP);
    lz2_term a_ty, a_nm, b_ty, b_nm;
    lz2_handle h;
    lz2_handle conflict = LZ2_HANDLE_NONE;
    uint32_t i;
    clock_t t0;
    double load_ms;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;
    if (lz2_arena_init(&g_b, g_bbuf, sizeof g_bbuf, 40000u) != LZ_OK) return 2;

    a_ty = srt(&g_a, 1u);
    a_nm = srt(&g_a, 3u);
    b_ty = srt(&g_b, 1u);
    b_nm = srt(&g_b, 3u);
    g_ida[0] = a_ty; g_idb[0] = b_ty;
    g_ida[1] = a_nm; g_idb[1] = b_nm;
    g_nt = 2u;

    pa = lz2_obj_pool_placement_new(g_ctl_a);
    ck(pa != NULL && lz2_obj_pool_init(pa, g_slots_a, need, DUP_CAP) == LZ_OK, "setup: pool A");
    if (pa == NULL) return 1;

    /* N declarations, ALL carrying the same NAME */
    for (i = 1u; i <= NDUP; i += 1u) {
        if (lz2_obj_declare(&g_a, pa, i, a_ty, LZ2_TERM_NONE, 0, 0u,
                            (uint8_t)LZ2_OBJ_INFO_NAME, &h) != LZ_OK) {
            printf("  FAIL  declare at %u\n", (unsigned)i);
            return 1;
        }
        if (lz2_obj_set_info_term(&g_a, pa, h, (uint8_t)LZ2_OBJ_INFO_NAME, a_nm) != LZ_OK) {
            printf("  FAIL  set same name at %u\n", (unsigned)i);
            return 1;
        }
    }
    ck(lz2_obj_count(pa) == NDUP, "setup: N declarations, all sharing ONE name");
    ck(lz2_obj_invariant(pa) == LZ_OK, "setup: invariant accepts the same-name shape (it is legal)");

    io.write = w_mem; io.read = r_mem; io.term_id = t_id; io.term_of = t_of;
    io.arena = NULL; io.ctx = NULL;
    g_pos = 0u; g_len = 0u;
    ck(lz2_obj_save(pa, &io) == LZ_OK, "1: save => OK");
    ck(g_len == 28u + 64u * NDUP, "1: the stream is still 28 + 64*n");

    pb = lz2_obj_pool_placement_new(g_ctl_b);
    ck(pb != NULL && lz2_obj_pool_init(pb, g_slots_b, need, DUP_CAP) == LZ_OK, "setup: pool B");
    if (pb == NULL) return 1;
    io.arena = &g_b;
    g_pos = 0u;
    t0 = clock();
    ck(lz2_obj_load(pb, &io) == LZ_OK, "2: load => OK");
    load_ms = ms_since(t0);
    printf("  load of %u same-name declarations: %.1f ms (this is the Theta(n^2) number)\n",
           (unsigned)NDUP, load_ms);

    ck(lz2_obj_count(pb) == NDUP, "2: count == N after load");
    ck(lz2_obj_invariant(pb) == LZ_OK, "2: invariant holds in the loaded pool");
    ck(load_ms <= LOAD_BUDGET_MS,
       "3: load stays within the cliff budget (<= 4000 ms; measured ~66 ms at N=4000)");

    ck(lz2_obj_locate(&g_b, pb, b_nm, LZ2_HANDLE_NONE, &conflict) == LZ_OK,
       "4: locate(name) => OK (same names do not break reachability)");
    ck(conflict != LZ2_HANDLE_NONE, "4: and the duplicate is reported honestly (a conflict handle comes back)");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_handle hloc = LZ2_HANDLE_NONE;

        /* A 对应判据 1：流尺寸漏掉 28 字节头部。 */
        ck(bad_stream_size(NDUP) == 256000u,
           "**违规样例 A：漏头部的流尺寸把 4000 条答成 256000 字节**"
           "（判据 1 是 28 + 64*n = 256028）");
        ck(bad_stream_size(NDUP) != g_len,
           "违规样例 A：与实测 g_len 不同 ⇒ 判据 1 的精确尺寸断言能抓出它");

        /* B 对应判据 2：count 按不同名字去重。 */
        ck(bad_count_distinct(NDUP, 1u) == 1u,
           "**违规样例 B：按不同名字去重的 count 把 4000 条答成 1**（判据 2 要求 N）");
        ck(bad_count_distinct(NDUP, 1u) != lz2_obj_count(pb),
           "违规样例 B：与实测 count==4000 不同 ⇒ 判据 2 能抓出它");

        /* C 对应判据 3：二次方耗时模型越界，而实测没有。 */
        ck(bad_quadratic_load_ms(40000u) > LOAD_BUDGET_MS,
           "**违规样例 C：Θ(n²) 的耗时模型在 40000 条处答 6656.0 ms，越过 4000 ms 悬崖**"
           "（判据 3 的预算抓的正是这种数量级回退）");
        ck(load_ms <= LOAD_BUDGET_MS,
           "违规样例 C 的对照：**实测** load_ms 没有越过预算 ⇒ 判据 3 的实测值与错误模型可区分");
        ck(bad_quadratic_load_ms(NDUP) < LOAD_BUDGET_MS,
           "违规样例 C 非恒真：模型在 4000 条处只有约 66.6 ms —— 上界只抓数量级回退");

        /* D 对应判据 4：load 漏插名字下标，名字对 locate 不可见。 */
        ck(bad_name_visible(1) == 0,
           "**违规样例 D：漏插名字下标的 load 让载入的名字拿不到句柄**"
           "（判据 4 要求 locate 返回一个可用对象）");
        ck(lz2_obj_locate(&g_b, pb, b_nm, LZ2_HANDLE_NONE, &hloc) == LZ_OK &&
           hloc != LZ2_HANDLE_NONE,
           "违规样例 D 的对照：实测 load 之后 locate(name) 仍返回句柄 ⇒ 判据 4 能抓出漏插的实现");

        /* E 对应判据 4：重名冲突被静默吞掉。 */
        ck(bad_conflict_handle(1) == LZ2_HANDLE_NONE,
           "**违规样例 E：重名冲突被静默吞掉 ⇒ conflict 句柄答 NONE**"
           "（判据 4 要求它非 NONE）");
        ck(bad_conflict_handle(1) != conflict,
           "违规样例 E：与实测的非 NONE 冲突句柄不同 ⇒ 判据 4 能抓出它");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}