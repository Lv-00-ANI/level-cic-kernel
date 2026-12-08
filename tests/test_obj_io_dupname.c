/* test_obj_io_dupname.c - the Theta(n^2) in `load` when many declarations share ONE name, measured and bounded
 *
 * ## 为什么有这个文件（审核 #680 的 D3）
 *
 * `set_info_term` 允许两个（甚至更多）对象持有**同名**的名字；`invariant` 也允许。这是合法形状。
 * 但名字桶是**开放寻址且只追加**（R295：不能复用槽，否则"第一个人被第二个人压掉"），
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

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}