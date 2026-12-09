/* test_obj_name_scale.c - naming stays cheap and stays SOUND at scale *
 * ## Why a timing assertion in the suite
 *
 * The naming path was Theta(N^2) per build (4000 names took 146 ms, 8000 took 546; a million
 * would have taken ~21 hours). After the name table it is Theta(N) (8000 in 2 ms). A geometry
 * check cannot see that, and a 20 000-name fixture hides it (it is fast enough there to pass).
 *
 * So the criterion is a **generous absolute bound on a small N**, with a 25x margin over the
 * measured 2 ms:
 *
 *     building 4000 names must take < 50 ms     (before the table: ~146 ms for 2000)
 *
 * and, because a fast index that has become UNSOUND would also be fast, the same test re-checks
 * the oracle at that size:
 *
 *     a duplicate name is still refused
 *     an existing name still locates to its object
 *     an absent name still reports no conflict
 *     the last name written is still findable (no later write destroyed it)
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   · `bad_quadratic_build_ms` —— 名字表之前的 Θ(N²) 构建（文件头：2000 个名字约
 *     146 ms）⇒ 4000 档约 584 ms，越过判据的 50 ms 预算；实测 ms 没有越过；
 *   · `bad_cache_has` —— "最近写入胜出"的一格名字表：最后一个名字查得到、中间的名字
 *     全丢 ⇒ 判据 "the last name written is still findable" 抓不到它，抓它的是
 *     "a name in the middle still locates"；
 *   · `bad_locate_ptr_eq` —— 冲突判定比句柄而不是比结构 ⇒ 结构相同、另建的名字被
 *     当成不冲突（重名被接受）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>
#include <time.h>

#define SCALE_N 4000u
#define SCALE_CAP (SCALE_N + 8u)

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[1 << 20];
static _Alignas(8) unsigned char g_ctl[4096];
static int g_pass = 0, g_fail = 0;

static void ck(int c, const char *w)
{
    if (c) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", w);
        g_fail += 1;
    }
}

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：名字表之前的 Θ(N²) 构建。文件头实测 2000 个名字约 146 ms，成本随 N² 增长
 * ⇒ 4000 档约 584 ms。 */
static double bad_quadratic_build_ms(uint32_t n)
{
    double ratio = (double)n / 2000.0;

    return 146.0 * ratio * ratio;
}

/* 错误 B：名字表只有一格，每次写入覆盖前一格（"最近写入胜出"）。
 * 返回查询的名字是否还在这一格里（1 = 还在）。 */
static int bad_cache_has(uint32_t queried, uint32_t last_written)
{
    return (queried == last_written) ? 1 : 0;
}

/* 错误 C：冲突判定比句柄而不是比结构。结构相等、分别构造的两个名字句柄不同 ⇒
 * 它答"不冲突"，重名被接受。 */
static int bad_locate_ptr_eq(uint32_t lhs, uint32_t rhs)
{
    return (lhs == rhs) ? 1 : 0;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    lz2_handle h = LZ2_HANDLE_NONE, found = LZ2_HANDLE_NONE, conf = LZ2_HANDLE_NONE;
    lz2_term names[SCALE_N];
    uint32_t i;
    clock_t t0;
    double ms;

    printf("naming is cheap and sound at scale\n");
    printf("======================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ty = srt(1u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, SCALE_CAP) == LZ_OK,
       "setup: pool");

    {
        int setup_ok = 1;

        for (i = 0u; i < SCALE_N; i += 1u) {
            names[i] = srt((lz2_level)(i + 2u));     /* distinct, built OUTSIDE the timing */
            if (lz2_obj_declare(&g_a, p, i + 1u, ty, LZ2_TERM_NONE, 0, 0u,
                                (uint8_t)LZ2_OBJ_INFO_NAME, &h) != LZ_OK) {
                setup_ok = 0;
                break;
            }
        }
        ck(setup_ok, "setup: all declarations");
        ck(i == SCALE_N, "setup: the loop ran to completion");
    }

    t0 = clock();
    for (i = 0u; i < SCALE_N; i += 1u) {
        lz2_handle hh = LZ2_HANDLE_NONE;

        if (lz2_obj_find(p, i + 1u, &hh) != LZ_OK ||
            lz2_obj_set_name(&g_a, p, hh, names[i]) != LZ_OK) {
            printf("  FAIL  naming failed at %u\n", (unsigned)i);
            return 1;
        }
    }
    ms = 1000.0 * (double)(clock() - t0) / (double)CLOCKS_PER_SEC;

    ck(ms < 50.0, "**building 4000 names is cheap** (criterion < 50 ms; Theta(N) gives ~2 ms)");
    printf("  measured: %.2f ms for %u names\n", ms, (unsigned)SCALE_N);

    /* ---- the oracle at scale: fast must not mean unsound ---- */
    ck(lz2_obj_locate(&g_a, p, names[SCALE_N / 2u], LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf != LZ2_HANDLE_NONE, "a name in the middle still locates to an object");

    ck(lz2_obj_locate(&g_a, p, names[SCALE_N - 1u], LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf != LZ2_HANDLE_NONE, "**the last name written is still findable**");

    {
        lz2_handle dup = LZ2_HANDLE_NONE;

        ck(lz2_obj_declare(&g_a, p, SCALE_N + 1u, ty, LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &dup) == LZ_OK, "a fresh object");
        ck(lz2_obj_set_name(&g_a, p, dup, names[7]) == LZ_E_OBJ_BAD_NAME,
           "**a duplicate name is still REFUSED at scale** (the index must not make locate blind)");
    }

    ck(lz2_obj_locate(&g_a, p, srt(90000u), LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf == LZ2_HANDLE_NONE, "an absent name reports no conflict");
    ck(lz2_obj_invariant(p) == LZ_OK, "the invariant holds at scale");
    (void)found;

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：判据 1 的 50 ms 预算（"building 4000 names is cheap"）。 */
        ck(bad_quadratic_build_ms(SCALE_N) == 584.0,
           "**违规样例 A：Θ(N²) 的错误构建在 4000 档答 584 ms**（判据要求 < 50 ms）");
        ck(bad_quadratic_build_ms(SCALE_N) > 50.0 && ms < 50.0,
           "违规样例 A：错误模型越过 50 ms 预算，而实测 ms 没有越过 ⇒ "
           "判据 'building 4000 names is cheap' 能抓出它");

        /* B：判据 "a name in the middle still locates to an object"。 */
        ck(bad_cache_has((uint32_t)names[SCALE_N / 2u], (uint32_t)names[SCALE_N - 1u]) == 0,
           "**违规样例 B：只知道最后一个名字的实现查不到中间的名字（答 0）**");
        {
            lz2_handle mid = LZ2_HANDLE_NONE;
            lz2_err em = lz2_obj_locate(&g_a, p, names[SCALE_N / 2u], LZ2_HANDLE_NONE, &mid);

            ck(em == LZ_OK && mid != LZ2_HANDLE_NONE &&
               bad_cache_has((uint32_t)names[SCALE_N / 2u], (uint32_t)names[SCALE_N - 1u]) != 1,
               "违规样例 B：实测中间的名字仍能定位到对象，错误实现答\"没有\" ⇒ "
               "判据 'a name in the middle still locates' 能抓出它");
        }
        ck(bad_cache_has((uint32_t)names[SCALE_N - 1u], (uint32_t)names[SCALE_N - 1u]) == 1,
           "违规样例 B 非恒真：最后一个名字它答得对 ⇒ 判据 "
           "'the last name written is still findable' 抓不到它");

        /* C：判据 "a duplicate name is still REFUSED at scale" —— 句柄相等 vs 结构相等。 */
        {
            lz2_term same = 0;
            lz2_handle dup2 = LZ2_HANDLE_NONE;
            lz2_err e2;

            (void)lz2_sort(&g_a, 9u, &same);   /* names[7] == Sort(9)，这里另建一个 */
            ck(same != names[7], "违规样例 C setup: 另建的 Sort(9) 是另一个句柄");
            ck(bad_locate_ptr_eq((uint32_t)same, (uint32_t)names[7]) == 0,
               "**违规样例 C：比句柄的冲突判定对结构相同的另建名字答\"不冲突\"(0)**");
            ck(lz2_obj_declare(&g_a, p, SCALE_N + 2u, ty, LZ2_TERM_NONE, 0, 0u,
                               (uint8_t)LZ2_OBJ_INFO_NAME, &dup2) == LZ_OK,
               "违规样例 C setup: 再建一个对象");
            e2 = lz2_obj_set_name(&g_a, p, dup2, same);
            ck(e2 == LZ_E_OBJ_BAD_NAME &&
               bad_locate_ptr_eq((uint32_t)same, (uint32_t)names[7]) == 0,
               "违规样例 C：实测结构相等的另建名字被拒（BAD_NAME），错误实现答\"不冲突\" ⇒ "
               "判据 'a duplicate name is still REFUSED at scale' 能抓出它");
        }
    }

    printf("\n======================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}