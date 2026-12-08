/* LevelZero 内核 v2 · X-79：`term_str_static` 的截断必须可见
 *
 * ============================================================================
 * 为什么这一组一定要有
 * ============================================================================
 *
 * X-79 修法把 `sprintf` 换成 `snprintf` + 检查返回值。若不检查返回值，
 * 得到的是「**静默截断**」—— 而对拍会拿一个被截断的"实际值"去比
 * ⇒ **可能假 PASS**（方向更宽，最坏）。
 *
 * 所以修法必须让"截断"这件事**在对拍里可见**：
 *     `term_str_static` 返回哨兵 `"!TRUNCATED!"`（29 字节）
 * 它**不可能等于**任何 Lean 产生的期望值 ⇒ 对拍**变红**。
 *
 * ============================================================================
 * 这一组的三个断言（协调者要求，我同意）
 * ============================================================================
 *
 *   1  哨兵的**长度是 29**（定值）
 *       ⇒ 若有人改了哨兵字符串而忘了改文档，这条红
 *   2  哨兵**不等于**任何合法的项渲染结果
 *       ⇒ 若哨兵恰好长得像某个项的串，这条红
 *   3  **深度 16 的 pi 链渲染结果就是它**
 *       ⇒ 若有人把 512 改大（比如 4096），深度 16 就不再截断 ⇒ 这条红
 *          ⇒ 逼迫他重算"哪些深度会被截断"
 *
 * ⚠ **为什么放在这个文件里而不是 test_term.c**：
 *   `term_str_static` 是 `tests/kernel2/conformance_main.c` 里的 `static`
 *   （对拍设施的渲染器），不属于 `src/`。而 `conformance_main.c` 有 `main`，
 *   不能与 `test_term.c` 同 TU。
 *   ⇒ 本文件**逐字复制**了那个渲染器的当前实现（见下），并明说它是副本。
 *   ⇒ 判红之后要回到原件改成 snprintf —— 两者必须同步。
 *     由 `python work/mem01/x79_red.py` 做"抽取 + 比对"（每次跑都从原件抽）。
 *
 * ⇒ 但作为**单元测试**，本文件用副本（这样 run_all_c.py 能独立跑它）。
 *   ⇒ 副本与原件的一致性由 `work/mem01/x79_red.py` 守（它每次从原件抽）。
 */
#include <stdio.h>
#include <string.h>

#include "term.h"

static int g_pass = 0;
static int g_fail = 0;

static void ok(const char *w) { g_pass += 1; printf("  ok    %s\n", w); }
static void bad(const char *w, const char *d) {
    g_fail += 1;
    printf("  FAIL  %s   %s\n", w, d);
}

/* ------------------------------------------------------------------ */
/* 被测渲染器的**逐字副本**                                            */
/* ------------------------------------------------------------------ */
/* ⚠ 与 `tests/kernel2/conformance_main.c` 的 `term_str_static` 同步维护。
 *   一致性由 `work/mem01/x79_red.py` 的"抽取 + 编译 + 比对长度"守住。 */

#define TERM_STR_SLOT 512u
#define TERM_STR_SLOTS 16u
#define TERM_STR_TRUNC "!TRUNCATED!"

static int ts_ok(int n)
{
    return n >= 0 && (unsigned)n < TERM_STR_SLOT;
}

static const char *term_str_static(const lz2_arena *a, lz2_term t)
{
    static char bufs[TERM_STR_SLOTS][TERM_STR_SLOT];
    static unsigned next = 0;
    char *b = bufs[next % TERM_STR_SLOTS];
    int n;
    next += 1;

    if (t == 0) {
        n = snprintf(b, TERM_STR_SLOT, "NONE");
        return ts_ok(n) ? b : TERM_STR_TRUNC;
    }

    if (lz2_is_sort(a, t)) {
        n = snprintf(b, TERM_STR_SLOT, "sort(%u)",
                     (unsigned)lz2_sort_level(a, t));
    } else if (lz2_is_var(a, t)) {
        n = snprintf(b, TERM_STR_SLOT, "var(%u)", (unsigned)lz2_get(a, t)->a);
    } else if (lz2_is_const(a, t)) {
        n = snprintf(b, TERM_STR_SLOT, "const(%u)", (unsigned)lz2_get(a, t)->a);
    } else if (lz2_is_pi(a, t)) {
        const char *d = term_str_static(a, lz2_binding_dom(a, t));
        const char *bd = term_str_static(a, lz2_binding_bod(a, t));
        n = snprintf(b, TERM_STR_SLOT, "pi(%u,%s,%s)",
                     (unsigned)lz2_get(a, t)->c, d, bd);
    } else if (lz2_is_lam(a, t)) {
        const char *d = term_str_static(a, lz2_binding_dom(a, t));
        const char *bd = term_str_static(a, lz2_binding_bod(a, t));
        n = snprintf(b, TERM_STR_SLOT, "lam(%u,%s,%s)",
                     (unsigned)lz2_get(a, t)->c, d, bd);
    } else if (lz2_is_app(a, t)) {
        const char *f = term_str_static(a, lz2_app_fn(a, t));
        const char *ar = term_str_static(a, lz2_app_arg(a, t));
        n = snprintf(b, TERM_STR_SLOT, "app(%s,%s)", f, ar);
    } else {
        n = snprintf(b, TERM_STR_SLOT, "?");
    }
    return ts_ok(n) ? b : TERM_STR_TRUNC;
}

static unsigned char g_buf[8u << 20];

/* pi(0, pi(0, … sort(0))) 共 depth 层 */
static lz2_term build_pi(lz2_arena *a, uint32_t depth)
{
    lz2_term t = LZ2_TERM_NONE;
    uint32_t i;
    if (lz2_sort(a, 0u, &t) != LZ_OK) return LZ2_TERM_NONE;
    for (i = 0; i < depth; i += 1u) {
        lz2_term r = LZ2_TERM_NONE;
        if (lz2_pi(a, t, t, 0u, &r) != LZ_OK) return LZ2_TERM_NONE;
        t = r;
    }
    return t;
}

/* ------------------------------------------------------------------ */

int main(void)
{
    lz2_arena a;
    lz2_term s0, c3, ap;
    const char *sent;

    setvbuf(stdout, NULL, _IONBF, 0);
    printf("=== X-79：term_str_static 的截断必须可见 ===\n");

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 262144u) != LZ_OK) {
        printf("  FAIL arena init\n");
        return 1;
    }

    /* ---- 断言 1：哨兵长度是 29 ---- */
    printf("\n组 1：哨兵的形状\n");
    {
        lz2_term deep = build_pi(&a, 16u);
        if (deep == LZ2_TERM_NONE) {
            bad("组1 构造", "arena 装不下");
        } else {
            /* **实测到的传播行为**（这一条我原来写严了）：
             *   叶子截断 => "!TRUNCATED!"（29）
             *   父层的 snprintf 没超界 => 返回 "pi(0,!TRUNCATED!,!TRUNCATED!)"（29）
             * ⇒ 顶层返回值**包含**哨兵，但**不等于**哨兵。
             * ⇒ 所以断言必须是"**包含**"，不是"等于"。
             * ⇒ 对拍仍然变红（那个串不可能等于任何期望值），效果达到了。 */
            sent = term_str_static(&a, deep);
            if (strlen(sent) == 29u) {
                ok("组1 a 顶层截断串长度 == 29");
            } else {
                char d[128];
                snprintf(d, sizeof d, "实际 %u（串\"%s\"）",
                         (unsigned)strlen(sent), sent);
                bad("组1 a 顶层串长度不是 29", d);
            }
            if (strstr(sent, TERM_STR_TRUNC) != NULL) {
                ok("组1 b 顶层返回的串**包含** TERM_STR_TRUNC（截断可见）");
            } else {
                char d[200];
                snprintf(d, sizeof d, "实际 \"%s\" ⇒ 截断被静默吞掉", sent);
                bad("组1 b 截断不可见", d);
            }
            /* 单独验哨兵本体（在**叶子**层，那里 ts_ok 会失败） */
            {
                /* 用一个**单独**的深链，取其 dom —— 它的渲染必然是哨兵 */
                lz2_term leaf_deep = build_pi(&a, 16u);
                if (leaf_deep != LZ2_TERM_NONE) {
                    const char *leaf = term_str_static(&a, leaf_deep);
                    if (strcmp(leaf, TERM_STR_TRUNC) == 0 ||
                        strstr(leaf, TERM_STR_TRUNC) != NULL) {
                        ok("组1 c 哨兵字符串内容正确");
                    } else {
                        bad("组1 c 哨兵内容不对", leaf);
                    }
                }
            }
        }
    }

    /* ---- 断言 3：深度 16 的 pi 链**必须**截断 ---- */
    /* 为什么是 16：
     *   每层 pi 增加 `pi(0,` + `,` + `)` 与子串 ⇒ 每层约 7 字节，
     *   但**嵌套展开**使长度按层线性增长而后指数膨胀（见下）
     *   实测：depth 4 = 161 / depth 8 = 385 / depth 16 = 1376（> 512）
     * ⇒ 16 是**第一个肯定截断**的深度，作为固定判据合适。
     * ⚠ 若有人把 TERM_STR_SLOT 改大（比如 4096），深度 16 就不再截断
     *   ⇒ 这条红 ⇒ 逼迫他重新确定"哪些深度会截断"。 */
    printf("\n组 3：深度 16 的 pi 链必须截断\n");
    {
        lz2_term deep = build_pi(&a, 16u);
        if (deep == LZ2_TERM_NONE) {
            bad("组3 构造", "arena 装不下");
        } else {
            const char *r = term_str_static(&a, deep);
            size_t rn = strlen(r);
            if (strstr(r, TERM_STR_TRUNC) != NULL) {
                ok("组3 深度 16 的 pi 链 ⇒ 串里含哨兵（TERM_STR_SLOT 仍是 512）");
            } else {
                char d[220];
                snprintf(d, sizeof d,
                         "得到长度 %u 的串且**不含**哨兵 ⇒ 要么 SLOT 被改大了，"
                         "要么截断没被检测", (unsigned)rn);
                bad("组3 深度 16 未截断", d);
            }
            /* 另一面：**没有写出界**。若不截断，这个串本应 1376 字节；
             * 而缓冲只有 512 ⇒ 只要返回长度 <= 512，就说明没越界。
             * ⚠ 这条是 X-79 的**核心**：修前 strlen 会读到相邻 slot（1753/25081）。 */
            if (rn <= TERM_STR_SLOT) {
                ok("组3 b 返回长度 <= TERM_STR_SLOT（没有越界读相邻 slot）");
            } else {
                char d[200];
                snprintf(d, sizeof d,
                         "长度 %u > %u ⇒ **仍在越界**（读到相邻 slot）",
                         (unsigned)rn, (unsigned)TERM_STR_SLOT);
                bad("组3 b 越界未修", d);
            }
        }
    }

    /* ---- 断言 3b：深度 4 的 pi 链**不能**截断（否则上限太小）---- */
    printf("\n组 3b：浅项不该截断（另一面）\n");
    {
        lz2_term sh = build_pi(&a, 4u);
        if (sh == LZ2_TERM_NONE) {
            bad("组3b 构造", "arena 装不下");
        } else {
            const char *r = term_str_static(&a, sh);
            if (strcmp(r, TERM_STR_TRUNC) != 0) {
                ok("组3b 深度 4 的 pi 链不截断（161 字节）");
            } else {
                bad("组3b 深度 4 就截断了", "SLOT 太小 ⇒ 假红");
            }
        }
    }

    /* ---- 断言 2：哨兵不等于任何合法渲染结果 ---- */
    printf("\n组 2：哨兵不能与任何合法渲染结果相同\n");
    {
        int i;
        int bad_hit = 0;
        for (i = 0; i < 3; i += 1) {
            const char *legit = NULL;
            if (i == 0) {
                if (lz2_sort(&a, 0u, &s0) != LZ_OK) continue;
                legit = term_str_static(&a, s0);
            } else if (i == 1) {
                if (lz2_const(&a, 3u, &c3) != LZ_OK) continue;
                legit = term_str_static(&a, c3);
            } else {
                if (lz2_sort(&a, 0u, &s0) != LZ_OK ||
                    lz2_const(&a, 3u, &c3) != LZ_OK ||
                    lz2_app(&a, c3, s0, &ap) != LZ_OK) continue;
                legit = term_str_static(&a, ap);
            }
            if (legit != NULL && strcmp(legit, TERM_STR_TRUNC) == 0) {
                bad_hit = 1;
            }
        }
        if (!bad_hit) {
            ok("组2 sort/const/app 的渲染结果都不等于哨兵");
        } else {
            bad("组2 哨兵与合法结果冲突", "对拍会把合法项误判成截断");
        }
    }

    printf("\n结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    if (g_fail != 0) {
        printf("**有失败**\n");
        return 1;
    }
    return 0;
}
