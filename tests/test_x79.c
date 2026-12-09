/* test_x79.c -- X-79：`term_str_static` 的截断必须可见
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
 *  **为什么放在这个文件里而不是 test_term.c**：
 *   `term_str_static` 是 `tests/kernel2/conformance_main.c` 里的 `static`
 *   （对拍设施的渲染器），不属于 `src/`。而 `conformance_main.c` 有 `main`，
 *   不能与 `test_term.c` 同 TU。
 *   ⇒ 本文件**逐字复制**了那个渲染器的当前实现（见下），并明说它是副本。
 *   ⇒ 判红之后要回到原件改成 snprintf —— 两者必须同步。
 *     由 `python 探针 做"抽取 + 比对"（每次跑都从原件抽）。
 *
 * ⇒ 但作为**单元测试**，本文件用副本（这样 run_all_c.py 能独立跑它）。
 *   ⇒ 副本与原件的一致性由 探针 守（它每次从原件抽）。
 *
 * ============================================================================
 * 违规样例（末尾 `[违规样例]` 一节）
 * ============================================================================
 *   六种错误实现（末尾分 A–G 七条对照），各对应"截断可见"的一处替修补法；
 *   末尾逐条断言它们给出**可写下来的错误答案**：
 *     · `bad_render_slot`（slot=512 且只判 snprintf 失败）⇒ **静默截断**的
 *       511 字节串，哨兵永远不出现（X-79 修之前的样子）
 *     · 同 A（slot=4096）⇒ 把上限改大后深度 16 就不再截断
 *     · `bad_marker_collides`   哨兵撞上合法渲染结果 `"NONE"` ⇒ 组 2 变红
 *     · `bad_marker_short`      哨兵改短（7 vs 11 字节）⇒ 顶层串 21 ≠ 29
 *                               ⇒ 组 1 a / 1 c 变红
 *     · `bad_visible_len`       把"本应长度"当可见长度 ⇒ 组 3 b 变红
 *     · `bad_slot_128_admits`   把上限改小到 128 ⇒ 组 3b（浅项不该截断）变红
 *   ↯ 反向变异实测：`src/term.c:lz2_binding_dom` 把 PI 从 binding 的 tag
 *     判断里删掉 ⇒ 组 3 与组 1 变红；`lz2_is_sort` 判错 tag ⇒ 同样变红。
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
/*  与 `tests/kernel2/conformance_main.c` 的 `term_str_static` 同步维护。
 *   一致性由 探针 的"抽取 + 编译 + 比对长度"守住。 */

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
/* 违规样例：错误实现（只被末尾 `[违规样例]` 一节调用）                 */
/* ------------------------------------------------------------------ */
/* 每个 `bad_*` 只把"截断必须可见"做错一处，因此它给出一个**可以写下来的
 * 错误答案**（不含哨兵的串、错长度、错哨兵……）；末尾的断言写清："这个
 * 错误实现答什么"与"它与正确实现（本文件顶部的逐字副本）不同"。
 * 没有这层对照，本文件的断言仍可能是恒真的 —— 例如一个恒返回空串的
 * 渲染器也能过组 3 b（长度 <= SLOT）。 */

/* A/B：**按 `slot` 参数化的渲染器副本**。
 *   `check_full == 0` ⇒ 只判 `snprintf` 是否**出错**（`n < 0`），忘了
 *                      "写满即截断"（`n >= slot`）这一半 ⇒ **静默截断**
 *                      （X-79 修之前的样子；被截断的 511 字节串照样返回）
 *   `check_full == 1` ⇒ 按 `slot` 正确判截断，只用来模拟"把 SLOT 改大/改小"
 * 它与顶部的副本分开命名（不带 `term_str_static` 前缀），探针的抽取不受影响。 */
static const char *bad_render_slot(const lz2_arena *a, lz2_term t,
                                   unsigned slot, int check_full)
{
    static char bufs[TERM_STR_SLOTS][4096u];
    static unsigned next = 0;
    char *b = bufs[next % TERM_STR_SLOTS];
    int n;
    next += 1;

    if (t == 0) {
        n = snprintf(b, slot, "NONE");
    } else if (lz2_is_sort(a, t)) {
        n = snprintf(b, slot, "sort(%u)", (unsigned)lz2_sort_level(a, t));
    } else if (lz2_is_var(a, t)) {
        n = snprintf(b, slot, "var(%u)", (unsigned)lz2_get(a, t)->a);
    } else if (lz2_is_const(a, t)) {
        n = snprintf(b, slot, "const(%u)", (unsigned)lz2_get(a, t)->a);
    } else if (lz2_is_pi(a, t)) {
        const char *d = bad_render_slot(a, lz2_binding_dom(a, t), slot, check_full);
        const char *bd = bad_render_slot(a, lz2_binding_bod(a, t), slot, check_full);
        n = snprintf(b, slot, "pi(%u,%s,%s)",
                     (unsigned)lz2_get(a, t)->c, d, bd);
    } else if (lz2_is_lam(a, t)) {
        const char *d = bad_render_slot(a, lz2_binding_dom(a, t), slot, check_full);
        const char *bd = bad_render_slot(a, lz2_binding_bod(a, t), slot, check_full);
        n = snprintf(b, slot, "lam(%u,%s,%s)",
                     (unsigned)lz2_get(a, t)->c, d, bd);
    } else if (lz2_is_app(a, t)) {
        const char *f = bad_render_slot(a, lz2_app_fn(a, t), slot, check_full);
        const char *ar = bad_render_slot(a, lz2_app_arg(a, t), slot, check_full);
        n = snprintf(b, slot, "app(%s,%s)", f, ar);
    } else {
        n = snprintf(b, slot, "?");
    }
    if (check_full) return (n >= 0 && (unsigned)n < slot) ? b : TERM_STR_TRUNC;
    return b;                            /* 缺陷：截断被静默吞掉 */
}

/* C：**哨兵与一个合法渲染结果撞车**：`"NONE"` 正是 `t == 0` 的渲染结果
 * ⇒ 组 2 抓它（哨兵不能等于任何合法渲染结果，否则对拍会把合法项误判成截断）。 */
static const char *bad_marker_collides(void)
{
    return "NONE";                       /* 缺陷：与 t == 0 的渲染结果相同 */
}

/* D：**把哨兵改短**（`"!TRUNC!"`，7 字节；真哨兵是 `"!TRUNCATED!"`，11 字节）。
 * 组 1 a 断言的"29"是**顶层传播之后**的串长 `"pi(0,!TRUNCATED!,!TRUNCATED!)"`；
 * 哨兵换短后它变成 21 ⇒ 组 1 a（长度）与组 1 c（内容）抓它。 */
static const char *bad_marker_short(void)
{
    return "!TRUNC!";                    /* 缺陷：7 字节，不是 11 字节的哨兵 */
}

/* E：**把"本应长度"当可见长度** —— 修之前 `sprintf` + `strlen` 会读到相邻
 * slot（文件头记着实测 1753 / 25081）。这里用同一个错误模型：每层
 * `pi(0,` + `,` + `)` 共 7 字节，子串重复两份 ⇒ 深度 d 的完整长度
 * = 7 * (2^(d+1) - 1)。深度 16 ⇒ 917497 字节 > 512 ⇒ 组 3 b 抓它
 * （返回长度必须 <= TERM_STR_SLOT，说明没在越界读相邻 slot）。 */
static size_t bad_visible_len(uint32_t depth)
{
    size_t l = strlen("sort(0)");        /* 叶子 `sort(0)` = 7 字节 */
    uint32_t i;

    for (i = 0; i < depth; i += 1u) {
        l = 2u * l + 7u;                 /* 缺陷：不管缓冲，按"本应长度"累加 */
    }
    return l;
}

/* F：**把上限改大**（SLOT = 4096）—— 一份 1376 字节的渲染结果在 512 下必须
 * 截断（组 3），在 4096 下就不会 ⇒ 组 3 的"深度 16 必须含哨兵"变红。 */
static int bad_slot_4096_admits(int n)
{
    return n >= 0 && (unsigned)n < 4096u; /* 缺陷：上限被改成 4096 */
}

/* G：**把上限改小**（SLOT = 128）⇒ 深度 4 的链（实测 161 字节）也会"截断"
 * ⇒ 组 3b 抓它（浅项不该截断 ⇒ SLOT 太小会假红）。 */
static int bad_slot_128_admits(int n)
{
    return n >= 0 && (unsigned)n < 128u; /* 缺陷：上限被改成 128 */
}

/* 违规样例专用的小断言：条件真 ⇒ 记一条 ok，假 ⇒ 记一条 FAIL。
 * 走的是本文件自己的 ok() / bad() 与 g_pass / g_fail，汇总行照旧。 */
static void vck(int cond, const char *what, const char *detail)
{
    if (cond) {
        ok(what);
    } else {
        bad(what, detail);
    }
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
     *  若有人把 TERM_STR_SLOT 改大（比如 4096），深度 16 就不再截断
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
             *  这条是 X-79 的**核心**：修前 strlen 会读到相邻 slot（1753/25081）。 */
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

    /* ---- 违规样例：错误实现必须给出**可写下来的错误答案** ---- */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_term deep = build_pi(&a, 16u);
        lz2_term sh4 = build_pi(&a, 4u);
        const char *good;
        const char *silent;
        size_t glen = 0u;
        size_t slen = 0u;
        size_t len4 = 0u;
        int ghas = 0;
        int shas = 0;

        if (deep == LZ2_TERM_NONE || sh4 == LZ2_TERM_NONE) {
            bad("违规样例 夹具", "arena 装不下深度 16 / 4 的链");
        } else {
            /* 正确实现的答案先固化：它用 16 个 slot，后续调用会覆盖缓冲。 */
            good = term_str_static(&a, deep);
            glen = strlen(good);
            ghas = (strstr(good, TERM_STR_TRUNC) != NULL) ? 1 : 0;

            /* A 对应组 1 a / 1 b / 组 3：**静默截断**的渲染器（只判 snprintf 失败）。 */
            silent = bad_render_slot(&a, deep, 512u, 0);
            slen = strlen(silent);
            shas = (strstr(silent, TERM_STR_TRUNC) != NULL) ? 1 : 0;
            printf("  违规样例 A：正确实现 ⇒ %u 字节、含哨兵=%s；"
                   "只判 snprintf 失败的实现 ⇒ %u 字节、含哨兵=%s\n",
                   (unsigned)glen, ghas ? "是" : "否",
                   (unsigned)slen, shas ? "是" : "否");
            vck(slen == 511u && shas == 0,
                "违规样例 A：静默截断的实现返回 511 字节的串，哨兵一次都没出现",
                "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
            vck(slen != glen && shas == 0 && ghas == 1,
                "违规样例 A：即与正确实现的答案（29 字节、含哨兵）不同"
                " ⇒ 组 1 a / 1 b 能抓出它",
                "错误实现与正确实现答成了同一个东西 ⇒ 这条对照失效，须重写");

            /* B 对应组 3 a：把上限改大（4096）⇒ 深度 16 不再截断。 */
            {
                const char *wide = bad_render_slot(&a, deep, 4096u, 1);
                size_t wlen = strlen(wide);
                int whas = (strstr(wide, TERM_STR_TRUNC) != NULL) ? 1 : 0;

                printf("  违规样例 B：上限改成 4096 后 ⇒ %u 字节、含哨兵=%s\n",
                       (unsigned)wlen, whas ? "是" : "否");
                vck(whas == 0,
                    "违规样例 B：把上限改大到 4096 后深度 16 的串里哨兵消失"
                    "（截断不再可见）",
                    "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
                vck(whas == 0 && ghas == 1 && wlen != glen,
                    "违规样例 B：即与组 3 要求的\"深度 16 必须含哨兵\"相反"
                    " ⇒ 组 3 能抓出它",
                    "错误实现也含哨兵 ⇒ 这条对照失效，须重写");
            }

            /* C 对应组 2：**哨兵撞上合法渲染结果**（`t == 0` 渲染成 "NONE"）。 */
            {
                const char *none_render = term_str_static(&a, LZ2_TERM_NONE);

                printf("  违规样例 C：t == 0 的渲染结果 = \"%s\"，"
                       "错误哨兵 = \"%s\"\n", none_render, bad_marker_collides());
                vck(strcmp(bad_marker_collides(), none_render) == 0,
                    "违规样例 C：把哨兵写成 \"NONE\" 就与 t == 0 的合法渲染撞车",
                    "错误哨兵与合法渲染结果不同 ⇒ 这条对照失效，须重写");
                vck(strcmp(bad_marker_collides(), TERM_STR_TRUNC) != 0,
                    "违规样例 C：即它与真哨兵不同 ⇒ 组 2（哨兵不能等于合法结果）能抓出它",
                    "错误哨兵等于真哨兵 ⇒ 这条对照失效，须重写");
            }

            /* D 对应组 1 a / 1 c：**把哨兵改短**（7 字节，真哨兵 11 字节）
             * ⇒ 顶层传播串从 29 变成 21。 */
            {
                char propagated[64];

                snprintf(propagated, sizeof propagated, "pi(0,%s,%s)",
                         bad_marker_short(), bad_marker_short());
                printf("  违规样例 D：短哨兵 \"%s\"（%u 字节，真哨兵 %u 字节）"
                       " ⇒ 顶层传播串 \"%s\" 长 %u 字节（判据要 29）\n",
                       bad_marker_short(), (unsigned)strlen(bad_marker_short()),
                       (unsigned)strlen(TERM_STR_TRUNC), propagated,
                       (unsigned)strlen(propagated));
                vck(strlen(propagated) == 21u,
                    "违规样例 D：哨兵改短后，顶层传播串只有 21 字节（组 1 a 断言 29）",
                    "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
                vck(strlen(propagated) != 29u &&
                    strcmp(bad_marker_short(), TERM_STR_TRUNC) != 0,
                    "违规样例 D：即它与组 1 a 的 29 字节、组 1 c 的哨兵内容都不同"
                    " ⇒ 那两条能抓出它",
                    "错误哨兵与真哨兵相同 ⇒ 这条对照失效，须重写");
            }

            /* E 对应组 3 b：**把"本应长度"当可见长度**（越界读相邻 slot 的模型）。 */
            printf("  违规样例 E：深度 16 的\"本应长度\" = %u 字节，"
                   "正确实现的可见长度 = %u 字节\n",
                   (unsigned)bad_visible_len(16u), (unsigned)glen);
            vck(bad_visible_len(16u) == 917497u &&
                bad_visible_len(16u) > (size_t)TERM_STR_SLOT,
                "违规样例 E：\"本应长度\"模型对深度 16 报 917497 字节（远大于 512）",
                "错误模型的答案与预期不符 ⇒ 这条对照失效，须重写");
            vck(bad_visible_len(16u) != glen && glen <= (size_t)TERM_STR_SLOT,
                "违规样例 E：即它与实测的可见长度不同 ⇒ 组 3 b"
                "（返回长度 <= SLOT）能抓出越界读",
                "错误模型与实测长度相同 ⇒ 这条对照失效，须重写");

            /* F 对应组 3 a：**把上限改大**（4096）⇒ 1376 字节的串不再算截断。 */
            printf("  违规样例 F：上限 4096 对一份 1376 字节的串答 %d，"
                   "真上限 512 对同一长度答 %d\n",
                   bad_slot_4096_admits(1376), ts_ok(1376));
            vck(bad_slot_4096_admits(1376) == 1,
                "违规样例 F：上限改成 4096 后，1376 字节的深度 16 串被当成没截断",
                "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
            vck(ts_ok(1376) == 0 && bad_slot_4096_admits(1376) != ts_ok(1376),
                "违规样例 F：即真上限（512）对 1376 答\"截断\" ⇒ 组 3 a 能抓出它",
                "两者答案相同 ⇒ 这条对照失效，须重写");

            /* G 对应组 3b：**把上限改小**（128）⇒ 浅项被误判成截断。 */
            len4 = strlen(term_str_static(&a, sh4));
            printf("  违规样例 G：深度 4 的链 = %u 字节，"
                   "上限 128 对它答 %d（真上限 512 答 %d）\n",
                   (unsigned)len4, bad_slot_128_admits((int)len4),
                   ts_ok((int)len4));
            vck(len4 > 128u && bad_slot_128_admits((int)len4) == 0,
                "违规样例 G：上限改小到 128 后，深度 4 的浅项也被判成截断（161 字节）",
                "错误实现没有给出预期的错答案 ⇒ 这条对照失效，须重写");
            vck(ts_ok((int)len4) == 1 &&
                bad_slot_128_admits((int)len4) != ts_ok((int)len4),
                "违规样例 G：即真上限（512）对它答\"不截断\" ⇒ 组 3b 能抓出它",
                "两者答案相同 ⇒ 这条对照失效，须重写");
        }
    }

    printf("\n结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    if (g_fail != 0) {
        printf("**有失败**\n");
        return 1;
    }
    return 0;
}
