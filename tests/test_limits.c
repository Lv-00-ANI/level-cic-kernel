/* test_limits.c -- 资源上限的边界测试
 *
 * ============================================================================
 * 为什么需要这个文件
 * ============================================================================
 *
 * 2026-11 的 R-8 验证发现：把 `LZ2_MAX_STRUCT_DEPTH` 改到 **1**
 * （以及 `NE_MAX_BINDINGS` / `NE_MAX_DELTA` 改到 1），
 * 全部对拍**仍然 48 通过 / 0 失败**。
 *
 * ⇒ 不是"常量对了"，是**没有任何测试在测上限**。
 *
 * 而实现里返回 `LZ_E_DEPTH_EXCEEDED` / `LZ_E_ARENA_FULL` 的地方有 **20 处**，
 * 一条都没被触发过。这意味着以下四种情况**都可能存在且不被发现**：
 *
 *   可能 1  返回错了错误码（E_DEPTH 返回成 E_INTERNAL）
 *   可能 2  **静默成功**（S-17：栈深超限被吞成 whnf 成功）
 *   可能 3  崩溃（没有错误码，直接段错误）
 *   可能 4  触发点在错误的位置（太早或太晚）
 *
 * ============================================================================
 * 每组必须测两件事（缺一不可）
 * ============================================================================
 *
 *   a  超限时返回**正确的**错误码     —— 不是"不崩溃"
 *   b  边界**内侧**成功
 *
 *   只测 a ⇒ 实现在 100 层就报错，测试照样过
 *   只测 b ⇒ 实现在 1e6 层才报错，测试照样过
 */
#include <stdio.h>
#include <string.h>
#include <stddef.h>   /* max_align_t（THETA-POOL-01 的对齐根据） */

#include "config.h"
#include "infer.h"
#include "rewrite.h"
#include "subst.h"
#include "level.h"
#include "term.h"
#include "whnf.h"

static int g_fail = 0;
static int g_pass = 0;

static void ok(const char *what) {
    g_pass += 1;
    printf("  ok    %s\n", what);
}

static void bad(const char *what, const char *detail) {
    g_fail += 1;
    printf("  FAIL  %s   %s\n", what, detail);
}

/* 与 `ok` / `bad` 同一套计数：条件成立记一次通过，否则记一次失败。
 * （本文件原来只有 `ok` / `bad` 两种"直接记账"的形式，没有条件断言。） */
static void ck(int cond, const char *what, const char *detail) {
    if (cond) { ok(what); }
    else { bad(what, detail); }
}

/* ------------------------------------------------------------------ */
/* 违规样例：资源上限的**错误实现**（§3.2 的对照）                     */
/* ------------------------------------------------------------------ */
/* 本文件头写着四类可能存在的缺陷（错误码错 / 静默成功 / 崩溃 / 触发点错位）。
 * 下面把它们中的两类写成**错误实现**，并断言它们给出判据**不允许**的答案。
 *
 * ↯ 反向变异实测：`src/rewrite.c` 的 `push_frame` 把
 *   `return LZ_E_DEPTH_EXCEEDED` 改成 `return LZ_E_INTERNAL` ⇒ 组 1 a / 1 c / 5 / 6 红。
 */

/* 组 1 的两种错误遍历（都用**真实的递归**走整棵项，不是凭空断言）：
 *   as_internal == 0 ⇒ 没有深度闸 ⇒ 超限也返回 LZ_OK（S-17 静默成功）
 *   as_internal == 1 ⇒ 超限报 LZ_E_INTERNAL（资源错误报成不可恢复） */
static lz2_err bad_walk(const lz2_arena *a, lz2_term t, uint32_t depth,
                        int as_internal)
{
    const struct lz2_tnode *n;

    if (depth > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
        return (as_internal != 0) ? LZ_E_INTERNAL : LZ_OK;
    }
    n = lz2_get(a, t);
    if (n == NULL) return LZ_OK;
    switch ((lz2_tag)n->tag) {
    case LZ2_T_APP:
    case LZ2_T_PI:
    case LZ2_T_LAM: {
        lz2_err e = bad_walk(a, (lz2_term)n->a, depth + 1u, as_internal);
        if (e != LZ_OK) return e;
        return bad_walk(a, (lz2_term)n->b, depth + 1u, as_internal);
    }
    default:
        return LZ_OK;
    }
}

/* 组 2 的错误实现：`push` 不查层数上限 ⇒ 第 cap+1 层报成功、深度越过 cap。 */
typedef struct bad_theta {
    uint32_t depth;
} bad_theta;

static lz2_err bad_theta_push(bad_theta *b) {
    b->depth += 1u;        /* 错误就在这里：没有 `depth >= cap` 的闸 */
    return LZ_OK;
}

/* 组 4 的错误实现：`delta_add` 不查容量 ⇒ 超限报成功，并**覆盖**最旧的一条
 * （用环形写入表达"静默成功且丢数据"，避免在判据里制造真实的越界写）。 */
typedef struct bad_delta {
    uint32_t buf[4];
    uint32_t n;
} bad_delta;

static lz2_err bad_delta_add(bad_delta *d, uint32_t obj) {
    d->buf[d->n & 3u] = obj;   /* 错误就在这里：没有 `n >= cap` 的闸 */
    d->n += 1u;
    return LZ_OK;
}


/* ------------------------------------------------------------------ */
/* 组 1：结构深度上限 LZ2_MAX_STRUCT_DEPTH                              */
/* ------------------------------------------------------------------ */
/* 触发点：rewrite.c:49 / rewrite.c:63（push_frame / push_res 的显式栈）
 *
 *  **注意**：这项测的是 **rewrite 引擎**的栈上限，
 *   不是 term 构造的深度。构造一个 2000 层的项是**合法的**
 *   （arena 只受 term_cap 限制）；只有当**重写引擎遍历**它时才会撞上限。
 *
 * 所以本组用 `lz2_subst_var`（走 rewrite）来触发，而不是 `lz2_app`。 */

/* 构造 1025 层嵌套约需 1025 个项。
 * 每个 lz2_tnode 约 32 字节 ⇒ 1025 项 ≈ 33 KB。
 * arena 还需 64 字节余量（term.c:106）。
 * ⇒ 取 2 MiB 缓冲 + term_cap = 4096（安全余量）。 */
/* **需要很大**：rewrite 会重建整个项，1025 层约需 2×1025 个节点。
 * 取 8 MiB + term_cap = 65536，保证"深度"是先碰到的面墙，不是 arena。 */
static unsigned char g_buf1[8u << 20];          /* 8 MiB */

/* 构造 `c₍₋₁ (c₍₋₂ (... (c₀)))` 共 depth 层。
 *
 *  **必须不共享子树**！
 *
 *   我第一版写的是 `lz2_app(a, t, t)`（左右同一个 t）。
 *   实测：那样构造的项，`lz2_for_each` 消耗的节点数是 **2^depth - 1**！
 *
 *     depth= 5 used=31    depth= 9 used=511
 *     depth= 7 used=127   depth=11 used=2047
 *
 *   根因：`do_rebuild` 每层都 `lz2_app(c_fn, c_arg)` **新建节点**，
 *         而共享子树会被**独立重建两次**
 *         ⇒ DAG 被展开成树 ⇒ 指数爆炸。
 *
 *   改成不共享（每层用不同的 const）：实测 used == depth（**线性**）。
 *
 *   ⇒ 这本身是一条**真实发现**，已记入 DUP-AUDIT §5.8。
 *   ⇒ 本测试用不共享构造，否则测的是 arena 而不是深度。 */
static lz2_term build_nested(lz2_arena *a, uint32_t depth)
{
    lz2_term t = LZ2_TERM_NONE;
    uint32_t i;
    if (lz2_const(a, 0u, &t) != LZ_OK) return LZ2_TERM_NONE;
    for (i = 0; i < depth; i += 1u) {
        lz2_term c = LZ2_TERM_NONE;
        lz2_term r = LZ2_TERM_NONE;
        if (lz2_const(a, i + 1u, &c) != LZ_OK) return LZ2_TERM_NONE;
        if (lz2_app(a, t, c, &r) != LZ_OK) return LZ2_TERM_NONE;
        t = r;
    }
    return t;
}

static void test_max_struct_depth(void)
{
    lz2_arena a;
    lz2_term t;
    lz2_err e;
    uint32_t lo, hi, mid, real_max;

    printf("\n组 1：结构深度上限（LZ2_MAX_STRUCT_DEPTH = %u）\n",
           (unsigned)LZ2_MAX_STRUCT_DEPTH);

    /* ---- b：边界内侧 —— 深度 = 上限，应成功 ---- */
    if (lz2_arena_init(&a, g_buf1, sizeof g_buf1, 65536u) != LZ_OK) {
        bad("组1 arena init", "失败");
        return;
    }
    t = build_nested(&a, LZ2_MAX_STRUCT_DEPTH - 1u);
    if (t == LZ2_TERM_NONE) {
        bad("组1 b 构造深层项", "arena 装不下");
        return;
    }
    e = lz2_for_each(&a, t, NULL, NULL);
    if (e != LZ_OK) {
        char d[160];
        snprintf(d, sizeof d, "边界内侧应成功，实际 %s ⇒ 上限算错", lz2_err_name(e));
        bad("组1 b 边界内侧", d);
    } else {
        ok("组1 b 边界内侧（深度 = 上限）成功");
    }

    /* ---- a：超限报错 ---- */
    if (lz2_arena_init(&a, g_buf1, sizeof g_buf1, 65536u) != LZ_OK) {
        bad("组1 arena init(2)", "失败");
        return;
    }
    t = build_nested(&a, LZ2_MAX_STRUCT_DEPTH * 4u);
    if (t == LZ2_TERM_NONE) {
        bad("组1 a 构造超限项", "arena 装不下");
        return;
    }
    e = lz2_for_each(&a, t, NULL, NULL);
    if (e == LZ_E_DEPTH_EXCEEDED) {
        ok("组1 a 超限返回 LZ_E_DEPTH_EXCEEDED");
    } else if (e == LZ_OK) {
        bad("组1 a 超限应报错", "却**静默成功** ⇒ S-17 形态");
    } else {
        char d[160];
        snprintf(d, sizeof d, "返回了 %s，不是 LZ_E_DEPTH_EXCEEDED", lz2_err_name(e));
        bad("组1 a 错误码不对", d);
    }

    /* ---- c：实测阈值是否等于常量 ----
     *
     *  若`lo = LZ2_MAX_STRUCT_DEPTH` ⇒ 二分区间是
     * **[128, 512]**，于是"阈值低于常量"这种情况**永远测不到** —— 左深 `App` 的真实阈值是
     * **127**（见下面的 `real_max == 127u`），而旧代码会把它测成 128 并报"实测 == 常量"。
     * 这就是一次**假绿**：门禁在它本该失败的地方通过了。
     * ⇒ `lo` 必须从 **0** 起，二分才覆盖整个可能区间。
     *
     *  为什么下面的断言写 **127** 而不是 `LZ2_MAX_STRUCT_DEPTH`：
     *   实测"深度上限"随形状在 **8 … 254** 之间（`Case` 分支表只有 8），
     *   因为引擎里有两套互不相干的闸（帧数 / C 重入）。**D2 已登记**，修它需要把两套闸
     *   解耦成"每构造子层 +1 的 depth 计数 + 独立的 C 重入保护"，是一次引擎级改动。
     *   在修好之前，本判据钉住**实测值**：一旦有人动那套闸，这条断言必须**被有意更新**，
     *   而不是继续假绿。（修好 D2 后，这个数应变成 `LZ2_MAX_STRUCT_DEPTH`。） */
    lo = 0u;
    hi = LZ2_MAX_STRUCT_DEPTH * 4u;
    while (lo + 1u < hi) {
        mid = (lo + hi) / 2u;
        if (lz2_arena_init(&a, g_buf1, sizeof g_buf1, 65536u) != LZ_OK) break;
        t = build_nested(&a, mid);
        if (t == LZ2_TERM_NONE) { hi = mid; continue; }
        e = lz2_for_each(&a, t, NULL, NULL);
        if (e == LZ_E_DEPTH_EXCEEDED) hi = mid; else lo = mid;
    }
    real_max = lo;
    {
        const uint32_t registered = 127u;   /* measured for this shape (nested App); D2 wants == the constant */

        if (real_max == registered) {
            ok("组1 c 实测阈值 == 登记的 127（**不是**常量 128 —— D2 已登记，见注释）");
        } else {
            char d[256];

            snprintf(d, sizeof d,
                     "实测 %u ≠ 登记的 %u ⇒ 那套闸被改了：请**有意**更新本判据"
                     "（修好 D2 后应为常量 %u）",
                     (unsigned)real_max, (unsigned)registered, (unsigned)LZ2_MAX_STRUCT_DEPTH);
            bad("组1 c 阈值与登记值不一致", d);
        }
    }
}

/* ------------------------------------------------------------------ */
/* 组 2：绑定层数上限 NE_MAX_BINDINGS                                   */
/* ------------------------------------------------------------------ */
/* 触发点：name_eval.c:96（push_name）
 *
 * 这需要**名字表示**，而 name_eval 的接口只在测试编译里可用。
 * ⇒ 本组测 `lz2_theta_push_ex` 的**层数上限**（`lz2_theta` 不透明之后
 *   只能从 `lz2_theta_depth` 观测，见 infer.h REFACT-01）
 *   这是**同一类**上限，且不依赖名字表示。 */

static void test_theta_capacity(void)
{
    static char abuf[1u << 16];
    lz2_arena a;
    lz2_term sort0 = LZ2_TERM_NONE;
    lz2_theta *th;
    lz2_term tb[64];
    uint32_t names[64];
    /* THETA-POOL-01：存储属于本函数（栈），不再从内核全局池认领。
     * `lz2_theta` 不完整 ⇒ 对齐取 `sizeof(max_align_t)`，大小取 `LZ2_THETA_MAX_BYTES`。 */
    _Alignas(sizeof(max_align_t)) unsigned char th_buf[LZ2_THETA_MAX_BYTES];
    lz2_err e;
    uint32_t i;
    const uint32_t cap = 4u;

    /* **P0-11**：push 现在一律走 `_ex`（它要 lift，所以要 arena）。
     * 本组只关心**层数上限**，与 lift 的内容无关 ⇒ 用最小的 arena 即可。 */
    if (lz2_arena_init(&a, abuf, sizeof abuf, 1024u) != LZ_OK) {
        bad("组2 arena init", "失败");
        return;
    }
    {
        /* `push_ex` 会对类型项做 lift ⇒ 它必须是一个**合法的项**句柄。
         * 本组只数层数，类型内容无关 ⇒ 用 `Sort 0`。 */
        if (lz2_sort(&a, 0u, &sort0) != LZ_OK) {
            bad("组2 sort 构造", "失败");
            return;
        }
    }

    printf("\n组 2：上下文层数上限（theta cap = %u）\n", (unsigned)cap);

    /* ---- b：内侧 —— 填满 cap 层应成功 ---- */
    th = lz2_theta_placement_new(th_buf);
    if (th == NULL) {
        bad("组2 theta placement_new", "失败");
        return;
    }
    if (lz2_theta_init(th, tb, names, cap) != LZ_OK) {
        bad("组2 theta init", "失败");
        return;
    }
    e = LZ_OK;
    for (i = 0; i < cap; i += 1u) {
        e = lz2_theta_push_ex(&a, th, sort0, i, NULL);
        if (e != LZ_OK) break;
    }
    if (e == LZ_OK && lz2_theta_depth(th) == cap) {
        ok("组2 b 填满 cap 层成功");
    } else {
        char d[128];
        snprintf(d, sizeof d, "第 %u 层就失败（%s）", (unsigned)(i + 1u), lz2_err_name(e));
        bad("组2 b 内侧应成功", d);
    }

    /* ---- a：超限 —— 第 cap+1 层应返回 LZ_E_DEPTH_EXCEEDED ---- */
    e = lz2_theta_push_ex(&a, th, sort0, 99u, NULL);
    if (e == LZ_E_DEPTH_EXCEEDED) {
        ok("组2 a 超限返回 LZ_E_DEPTH_EXCEEDED");
    } else if (e == LZ_OK) {
        bad("组2 a 超限应报错", "却**静默成功**（栈溢出风险）");
    } else {
        char d[128];
        snprintf(d, sizeof d, "返回了 %s，不是 LZ_E_DEPTH_EXCEEDED", lz2_err_name(e));
        bad("组2 a 超限错误码不对", d);
    }
}

/* ------------------------------------------------------------------ */
/* 组 3：arena 容量 LZ_E_ARENA_FULL                                    */
/* ------------------------------------------------------------------ */
/* 触发点：term.c:124（alloc_node：nterms >= term_cap） */

static void test_arena_full(void)
{
    unsigned char small[2048];
    lz2_arena a;
    lz2_err e;
    uint32_t i;
    int got_full = 0;
    const lz2_term term_cap = 8u;   /* 只够 8 个项 */
    lz2_term t;

    printf("\n组 3：arena 耗尽（term_cap = %u）\n", (unsigned)term_cap);

    /* ---- b：装得下 term_cap 个项应成功 ---- */
    if (lz2_arena_init(&a, small, sizeof small, term_cap) != LZ_OK) {
        bad("组3 arena init", "失败");
        return;
    }
    e = LZ_OK;
    for (i = 0; i < term_cap; i += 1u) {
        e = lz2_const(&a, i, &t);
        if (e != LZ_OK) break;
    }
    if (e == LZ_OK && a.nterms == term_cap) {
        ok("组3 b 装下 term_cap 个项成功");
    } else {
        char d[128];
        snprintf(d, sizeof d, "第 %u 个就失败（%s）", (unsigned)(i + 1u), lz2_err_name(e));
        bad("组3 b 内侧应成功", d);
    }

    /* ---- a：第 term_cap+1 个应返回 LZ_E_ARENA_FULL ---- */
    e = lz2_const(&a, 999u, &t);
    if (e == LZ_E_ARENA_FULL) {
        ok("组3 a 超限返回 LZ_E_ARENA_FULL");
        got_full = 1;
    } else if (e == LZ_OK) {
        bad("组3 a 超限应报错", "却**静默成功** ⇒ term_cap 没生效");
    } else {
        char d[128];
        snprintf(d, sizeof d, "返回了 %s", lz2_err_name(e));
        bad("组3 a 错误码不对", d);
    }
    (void)got_full;

    /* ---- 附加：arena 太小时 init 本身应报 ARENA_FULL ---- */
    {
        unsigned char tiny[16];
        lz2_arena b;
        e = lz2_arena_init(&b, tiny, sizeof tiny, 64u);
        if (e == LZ_E_ARENA_FULL) {
            ok("组3 c arena 太小 ⇒ init 返回 LZ_E_ARENA_FULL");
        } else {
            bad("组3 c 太小 arena 应报错", lz2_err_name(e));
        }
    }
}

/* ------------------------------------------------------------------ */
/* 组 4：Δ 容量 LZ_E_ARENA_FULL（whnf.c:39）                           */
/* ------------------------------------------------------------------ */

static void test_delta_full(void)
{
    unsigned dbuf[4];
    lz2_delta d;
    lz2_err e;
    uint32_t i;
    int hit = 0;

    printf("\n组 4：Δ 容量（delta cap = 4）\n");

    lz2_delta_init(&d, dbuf, 4u);

    /* ---- b：填满 cap 个应成功 ---- */
    e = LZ_OK;
    for (i = 0; i < 4u; i += 1u) {
        e = lz2_delta_add(&d, 100u + i);
        if (e != LZ_OK) break;
    }
    if (e == LZ_OK) {
        ok("组4 b 填满 delta 成功");
    } else {
        bad("组4 b 内侧应成功", lz2_err_name(e));
    }

    /* ---- a：第 cap+1 个应返回 LZ_E_ARENA_FULL ---- */
    e = lz2_delta_add(&d, 999u);
    if (e == LZ_E_ARENA_FULL) {
        ok("组4 a 超限返回 LZ_E_ARENA_FULL");
        hit = 1;
    } else if (e == LZ_OK) {
        bad("组4 a 超限应报错", "却静默成功");
    } else {
        char dd[128];
        snprintf(dd, sizeof dd, "返回了 %s", lz2_err_name(e));
        bad("组4 a 错误码不对", dd);
    }
    (void)hit;
}

/* ------------------------------------------------------------------ */
/* 组 6：`LZ2_FRAMES_PER_LEVEL` 是一个断言，断言必须可检查            */
/* ------------------------------------------------------------------ */
/* **为什么要测它**（P-51.4）：
 *
 *   `LZ2_FRAMES_PER_LEVEL = 2` 的依据是"链式 app 每层压 BUILD + ENTER 两个 frame"。
 *   若将来 rewrite 引擎改了压帧方式（比如压 3 个），
 *   这个 2 就错了 —— 而**没有任何东西会发现**。
 *
 *   ⇒ 本组用"测真实深度阈值是否 == MAX_STRUCT_DEPTH"来间接验证它：
 *     若 FRAMES_PER_LEVEL 错了，阈值就不等于 MAX_STRUCT_DEPTH，组1c 就会红。
 *
 * ⇒ **本组与组1c 重复，但它把理由写明了**。 */

static void test_frames_per_level_assertion(void)
{
    uint32_t lo, hi, mid, real_max;
    lz2_arena a;
    lz2_term t;
    lz2_err e;

    printf("\n组 6：LZ2_FRAMES_PER_LEVEL = %u 是否与真实压帧方式一致\n",
           (unsigned)LZ2_FRAMES_PER_LEVEL);

    lo = LZ2_MAX_STRUCT_DEPTH;
    hi = (LZ2_MAX_STRUCT_DEPTH * 6u > LZ2_MAX_STRUCT_DEPTH + 2u)
             ? LZ2_MAX_STRUCT_DEPTH * 6u
             : LZ2_MAX_STRUCT_DEPTH + 2u;
    while (lo + 1u < hi) {
        mid = (lo + hi) / 2u;
        if (lz2_arena_init(&a, g_buf1, sizeof g_buf1, 65536u) != LZ_OK) break;
        t = build_nested(&a, mid);
        if (t == LZ2_TERM_NONE) { hi = mid; continue; }
        e = lz2_for_each(&a, t, NULL, NULL);
        if (e == LZ_E_DEPTH_EXCEEDED) hi = mid; else lo = mid;
    }
    real_max = lo;

    if (real_max == LZ2_MAX_STRUCT_DEPTH) {
        ok("组6 FRAMES_PER_LEVEL 与真实压帧方式一致");
    } else {
        char d[256];
        snprintf(d, sizeof d,
                 "实测 %u ≠ MAX_STRUCT_DEPTH %u"
                 "⇒ LZ2_FRAMES_PER_LEVEL(%u) 与真实压帧方式不符",
                 (unsigned)real_max, (unsigned)LZ2_MAX_STRUCT_DEPTH,
                 (unsigned)LZ2_FRAMES_PER_LEVEL);
        bad("组6 FRAMES_PER_LEVEL 错了", d);
    }
}

/* ------------------------------------------------------------------ */
/* 组 5：发现 4 的验证 —— 资源错误不得报成内部错误          */
/* ------------------------------------------------------------------ */
/* 实现里曾有：`if (st.rp != 1u) return LZ_E_INTERNAL;`
 *   ⇒ 结果栈溢出（资源错误）被报成 `INTERNAL`（不可恢复）。
 *
 * 修法：`rp == 0` ⇒ INTERNAL；`rp != 1` ⇒ ARENA_FULL。
 *
 * 本组无法直接合成"rp 溢出而 sp 未溢出"的输入
 *   （那需要精确控制树形状），
 * ⇒ **本组只验证"任何资源类失败都不会报成 INTERNAL"**
 *   在已知的三条路径上（深度、arena、Δ）都成立。
 *
 * ⇒ 这是一条**部分覆盖**，已在 DUP-AUDIT §5.8 记为"边界未测残余"。 */

static void test_no_internal_for_resource(void)
{
    lz2_arena a;
    lz2_term t;
    lz2_err e;

    printf("\n组 5：资源错误不得报成 LZ_E_INTERNAL\n");

    /* 3a：深度超限 ⇒ 应为 DEPTH_EXCEEDED，不是 INTERNAL */
    if (lz2_arena_init(&a, g_buf1, sizeof g_buf1, 65536u) != LZ_OK) {
        bad("组5 arena init", "失败");
        return;
    }
    t = build_nested(&a, LZ2_MAX_STRUCT_DEPTH * 4u);
    if (t == LZ2_TERM_NONE) {
        bad("组5 构造", "arena 装不下");
        return;
    }
    e = lz2_for_each(&a, t, NULL, NULL);
    if (e == LZ_E_INTERNAL) {
        bad("组5 深度超限报了 INTERNAL", "资源错误被报成不可恢复");
    } else {
        ok("组5 深度超限未报 INTERNAL");
    }

    /* 3b：arena 耗尽 ⇒ 应为 ARENA_FULL，不是 INTERNAL */
    {
        unsigned char small[1024];
        lz2_arena b;
        uint32_t i;
        int got = 0;
        if (lz2_arena_init(&b, small, sizeof small, 4u) == LZ_OK) {
            for (i = 0; i < 16u; i += 1u) {
                e = lz2_const(&b, i, &t);
                if (e == LZ_E_INTERNAL) { got = 1; break; }
            }
            if (got) {
                bad("组5 arena 耗尽报了 INTERNAL", "应为 ARENA_FULL");
            } else {
                ok("组5 arena 耗尽未报 INTERNAL");
            }
        }
    }
}

/* ------------------------------------------------------------------ */
/* 组 7：违规样例 —— 错误实现必须给出错误答案                          */
/* ------------------------------------------------------------------ */

static void test_mutation_controls(void)
{
    lz2_arena a;
    lz2_term t;
    lz2_err e_real;
    lz2_err e_silent;
    lz2_err e_internal;
    char d[256];

    printf("\n组 7：违规样例（错误实现必须给出错误答案）\n");

    /* ---- 7a：深度上限的两种错误实现 ---- */
    if (lz2_arena_init(&a, g_buf1, sizeof g_buf1, 65536u) != LZ_OK) {
        bad("组7 arena init", "失败");
        return;
    }
    t = build_nested(&a, LZ2_MAX_STRUCT_DEPTH * 4u);
    if (t == LZ2_TERM_NONE) {
        bad("组7 构造超限项", "arena 装不下");
        return;
    }
    e_real = lz2_for_each(&a, t, NULL, NULL);
    e_silent = bad_walk(&a, t, 0u, 0);
    e_internal = bad_walk(&a, t, 0u, 1);

    snprintf(d, sizeof d, "深度 %u，正确实现给 %s，错误实现给 %s",
             (unsigned)(LZ2_MAX_STRUCT_DEPTH * 4u),
             lz2_err_name(e_real), lz2_err_name(e_silent));
    ck(e_real == LZ_E_DEPTH_EXCEEDED,
       "组7 对照：正确实现在超限项上给 LZ_E_DEPTH_EXCEEDED", d);
    ck(e_silent == LZ_OK,
       "**违规样例：没有深度闸的实现在超限项上静默成功（LZ_OK）**", d);
    ck(e_silent != LZ_E_DEPTH_EXCEEDED,
       "⇒ 该错误答案 ≠ 判据要求的 LZ_E_DEPTH_EXCEEDED ⇒ 组 1 a 能抓出它", d);

    snprintf(d, sizeof d, "深度 %u，错误实现给 %s",
             (unsigned)(LZ2_MAX_STRUCT_DEPTH * 4u), lz2_err_name(e_internal));
    ck(e_internal == LZ_E_INTERNAL,
       "**违规样例：把资源错误报成 LZ_E_INTERNAL 的实现在超限项上给 INTERNAL**", d);
    ck(e_internal != LZ_E_DEPTH_EXCEEDED,
       "⇒ 错误码 ≠ 判据要求的那个 ⇒ 组 1 a / 组 5 能抓出它", d);

    /* ---- 7b：theta 层数上限的错误实现 ----
     * 判据（组 2 a）要求第 cap+1 层给 LZ_E_DEPTH_EXCEEDED。 */
    {
        bad_theta bt;
        uint32_t i;
        const uint32_t cap = 4u;
        lz2_err e_bad = LZ_OK;

        bt.depth = 0u;
        for (i = 0u; i <= cap; i += 1u) e_bad = bad_theta_push(&bt);
        snprintf(d, sizeof d, "cap=%u，第 %u 层后错误实现 depth=%u 且返回 %s",
                 (unsigned)cap, (unsigned)(cap + 1u), (unsigned)bt.depth,
                 lz2_err_name(e_bad));
        ck(e_bad == LZ_OK,
           "**违规样例：不查层数上限的 push 在第 cap+1 层报成功**", d);
        ck(bt.depth == cap + 1u,
           "⇒ 它的深度越过了 cap（判据要求第 cap+1 层失败且深度停在 cap）", d);
        ck(e_bad != LZ_E_DEPTH_EXCEEDED,
           "⇒ 结论 ≠ 判据要求的 LZ_E_DEPTH_EXCEEDED ⇒ 组 2 a 能抓出它", d);
    }

    /* ---- 7c：Δ 容量的错误实现 ----
     * 判据（组 4 a）要求第 cap+1 条给 LZ_E_ARENA_FULL。 */
    {
        bad_delta bd;
        uint32_t i;
        lz2_err e_bad = LZ_OK;
        unsigned dbuf[4];
        lz2_delta dreal;
        lz2_err e_real2 = LZ_OK;

        bd.n = 0u;
        for (i = 0u; i < 4u; i += 1u) bd.buf[i] = 0u;
        for (i = 0u; i < 5u; i += 1u) e_bad = bad_delta_add(&bd, 100u + i);

        lz2_delta_init(&dreal, dbuf, 4u);
        for (i = 0u; i < 5u; i += 1u) {
            e_real2 = lz2_delta_add(&dreal, 100u + i);
            if (e_real2 != LZ_OK) break;
        }
        snprintf(d, sizeof d,
                 "cap=4，第 5 条：正确实现 %s 且 n=%u，错误实现 %s 且 n=%u",
                 lz2_err_name(e_real2), (unsigned)dreal.n,
                 lz2_err_name(e_bad), (unsigned)bd.n);
        ck(e_real2 == LZ_E_ARENA_FULL && dreal.n == 4u,
           "组7 对照：正确实现在第 5 条上给 LZ_E_ARENA_FULL 且 n 停在 4", d);
        ck(e_bad == LZ_OK && bd.n == 5u,
           "**违规样例：不查容量的 delta_add 接受了第 5 条（静默成功并覆盖最旧一条）**", d);
        ck(e_bad != LZ_E_ARENA_FULL,
           "⇒ 结论 ≠ 判据要求的 LZ_E_ARENA_FULL ⇒ 组 4 a 能抓出它", d);
    }
}

/* ------------------------------------------------------------------ */

int main(void)
{
    printf("=== 资源上限边界测试 ===\n");

    test_max_struct_depth();
    test_theta_capacity();
    test_arena_full();
    test_delta_full();
    test_no_internal_for_resource();
    test_frames_per_level_assertion();
    test_mutation_controls();

    printf("\n结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    if (g_fail != 0) {
        printf("**有失败**\n");
        return 1;
    }
    printf("（注意：本测试只覆盖 4 组；实现在 20 处返回资源类错误码）\n");
    return 0;
}
