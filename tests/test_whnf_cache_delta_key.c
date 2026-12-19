/* test_whnf_cache_delta_key.c -- 缓存的 Δ 键：判据与反证
 *
 * ## 被测的键
 *
 *   `lz2_whnf_conv_cached` 的条目键是 `(句柄, allow_delta, Δ 长度)`。长度是 Δ **集合**
 *   的代理量：只有当"长度相同 ⇒ 集合相同"成立时，把长度放进键里才是安全的。这条
 *   推理的前提是 Δ 只增不减；全库唯一的回退点（两侧对称展开处）在把长度退回去之后
 *   立刻把整表作废。
 *
 * ## 本文件钉住什么
 *
 *   1  同长度、不同集合的**正确结果确实不同**。于是"键只记长度"是一个真实的风险，
 *      不是一个无法兑现的差别。
 *   1b 对照：对 Δ 内容不敏感的同序调用两次得到相同句柄。于是 1 的差异只能来自
 *      Δ 内容，而不是"调用了两次"本身。
 *   2  `lz2_whnf_cache_clear` 之后，同长度旧条目不再命中。
 *   3  反向控制：故意漏掉 clear 的**同一序列**会命中旧条目并给出错答案。于是 2
 *      不是恒真。
 *   4  长度不同 ⇒ 天然不同键，即长度确实进了键。附一个"忽略长度"的错误查表实现，
 *      证明 4 能抓住它。
 *
 * ## 诚实边界
 *
 *   键只记长度，因此"同长度不同集合 ⇒ 不复用旧条目"在**不作废**时是假的：判据 3
 *   构造的正是那次复用。生产实现里它只能由"回退后忘记作废"产生，而回退点成对地
 *   写了作废。所以判据 1 断言的是"作废之后答案正确且与另一侧不同"，不是"键能分辨
 *   集合" —— 后者在当前实现下不成立，把它写进断言就是在测一个不存在的保证。
 *
 *   本文件不改 `src/`：判据 1 的两侧之间执行 clear，判据 3 在同样的序列上省略它，
 *   两者的差就是这条纪律的载荷。
 */
#include "whnf.h"
#include "whnf_cache.h"

#include <stdio.h>

static unsigned char g_arena_buf[LZ2_ARENA_MIN(60000u)];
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

/* ------------------------------------------------------------------ */
/* 夹具：三个常量，全部展开到同一个体                                  */
/* ------------------------------------------------------------------ */

/* 三个常量必须**存在**（引用完整性在 δ 闸门之前），但是否展开只由 Δ 决定。
 * 体取同一个 `Sort 0`，这样"结果不同"只可能来自"这个常量还被折叠着"。 */
typedef struct {
    lz2_term body;
} dkey_env_ctx;

static lz2_lookup dkey_body(void *ctx, uint32_t obj, lz2_term *out)
{
    dkey_env_ctx *e = (dkey_env_ctx *)ctx;

    if (obj == 0u || obj > 3u) {
        *out = LZ2_TERM_NONE;
        return LZ2_LOOKUP_MISSING;
    }
    *out = e->body;
    return LZ2_LOOKUP_OK;
}

static int dkey_trans(void *ctx, uint32_t obj)
{
    (void)ctx;
    return (obj >= 1u && obj <= 3u) ? 1 : 0;
}

static uint32_t dkey_height(void *ctx, uint32_t obj)
{
    (void)ctx;
    (void)obj;
    return 0u;
}

/* 用 `lz2_delta_add` 直接搭出一个**恰好两个元素**的集合。
 * 两个集合长度相同、内容不同 —— 这正是键只记长度时会被混为一谈的两种状态。 */
static void delta_set(lz2_delta *d, uint32_t a, uint32_t b)
{
    lz2_delta_clear(d);
    (void)lz2_delta_add(d, a);
    (void)lz2_delta_add(d, b);
}

static lz2_verdict run_cached(lz2_arena *a, const lz2_env *env, lz2_delta *d,
                              lz2_term t, lz2_term *out, lz2_whnf_cache *cache)
{
    lz2_fuel fuel = lz2_fuel_default();

    return lz2_whnf_conv_cached(a, env, d, fuel, t, out, NULL, cache);
}

static lz2_verdict run_uncached(lz2_arena *a, const lz2_env *env, lz2_delta *d,
                                lz2_term t, lz2_term *out)
{
    lz2_fuel fuel = lz2_fuel_default();

    return lz2_whnf_conv(a, env, d, fuel, t, out, NULL);
}

/* ------------------------------------------------------------------ */
/* 判据 4 的错误实现：查表时把 Δ 长度丢掉                               */
/* ------------------------------------------------------------------ */

typedef struct {
    uint32_t term;
    uint32_t val;
} bad_entry;

static int bad_get_ignore_len(const bad_entry *e, uint32_t delta_n, uint32_t term,
                              uint32_t *out)
{
    uint32_t i;

    (void)delta_n;      /* 错误就在这里：形参收下长度，却不用它区分条目 */
    for (i = 0u; i < 2u; i += 1u) {
        if (e[i].term == term) {
            *out = e[i].val;
            return 1;
        }
    }
    return 0;
}

int main(void)
{
    static uint32_t cterm[16];
    static uint32_t cval[16];
    static uint32_t cdelta[16];
    static uint8_t  callow[16];
    static uint32_t cc_term[16];
    static uint32_t cc_val[16];
    static uint32_t cc_delta[16];
    static uint8_t  cc_allow[16];

    lz2_arena arena;
    lz2_arena *a = &arena;
    lz2_env env;
    dkey_env_ctx ec;
    lz2_delta d;
    uint32_t dbuf[32];
    lz2_whnf_cache c;
    lz2_whnf_cache cc;
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term c1 = LZ2_TERM_NONE;
    lz2_term c2 = LZ2_TERM_NONE;
    lz2_term c3 = LZ2_TERM_NONE;
    lz2_term out = LZ2_TERM_NONE;
    lz2_term o1 = LZ2_TERM_NONE;
    lz2_term o2 = LZ2_TERM_NONE;
    lz2_verdict v;

    printf("Δ 键判据\n");
    printf("======================================================================\n\n");

    if (lz2_arena_init(a, g_arena_buf, sizeof g_arena_buf, 60000u) != LZ_OK) {
        printf("  FAIL  setup: arena_init\n");
        return 1;
    }
    ck(lz2_sort(a, 0u, &s0) == LZ_OK, "setup: Sort 0");
    ck(lz2_sort(a, 1u, &s1) == LZ_OK, "setup: Sort 1");
    ck(lz2_const(a, 1u, &c1) == LZ_OK, "setup: Const 1");
    ck(lz2_const(a, 2u, &c2) == LZ_OK, "setup: Const 2");
    ck(lz2_const(a, 3u, &c3) == LZ_OK, "setup: Const 3");

    ec.body = s0;
    env.get_type = NULL;
    env.get_body = dkey_body;
    env.is_transparent = dkey_trans;
    env.get_height = dkey_height;
    env.get_level_arity = NULL;
    env.get_recursor = NULL;
    env.get_recursor_rule = NULL;
    env.is_well_founded = NULL;
    env.ctx = &ec;

    lz2_delta_init(&d, dbuf, 32u);
    ck(lz2_whnf_cache_init(&c, cterm, cval, cdelta, callow, 16u) == LZ_OK,
       "setup: 缓存容量 16");
    ck(lz2_whnf_cache_init(&cc, cc_term, cc_val, cc_delta, cc_allow, 16u) == LZ_OK,
       "setup: 反向控制用缓存容量 16");

    /* ================================================================== */
    /* 判据 1：同长度、不同集合的正确结果不同                              */
    /* ================================================================== */
    printf("[1] 同长度、不同集合\n");
    {
        /* 状态 A：{c1, c2}。被归约项是 c2 —— 它已在 Δ 中，所以停在常量上。
         * 这次计算没有让 Δ 变长 ⇒ 条目允许插入（dn_before == dn_after）。 */
        delta_set(&d, 1u, 2u);
        lz2_whnf_cache_clear(&c);
        v = run_cached(a, &env, &d, c2, &o1, &c);
        ck(lz2_v_is_yes(v) && o1 == c2,
           "1 前置：{c1,c2} 下 c2 停在自己身上");
        ck(c.n == 1u && d.n == 2u,
           "1 前置：该结果确实进了缓存，且计算期间 Δ 未变长");

        /* 状态 B：{c1, c3}。长度仍是 2，但 c2 不在集合里 ⇒ 必须展开成 Sort 0。
         * 生产实现里，任何让长度回退的调用点都紧跟整表作废；这里照做。 */
        delta_set(&d, 1u, 3u);
        lz2_whnf_cache_clear(&c);
        v = run_cached(a, &env, &d, c2, &o2, &c);
        ck(lz2_v_is_yes(v) && o2 == s0,
           "1 前置：{c1,c3} 下 c2 展开成 Sort 0");
        ck(o1 != o2,
           "**1: 同长度不同集合的正确结果不同**（c2 vs Sort 0）");
        ck(c.n == 0u,
           "1 附记：这次计算让 Δ 变长 ⇒ 结果不被插入（属于另一套 Δ）");

        /* 1b 对照：同一个调用序列，换成一个 Δ-无关的项。两次句柄必须相同，
         * 否则"不同"就可能只是每次调用重建了节点，而不是 Δ 内容起了作用。 */
        delta_set(&d, 1u, 2u);
        lz2_whnf_cache_clear(&c);
        v = run_cached(a, &env, &d, s1, &o1, &c);
        ck(lz2_v_is_yes(v) && o1 == s1, "1b 前置：{c1,c2} 下 Sort 1 停在自身");
        delta_set(&d, 1u, 3u);
        lz2_whnf_cache_clear(&c);
        v = run_cached(a, &env, &d, s1, &o2, &c);
        ck(lz2_v_is_yes(v) && o2 == s1, "1b 前置：{c1,c3} 下 Sort 1 停在自身");
        ck(o1 == o2,
           "**1b 对照：Δ-无关项在同样两状态下句柄相同**（1 的差异来自 Δ 内容）");
    }

    /* ================================================================== */
    /* 判据 2：clear 之后同长度的旧条目一律不再命中                        */
    /* ================================================================== */
    printf("\n[2] clear 之后\n");
    {
        /* 用真实归约路径插入一条 n = 2 的条目，再直接插入另一条 n = 3 的。
         * 两条都查询一次以证明它们在 clear 之前**是**可命中的。 */
        delta_set(&d, 1u, 2u);
        lz2_whnf_cache_clear(&c);
        v = run_cached(a, &env, &d, c2, &o1, &c);
        ck(lz2_v_is_yes(v) && o1 == c2 && c.n == 1u,
           "2 前置：真实路径插入 (c2, allow=1, n=2)");

        out = LZ2_TERM_NONE;
        ck(lz2_whnf_cache_get(&c, c2, 1, 2u, &out) == 1 && out == c2,
           "2 前置：clear 之前同键查询命中");
        ck(lz2_whnf_cache_put(&c, c2, 1, 3u, s0) == LZ_OK,
           "2 前置：再插入一条 n=3 的条目");

        lz2_whnf_cache_clear(&c);
        out = LZ2_TERM_NONE;
        ck(lz2_whnf_cache_get(&c, c2, 1, 2u, &out) == 0,
           "**2: clear 之后 (c2,1,2) 不再命中**");
        out = LZ2_TERM_NONE;
        ck(lz2_whnf_cache_get(&c, c2, 1, 3u, &out) == 0,
           "**2: clear 之后 (c2,1,3) 也不再命中**");
        ck(c.n == 0u, "**2: clear 之后表是空的**");
    }

    /* ================================================================== */
    /* 判据 3：反向控制 —— 漏掉 clear 时旧条目会被复用                     */
    /* ================================================================== */
    printf("\n[3] 反向控制：漏掉 clear\n");
    {
        lz2_term stale = LZ2_TERM_NONE;
        lz2_term correct = LZ2_TERM_NONE;

        /* 与判据 1 完全相同的两个状态和顺序，唯一差别是状态 B 之前**不** clear。 */
        delta_set(&d, 1u, 2u);
        lz2_whnf_cache_clear(&cc);
        v = run_cached(a, &env, &d, c2, &o1, &cc);
        ck(lz2_v_is_yes(v) && o1 == c2 && cc.n == 1u,
           "3 前置：状态 A 插入 (c2,1,2) -> c2");

        delta_set(&d, 1u, 3u);
        v = run_cached(a, &env, &d, c2, &stale, &cc);
        ck(lz2_v_is_yes(v) && stale == c2,
           "**3: 漏掉 clear 时旧条目被复用**（返回状态 A 的 c2）");
        ck(d.n == 2u,
           "3: 命中路径一步都没走 ⇒ 状态 B 的 Δ 没有被追加");

        /* 同一状态下的无缓存参考：正确结果是 Sort 0。 */
        delta_set(&d, 1u, 3u);
        v = run_uncached(a, &env, &d, c2, &correct);
        ck(lz2_v_is_yes(v) && correct == s0,
           "3 参考：同一状态不经过缓存时给出 Sort 0");
        ck(stale != correct,
           "**3: 那次复用是错答案**（返回 c2，正确是 Sort 0）");

        /* 判据 2 断言为"未命中"的那次查询，在这里必须**命中** ——
         * 否则判据 2 就是恒真的。 */
        out = LZ2_TERM_NONE;
        ck(lz2_whnf_cache_get(&cc, c2, 1, 2u, &out) == 1 && out == c2,
           "**3: 判据 2 的同键查询在此命中 ⇒ 判据 2 不是恒真**");
    }

    /* ================================================================== */
    /* 判据 4：长度不同 ⇒ 天然不同键                                       */
    /* ================================================================== */
    printf("\n[4] 长度进了键\n");
    {
        bad_entry bad[2];

        lz2_whnf_cache_clear(&c);
        ck(lz2_whnf_cache_put(&c, c2, 1, 2u, c2) == LZ_OK,
           "4 前置：插入 (c2,1,2) -> c2");
        ck(lz2_whnf_cache_put(&c, c2, 1, 3u, s0) == LZ_OK,
           "4 前置：插入 (c2,1,3) -> Sort 0");

        out = LZ2_TERM_NONE;
        ck(lz2_whnf_cache_get(&c, c2, 1, 2u, &out) == 1 && out == c2,
           "**4: n=2 查到 c2**");
        out = LZ2_TERM_NONE;
        ck(lz2_whnf_cache_get(&c, c2, 1, 3u, &out) == 1 && out == s0,
           "**4: n=3 查到 Sort 0，而不是 n=2 的条目**");
        ck(c.n == 2u, "4: 两个键各占一条，没有互相覆盖");

        /* 反向控制：把长度从查表里删掉，n=3 的查询就会拿到 n=2 的条目。 */
        bad[0].term = c2;
        bad[0].val = c2;
        bad[1].term = c2;
        bad[1].val = s0;
        out = LZ2_TERM_NONE;
        ck(bad_get_ignore_len(bad, 3u, c2, &out) == 1 && out == c2,
           "**4 反向控制：忽略长度的查表在 n=3 上返回 c2（正确是 Sort 0）**");
        ck(out != s0,
           "4 反向控制：该错误实现确实给出了错的答案");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
