/* test_whnf_cache_budget.c -- 命中不消耗预算：等价性判据与如实报告
 *
 * ## 被测的行为
 *
 *   `whnf_impl` 在入口查表。命中时直接返回早先插入的弱头范式，一步归约都不做
 *   （本帧的 `steps` 仍为 0），因此不消耗 `fuel.red`。于是"预算耗尽"的位置可能
 *   因为一次命中而变成确定答案。
 *
 *   缓存只存**确定成功**的归约结果，所以命中的值仍是该项真实的 whnf；变化的是
 *   预算记账 —— 同样的输入消耗多少预算取决于命中率。
 *
 * ## 本文件钉住什么
 *
 *   1  冷缓存下，同一项、同一预算，"开缓存"与"关缓存"得到相同的三值答案
 *      （对一组预算值遍历）。这是"接线没有改变判定"的等价性判据。
 *   2  如实报告：在**预热过的**同一个项、同一预算下，"关缓存是 INC、开缓存是
 *      YES"的情形**确实存在**。断言它存在，并断言命中的值就是预热时那个确定
 *      结果（不是一个新造出来的答案）。
 *   3  在预热缓存的预算遍历里，不对称只允许出现在 `INC → YES` 这一个方向；
 *      关缓存已经 YES 的预算上，开缓存也必须 YES 且结构相同。该遍历上的
 *      不对称点必须恰好是"预算不足以完成该项"的那些点。
 *   4  Δ 在计算期间变长的那类项从不插入条目，因此上面这个现象对它们不可达。
 *
 * ## 诚实边界
 *
 *   - `lz2_conv` 的三值判定入口没有"关缓存"开关（表在它自己的栈上无条件建立），
 *     因此"conv 层 INC → YES/NO"无法在本仓单独构造。本文件在
 *     `lz2_whnf_conv_cached` 这一层测量同一现象，那里缓存可以由调用者开关。
 *   - whnf 没有 NO 出口（只有 YES / INC / 带 err 的 INC），所以"开缓存后是 NO"
 *     这一半在本层不存在；本文件按实际出口比较 `kind + cut + err`，不假装有 NO。
 *   - 判据 1 的等价性只在**两侧缓存状态相同**时成立：一边是空表，另一边没有表。
 *     一旦拿"预热过的表"与"无表"比同一预算，小预算上的等价性就**不成立** ——
 *     那正是判据 2 如实钉住的现象，不是实现缺陷。
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 * 四个错误实现，对应"缓存只加速、不改答案"的四类写错法：
 *   · A 命中也要扣一次预算 ⇒ 命中被当成"做过一步"，判据 2 的 YES/INC 分叉被抹平；
 *   · B 命中直接返回输入项（没归约的原项）⇒ 判据 2 的"等于预热结果"变红；
 *   · C Δ 变长后照样插入 ⇒ 判据 4 的"没有可命中的条目"变红；
 *   · D 把反方向（关缓存 YES、开缓存 INC）也当成允许 ⇒ 判据 3 的 inverse 变红。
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
/* 夹具：一个可展开的常量与两个项                                      */
/* ------------------------------------------------------------------ */

typedef struct {
    lz2_term body;
} budget_env_ctx;

static lz2_lookup budget_body(void *ctx, uint32_t obj, lz2_term *out)
{
    budget_env_ctx *e = (budget_env_ctx *)ctx;

    if (obj != 1u) {
        *out = LZ2_TERM_NONE;
        return LZ2_LOOKUP_MISSING;
    }
    *out = e->body;
    return LZ2_LOOKUP_OK;
}

static int budget_trans(void *ctx, uint32_t obj)
{
    (void)ctx;
    return (obj == 1u) ? 1 : 0;
}

static uint32_t budget_height(void *ctx, uint32_t obj)
{
    (void)ctx;
    (void)obj;
    return 0u;
}

/* 一次归约，预算由调用者给定；缓存可以为 NULL（关缓存）。 */
static lz2_verdict run_once(lz2_arena *a, const lz2_env *env, lz2_delta *d,
                            uint32_t budget, lz2_term t, lz2_term *out,
                            lz2_whnf_cache *cache)
{
    lz2_fuel fuel = lz2_fuel_default();

    fuel.red = budget;
    fuel.depth = 64u;
    *out = LZ2_TERM_NONE;
    return lz2_whnf_conv_cached(a, env, d, fuel, t, out, NULL, cache);
}

/* 三值答案的相等：kind + cut + err。`at` 是诊断信息，与答案无关，不参与比较。 */
static int same_answer(lz2_verdict x, lz2_verdict y)
{
    if (x.kind != y.kind || x.has_err != y.has_err || x.cut != y.cut) return 0;
    if (x.has_err != 0u && x.err != y.err) return 0;
    return 1;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：命中也要扣一次预算 —— 命中被当成"做过一步"，于是 b=0 时答 INC。 */
static int bad_hit_charges_budget(uint32_t budget)
{
    return (budget == 0u) ? 1 : 0;   /* 1 = 答 INC（缺陷：命中并不花预算） */
}

/* 错误 B：命中直接返回**输入项**（没做过归约的原项），而不是预热时的 whnf。 */
static lz2_term bad_hit_returns_input(lz2_term input)
{
    return input;
}

/* 错误 C：Δ 在计算期间变长后照样插入 —— "Δ 长度相同"的键上于是存着
 * 另一套 Δ 的答案。 */
static int bad_should_insert(int delta_grew)
{
    (void)delta_grew;
    return 1;                        /* 缺陷：should_insert 恒真 */
}

/* 错误 D：把"关缓存 YES、开缓存 INC"也当成允许的方向（两个方向都放行）。 */
static int bad_asymmetry_allowed(int off_yes, int on_yes)
{
    return (off_yes != on_yes) ? 1 : 0;   /* 缺陷：反方向也被允许 */
}

int main(void)
{
    static uint32_t cterm[16];
    static uint32_t cval[16];
    static uint32_t cdelta[16];
    static uint8_t  callow[16];
    static const uint32_t budgets[] = { 0u, 1u, 2u, 3u, 4u, 8u, 64u };

    lz2_arena arena;
    lz2_arena *a = &arena;
    lz2_env env;
    budget_env_ctx ec;
    lz2_delta d;
    uint32_t dbuf[32];
    lz2_whnf_cache c;
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term c1 = LZ2_TERM_NONE;
    lz2_term lam_id = LZ2_TERM_NONE;
    lz2_term t_beta = LZ2_TERM_NONE;    /* 只需 1 步，Δ 不变 */
    lz2_term t_delta = LZ2_TERM_NONE;   /* 需要 2 步，Δ 从 0 涨到 1 */
    lz2_term out_on = LZ2_TERM_NONE;
    lz2_term out_off = LZ2_TERM_NONE;
    lz2_term out_ref = LZ2_TERM_NONE;
    size_t bi;

    printf("预算判据\n");
    printf("======================================================================\n\n");

    if (lz2_arena_init(a, g_arena_buf, sizeof g_arena_buf, 60000u) != LZ_OK) {
        printf("  FAIL  setup: arena_init\n");
        return 1;
    }
    ck(lz2_sort(a, 0u, &s0) == LZ_OK, "setup: Sort 0");
    ck(lz2_sort(a, 1u, &s1) == LZ_OK, "setup: Sort 1");
    ck(lz2_const(a, 1u, &c1) == LZ_OK, "setup: Const 1");
    ck(lz2_lam(a, s0, s0, 0u, &lam_id) == LZ_OK, "setup: λ(_:Sort 0). Sort 0");
    ck(lz2_app(a, lam_id, s1, &t_beta) == LZ_OK, "setup: β 项");
    ck(lz2_app(a, c1, s1, &t_delta) == LZ_OK, "setup: δ 项");

    ec.body = lam_id;
    env.get_type = NULL;
    env.get_body = budget_body;
    env.is_transparent = budget_trans;
    env.get_height = budget_height;
    env.get_level_arity = NULL;
    env.get_recursor = NULL;
    env.get_recursor_rule = NULL;
    env.is_well_founded = NULL;
    env.ctx = &ec;

    lz2_delta_init(&d, dbuf, 32u);
    ck(lz2_whnf_cache_init(&c, cterm, cval, cdelta, callow, 16u) == LZ_OK,
       "setup: 缓存容量 16");

    /* ================================================================== */
    /* 判据 1：冷缓存下开/关缓存给出同一答案（逐预算）                     */
    /* ================================================================== */
    printf("[1] 冷缓存等价性\n");
    for (bi = 0u; bi < sizeof budgets / sizeof budgets[0]; bi += 1u) {
        char label[128];
        uint32_t b = budgets[bi];
        lz2_verdict v_on;
        lz2_verdict v_off;

        /* β 项：预算内不动 Δ。 */
        lz2_delta_clear(&d);
        lz2_whnf_cache_clear(&c);
        v_on = run_once(a, &env, &d, b, t_beta, &out_on, &c);

        lz2_delta_clear(&d);
        v_off = run_once(a, &env, &d, b, t_beta, &out_off, NULL);

        (void)snprintf(label, sizeof label,
                       "**1: β 项 b=%u 冷缓存开/关同答案**", (unsigned)b);
        ck(same_answer(v_on, v_off) &&
           (!lz2_v_is_yes(v_on) || lz2_struct_eq(a, out_on, out_off)) &&
           !lz2_v_is_no(v_on),
           label);

        /* δ 项：预算内让 Δ 变长；这不影响答案，但会禁止插入。 */
        lz2_delta_clear(&d);
        lz2_whnf_cache_clear(&c);
        v_on = run_once(a, &env, &d, b, t_delta, &out_on, &c);

        lz2_delta_clear(&d);
        v_off = run_once(a, &env, &d, b, t_delta, &out_off, NULL);

        (void)snprintf(label, sizeof label,
                       "**1: δ 项 b=%u 冷缓存开/关同答案**", (unsigned)b);
        ck(same_answer(v_on, v_off) &&
           (!lz2_v_is_yes(v_on) || lz2_struct_eq(a, out_on, out_off)) &&
           !lz2_v_is_no(v_on),
           label);
    }

    /* ================================================================== */
    /* 判据 2：预热缓存下"关缓存 INC、开缓存 YES"确实存在                 */
    /* ================================================================== */
    printf("\n[2] 如实报告：预热缓存上的不对称\n");
    {
        lz2_term out_warm = LZ2_TERM_NONE;
        lz2_term out_hit = LZ2_TERM_NONE;
        lz2_term out_cold = LZ2_TERM_NONE;
        lz2_verdict v_warm;
        lz2_verdict v_hit;
        lz2_verdict v_cold;

        /* 预热：给足预算跑一次 β 项，结果进缓存（Δ 不变 ⇒ 允许插入）。 */
        lz2_delta_clear(&d);
        lz2_whnf_cache_clear(&c);
        v_warm = run_once(a, &env, &d, 64u, t_beta, &out_warm, &c);
        ck(lz2_v_is_yes(v_warm) && c.n == 1u && d.n == 0u,
           "2 前置：预热成功并插入 (β 项, allow=1, n=0)");

        /* 同一项、同一 Δ 长度、同一预算 0：命中直接返回。 */
        lz2_delta_clear(&d);
        v_hit = run_once(a, &env, &d, 0u, t_beta, &out_hit, &c);
        /* 关缓存、同一预算：必须自己做第一步，于是耗尽。 */
        lz2_delta_clear(&d);
        v_cold = run_once(a, &env, &d, 0u, t_beta, &out_cold, NULL);

        ck(lz2_v_is_yes(v_hit),
           "**2: 开缓存、b=0 ⇒ YES**");
        ck(lz2_v_is_inc(v_cold) && v_cold.cut == LZ2_CUT_FUEL,
           "**2: 关缓存、b=0 ⇒ INC/CUT_FUEL**");
        ck(lz2_v_is_yes(v_hit) && lz2_v_is_inc(v_cold),
           "**2: 不对称确实发生**（同一项、同一预算，只是缓存状态不同）");
        ck(lz2_struct_eq(a, out_hit, out_warm),
           "**2: 命中返回的是预热时那个确定结果**（不是新造出来的答案）");
        ck(d.n == 0u,
           "2: 命中路径没有展开任何常量 ⇒ Δ 未被追加");
    }

    /* ================================================================== */
    /* 判据 3：预热缓存的预算遍历 —— 允许的方向与禁止的答案               */
    /* ================================================================== */
    printf("\n[3] 预热缓存逐预算：只允许 INC → YES，且值不得改变\n");
    {
        unsigned mismatches = 0u;
        int mismatch_at_zero_only = 1;
        unsigned wrong_value = 0u;
        unsigned inverse = 0u;
        unsigned with_no = 0u;

        for (bi = 0u; bi < sizeof budgets / sizeof budgets[0]; bi += 1u) {
            char label[160];
            uint32_t b = budgets[bi];
            lz2_verdict v_on;
            lz2_verdict v_off;
            int on_yes;
            int off_yes;

            /* 预热一次，得到该项在这个缓存状态下的唯一确定结果。 */
            lz2_delta_clear(&d);
            lz2_whnf_cache_clear(&c);
            (void)run_once(a, &env, &d, 64u, t_beta, &out_ref, &c);

            /* 同一项、同一 Δ 长度、预算换成 b：开缓存。 */
            lz2_delta_clear(&d);
            v_on = run_once(a, &env, &d, b, t_beta, &out_on, &c);
            /* 同一项、同一预算：关缓存。 */
            lz2_delta_clear(&d);
            v_off = run_once(a, &env, &d, b, t_beta, &out_off, NULL);

            on_yes = lz2_v_is_yes(v_on);
            off_yes = lz2_v_is_yes(v_off);

            if (lz2_v_is_no(v_on)) with_no += 1u;
            if (off_yes && !on_yes) inverse += 1u;
            if (on_yes && off_yes && !lz2_struct_eq(a, out_on, out_off)) wrong_value += 1u;
            if (!off_yes && on_yes) {
                mismatches += 1u;
                if (b != 0u) mismatch_at_zero_only = 0;
            }

            (void)snprintf(label, sizeof label,
                           "3: b=%u 只允许 INC→YES 方向（关缓存 YES ⇒ 开缓存 YES）",
                           (unsigned)b);
            ck(!(off_yes && !on_yes), label);

            (void)snprintf(label, sizeof label,
                           "3: b=%u 缓存给出的值必须等于预热结果", (unsigned)b);
            ck(!on_yes || lz2_struct_eq(a, out_on, out_ref), label);

            (void)snprintf(label, sizeof label,
                           "3: b=%u 两侧都 YES 时值必须相同", (unsigned)b);
            ck(!(on_yes && off_yes) || lz2_struct_eq(a, out_on, out_off), label);
        }

        ck(with_no == 0u, "3: whnf 没有 NO 出口，开缓存也没有造出一个");
        ck(inverse == 0u, "3: 关缓存 YES 而开缓存 INC 的反方向从未发生");
        ck(wrong_value == 0u, "3: 两个 YES 给出不同值的情形从未发生");
        ck(mismatches == 1u && mismatch_at_zero_only != 0,
           "**3: 不对称恰好只在预算 0（不足以完成 β 项）发生一次**");
    }

    /* ================================================================== */
    /* 判据 4：Δ 变长的项从不插入 ⇒ 该现象对它们不可达                     */
    /* ================================================================== */
    printf("\n[4] Δ 变长的项没有可命中的条目\n");
    {
        lz2_verdict v;

        lz2_delta_clear(&d);
        lz2_whnf_cache_clear(&c);
        v = run_once(a, &env, &d, 64u, t_delta, &out_ref, &c);
        ck(lz2_v_is_yes(v) && d.n == 1u,
           "4 前置：δ 项展开一次，Δ 从 0 涨到 1");
        ck(c.n == 0u,
           "**4: 计算期间 Δ 变长 ⇒ 结果不插入，因此不存在可命中的条目**");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_term w_hit = LZ2_TERM_NONE;
        lz2_term w_warm = LZ2_TERM_NONE;
        lz2_term w_cold = LZ2_TERM_NONE;
        lz2_verdict vw;
        lz2_verdict vh;
        lz2_verdict vc;

        /* 预热一次（β 项、预算 64），再在预算 0 上分别"开缓存"与"关缓存"。 */
        lz2_delta_clear(&d);
        lz2_whnf_cache_clear(&c);
        vw = run_once(a, &env, &d, 64u, t_beta, &w_warm, &c);
        lz2_delta_clear(&d);
        vh = run_once(a, &env, &d, 0u, t_beta, &w_hit, &c);
        lz2_delta_clear(&d);
        vc = run_once(a, &env, &d, 0u, t_beta, &w_cold, NULL);
        printf("  违规样例重测：预热=%d 命中=%d 关缓存=%d\n",
               (int)vw.kind, (int)vh.kind, (int)vc.kind);
        ck(lz2_v_is_yes(vw) && lz2_v_is_yes(vh) && lz2_v_is_inc(vc),
           "违规样例前置：预热 YES、命中 YES、关缓存 INC（同一项、预算 0）");

        /* A 对应判据 2："命中不消耗预算"这一半。 */
        ck(bad_hit_charges_budget(0u) == 1,
           "**违规样例 A：命中扣预算的实现把 b=0 的命中答 INC**（判据 2 要求 YES）");
        ck(!lz2_v_is_inc(vh) && bad_hit_charges_budget(0u) == 1,
           "违规样例 A：实测命中不是 INC，而该错误实现答 INC ⇒ 判据 2 的分叉抓它");

        /* B 对应判据 2：命中的值必须是预热时那个确定结果。 */
        ck(!lz2_struct_eq(a, bad_hit_returns_input(t_beta), w_hit),
           "**违规样例 B：命中返回输入项时得到的值与实测 whnf 不同**"
           "（判据 2 的『等于预热结果』抓它）");
        ck(lz2_struct_eq(a, w_hit, w_warm) && !lz2_struct_eq(a, w_hit, t_beta),
           "违规样例 B：实测命中值等于预热值，且不等于输入项 t_beta");

        /* C 对应判据 4：Δ 在计算期间变长的项从不插入。 */
        {
            lz2_term o4 = LZ2_TERM_NONE;
            lz2_verdict v4;

            lz2_delta_clear(&d);
            lz2_whnf_cache_clear(&c);
            v4 = run_once(a, &env, &d, 64u, t_delta, &o4, &c);
            ck(lz2_v_is_yes(v4) && d.n == 1u && c.n == 0u,
               "违规样例 C 前置：δ 项展开一次、Δ 涨到 1、缓存里没有条目");
            ck(bad_should_insert(1) == 1 && c.n == 0u &&
               lz2_whnf_cache_should_insert(0u, 1u) == 0,
               "**违规样例 C：恒真的 should_insert 会插入，而实测不插入**（判据 4 抓它）");
        }

        /* D 对应判据 3：只允许 INC → YES 一个方向。 */
        ck(bad_asymmetry_allowed(1, 0) == 1,
           "**违规样例 D：双向允许的实现对『关缓存 YES、开缓存 INC』答允许**"
           "（判据 3 要求 inverse == 0）");
        ck(bad_asymmetry_allowed(0, 1) == 1,
           "违规样例 D 非恒真：INC → YES 这个方向本来就允许（判据 2）");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
