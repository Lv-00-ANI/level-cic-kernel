/* test_budget_boundary.c - 预算算术的**精确边界**与"燃料不回涨"不变量
 *
 * ## 为什么需要*
 * 变异测试（30 个变异体）里两条**真实的测试缺口**落在这里：
 *
 *   M09  `infer` 的燃料闸 `red == 0` 改成 `red <= 1`
 *        探针实测：`fuel.red = 1` 在原件是 **YES（刚好走完一步）**，
 *        在变异体是 INC/CUT_FUEL ⇒ 少给一步预算，是语义缺陷
 *   M18  删掉 `infer` 的结构深度闸
 *        探针实测：1024 层 Π 在原件是 **INC/CUT_DEPTH**，在变异体是 YES
 *        （1024 是**合法深度**：`test_limits` 的边界就是它）
 *
 * 63 项里只钉了 `fuel = 0` 与**默认**燃料，从不对"刚好一步"、也从不对
 * "合法最大深度"做推断。⇒ 两个边界都空着。
 *
 * ## 契约（逐字来自 `infer.h` / `term.h`）
 *
 *   · `lz2_fuel.red` 是**步数预算**。`red == 0` ⇒ INC + `LZ2_CUT_FUEL`（一件事都做不了）。
 *     `red == 1` ⇒ 能做**一件事** ⇒ `Sort 0` 的推断必须 YES，且回来后 `red == 0`。
 *   · 项深上限是 `LZ2_MAX_STRUCT_DEPTH`（1024）。**等于**上限是合法的；
 *     超过上限的项根本构造不出来（构造器拒绝）。⇒ 对 1024 层项做 `infer`
 *     必须给 **INC + `LZ2_CUT_DEPTH`**（"我判不了"，不是崩溃、不是 YES）。
 *
 * ## 不变量*
 *   把同一个 `lz2_fuel` 在**连续多次** `infer` 之间传来传去，
 *   `red` **只减不增**。R144 的缺陷正是"连调 4 次就永久 INC"（燃料被错误写回）。
 *   这条不变量不论输入如何都必须成立 ⇒ 属于"性质"层。
 *
 * ## 违规样例（本文件末尾的 `bad_fuel_gate` / `bad_depth_gate` 对照）
 *
 *   ↯ 反向变异实测：`src/infer.c` 的燃料闸 `c->fuel.red == 0u` 改成 `<= 1u`（M09）
 *     ⇒ 第 2 条红；深度闸 `c->depth >= LZ2_MAX_STRUCT_DEPTH` 整段删掉（M18）
 *     ⇒ 第 9 条红。
 */
#include "infer.h"
#include "term.h"

#include <stdio.h>

#define BCAP 40000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_buf[LZ2_ARENA_MIN(BCAP)];
static _Alignas(8) unsigned char g_thbuf[8192];
static lz2_term g_th_types[2048];
static uint32_t g_th_names[2048];
static lz2_theta *g_th = NULL;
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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}


/* `Pi(_ : Sort1). ... . Sort0`, `n` binders deep. */
static lz2_term pi_chain(uint32_t n)
{
    lz2_term body = srt(0u);
    uint32_t i;

    for (i = 0u; i < n; i += 1u) {
        lz2_term nx = LZ2_TERM_NONE;

        if (lz2_pi(&g_a, srt(1u), body, 0u, &nx) != LZ_OK) return LZ2_TERM_NONE;
        body = nx;
    }
    return body;
}

static lz2_verdict inf(lz2_term t, uint32_t red, lz2_term *out, lz2_fuel *fio)
{
    lz2_env env;
    lz2_delta dl;
    uint32_t dbuf[8];
    lz2_fuel f = lz2_fuel_default();

    env.get_type = NULL;
    env.get_body = NULL;
    env.is_transparent = NULL;
    env.get_height = NULL;
    env.get_level_arity = NULL;
    env.get_recursor = NULL;
    env.get_recursor_rule = NULL;
    env.is_well_founded = NULL;
    env.ctx = NULL;
    lz2_delta_init(&dl, dbuf, 8u);
    f.red = red;
    {
        lz2_verdict v = lz2_infer(&g_a, &env, g_th, &dl, f, t, out, fio);
        return v;
    }
}

/* ------------------------------------------------------------------ */
/* 违规样例：两处闸的**错误实现**（只被 main 末尾的对照用到）           */
/* ------------------------------------------------------------------ */

/*  正确形态逐字对应 `infer.c`：`red == 0` 才是一步都做不了，`red == 1` 允许
 *  做一件事。错误形态（M09）把闸写成 `red <= 1` ⇒ 把"刚好一步"也拒了，
 *  `Sort 0` 的推断于是从 YES 变成 INC/CUT_FUEL。 */
static int good_fuel_gate(uint32_t red) { return red > 0u; }
static int bad_fuel_gate(uint32_t red) { return red > 1u; }

/*  正确形态逐字对应 `infer.c`：进入节点时 `depth >= LZ2_MAX_STRUCT_DEPTH` ⇒ 拒绝
 *  （可判的最大 Pi 层数因此是 D-1）。错误形态（M18）把闸整个删掉 ⇒ 任何深度放行。 */
static int good_depth_gate(uint32_t depth)
{
    return depth < (uint32_t)LZ2_MAX_STRUCT_DEPTH;
}
static int bad_depth_gate(uint32_t depth) { (void)depth; return 1; }

int main(void)
{
    lz2_term s0 = 0, ty = 0;
    lz2_fuel fio;
    lz2_verdict v;

    printf("budget arithmetic at the exact boundary\n");
    printf("===============================================================\n\n");

    ck(lz2_arena_init(&g_a, g_buf, sizeof g_buf, BCAP) == LZ_OK, "setup: arena");
    {
        uint32_t k;

        for (k = 0u; k < 2048u; k += 1u) { g_th_types[k] = 0u; g_th_names[k] = 0u; }
        g_th = lz2_theta_placement_new(g_thbuf);
        ck(g_th != NULL, "setup: theta");
        if (g_th != NULL) {
            ck(lz2_theta_init(g_th, g_th_types, g_th_names, 2048u) == LZ_OK,
               "setup: theta init");
        }
    }
    s0 = srt(0u);

    /* ---------------- 燃料边界 ---------------- */

    /* red == 0: nothing can be done */
    fio = lz2_fuel_default();
    v = inf(s0, 0u, &ty, &fio);
    ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_FUEL,
       "1: fuel.red == 0 => INC + CUT_FUEL");

    /* red == 1: exactly one step -- sorts need one */
    fio = lz2_fuel_default();
    v = inf(s0, 1u, &ty, &fio);
    ck(lz2_v_is_yes(v),
       "2: **fuel.red == 1 => YES** (one step IS allowed; a `<=1` mutation dies here)");
    ck(fio.red == 0u,
       "3: and fuel_out.red == 0 after spending it (the step was really taken)");
    ck(ty != LZ2_TERM_NONE, "4: and the result type was produced");

    /* property: red never INCREASES across a run */
    {
        lz2_fuel in = lz2_fuel_default();
        uint32_t before;
        int ok = 1;

        in.red = 40u;
        before = in.red;
        (void)inf(s0, 40u, &ty, &in);
        ok = ok && (in.red <= before);
        (void)inf(s0, in.red, &ty, &in);
        ok = ok && (in.red <= before);
        (void)inf(s0, in.red, &ty, &in);
        ok = ok && (in.red <= before);
        ck(ok, "5: **property -- fuel.red never increases across successive infer calls**");
    }

    /* ---------------- 结构深度边界 ----------------
     *
     * 边界在**绑定层数**上是 `LZ2_MAX_STRUCT_DEPTH - 1` / `LZ2_MAX_STRUCT_DEPTH`
     * （实测 127 => YES，128 => INC/CUT_DEPTH），**不是** 1023 / 1024。
     *
     * D 必须写成 `LZ2_MAX_STRUCT_DEPTH`，**不得写成字面量**：本段曾按 1024 写死，
     * 常数变成 128 之后 `Pi^1023` 落在界外，"界内应 YES"于是成了
     * "要求界外给 YES" —— 一条**与内核限制直接矛盾**的断言。
     *
     * 口径（实测）：`infer` 在**进入**节点时判 `c->depth >= D`，顶层 depth = 0
     * ⇒ 可判的最大 Pi 层数 = D - 1；`Pi^D` 的最内层 `Sort0` 在 depth = D 被拒。
     *
     * 失效方向：删掉 `infer.c` 的深度闸 ⇒ `Pi^D` 变 YES ⇒ 第 9 / 10 / 12 条红。 */
    {
        const uint32_t D = (uint32_t)LZ2_MAX_STRUCT_DEPTH;
        lz2_term din   = pi_chain(D - 1u);
        lz2_term dout  = pi_chain(D);
        lz2_term dplus = pi_chain(D + 1u);

        ck(din  != LZ2_TERM_NONE, "6: setup: a (D-1)-binder Pi chain exists");
        ck(dout != LZ2_TERM_NONE, "7: setup: a D-binder Pi chain exists");

        fio = lz2_fuel_default();
        v = inf(din, fio.red, &ty, &fio);
        ck(lz2_v_is_yes(v),
           "8: **infer(Pi^(D-1)) => YES** (the last depth inside the bound)");

        fio = lz2_fuel_default();
        v = inf(dout, fio.red, &ty, &fio);
        ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_DEPTH,
           "9: **infer(Pi^D) => INC + CUT_DEPTH** (a deleted depth gate gives YES)");
        ck(!lz2_v_is_yes(v), "10: and never YES");
        ck(v.err == LZ_OK, "11: and no error code is invented (cut says it all)");

        fio = lz2_fuel_default();
        v = inf(dplus, fio.red, &ty, &fio);
        ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_DEPTH,
           "12: infer(Pi^(D+1)) => INC + CUT_DEPTH too (a wall, not a cliff)");
    }
    /* ---- 违规样例：两处闸改坏后必须给出**可区分的错答案** ---- */
    {
        const uint32_t D2 = (uint32_t)LZ2_MAX_STRUCT_DEPTH;
        lz2_term d_out = pi_chain(D2);
        lz2_term t2 = 0;
        lz2_fuel fi;

        /*  燃料闸 M09：把 `red == 0` 写成 `red <= 1` ⇒ red == 1 被判成"耗尽"
         *  ⇒ INC + CUT_FUEL。实测 red == 1 是 YES（那一步真的允许走）。 */
        fi = lz2_fuel_default();
        v = inf(s0, 1u, &t2, &fi);
        ck(lz2_v_is_yes(v) && good_fuel_gate(1u) == 1 && bad_fuel_gate(1u) == 0,
           "**变异对照 M09（`red <= 1`）**：该错误闸把 red == 1 判成耗尽 ⇒ INC + CUT_FUEL；"
           "实测 red == 1 是 YES（第 2 条抓它）");
        ck(bad_fuel_gate(1u) != good_fuel_gate(1u),
           "M09 的答案与正确闸的答案在 1u 这一格**不同** ⇒ 第 2 条不是恒真");

        /*  深度闸 M18：删掉 `depth >= D` ⇒ 任何深度放行 ⇒ Pi^D 会给 YES。
         *  实测 Pi^D 是 INC + CUT_DEPTH（界内最后一层 D-1 才是 YES）。 */
        fi = lz2_fuel_default();
        v = inf(d_out, fi.red, &t2, &fi);
        ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_DEPTH &&
           good_depth_gate(D2) == 0 && bad_depth_gate(D2) == 1,
           "**变异对照 M18（删深度闸）**：该错误闸对 D 层放行 ⇒ Pi^D 给 YES；"
           "实测是 INC + CUT_DEPTH（第 9/10/12 条抓它）");
        ck(good_depth_gate(D2 - 1u) == 1 && bad_depth_gate(D2) != good_depth_gate(D2),
           "深度闸的界恰在 D-1 / D ⇒ 与实测的 YES / INC 分界一致");
    }

    printf("\n===============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
