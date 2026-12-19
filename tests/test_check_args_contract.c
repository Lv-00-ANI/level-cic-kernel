/* test_check_args_contract.c - `lz2_check_args_against_sig` 的 NULL 与容量契约
 *
 * ## 为什么需要*
 * 一次针对 63 项套件的变异测试（30 个变异体）发现：**删除输入校验守卫**这一类
 * 是本仓最弱的一环（2/8 被抓）。其中三条在本文件里钉住：
 *
 *   M13  删掉 `a == NULL` 检查        => 同一入口从 `INC/INTERNAL` 变成 **YES**
 *   M14  删掉 `args == NULL` 检查     => 进程 **0xC0000005**（访问违规）
 *   M10  `nargs > 64` 改成 `>= 64`    => `nargs == 64`（契约的**内侧**）从
 *                                        `YES/used=64` 变成 `ARENA_FULL`
 *
 * `infer.h` 逐字写着边界是 `nargs > LZ2_SIG_STACK_ARGS`（即 64 合法、65 超限），
 * 而 63 项里没有任何一处把 `nargs` 顶到 64，也没有一处喂 NULL 给这个入口。
 *
 * ## 判据
 *
 *   1  `a == NULL`            => INC + LZ_E_INTERNAL（不得 YES、不得崩）
 *   2  `args == NULL`（真 Π 签名）=> INC + LZ_E_BAD_REF（不得崩）
 *   3  `th == NULL`           => INC + LZ_E_INTERNAL
 *   4  `nargs == 64`（上一行一条 64 binder 的 Π 链）=> YES 且 `*out_used == 64`
 *   5  `nargs == 65`          => ARENA_FULL
 *   6  64 binder 的链在 64 个实参下**每个**都真的被检查过（used 是计数，不是上限）
 *
 * ## 违规样例（本文件末尾的 `bad_*` 对照）
 *
 *   ↯ 反向变异实测：`src/argcheck.c` 的 `nargs > LZ2_SIG_STACK_ARGS` 改成 `>=`
 *     （M10）⇒ 第 4 条红（64 变成 ARENA_FULL）。
 *   ↯ 另两个模型：删掉 `a == NULL` / `args == NULL` 守卫（M13 / M14）——
 *     删 `args` 那条会直接访问违规，所以只能判"守卫会被放过去"，不能真的调用。
 */
#include "infer.h"
#include "sig.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"

#include <stdio.h>

#define TCAP 40000u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_buf[LZ2_ARENA_MIN(TCAP)];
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

/* `Pi(_ : Sort0). Pi(_ : Sort0). ... . Sort0` with `n` binders. */
static lz2_term pi_chain(uint32_t n)
{
    lz2_term body = srt(0u);
    uint32_t i;

    for (i = 0u; i < n; i += 1u) {
        lz2_term nx = 0;
        lz2_term dom = srt(1u);

        if (lz2_pi(&g_a, dom, body, 0u, &nx) != LZ_OK) return LZ2_TERM_NONE;
        body = nx;
    }
    return body;
}

/* ------------------------------------------------------------------ */
/* 违规样例：两处契约的**错误实现**（只被 main 末尾的对照用到）         */
/* ------------------------------------------------------------------ */

/*  错误 A（M13 / M14）：入参守卫被删 ⇒ `a == NULL` / `args == NULL` 也"放过去"。
 *  正确实现的两道门都在进入逐位循环**之前**：`a / th == NULL` ⇒ INTERNAL，
 *  `args == NULL`（而 nargs > 0）⇒ BAD_REF。
 *
 *  注意：这里**只判"会不会被放过去"**，不真的用 NULL 去调 —— 删掉 `args` 守卫的
 *  后果就是访问违规（M14 实测 0xC0000005），不能在判据里复现它。 */
static int bad_guard_admits(const void *a, const void *args)
{
    (void)a;
    (void)args;
    return 1;   /* 不看任何入参 ⇒ 一律往下走 */
}

/*  错误 B（M10）：把 `nargs > LZ2_SIG_STACK_ARGS` 写成 `>=`
 *  ⇒ 契约的**内侧**（恰好 64）被当成超限，报 ARENA_FULL。
 *  正确形态（`infer.h` 逐字）：64 合法、65 超限。 */
static int good_nargs_gate(uint32_t n)
{
    return n <= (uint32_t)LZ2_SIG_STACK_ARGS;
}
static int bad_nargs_gate(uint32_t n)
{
    return n < (uint32_t)LZ2_SIG_STACK_ARGS;
}

int main(void)
{
    lz2_theta *th = 0;
    lz2_term th_types[128];
    uint32_t th_names[128];
    static _Alignas(8) unsigned char thbuf[4096];
    lz2_env env;
    lz2_delta dl;
    uint32_t dbuf[8];
    lz2_term sig1 = 0, arg1 = 0, sig64 = 0;
    lz2_term args64[LZ2_SIG_STACK_ARGS];
    uint32_t used = 999u;
    lz2_verdict v;
    uint32_t i;

    printf("check_args_against_sig: NULL and capacity contract\n");
    printf("=======================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_buf, sizeof g_buf, TCAP) == LZ_OK, "setup: arena");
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

    th = lz2_theta_placement_new(thbuf);
    ck(th != NULL, "setup: theta");
    if (th == NULL) { printf("PASS 0/1\n"); return 1; }
    for (i = 0u; i < 128u; i += 1u) { th_types[i] = 0u; th_names[i] = 0u; }
    ck(lz2_theta_init(th, th_types, th_names, 128u) == LZ_OK, "setup: theta init");

    sig1 = pi_chain(1u);
    ck(sig1 != LZ2_TERM_NONE, "setup: 1-binder Pi chain");
    arg1 = srt(0u);

    /* ---- 1: a == NULL ---- */
    used = 999u;
    v = lz2_check_args_against_sig(NULL, &env, th, &dl, lz2_fuel_default(),
                                  sig1, &arg1, 1u, &used);
    ck(lz2_v_is_inc(v) && v.err == LZ_E_INTERNAL,
       "1: **a == NULL => INC + LZ_E_INTERNAL** (was YES without the guard)");
    ck(lz2_v_is_yes(v) == 0, "1: and never YES");

    /* ---- 2: args == NULL ---- */
    used = 999u;
    v = lz2_check_args_against_sig(&g_a, &env, th, &dl, lz2_fuel_default(),
                                  sig1, NULL, 1u, &used);
    ck(lz2_v_is_inc(v) && v.err == LZ_E_BAD_REF,
       "2: **args == NULL => INC + LZ_E_BAD_REF** (used to be 0xC0000005)");

    /* ---- 3: th == NULL ---- */
    used = 999u;
    v = lz2_check_args_against_sig(&g_a, &env, NULL, &dl, lz2_fuel_default(),
                                  sig1, &arg1, 1u, &used);
    ck(lz2_v_is_inc(v) && v.err == LZ_E_INTERNAL, "3: th == NULL => INC + INTERNAL");

    /* ---- 4: the boundary's INSIDE is 64, not 63 ---- */
    sig64 = pi_chain(LZ2_SIG_STACK_ARGS);
    ck(sig64 != LZ2_TERM_NONE, "4: 64-binder Pi chain built");
    for (i = 0u; i < LZ2_SIG_STACK_ARGS; i += 1u) {
        args64[i] = srt(0u);
    }
    used = 999u;
    v = lz2_check_args_against_sig(&g_a, &env, th, &dl, lz2_fuel_default(),
                                  sig64, args64, LZ2_SIG_STACK_ARGS, &used);
    ck(lz2_v_is_yes(v),
       "4: **nargs == LZ2_SIG_STACK_ARGS (64) => YES** (infer.h: \"nargs > ...\")");
    ck(used == LZ2_SIG_STACK_ARGS,
       "4: and *out_used counts all 64 (the count is not a cap)");

    /* ---- 5: one past the boundary ---- */
    used = 999u;
    v = lz2_check_args_against_sig(&g_a, &env, th, &dl, lz2_fuel_default(),
                                  sig64, args64, LZ2_SIG_STACK_ARGS + 1u, &used);
    ck(lz2_v_is_inc(v) && v.err == LZ_E_ARENA_FULL,
       "5: nargs == 65 => INC + ARENA_FULL (the documented overflow)");

    /* ---- 6: 63 is inside too (so a >=/> mutant shows up on both sides) ---- */
    used = 999u;
    v = lz2_check_args_against_sig(&g_a, &env, th, &dl, lz2_fuel_default(),
                                  sig64, args64, LZ2_SIG_STACK_ARGS - 1u, &used);
    ck(lz2_v_is_yes(v) && used == LZ2_SIG_STACK_ARGS - 1u,
       "6: nargs == 63 => YES + used == 63");

    /* ---- 违规样例：两处契约改坏后必须给出**可区分的错答案** ---- */
    {
        lz2_verdict v_null;
        lz2_verdict v_args;
        lz2_verdict v_64;

        used = 999u;
        v_null = lz2_check_args_against_sig(NULL, &env, th, &dl, lz2_fuel_default(),
                                           sig1, &arg1, 1u, &used);
        ck(!lz2_v_is_yes(v_null) && v_null.err == LZ_E_INTERNAL &&
           bad_guard_admits(NULL, &arg1) == 1,
           "**变异对照 M13（删 `a == NULL`）**：该错误入口会把 NULL arena 放过去；"
           "实测给 INC + LZ_E_INTERNAL（不是 YES）");

        used = 999u;
        v_args = lz2_check_args_against_sig(&g_a, &env, th, &dl, lz2_fuel_default(),
                                           sig1, NULL, 1u, &used);
        ck(lz2_v_is_inc(v_args) && v_args.err == LZ_E_BAD_REF &&
           bad_guard_admits(&g_a, NULL) == 1,
           "**变异对照 M14（删 `args == NULL`）**：该错误入口会带着 NULL 实参进循环"
           "（M14 实测 0xC0000005）；实测给 INC + LZ_E_BAD_REF");

        used = 999u;
        v_64 = lz2_check_args_against_sig(&g_a, &env, th, &dl, lz2_fuel_default(),
                                         sig64, args64, LZ2_SIG_STACK_ARGS, &used);
        ck(lz2_v_is_yes(v_64) && used == LZ2_SIG_STACK_ARGS &&
           good_nargs_gate(LZ2_SIG_STACK_ARGS) == 1 &&
           bad_nargs_gate(LZ2_SIG_STACK_ARGS) == 0,
           "**变异对照 M10（`>= 64`）**：该错误闸把 64 判成超限 ⇒ ARENA_FULL；"
           "实测 nargs == 64 是 YES + used == 64（第 4 条抓它）");
        ck(bad_nargs_gate(LZ2_SIG_STACK_ARGS) != good_nargs_gate(LZ2_SIG_STACK_ARGS) &&
           bad_nargs_gate(LZ2_SIG_STACK_ARGS - 1u) == 1,
           "M10 只在边界内侧那一格错（63 两侧都合法）⇒ 第 4 条不是恒真");
    }

    printf("\n=======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
