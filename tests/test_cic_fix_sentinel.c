/* test_cic_fix_sentinel.c -- `Fix` 的**哨兵态**三条判据（`CIC-A5` 的 S1/S2/S3
 *
 * ============================================================================
 *  它们钉住什么
 * ============================================================================
 *
 * 阶段 C 之前，`Fix` 的 `wf` 是**哨兵**（`LZ2_TERM_NONE`）：证明"还没提供"。
 * ⇒ 而哨兵态必须是**惰性死项**：
 *     S1  `infer` **拒绝**（不是"接受然后不算"）
 *         ⇒ 若接受，就等于**假设**了 `wf` —— 那是公理（用户裁定禁止）
 *     S2  `whnf` **停在原地**（零步）
 *     S3  `conv` **只做结构比较**（不做展开、不因 wf=NONE 而判任意两个 Fix 相等）
 *
 * ⇒ 三条合起来：它**不会让任何假的定理通过**，因为它压根不能被赋予类型。
 *   "零公理"因此不受影响。
 *
 * ============================================================================
 *  S4（`lz2_fix` 的成对判据）
 * ============================================================================
 *
 * `R` 与 `wf` 必须**成对**：同时哨兵，或同时真实项。
 * ⇒ 单边 ⇒ `LZ_E_BAD_REF`（坏形状**不进 arena**）
 * ⇒ 见 `test_cic_fix_s4.c`（45 条断言）。
 *
 * ============================================================================
 *  违规样例（本文件末尾的 `bad_inf_fix_assume_wf`）
 * ============================================================================
 *
 *  ↯ 反向变异实测：`src/infer.c` 的哨兵分支
 *    `v = lz2_v_inc(LZ2_CUT_LOOKUP, t);` 改成"假设 `wf` 成立"（写 `*out = A` 并
 *    返回 `lz2_v_yes()`）⇒ S1-a / S1-b / 对照 红。
 *  ⇒ 该对照把 S1 的语义写成了**可执行的错答案**：接受哨兵 = 假设 `wf` = 公理。
 */

#include <stdio.h>
#include <string.h>
#include "term.h"
#include "level.h"
#include "pos.h"
#include "infer.h"

#define TCAP 512u
static unsigned char g_buf[LZ2_ARENA_MIN(TCAP) + 65536u];
static lz2_arena g_a;
static lz2_term g_tt[64], g_nn[64];
static unsigned char g_thbuf[256];
static uint32_t g_dbuf[64];
static int g_fail = 0;
/*  F-2（）：**判据行**的计数器。
 *
 * 修前本文件有 6 条断言、6 条都在跑，但**不打印 `PASS n/n`**
 * ⇒ `tools/run_all_c.py` 的 summary 是空串
 * ⇒ 全量输出里这一行长这样：`  test_cic_fix_sentinel  OK  `（后面什么都没有）
 * ⇒ 它与"没有任何断言、rc 恒 0"的探针**在输出上不可区分**
 *   ⇒ 于是"43 个测试通过"这个数字里混进了看不见断言的东西。
 *
 * 修法：`ck` 数**执行了几条**（`g_pass`），末尾打一行与其它 39 个测试
 * 同一格式的 `PASS n/n`。`n` 是**实际执行**的断言数，不是手写的常数
 * ⇒ 以后有人加一条 `ck(` 却让它走不到，分母不会跟着涨。 */
static int g_pass = 0;

static lz2_term S(uint32_t n) { lz2_term t = 0; (void)lz2_sort(&g_a, n, &t); return t; }

static void ck(int cond, const char *lbl)
{
    printf("  %-56s %s\n", lbl, cond ? "OK" : "**FAIL**");
    if (!cond) g_fail += 1;
    else g_pass += 1;
}

static const char *CUTN(lz2_cut c)
{
    switch (c) {
    case LZ2_CUT_NONE: return "NONE";
    case LZ2_CUT_FUEL: return "FUEL";
    case LZ2_CUT_DEPTH: return "DEPTH";
    case LZ2_CUT_LEVEL: return "LEVEL";
    case LZ2_CUT_LOOKUP: return "LOOKUP";
    case LZ2_CUT_RESOURCE: return "RESOURCE";
    case LZ2_CUT_UNKNOWN: return "UNKNOWN";
    default: return "?";
    }
}

/* 构造一个**哨兵态**的 Fix：5 个字段全填 Sort n（互不相同以便区分） */
static lz2_term mk_sentinel_fix(uint32_t tag_n, lz2_err *e)
{
    lz2_table refs;
    lz2_term out = LZ2_TERM_NONE;
    uint32_t i;

    *e = lz2_table_new(&g_a, &refs);
    if (*e != LZ_OK) return LZ2_TERM_NONE;
    for (i = 0u; i < (uint32_t)LZ2_FIX_NFIELDS; i += 1u) {
        lz2_term f = S(tag_n + i);
        if (i == (uint32_t)LZ2_FIX_R || i == (uint32_t)LZ2_FIX_WF) {
            f = LZ2_TERM_NONE;      /*  成对哨兵 */
        }
        *e = lz2_fill(&g_a, &refs, (uint32_t)f);
        if (*e != LZ_OK) return LZ2_TERM_NONE;
    }
    *e = lz2_fix(&g_a, refs, &out);
    return out;
}

/* ------------------------------------------------------------------ */
/* 违规样例：把哨兵 `wf` 当成"已有证明"的错误实现                      */
/* ------------------------------------------------------------------ */

/*  错误实现：`Fix` 的 `wf` 是哨兵时**不拒绝**，而是"假设它成立"，
 *  直接交出 `Fix` 的类型（取 `A` 字段），返回 YES。
 *  这正是 S1 存在的理由 —— 接受就等于假设 `wf`，那是公理（用户裁定禁止）。 */
static lz2_verdict bad_inf_fix_assume_wf(lz2_arena *a, lz2_term t, lz2_term *out)
{
    lz2_table refs;
    lz2_term fa = LZ2_TERM_NONE;

    if (lz2_try_fix_refs(a, t, &refs) != LZ_OK) return lz2_v_err(LZ_E_BAD_REF, t);
    if (lz2_table_get(a, refs, (uint32_t)LZ2_FIX_A, &fa) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, t);
    }
    *out = fa;
    return lz2_v_yes();
}

int main(void)
{
    lz2_theta *th;
    lz2_delta dl;
    lz2_fuel f0, fo;
    lz2_term fx = 0, out = 0, w = 0;
    lz2_err e;
    lz2_verdict v;

    (void)lz2_arena_init(&g_a, g_buf, sizeof g_buf, TCAP);
    printf("Fix 的哨兵态判据（S1 / S2）\n");

    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    (void)lz2_delta_init(&dl, g_dbuf, 64u);
    f0 = lz2_fuel_default();

    /* ---------- 夹具 ---------- */
    fx = mk_sentinel_fix(3u, &e);
    printf("  哨兵 Fix 构造: e=%d fx=%u\n", (int)e, (unsigned)fx);
    ck(e == LZ_OK && fx != LZ2_TERM_NONE, "F-1 成对哨兵的 Fix 构造成功");

    /* ---------- S1：infer 必须拒绝 ---------- */
    v = lz2_infer(&g_a, NULL, th, &dl, f0, fx, &out, &fo);
    printf("      [S1] is_yes=%d is_inc=%d cut=%s has_err=%d\n",
           lz2_v_is_yes(v), lz2_v_is_inc(v), CUTN(v.cut), lz2_v_has_err(v));
    ck(!lz2_v_is_yes(v), "S1-a 哨兵 Fix 的 infer **不是** YES（绝不假装有类型）");
    ck(lz2_v_is_inc(v), "S1-b 哨兵 Fix 的 infer 是 INC");
    ck(v.cut == LZ2_CUT_LOOKUP, "S1-c cut == LOOKUP（\"wf 还没提供\"的同族语义）");

    /* ---------- S2：whnf 停在原地 ---------- */
    v = lz2_whnf_typing(&g_a, NULL, &dl, f0, fx, &w, &fo);
    printf("      [S2] is_yes=%d w=%u\n", lz2_v_is_yes(v), (unsigned)w);
    ck(lz2_v_is_yes(v), "S2-a whnf(Fix) 返回 YES");
    ck(w == fx, "S2-b whnf(Fix) **停在原地**（返回同一句柄，零步）");

    /* ---------- 违规样例：把哨兵 wf 当成"已有证明" ---------- */
    printf("      [对照] 假设 wf 成立的错误实现\n");
    {
        lz2_term bad_ty = LZ2_TERM_NONE;
        lz2_term good_ty = LZ2_TERM_NONE;
        lz2_term fa = LZ2_TERM_NONE;
        lz2_table refs;
        lz2_fuel f2 = lz2_fuel_default();
        lz2_verdict bad = bad_inf_fix_assume_wf(&g_a, fx, &bad_ty);
        lz2_verdict good = lz2_infer(&g_a, NULL, th, &dl, f2, fx, &good_ty, NULL);

        ck(lz2_try_fix_refs(&g_a, fx, &refs) == LZ_OK &&
           lz2_table_get(&g_a, refs, (uint32_t)LZ2_FIX_A, &fa) == LZ_OK,
           "对照前提：能读到哨兵 Fix 的 A 字段");
        ck(lz2_v_is_yes(bad) && bad_ty == fa && bad_ty != LZ2_TERM_NONE,
           "**变异对照：假设哨兵 wf 成立的错误实现给 YES + 类型 A**（它把\"还没提供\"当成公理）");
        ck(!lz2_v_is_yes(good) && lz2_v_is_inc(good) &&
           good.cut == LZ2_CUT_LOOKUP && good_ty == LZ2_TERM_NONE,
           "实测正确实现给 INC + LOOKUP 且**不交类型** ⇒ 与错误实现的 YES 不同（S1 抓它）");
    }

    printf("\n失败 %d 条\n", g_fail);
    lz2_theta_clear(th);
    /*  F-2：**判据行**（与其它测试同一格式 `PASS g_pass/g_pass+g_fail`）。
     * 末行为判据行，rc 仍由 `g_fail` 决定 —— 格式统一，语义不变。 */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
