/* LevelZero 内核 v2 · `lz2_level_of_pi_of_var_layer` 的**守卫判据**
 *
 * ============================================================================
 * ★ 它钉住什么
 * ============================================================================
 *
 * 修前 `level.c` 的守卫是：
 *     if (j >= cur || j >= sp) return LZ_E_STUCK;
 * 而 `j >= cur` **过强** —— 它拒绝了所有"指向更外层"的边。
 *
 * `[实测]`（`Var j` 与层号**同方向**，都是 0 = 最近推入）：
 *     在「第 i 层的类型项」里出现 `Var j`：
 *         j < i   => 指向**更内层**
 *         j > i   => 指向**更外层**   <= **这条被误拒**
 *     而 `x : A` 里的 `A` 恰好指向**更外层**（`A` 比 `x` 早绑定）
 *     => 这导致 `Acc` 的依赖索引**一律** `INC/cut=LEVEL`。
 *
 * 修后：
 *     · `j >= sp`   => `Var` 指向**不存在**的层 => 真的坏（**边界检查**）
 *     · `seen[j]`   => **重复访问** => 真的**环**（这才是环检测）
 *     => `j >= cur` 删掉
 *
 * ## 为什么删掉它**不影响终止性**
 *
 *   本函数用 **BFS + `seen[]`**：
 *       每层最多入队一次 => 最多 `sp` 步 => **终止性已由 `seen[]` 保证**
 *   => `j >= cur` 不提供终止性，只带来"拒绝向上"这一个效果。
 *
 *   原注释里的反例（"Θ[1]=Var2、Θ[2]=Var3… 无限上升"）是 **DFS 递归（无 `seen[]`）**
 *   的形态 => **不适用于本实现**。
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
static uint32_t g_scr[256];
static int g_fail = 0;
/* ★ F-2（2026-11）：**判据行**的计数器（与 `test_cic_fix_sentinel.c` 同一修法）。
 *
 * 修前本文件有 5 条断言、5 条都在跑，但**不打印 `PASS n/n`**
 * ⇒ `tools/run_all_c.py` 的 summary 是空串 ⇒ 输出上无法与"零断言的探针"区分。
 * ⇒ 现在 `ck` 数**实际执行**的断言数，末尾打 `PASS n/n`。 */
static int g_pass = 0;

static lz2_term S(uint32_t n) { lz2_term t = 0; (void)lz2_sort(&g_a, n, &t); return t; }
static lz2_term V(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }

static void ck(int cond, const char *lbl)
{
    printf("  %-56s %s\n", lbl, cond ? "OK" : "**FAIL**");
    if (!cond) g_fail += 1;
    else g_pass += 1;
}

static const char *EN(lz2_err e)
{
    switch (e) {
    case LZ_OK: return "OK";
    case LZ_E_STUCK: return "STUCK";
    case LZ_E_BAD_DEBRUIJN: return "BAD_DEBRUIJN";
    case LZ_E_ARENA_FULL: return "ARENA_FULL";
    default: return "?";
    }
}

int main(void)
{
    lz2_theta *th;
    lz2_err e;
    uint32_t d = 0;
    lz2_lvl lv = 0;

    (void)lz2_arena_init(&g_a, g_buf, sizeof g_buf, TCAP);
    printf("level_of_pi_of_var_layer 的守卫判据\n");

    /* --- 组 A：闭项层（非 Var）不受守卫影响 --- */
    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    (void)lz2_theta_push_ex(&g_a, th, S(0u), 1u, &d);
    e = lz2_level_of_pi_of_var_layer(&g_a, th, 0u, g_scr, 256u, &lv);
    printf("    A-1 Θ=[Sort0], layer=0 => %s lv=%u\n", EN(e), (unsigned)lv);
    ck(e == LZ_OK && lv == 0u, "A-1 闭项层 => OK 且 lv == 0");
    lz2_theta_clear(th);

    /* --- 组 B：**向上**的边（j > cur）必须**能算**（修前被误拒） ---
     *
     * ★ 这是本文件**唯一有咬合力**的组：它必须真的经过 `j` 分支。
     *
     *   `push_ex` 会 lift 1 ⇒ 推入 `Var 0` 会**存成** `Var 1`。
     *   Θ = [Sort 3（层1）, Var 0 ⇒ 存成 Var 1（层0）]
     *   ⇒ var_layer(层0)：
     *       层0 的类型 = `Var 1` ⇒ j = 1 > cur = 0
     *       修前 `j >= cur` ⇒ **STUCK**（误拒）
     *       修后 ⇒ 走 seen[1] ⇒ 层1 的类型 `Sort 3` ⇒ **lv = 3**
     *   ⇒ `[变异 M1]` 把 `j >= cur` 加回去 ⇒ **这条必须红** */
    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    (void)lz2_theta_push_ex(&g_a, th, S(3u), 1u, &d);    /* 层 1（最外）= Sort 3 */
    (void)lz2_theta_push_ex(&g_a, th, V(0u), 2u, &d);    /* 层 0（最内）= Var 0 ⇒ 存成 Var 1 */
    e = lz2_level_of_pi_of_var_layer(&g_a, th, 0u, g_scr, 256u, &lv);
    printf("    B-1 Θ=[Sort3,Var0], layer=0 (j=1 > cur=0) => %s lv=%u\n",
           EN(e), (unsigned)lv);
    ck(e == LZ_OK && lv == 3u, "B-1 **向上**的边 => OK 且 lv == 3（修前 STUCK）");

    /* --- 组 C（**已移除**）：环检测 `seen[j]` 的判据 ---
     *
     * ⚠ **本组原本要测 `level.c:257` 的 `seen[j]`，但造不出合规夹具**
     *
     * ## 为什么造不出
     *
     *   ① `push_ex` **总是** `lift(type, 1)` 再存（`infer.c:178`）
     *      ⇒ 存入的 `Var k` 必然是 `Var (k+1)`（只增不减）
     *   ② 只有 `lz2_theta_push`（**不 lift**）能精确控制，但它被
     *      `DUP-AUDIT.md:557-558` **禁止在 tests 里使用**：
     *      `tests 不得用旧 push ;; tests/kernel2 ;; 0`
     *   ③ ⇒ **用合规 API 造不出 `Θ[i] = Var j` 且 `j < i` 的形状** ⇒ 造不出环
     *
     * ## 所以那条例外的等价做法（已实测失败）
     *
     *   · 想存 `Var 0` 就得传 `lower(Var 0, 1)`；而 `lower` 在 `d=1` 时对
     *     `Var 0` **饱和不变**（实测）⇒ `push_ex` 再 lift ⇒ 仍是 `Var 1` ✗
     *
     * ## 登记
     *
     *   ⇒ `seen[j]` 的**外部判据不可写**（受 DUP-AUDIT 规则约束）
     *   ⇒ 已登记到 `AXIOMS.md §6.2e`（与 §6.2d 同族的"不可从外部触发"）
     *   ⇒ **不是零判据，是"用合规 API 不可达"** —— 与 ② 的区别是原因不同：
     *      ② 是"外部输入摸不到内部函数"；本条是"合规夹具造不出该形状"
     */

    lz2_theta_clear(th);

    /* --- 组 C：**越界**的 Var 仍必须拒（j >= sp） --- */
    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    (void)lz2_theta_push_ex(&g_a, th, S(0u), 1u, &d);
    (void)lz2_theta_push_ex(&g_a, th, S(2u), 2u, &d);
    (void)lz2_theta_push_ex(&g_a, th, V(2u), 3u, &d);    /* 层0 类型 = Var(2+1)=Var3 */
    e = lz2_level_of_pi_of_var_layer(&g_a, th, 0u, g_scr, 256u, &lv);
    printf("    C-1 层0 类型是越界 Var => %s\n", EN(e));
    ck(e == LZ_E_STUCK, "C-1 越界 Var => STUCK");
    lz2_theta_clear(th);

    /* --- 组 D：layer 越界 --- */
    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    (void)lz2_theta_push_ex(&g_a, th, S(0u), 1u, &d);
    e = lz2_level_of_pi_of_var_layer(&g_a, th, 9u, g_scr, 256u, &lv);
    printf("    D-1 layer=9 (depth=1) => %s\n", EN(e));
    ck(e == LZ_E_BAD_DEBRUIJN, "D-1 layer 越界 => BAD_DEBRUIJN");
    lz2_theta_clear(th);

    /* --- 组 E：scratch 不足 --- */
    th = lz2_theta_placement_new(g_thbuf);
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    (void)lz2_theta_push_ex(&g_a, th, S(0u), 1u, &d);
    e = lz2_level_of_pi_of_var_layer(&g_a, th, 0u, g_scr, 1u, &lv);
    printf("    E-1 scratch=1 (需 2*depth=2) => %s\n", EN(e));
    ck(e == LZ_E_ARENA_FULL, "E-1 scratch 不足 => ARENA_FULL");
    lz2_theta_clear(th);

    printf("\n失败 %d 条\n", g_fail);
    /* ★ F-2：**判据行**（与其它测试同一格式 `PASS g_pass/g_pass+g_fail`）。 */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
