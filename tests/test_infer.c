/* test_infer.c -- infer（M5-lite）测试
 *
 * 重点：
 *   1  Pi 的层级（K-2.8，若R2-01 的错法）
 *   2  Θ 必须真的被用（若引用 0 次）
 *   3  lz2_is_prop 判 infer(T) 而非 T（S-04）
 *   4  check 不恒 Yes（F-3）
 *   5  **反向控制 A（Pi 层级）**：把「B 自身的层级」当成 K-2.8 的 w（少一层）
 *      的错误实现判 Π(Prop,Prop) = Sort 0（正确 Sort 1）、Π(Type1,Type5) = Sort 6
 *      （正确 Sort 7）⇒ Π 层级的断言能抓出它
 *   6  **反向控制 B（P0-5）**：`check` 用 whnf + struct_eq 的错误实现对
 *      `check(id : P1)` 给 NO（正确 YES）⇒ P0-5 ⑩ 能抓出它
 *
 *   ↯ 反向变异实测（各在临时副本上做，仓库 `src/` 不动；两次都实测到退出码 1）：
 *     · `src/level.c` 的 `lz2_level_of_pi_of_types` 把 cod 的类型层级减 1
 *       ⇒ `infer(Π(Prop,Prop)) = expect_pi(0,0)`、`Π(Prop,Type0)`、
 *       `Π(Type1,Type5)` 与 `is_prop(Π(Prop,Prop))` 等断言红
 *       （`Π(Type0,Type0)` 那一格因两侧都落在 `max` 的同一支而**不**区分 —— 如实记下）。
 *     · `src/infer.c` 的 `lz2_check_fuel` 把 `lz2_conv(...)` 换成
 *       `whnf + struct_eq` ⇒ `P0-5 ⑩ ★ check(id : P1) 必须 YES` 红。
 */
#include "infer.h"
#include "test_expect.h"
#include <stddef.h>   /* max_align_t（THETA-POOL-01 的对齐根据） */

#include <stdio.h>

/* 从容量派生：节点 16→20 字节后，手写的 1 MiB 不够 cap = 60000。 */
static unsigned char g_buf[LZ2_ARENA_MIN(60000u)];
static lz2_term g_th_types[64];
static uint32_t g_th_names[64];
/* THETA-POOL-01：Θ 的存储由**本测试**提供（infer.c 里已无全局池）。
 * 实体定义在下面：对齐取 `sizeof(max_align_t)`，大小取 `LZ2_THETA_MAX_BYTES`。 */
/* `lz2_theta` 是**不完全类型** ⇒ `sizeof(lz2_theta)` 取不到值，所以：
 *   对齐取最严的 `sizeof(max_align_t)`；大小取**编译期上界** `LZ2_THETA_MAX_BYTES`
 *   （它 ≥ sizeof，由 `infer.c` 的 `_Static_assert` 守着）。 */
static _Alignas(sizeof(max_align_t)) unsigned char g_th_buf[LZ2_THETA_MAX_BYTES];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static int is_sort_n(const lz2_arena *a, lz2_term t, lz2_lvl n) {
    return lz2_is_sort(a, t) && lz2_sort_level(a, t) == n;
}

static lz2_verdict infer_t(lz2_arena *a, lz2_theta *th, lz2_term t, lz2_term *out) {
    lz2_delta d;
    uint32_t db[16];
    lz2_delta_init(&d, db, 16u);
    return lz2_infer(a, NULL, th, &d, lz2_fuel_default(), t, out, NULL);
}

/* ------------------------------------------------------------------ */
/*  反向控制 A（Pi 的层级）：把「B 自身的层级」当成 K-2.8 的 w         */
/* ------------------------------------------------------------------ */
/*  K-2.8 的两个参数都是"某个东西的**类型**的层级"：
 *      dom 侧：A 的类型层级 = sort_of_A + 1
 *      cod 侧：B 的类型层级 = sort_of_B + 1
 *  这个错误实现把 cod 侧写成 `sort_of_B`（B **自身**的层级，少一层）。
 *
 *  正确的期望值由 `lz2t_expect_pi` **独立**给出（`test_expect.c` 按 K-2.8
 *  的规范重写，不调用 `lz2_level_of_pi`）⇒ 两者在同一夹具上给出不同的数，
 *  就是"这个缺陷会被判据抓住"的载荷。
 *
 *  实测它**不是**每格都能区分：`Π(Type0,Type0)` 两侧都落在 `max` 的另一支，
 *  所以本对照只用 Π(Prop,Prop) 与 Π(Type1,Type5) 两格。 */
static lz2_lvl bad_pi_level_cod_not_ty(lz2_lvl sort_of_A, lz2_lvl sort_of_B) {
    lz2_lvl dom = sort_of_A + 1u;   /* A 的类型层级 */
    lz2_lvl cod = sort_of_B;        /* **错误就在这里**：少了 +1，用的是 B 自身 */

    if (cod == 0u) return 0u;       /* 误把 B = Prop 当成"体的类型是 Prop"（Π-1） */
    return (dom > cod) ? dom : cod;
}

/* ------------------------------------------------------------------ */
/*  反向控制 B（P0-5）：`check` 用 whnf + struct_eq 的错误实现          */
/* ------------------------------------------------------------------ */
/*  修前的 `lz2_check_fuel` 只把两侧推到 whnf 再整项 `struct_eq`。
 *  `whnf` 只推到**头部** ⇒ "Π 的体里有 β" 那一类定义等价会被判**不等**
 *  （`check(id : P1)` 给 NO，而 `P1` 与 `id` 的类型是同一个类型）。
 *
 *  这里用公开 API 把那个错误实现原样写出来：infer(t) → whnf 两侧 → struct_eq。
 *  `*out_eq` 是它对"是否相等"的答案（1 = 相等）。 */
static lz2_verdict bad_check_whnf_struct_eq(lz2_arena *a, lz2_theta *th,
                                            lz2_term t, lz2_term T, int *out_eq) {
    lz2_delta d;
    uint32_t db[32];
    lz2_term ty = 0, wa = 0, wb = 0;
    lz2_fuel f;
    lz2_verdict v;

    if (out_eq == NULL) return lz2_v_err(LZ_E_INTERNAL, t);
    *out_eq = 0;

    lz2_delta_init(&d, db, 32u);
    f = lz2_fuel_default();
    v = lz2_infer(a, NULL, th, &d, f, t, &ty, &f);
    if (!lz2_v_is_yes(v)) return v;

    lz2_delta_init(&d, db, 32u);
    f = lz2_fuel_default();
    v = lz2_whnf_conv(a, NULL, &d, f, ty, &wa, &f);
    if (!lz2_v_is_yes(v)) return v;

    lz2_delta_init(&d, db, 32u);
    f = lz2_fuel_default();
    v = lz2_whnf_conv(a, NULL, &d, f, T, &wb, &f);
    if (!lz2_v_is_yes(v)) return v;

    *out_eq = lz2_struct_eq(a, wa, wb);
    return lz2_v_yes();
}

int main(void) {
    lz2_arena ar, *a = &ar;
    lz2_theta *th;
    lz2_err e;

    printf("infer (M5-lite) 测试\n");
    printf("=========================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 60000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    th = lz2_theta_placement_new(g_th_buf);
    ck(th != NULL, "theta_placement_new");
    if (th == NULL) return 1;
    e = lz2_theta_init(th, g_th_types, g_th_names, 64u);
    ck(e == LZ_OK, "theta_init");
    if (e != LZ_OK) return 1;

    /* ---------------- Sort ---------------- */
    printf("[Sort]\n");
    {
        lz2_term s0 = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 0u, &s0);
        v = infer_t(a, th, s0, &ty);
        ck(lz2_v_is_yes(v), "infer(Sort 0) 成功");
        ck(is_sort_n(a, ty, 1u), "infer(Sort 0) = Sort 1");
    }
    {
        lz2_term s5 = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 5u, &s5);
        v = infer_t(a, th, s5, &ty);
        ck(lz2_v_is_yes(v), "infer(Sort 5) 成功");
        ck(is_sort_n(a, ty, 6u), "infer(Sort 5) = Sort 6");
    }

    /* ---------------- Pi 的层级（**K-2.8**）---------------- */
    printf("\n[Pi 的层级 —— K-2.8]\n");
    {
        lz2_term s0 = 0, pi = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 0u, &s0);
        lz2_pi(a, s0, s0, 0u, &pi);          /* Π (x : Prop). Prop */
        v = infer_t(a, th, pi, &ty);
        ck(lz2_v_is_yes(v), "infer(Π(Prop,Prop)) 成功");
        /* **关键断言**：若给 Sort 2，正确是 Sort 0 */
        /* **A 补法**：期望由 K-2.8 的公式算，不手算。
         * A = Sort 0（Prop），B = Sort 0（Prop） */
        ck(is_sort_n(a, ty, lz2t_expect_pi(0u, 0u)),
           "infer(Π(Prop,Prop)) = expect_pi(0,0)");
    }
    {
        lz2_term s1 = 0, pi = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 1u, &s1);
        lz2_pi(a, s1, s1, 0u, &pi);          /* Π (x : Type). Type */
        v = infer_t(a, th, pi, &ty);
        ck(lz2_v_is_yes(v), "infer(Π(Type,Type)) 成功");
        ck(is_sort_n(a, ty, lz2t_expect_pi(1u, 1u)),
           "infer(Π(Type0,Type0)) = expect_pi(1,1)");
    }
    {
        lz2_term s0 = 0, s1 = 0, pi = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 0u, &s0);
        lz2_sort(a, 1u, &s1);
        lz2_pi(a, s0, s1, 0u, &pi);          /* Π (x : Prop). Type */
        v = infer_t(a, th, pi, &ty);
        ck(lz2_v_is_yes(v), "infer(Π(Prop,Type)) 成功");
        ck(is_sort_n(a, ty, lz2t_expect_pi(0u, 1u)),
           "infer(Π(Prop,Type0)) = expect_pi(0,1)");
    }
    {
        lz2_term s2 = 0, s6 = 0, pi = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 2u, &s2);
        lz2_sort(a, 6u, &s6);
        lz2_pi(a, s2, s6, 0u, &pi);          /* Π (x : Type1). Type5 */
        v = infer_t(a, th, pi, &ty);
        ck(lz2_v_is_yes(v), "infer(Π(Type1,Type5)) 成功");
        /* **A 补法**：A = Sort 2，B = Sort 6 ⇒ 用公式算，不心算。
         * （我第一版手写成 5，错了；改用公式后不再可能算错） */
        ck(is_sort_n(a, ty, lz2t_expect_pi(2u, 6u)),
           "infer(Π(Type1,Type5)) = expect_pi(2,6)");
    }

    /* ---------------- Θ 必须真的被用 ---------------- */
    printf("\n[Θ 必须真的被用 —— K-4.5]\n");
    {
        lz2_term s0 = 0, v0 = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 0u, &s0);
        lz2_var(a, lz2t_var_index_for(0u), &v0);

        /* Θ 空 ⇒ 必须报 E-BAD-DEBRUIJN，**不得静默返回任何东西** */
        lz2_theta_clear(th);
        v = infer_t(a, th, v0, &ty);
        ck(lz2_v_has_err(v), "Θ 空时 infer(Var0) 报错");
        ck(v.err == LZ_E_BAD_DEBRUIJN, "错误码是 E-BAD-DEBRUIJN");
        ck(!lz2_v_is_yes(v), "**不得**静默成功");
    }
    {
        lz2_term s3 = 0, v0 = 0, ty = 0;
        lz2_verdict v;
        uint32_t depth = 0u;
        lz2_sort(a, 3u, &s3);
        lz2_var(a, lz2t_var_index_for(0u), &v0);

        lz2_theta_clear(th);
        e = lz2_theta_push_ex(a, th, s3, 100u, &depth);
        ck(e == LZ_OK, "theta_push");
        v = infer_t(a, th, v0, &ty);
        ck(lz2_v_is_yes(v), "Θ 有定义时 infer(Var0) 成功");
        ck(ty == s3, "infer(Var0) = Θ 里的类型 Sort 3");
        ck(depth == 1u, "push 返回深度 1");
        lz2_theta_clear(th);
    }
    {
        /* Θ-2 无别名：push 两层后 pop 回 0，再 push 不应看到旧内容 */
        lz2_term s1 = 0, s2 = 0, v0 = 0, ty = 0;
        uint32_t d1 = 0u;
        lz2_verdict v;
        lz2_sort(a, 1u, &s1);
        lz2_sort(a, 2u, &s2);
        lz2_var(a, lz2t_var_index_for(0u), &v0);

        lz2_theta_clear(th);
        lz2_theta_push_ex(a, th, s1, 1u, &d1);
        lz2_theta_push_ex(a, th, s2, 2u, NULL);
        ck(lz2_theta_depth(th) == 2u, "push 两层后 sp=2");
        lz2_theta_pop_to(th, d1);
        ck(lz2_theta_depth(th) == 1u, "pop 回深度 1");
        v = infer_t(a, th, v0, &ty);
        ck(lz2_v_is_yes(v) && ty == s1, "pop 后看到的是第 1 层的类型（无别名）");
        lz2_theta_clear(th);
    }

    /* ---------------- Lam ---------------- */
    printf("\n[Lam]\n");
    {
        lz2_term s0 = 0, v0 = 0, lam = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 0u, &s0);
        lz2_var(a, lz2t_var_index_for(0u), &v0);
        lz2_lam(a, s0, v0, 0u, &lam);        /* λ (x : Prop). x */
        lz2_theta_clear(th);
        v = infer_t(a, th, lam, &ty);
        ck(lz2_v_is_yes(v), "infer(λx:Prop.x) 成功");
        ck(lz2_is_pi(a, ty), "infer(λ) = Pi");
        ck(lz2_binding_dom(a, ty) == s0, "Pi 的域是 Prop");
        ck(lz2_binding_bod(a, ty) == s0, "Pi 的余域是 Prop（x 的类型）");
        lz2_theta_clear(th);
    }

    /* ---------------- is_prop（**S-04**）---------------- */
    printf("\n[is_prop —— K-4.8 / S-04]\n");
    {
        lz2_term s0 = 0, s5 = 0;
        int ip = 0;
        lz2_verdict v;
        lz2_delta d;
        uint32_t db[16];
        lz2_sort(a, 0u, &s0);
        lz2_sort(a, 5u, &s5);
        lz2_delta_init(&d, db, 16u);
        lz2_theta_clear(th);

        /* T = Prop（Sort 0）⇒ infer(T) = Sort 1 ⇒ **不是** Prop 的居民 */
        v = lz2_is_prop(a, NULL, th, &d, lz2_fuel_default(), s0, &ip);
        ck(lz2_v_is_yes(v), "is_prop(Prop) 成功");
        ck(ip == 0, "is_prop(Prop) = 0（Prop 本身不是命题）");

        /* T = Sort 5 ⇒ infer = Sort 6 ⇒ 不是命题 */
        ip = 1;
        v = lz2_is_prop(a, NULL, th, &d, lz2_fuel_default(), s5, &ip);
        ck(lz2_v_is_yes(v), "is_prop(Sort 5) 成功");
        ck(ip == 0, "is_prop(Sort 5) = 0");

        /* **构造一个真正的命题**。
         *
         * 注意：Π(Sort a, Sort b) **永远不是命题** ——
         *   余域是 Sort l 时它的类型是 Sort (l+1)，永远不是 Prop。
         *   （我第一版期望 is_prop(Π(Prop,Prop))=1，是错的：
         *     infer(Π(Prop,Prop)) = Sort 1 ⇒ 不是 Prop 的居民。）
         *
         * 真命题需要余域是**具体命题**。用 Θ 里放一个 P : Prop，构造
         *   Π (x : Prop). P
         * 余域 P 的类型是 Prop ⇒ infer(这个 Π) = Prop ⇒ is_prop = 1 */
        {
            lz2_term vP = 0, pi = 0;
            lz2_theta_clear(th);
            lz2_var(a, lz2t_var_index_for(0u), &vP);     /* P */
            lz2_theta_push_ex(a, th, s0, 999u, NULL);          /* P : Prop */
            lz2_pi(a, s0, vP, 0u, &pi);                   /* Π (x : Prop). P */
            ip = 0;
            v = lz2_is_prop(a, NULL, th, &d, lz2_fuel_default(), pi, &ip);
            ck(lz2_v_is_yes(v), "is_prop(Π(Prop,P)) 成功");
            ck(ip == 1, "is_prop(Π(Prop,P)) = 1（**这才是真命题**）");
            lz2_theta_clear(th);
        }

        /* 对照：Π(Prop,Prop) **不是**命题（余域是宇宙） */
        {
            lz2_term pi = 0;
            ip = 1;
            lz2_pi(a, s0, s0, 0u, &pi);
            v = lz2_is_prop(a, NULL, th, &d, lz2_fuel_default(), pi, &ip);
            ck(lz2_v_is_yes(v), "is_prop(Π(Prop,Prop)) 成功");
            ck(ip == 0, "is_prop(Π(Prop,Prop)) = 0（余域是宇宙，不是命题）");
        }
    }

    /* ---------------- check 不恒 Yes（**F-3**）---------------- */
    printf("\n[check 不恒 Yes —— F-3]\n");
    {
        lz2_term s0 = 0, s5 = 0, v0 = 0;
        lz2_delta d;
        uint32_t db[16];
        lz2_verdict v;
        lz2_sort(a, 0u, &s0);
        lz2_sort(a, 5u, &s5);
        lz2_var(a, lz2t_var_index_for(0u), &v0);
        lz2_delta_init(&d, db, 16u);
        lz2_theta_clear(th);

        /* Var0 : Sort 5 —— Θ 空 ⇒ infer 失败 ⇒ check 必须失败 */
        v = lz2_check(a, NULL, th, &d, lz2_fuel_default(), v0, s5);
        ck(!lz2_v_is_yes(v), "check(Var0 : Sort5) 在 Θ 空时**不得**返回 YES");
        ck(lz2_v_has_err(v) || lz2_v_is_no(v), "是错误或 NO");

        /* Θ 里给 Var0 : Sort 5 ⇒ check 通过 */
        lz2_theta_push_ex(a, th, s5, 0u, NULL);
        v = lz2_check(a, NULL, th, &d, lz2_fuel_default(), v0, s5);
        ck(lz2_v_is_yes(v), "Θ 给出正确类型后 check 通过");
        lz2_theta_clear(th);

        /* Θ 里给错类型 ⇒ check 必须 NO */
        lz2_theta_push_ex(a, th, s0, 0u, NULL);
        v = lz2_check(a, NULL, th, &d, lz2_fuel_default(), v0, s5);
        ck(!lz2_v_is_yes(v), "Θ 给错类型时 check 不得 YES");
        lz2_theta_clear(th);
    }

    /* ---------------- Θ 的 de Bruijn lift（**P0-8**）----------------
     *
     * ============================================================================
     * 这一组测什么
     * ============================================================================
     *
     * `Θ▷(x : A)` 把「一个类型项 A」放进「新的一层绑定之下」。
     * de Bruijn 下这**必然**要求把 A 里的自由 Var 全部 +1：
     *
     *   push 之前：栈深 sp        ⇒ Var 0 … Var (sp-1) 分别指第 1 … sp 层绑定
     *   push 之后：栈深 sp+1      ⇒ **同一个绑定**的索引变成了 1 … sp
     *   ⇒ 类型项里原样写着的 `Var k` 若不 +1，就落到**下面那一层**去了
     *
     * 实测形态（EXTERNAL-REVIEW-FOLLOWUP.md §1）：
     *
     *   推入顺序（自底向上）：  T : Sort 0    (sp=1)
     *                           x : Var 0    (sp=2)   ← 推入时刻 Var0 指 T
     *                           y : Var 1    (sp=3)   ← 推入时刻 Var1 指 T
     *   从栈顶（sp=3）看：      Var2 = T，Var1 = x，Var0 = y
     *   ⇒ y 的类型里写的 `Var 1` 现在指 **x**，不是 T。**静默错位。**
     *
     * ============================================================================
     * 本组**只准用自然写法**
     * ============================================================================
     *
     * 推入时写的是**推入那一刻**的索引（x 的类型 = `Var 0`，y 的类型 = `Var 1`），
     * 不是"栈顶视角的 Var 2"。后者是 P0-8 修复前为了绕开缺陷而手写的写法，
     * 现在**写它就是错的**（会被 lift 成 Var 3）。
     *
     *   ⇒ 修复前本组红（返回的项指错一层）；修复后绿（R-8）。
     *
     * ============================================================================
     * 判据用 `lz2_struct_eq`，不用 `==`
     * ============================================================================
     *
     * Θ 存的是 lift 之后**重新分配**的项 ⇒ 句柄必然不同，
     * "同一个索引"要按**结构**判（P-47.1：别让"同一知识"有两份判据）。
     *
     * 但反例断言用 `==` 是**故意的**：
     *   未 lift 时 `infer(x)` 返回的就是推入时**同一个句柄**
     *   ⇒ 那时 `==` 恰好是"未 lift"的最强证据，不可能因重建而伪通过。 */
    printf("\n[Θ 的 de Bruijn lift —— P0-8]\n");
    {
        lz2_term s0 = 0;
        lz2_term vT = 0;            /* 推入 x 时的 T：sp=1 视角 = Var 0 */
        lz2_term vT2_in = 0;        /* 推入 y 时的 T：sp=2 视角 = Var 1 */
        lz2_term vT_now = 0;        /* sp=3 视角的 T       = Var 2 */
        lz2_term want_x = 0;        /* 期望 infer(x)       = Var 2（= T） */
        lz2_term want_y = 0;        /* 期望 infer(y)       = Var 2（= T） */
        lz2_term vx = 0, vy = 0;
        lz2_term tx = 0, ty = 0;
        uint32_t depth = 0u;
        lz2_verdict v;

        lz2_sort(a, 0u, &s0);
        lz2_var(a, lz2t_var_index_for(0u), &vT);     /* Var 0 */
        lz2_var(a, 1u, &vT2_in);                     /* Var 1 */
        lz2_var(a, 2u, &vT_now);                     /* Var 2 */
        lz2_var(a, 1u, &want_x);                     /* 期望 infer(x) = Var 2 */
        lz2_var(a, 2u, &want_y);                     /* 期望 infer(y) = Var 2 */
        lz2_var(a, 1u, &vx);                         /* sp=3 时的 x */
        lz2_var(a, 0u, &vy);                         /* sp=3 时的 y */

        ck(vT != vT2_in && vT2_in != want_y && vx != vy,
           "P0-8 ⓪ 门禁：几个 var 句柄互不相同");
        ck(want_x != vT, "P0-8 ⓪ 门禁：期望值（Var1）≠ 推入值（Var0）");
        ck(want_y != vT2_in, "P0-8 ⓪ 门禁：期望值（Var2）≠ 推入值（Var1）");

        lz2_theta_clear(th);
        ck(lz2_theta_push_ex(a, th, s0, 42u, &depth) == LZ_OK,
           "P0-8 ① push T : Prop");
        /*  两次 push 的**存时深度**不同 ⇒ 自然写法也不同：
         *     push x 时 sp=1 ⇒ 要让 x : T 只写 `Var 0`
         *     push y 时 sp=2 ⇒ 要让 y : T 只写 `Var 1`
         *   `push_ex` 各自 rebase。**不能用同一个句柄** —— 一条句柄
         *   不可能同时是 `Var 0` 和 `Var 1`（P0-8 的原始用例混用了，
         *   rebase 上线后它就静默错了；这是**测试**的错，不是内核的）。 */
        ck(lz2_theta_push_ex(a, th, vT, 43u, NULL) == LZ_OK,
           "P0-8 ② push x : T（自然写法 Var 0）");
        ck(lz2_theta_push_ex(a, th, vT2_in, 44u, NULL) == LZ_OK,
           "P0-8 ③ push y : T（自然写法 Var 1）");
        ck(lz2_theta_depth(th) == 3u, "P0-8 ④ push 三层后 sp = 3");

        /* ---- ① 两个变量的类型都必须指到 T ---- */
        ck(lz2_v_is_yes(infer_t(a, th, vx, &tx)), "P0-8 ⑤ infer(x) 成功");
        ck(lz2_v_is_yes(infer_t(a, th, vy, &ty)), "P0-8 ⑥ infer(y) 成功");
        ck(lz2_struct_eq(a, tx, want_y),
           "P0-8 ⑦ infer(x) = Var 2（= T，从 sp=3 的栈顶看）");
        ck(lz2_struct_eq(a, ty, want_y),
           "P0-8 ⑧ infer(y) = Var 2（= T，同一个项）");
        ck(tx != vT,
           "P0-8 ⑨ 反例断言：infer(x) **不得**原样返回推入时的句柄（未 lift）");
        ck(ty != vT2_in,
           "P0-8 ⑩ 反例断言：infer(y) **不得**原样返回推入时的句柄（未 lift）");
        ck(!lz2_struct_eq(a, ty, vx),
           "P0-8 ⑪ 反例断言：infer(y) **不得**等于 x（静默指错对象）");

        /* ---- ② check：YES/NO 归 **P0-5** ----
         * 修前：whnf + struct_eq ⇒ `check(x : T)` 给 **NO**（假否定）。
         * 修后：改走 conv ⇒ YES。⇒ 这条现在**是真断言**（可红可绿）。 */
        {
            uint32_t dbb[16];
            lz2_delta dc;
            lz2_delta_init(&dc, dbb, 16u);
            v = lz2_check(a, NULL, th, &dc, lz2_fuel_default(), vx, vT_now);
            printf("    [P0-5] check(x : T) 实测 kind=%u err=%s\n",
                   (unsigned)v.kind, lz2_v_has_err(v)?lz2_err_name(v.err):"-");
            ck(lz2_v_is_yes(v),
               "P0-8 ⑫ / P0-5 ① check(x : T) 必须 YES"
               "（修前 whnf+struct_eq 给 NO ⇒ 假否定）");
        }

        /* ---- ③ 嵌套：λ 扩展 Θ 后，推入的类型项仍指得住 ----
         * Θ = [T : Prop]；项 = λ (z : T). z
         *   · 域 T：**外视角** `Var 1`（Θ 里 T 是 `Var 0`，跨过 λ 的参数一层）
         *   · 体 z：**内视角** `Var 0`（λ 的 binder 不是体的上下文 ⇒ LZ 级）
         *
         * ====================================================================
         * 下表是**实测**（tools/p0r01_p11_probe.py，逐条可复跑），不是推理。
         * 视角问题凭直觉判断已在同一个缺陷上错了两次（PITFALLS P-24）：
         *
         *   | 项                      | 修前         | 修后                 |
         *   |-------------------------|--------------|----------------------|
         *   | λx:Prop.x（体 Var 0）   | YES          | YES                  |
         *   | λx:Prop.x（体 Var 1）   | BAD_DEBRUIJN | BAD_DEBRUIJN（正确） |
         *   | Π(x:T).T，Θ=[T]         | BAD_DEBRUIJN | YES                  |
         *   | λ(z:T).z，Θ=[T]         | BAD_DEBRUIJN | YES                  |
         *   | λ(z:T). z=V1，Θ=[T]     | BAD_DEBRUIJN | BAD_DEBRUIJN（正确） |
         *
         * 判据：修前根因是 `lz2_theta_lookup` **取时不 rebase**
         * （存的是推入时刻 `j+1` 视角的项，读时深度是 `sp`，少了 `sp-(j+1)` 层）。
         * 见 infer.h 的 `lz2_theta_lookup_ex`。
         * ==================================================================== */
        {
            lz2_term lam = 0, lty = 0;
            /* ---- 自包含设置（不依赖前面各段的残留状态）----
             * 这一段必须在**自己**的 Θ 上跑，并且**自己的句柄**：
             * 前面 P0-8 段推过三层 Θ 又在里面 lift 过，用旧句柄会指向
             * 一个"在别的深度下"的项（实测这正是一次误读的来源）。 */
            lz2_term s0p = 0, vT_out = 0, vT_in = 0, vZ = 0;
            lz2_theta_clear(th);
            ck(lz2_sort(a, 0u, &s0p) == LZ_OK, "P0-11 ⑫a 构造 Prop");
            ck(lz2_theta_push_ex(a, th, s0p, 42u, &depth) == LZ_OK,
               "P0-11 ⑫b Θ = [T : Prop]");
            ck(lz2_var(a, 1u, &vT_out) == LZ_OK,
               "P0-11 ⑫c T 的**外视角**句柄（Var 1，= 从 λ 体内看）");
            ck(lz2_var(a, 0u, &vT_in) == LZ_OK,
               "P0-11 ⑫d T 的**推入时刻**句柄（Var 0，= inf_lam 推 dom 时用）");
            ck(lz2_var(a, 0u, &vZ) == LZ_OK, "P0-11 ⑫e z 的内视角句柄（Var 0）");
            /* 门禁（P0-11 的教训：先钉住前提，再判结论）。
             *  两个 T 句柄的区别**只有索引**：Var 1 与 Var 0 指同一层绑定，
             *   但 inf_lam 把 `dom` 原样交给 `theta_push_ex`，而后者会再 lift 1
             *   ⇒ `dom` 必须按**推入时刻**写（`Var 0`）。
             *   写成 `Var 1` ⇒ 变成 Var 2 ⇒ 越界（见 build/_diag5 的表）。 */
            printf("    [P0-11 门禁] nterms=%u vT_out=%u vT_in=%u vZ=%u sp=%u\n",
                   (unsigned)a->nterms, (unsigned)vT_out, (unsigned)vT_in,
                   (unsigned)vZ, (unsigned)lz2_theta_depth(th));
            ck(lz2_get(a, vT_out) != NULL && lz2_get(a, vZ) != NULL,
               "P0-11 ⑫f 门禁：两个句柄都在 arena 内（否则下面的红是假的）");

            ck(lz2_lam(a, vT_in, vZ, 7u, &lam) == LZ_OK,
               "P0-11 ⑬ 构造 λ(z : T). z（域按推入时刻写 Var 0）");
            v = infer_t(a, th, lam, &lty);
            printf("    [P0-11] infer(lam z:T. z) 实测 kind=%u err=%s\n",
                   (unsigned)v.kind, lz2_v_has_err(v)?lz2_err_name(v.err):"-");
            ck(lz2_v_is_yes(v),
               "P0-11 ⑮ λ 扩 Θ 后：infer(λ(z:T).z) 必须成功"
               "（修前 BAD_DEBRUIJN，根因 = lookup 不 rebase）");
            ck(lz2_is_pi(a, lty), "P0-11 ⑯ infer(λ) = Π（域 T，余域 T）");
            /* Π 的域就是 `dom` 原样（旧视角）⇒ 按结构 = `vT_in`（Var 0） */
            ck(lz2_struct_eq(a, lz2_binding_dom(a, lty), vT_in),
               "P0-11 ⑰ Π 的域 = T（= inf_lam 收到的 dom，原样，Var 0）");
            /* infer(z) 在 sp=2 下推出 T 的编号是 Var 1 ⇒ 就是 vT_out。 */
            ck(lz2_struct_eq(a, lz2_binding_bod(a, lty), vT_out),
               "P0-11 ⑱ Π 的余域 = T（infer(z) 在 sp=2 下看到的 T，Var 1）");
            (void)s0;
        }

        lz2_theta_clear(th);
    }

    /* ---------------- Pi（依赖域）----------------
     *
     * **这一组是 P0-11 回退② 的钉子**：
     * `inf_pi` 曾经在 `infer(B)` 前后多做了 `lift(cod,1)` / `lower(cod_ty,1)`。
     * 那是给 `inf_lam` 的缺陷做补偿的"手工换视角"。
     * `lz2_theta_lookup_ex` 上线后它变成**双重换视角**。
     *
     * 实测（Θ = [T : Prop]，全部逐条可复跑，见 tools/p0r01_p11_probe.py）：
     *
     *   | 项                        | 旧（有 lift+lower） | 中间（都删） | **本版（只 lower）** |
     *   |---------------------------|---------------------|--------------|---------------------|
     *   | **Π(x:T). T**（cod=V1）   | STUCK               | STUCK        | **YES，Sort 0**     |
     *   | Π(x:T). Prop              | YES Sort 1          | YES Sort 1   | YES Sort 1          |
     *   | Π(x:Prop). T（cod=V1）    | YES Sort 0          | YES Sort 0   | YES Sort 0          |
     *
     *  **`dom` 与 `cod` 的写法不同，这是 LZ 级的必然结果：**
     *     `dom`（域）在 λ/Π **之外**被解释 ⇒ 写推入时刻的索引（sp=1 时 `Var 0`）。
     *     `cod`（余域）在 **x 的 binder 之内**被解释 ⇒ 写外一层的索引（`Var 1`）。
     *   两者不是"同一个视角的选择"，而是**各自所在的位置**决定的。
     *   ⇒ 写反了（cod 用 `Var 0`）就是 `Π(x:T).x`，那是**另一个项**，STUCK 正常。 */
    printf("\n[Pi 的依赖域 —— P0-11 回退② 的钉子]\n");
    {
        lz2_term s0 = 0;
        lz2_term tvar_in = 0;   /* T 的**推入时刻**写法（sp=1，Var 0）—— 给 `dom` 用 */
        lz2_term tvar_out = 0;  /* T 的**外一层**写法（Var 1）—— 给 `cod` 用 */
        lz2_term pi = 0, ty = 0;
        lz2_verdict v;
        uint32_t depth = 0u;

        lz2_theta_clear(th);
        ck(lz2_sort(a, 0u, &s0) == LZ_OK, "Π 段 ⓪a 构造 Prop");
        ck(lz2_theta_push_ex(a, th, s0, 42u, &depth) == LZ_OK,
           "Π 段 ⓪b Θ = [T : Prop]");
        ck(lz2_var(a, 0u, &tvar_in) == LZ_OK,
           "Π 段 ⓪c T 的推入时刻写法（Var 0，给 dom）");
        ck(lz2_var(a, 1u, &tvar_out) == LZ_OK,
           "Π 段 ⓪d T 的外一层写法（Var 1，给 cod）");

        /* Π(x : T). T —— 依赖余域。**dom=V0（它在 Π 之外）、cod=V1（它在 x 之下）** */
        ck(lz2_pi(a, tvar_in, tvar_out, 9u, &pi) == LZ_OK,
           "Π 段 ① 构造 Π(x:T). T（dom=Var0，cod=Var1）");
        v = infer_t(a, th, pi, &ty);
        printf("    [P0-11] infer(Π(x:T).T) 实测 kind=%u err=%s\n",
               (unsigned)v.kind, lz2_v_has_err(v)?lz2_err_name(v.err):"-");
        ck(lz2_v_is_yes(v),
           "Π 段 ② infer(Π(x:T).T) 必须成功"
           "（回退② 删掉 lower(cod_ty) 会让它 STUCK ⇒ 这条红）");
        ck(lz2_is_sort(a, ty) && lz2_sort_level(a, ty) == 0u,
           "Π 段 ③ 类型是 Sort 0（T : Prop ⇒ Π 的层级是 0）");

        /* Π(x : T). Prop —— 对照组：非依赖余域 */
        {
            lz2_term pi2 = 0, ty2 = 0;
            ck(lz2_pi(a, tvar_in, s0, 9u, &pi2) == LZ_OK,
               "Π 段 ④ 构造 Π(x:T). Prop");
            v = infer_t(a, th, pi2, &ty2);
            ck(lz2_v_is_yes(v) && lz2_is_sort(a, ty2) &&
                  lz2_sort_level(a, ty2) == 1u,
               "Π 段 ⑤ infer(Π(x:T).Prop) = Sort 1（对照组）");
        }

        lz2_theta_clear(th);
    }

    /* ---------------- check（P0-5）----------------
     *
     * **P0-5 的判据**：`check(t : T)` 必须用**判定性相等**判 `infer(t)` 与 `T`，
     * 不是"都 whnf 一下再结构比较"。
     *
     * ### 唯一能区分两种实现的证据对
     *
     * ```
     *   id : Π(x:Prop). Prop                       ← infer(λx:Prop.x) 的推定类型
     *   P1 = Π(x : Prop). ((λ y : Prop. y) Prop)   ← 体内有 β-redex
     *   P2 = Π(x : Prop). Prop                     ← 与 idty 字面相同
     *
     *   check(id : P1)  期望 YES   修前 **NO**   ⇒ 红
     *   check(id : P2)  期望 YES   修前 YES      ⇒ 绿（对照）
     * ```
     *
     * **为什么这一对是唯一的**（`tools/p0r05_probe5.py` 的系统搜索，6 种形态）：
     *
     * ```
     *   (lam y:Prop.y) Prop        vs Prop     conv=1  whnf_eq=1   ← 不区分
     *   (lam y:Prop.Prop) Prop     vs Prop     conv=1  whnf_eq=1   ← 不区分
     *   (lam y.lam z.z) Prop Prop  vs Prop     conv=1  whnf_eq=1   ← 不区分
     *   lam y. f y                 vs f        conv=0  whnf_eq=0
     *   Prop                       vs Sort 5   conv=0  whnf_eq=0
     *   **Π(x).((lam y.y) Prop)    vs Π(x).Prop conv=YES whnf_eq=0** ← **唯一区分**
     * ```
     *
     * ⇒ 原因：`whnf` 只到**头部**，`struct_eq` 逐字段 ⇒ 只有"Π 的**体**里有 β"
     *   这一类会漏掉。**P0-5 就是这一个缺陷，不多不少。**
     *
     *  曾经用过的例子 `T3 = (λ (y : Π(x:Prop).Prop). y) T1` **测不到 P0-5**：
     *   它的 β 在**头部**，`whnf(T3)` 一次就回 T1 ⇒ 修前也是 YES。
     *   （`tools/p0r05_probe4.py` 实测。留着这条记录防止再被拿回来。） */

    printf("\n[check —— P0-5：定义等价必须判相等]\n");
    {
        lz2_term s0 = 0, v0 = 0;
        lz2_term id = 0, idty = 0;
        lz2_term P1 = 0, P2 = 0;
        lz2_term lam_y = 0, beta = 0;
        lz2_verdict v;
        uint32_t dbb2[32];
        lz2_delta dc;

        lz2_theta_clear(th);
        ck(lz2_sort(a, 0u, &s0) == LZ_OK, "P0-5 ⓪a 构造 Prop");
        ck(lz2_var(a, 0u, &v0) == LZ_OK, "P0-5 ⓪b 构造 Var 0");

        /* id = λ (x : Prop). x */
        ck(lz2_lam(a, s0, v0, 0u, &id) == LZ_OK, "P0-5 ① 构造 λ(x:Prop).x");
        v = infer_t(a, th, id, &idty);
        ck(lz2_v_is_yes(v), "P0-5 ② infer(λx:Prop.x) 成功");
        ck(lz2_is_pi(a, idty), "P0-5 ③ 它的类型是 Π");

        /* P2 = Π (x : Prop). Prop —— 与推定类型字面相同 */
        ck(lz2_pi(a, s0, s0, 10u, &P2) == LZ_OK, "P0-5 ④ 构造 P2 = Π(x:Prop).Prop");

        /* 对照：`check(id : P2)` 修前修后都应 YES */
        lz2_delta_init(&dc, dbb2, 32u);
        v = lz2_check(a, NULL, th, &dc, lz2_fuel_default(), id, P2);
        ck(lz2_v_is_yes(v), "P0-5 ⑤ check(id : P2) = YES（字面相等）");

        /* P1 = Π (x : Prop). ((λ (y : Prop). y) Prop) —— **体内有 β** */
        ck(lz2_lam(a, s0, v0, 8u, &lam_y) == LZ_OK, "P0-5 ⑥ 构造 λ(y:Prop).y");
        ck(lz2_app(a, lam_y, s0, &beta) == LZ_OK,
           "P0-5 ⑦ 构造 ((λ y : Prop. y) Prop)");
        ck(lz2_pi(a, s0, beta, 9u, &P1) == LZ_OK,
           "P0-5 ⑧ 构造 P1 = Π(x:Prop).((λy.y) Prop)");

        /* ---- 门禁：先钉住"这一对确实只能靠 conv 区分"，再判结论 ---- */
        {
            lz2_fuel f = lz2_fuel_default();
            lz2_term w1 = 0, w2 = 0;
            lz2_delta dw;
            uint32_t bw[32];
            lz2_delta_init(&dw, bw, 32u);
            v = lz2_whnf_conv(a, NULL,  &dw, f, P1, &w1, &f);
            ck(lz2_v_is_yes(v), "P0-5 ⑨a 门禁：whnf(P1) 成功");
            f = lz2_fuel_default();
            lz2_delta_init(&dw, bw, 32u);
            v = lz2_whnf_conv(a, NULL,  &dw, f, P2, &w2, &f);
            ck(lz2_v_is_yes(v), "P0-5 ⑨b 门禁：whnf(P2) 成功");
            printf("    [P0-5 门禁] struct_eq(whnf(P1), whnf(P2)) = %d"
                   "（**必须 0**，否则这一对测不到 P0-5）\n",
                   lz2_struct_eq(a, w1, w2));
            ck(!lz2_struct_eq(a, w1, w2),
               "P0-5 ⑨c 门禁：whnf(P1) 与 whnf(P2) **结构不等**"
               "（这正是 whnf+struct_eq 给出的错答案）");
            /* 但**体**的 whnf 相等：说明差别只在"体没被推到 whnf" */
            {
                lz2_term b1 = lz2_binding_bod(a, w1);
                lz2_term b2 = lz2_binding_bod(a, w2);
                lz2_term wb1 = 0, wb2 = 0;
                f = lz2_fuel_default();
                lz2_delta_init(&dw, bw, 32u);
                (void)lz2_whnf_conv(a, NULL,  &dw, f, b1, &wb1, &f);
                f = lz2_fuel_default();
                lz2_delta_init(&dw, bw, 32u);
                (void)lz2_whnf_conv(a, NULL,  &dw, f, b2, &wb2, &f);
                ck(lz2_struct_eq(a, wb1, wb2),
                   "P0-5 ⑨d 门禁：两边的**体**各自 whnf 后相等"
                   "（⇒ 差别只在「体没被推到 whnf」，不是真的不等）");
            }
        }

        /* **本条是 P0-5 的钉子**：修前 NO，修后 YES */
        lz2_delta_init(&dc, dbb2, 32u);
        v = lz2_check(a, NULL, th, &dc, lz2_fuel_default(), id, P1);
        printf("    [P0-5] check(id : P1) 实测 kind=%u err=%s"
               "（修前应为 0 = NO）\n",
               (unsigned)v.kind, lz2_v_has_err(v)?lz2_err_name(v.err):"-");
        ck(lz2_v_is_yes(v),
           "P0-5 ⑩ ★ check(id : P1) 必须 YES"
           "（P1 定义等价于 P2；修前 whnf+struct_eq 给 NO ⇒ 假否定）");

        /* 反例方向：**必须**拒绝的仍要拒绝（改 conv 不得放宽） */
        {
            lz2_term s5 = 0;
            lz2_sort(a, 5u, &s5);
            lz2_delta_init(&dc, dbb2, 32u);
            v = lz2_check(a, NULL, th, &dc, lz2_fuel_default(), id, s5);
            ck(!lz2_v_is_yes(v),
               "P0-5 ⑪ ★ check(id : Sort 5) 必须**不是** YES"
               "（id 的类型是 Π，不是宇宙）");
        }
        /* 反例方向 ②：`Prop` 本身不是 id 的类型 */
        {
            lz2_delta_init(&dc, dbb2, 32u);
            v = lz2_check(a, NULL, th, &dc, lz2_fuel_default(), id, s0);
            ck(!lz2_v_is_yes(v), "P0-5 ⑫ ★ check(id : Prop) 必须**不是** YES");
        }
        /* 反例方向 ③：`check(Prop : idty)` —— 项的形态完全不对 */
        {
            lz2_delta_init(&dc, dbb2, 32u);
            v = lz2_check(a, NULL, th, &dc, lz2_fuel_default(), s0, idty);
            ck(!lz2_v_is_yes(v),
               "P0-5 ⑬ ★ check(Prop : Π(x:Prop).Prop) 必须**不是** YES"
               "（Prop 的类型是 Sort 1，不是 Π）");
        }

        lz2_theta_clear(th);
    }

    /* ---------------- App ---------------- */
    printf("\n[App]\n");
    {
        lz2_term s0 = 0, s1 = 0, v0 = 0, lam = 0, app = 0, ty = 0;
        lz2_verdict v;
        lz2_sort(a, 0u, &s0);
        lz2_sort(a, 1u, &s1);
        lz2_var(a, lz2t_var_index_for(0u), &v0);
        /* λ (x : Sort1). x   —— 恒等函数 */
        lz2_lam(a, s1, v0, 0u, &lam);
        /* (λx.x) Sort 0 */
        lz2_app(a, lam, s0, &app);
        lz2_theta_clear(th);
        v = infer_t(a, th, app, &ty);
        ck(lz2_v_is_yes(v), "infer((λx:Type0.x) Prop) 成功");
        ck(ty == s1, "结果类型是 Sort 1（即 x 的类型）");
        lz2_theta_clear(th);
    }

    /* ---------------- LVL-OVF：level 溢出（回归判据）----------------
     *
     * 实测 ：
     *     lz2_infer(Sort 4294967295)         = YES，推出的类型层级 = **0**
     *     lz2_check(Sort 4294967295 : Prop)  = **YES**
     * 根因：`inf_sort` 里的 `l + 1u` 在 `l == UINT32_MAX` 时**回绕成 0**
     * ⇒ `Sort MAX : Sort 0` ⇒ **最大的宇宙被判成 Prop**。
     *
     * 修法：`l == 0xFFFFFFFFu` ⇒ `INC + CUT_LEVEL`（"层级约束无法判定"），
     *       既不是 YES，也不是错误码（输入是合法的 `Sort l`）。
     */
    printf("\n[LVL-OVF: level 溢出]\n");
    {
        lz2_term smax = 0, ty = 0, prop = 0;
        lz2_verdict v;

        lz2_sort(a, 0xFFFFFFFFu, &smax);
        lz2_theta_clear(th);

        ty = 0;
        v = infer_t(a, th, smax, &ty);
        ck(!lz2_v_is_yes(v),
           "infer(Sort 4294967295) **不得**是 YES（改前是 YES 且类型层级 0）");
        ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_LEVEL,
           "infer(Sort 4294967295) ⇒ INC + CUT_LEVEL（不是 ARENA_FULL）");

        /* check(Sort MAX : Prop) 也必须被拒 */
        lz2_sort(a, 0u, &prop);
        lz2_theta_clear(th);
        {
            lz2_delta dl2;
            uint32_t db2[64];
            lz2_delta_init(&dl2, db2, 64u);
            v = lz2_check(a, NULL, th, &dl2, lz2_fuel_default(), smax, prop);
        }
        ck(!lz2_v_is_yes(v),
           "check(Sort 4294967295 : Prop) **不得**是 YES（改前是 YES）");
        lz2_theta_clear(th);

        /* 对照：Sort MAX-1 仍应正常（守卫不能误伤边界内侧） */
        {
            lz2_term snear = 0;
            ty = 0;
            lz2_sort(a, 0xFFFFFFFEu, &snear);
            lz2_theta_clear(th);
            v = infer_t(a, th, snear, &ty);
            ck(lz2_v_is_yes(v),
               "infer(Sort 4294967294) 仍然 YES（守卫只挡回绕那一格）");
            lz2_theta_clear(th);
        }
    }

    /* ---- 反向控制 A：Pi 层级（K-2.8）的错误实现 ---- */
    printf("\n[反向控制 A —— Pi 的层级：少一层的实现会给错层级]\n");
    {
        lz2_lvl bad00 = bad_pi_level_cod_not_ty(0u, 0u);
        lz2_lvl expect00 = lz2t_expect_pi(0u, 0u);
        lz2_lvl bad26 = bad_pi_level_cod_not_ty(2u, 6u);
        lz2_lvl expect26 = lz2t_expect_pi(2u, 6u);

        ck(bad00 == 0u && expect00 == 1u,
           "**反向控制 A：少一层的错误实现判 Π(Prop,Prop) = Sort 0**"
           "（正确 = expect_pi(0,0) = Sort 1 ⇒ 两个答案不同）");
        ck(bad26 == 6u && expect26 == 7u,
           "**反向控制 A：同一错法判 Π(Type1,Type5) = Sort 6**"
           "（正确 = expect_pi(2,6) = Sort 7 —— 手算期望最常错的正是这一格）");
        ck(bad00 != expect00 && bad26 != expect26,
           "**反向控制 A：错误答案 ≠ 正确答案 ⇒ 本文件的 Π 层级断言能抓出这个实现**");
    }

    /* ---- 反向控制 B：check 的定义等价（P0-5）的错误实现 ---- */
    printf("\n[反向控制 B —— P0-5：whnf + struct_eq 的 check 给假否定]\n");
    {
        lz2_term s0c = 0, v0c = 0, idc = 0, lamc = 0, betac = 0;
        lz2_term P1c = 0, P2c = 0, idtyc = 0;
        lz2_delta dc;
        uint32_t dbc[32];
        lz2_verdict v;
        int eq1 = 7, eq2 = 7;

        lz2_theta_clear(th);
        ck(lz2_sort(a, 0u, &s0c) == LZ_OK && lz2_var(a, 0u, &v0c) == LZ_OK,
           "反向控制 B ⓪a 夹具：Prop 与 Var 0");
        ck(lz2_lam(a, s0c, v0c, 0u, &idc) == LZ_OK,
           "反向控制 B ⓪b 夹具：id = λ(x:Prop).x");
        ck(lz2_v_is_yes(infer_t(a, th, idc, &idtyc)) && lz2_is_pi(a, idtyc),
           "反向控制 B ⓪c 夹具：infer(id) = Π（带类型的项）");
        ck(lz2_lam(a, s0c, v0c, 8u, &lamc) == LZ_OK &&
           lz2_app(a, lamc, s0c, &betac) == LZ_OK &&
           lz2_pi(a, s0c, betac, 9u, &P1c) == LZ_OK,
           "反向控制 B ⓪d 夹具：P1 = Π(x:Prop).((λ y:Prop.y) Prop)（体内有 β）");
        ck(lz2_pi(a, s0c, s0c, 10u, &P2c) == LZ_OK,
           "反向控制 B ⓪e 夹具：P2 = Π(x:Prop).Prop（与 id 的类型字面相同）");

        /* 错误实现：`check(id : P1)` 给 NO（0），`check(id : P2)` 给 YES（1） */
        ck(lz2_v_is_yes(bad_check_whnf_struct_eq(a, th, idc, P1c, &eq1)) && eq1 == 0,
           "**反向控制 B：whnf + struct_eq 的错误实现对 `check(id : P1)` 给 0（= NO）**");
        ck(lz2_v_is_yes(bad_check_whnf_struct_eq(a, th, idc, P2c, &eq2)) && eq2 == 1,
           "反向控制 B 的对照：同一错误实现给 `check(id : P2)` = 1"
           "（字面相等的那一格它答得对 ⇒ 不是「一律 NO」）");

        /* 正确实现：两者都 YES ⇒ 错误实现在 P1 上确实是错的 */
        lz2_delta_init(&dc, dbc, 32u);
        v = lz2_check(a, NULL, th, &dc, lz2_fuel_default(), idc, P1c);
        ck(lz2_v_is_yes(v) && eq1 == 0,
           "**反向控制 B：正确实现给 YES、错误实现给 NO"
           " ⇒ 判据 P0-5 ⑩ 能抓出这个实现**");
        lz2_theta_clear(th);
    }

    printf("\n=========================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
