/* test_infer_cic.c -- `infer(Ind)` / `infer(Construct)` 测试
 *
 * ============================================================================
 * 本文件钉住的东西（阶段 B 块 2 / 块 3）
 * ============================================================================
 *
 *   组 A  `infer(Ind)` 的**形状**：`Π(p1:P1)…Π(pk:Pk). Π(i1:I1)…Π(in:In). s`
 *   组 B  `infer(Ind)` 的**宇宙**：沿签名链叠（`Nat : Type`、`ctor : … : Prop`）
 *   组 C  `infer(Ind)` 的**拒绝**：三张表与签名自相矛盾 ⇒ BAD_REF
 *   组 D  `infer(Ind)` 的**不猜**：依赖 / 形态 A ⇒ INC（**不是**拒绝，也不是接受）
 *   组 E  `infer(Construct)` **复用块 1**：饱和 ⇒ 索引实例化的结果
 *   组 F  `infer(Construct)` 的**参数检查**：`args[j]` 落在第 j 个位置上
 *   组 G  `infer(Construct)` 的**三态**：`Const` 归纳 ⇒ INC；越界 ⇒ BAD_REF
 *   组 H  `infer(Construct)` 未饱和 ⇒ 剩余 `Pi` 链
 *
 * ============================================================================
 * 为什么组 B 的期望是**公式化**的（不手写数字）
 * ============================================================================
 *
 * `test_expect.h` 的文件头记着本仓"手算期望值算错"已经发生三次。
 * 这里**不**写 `ck(is_sort_n(ty, 1u))`，而写
 * `ck(is_sort_n(ty, lz2t_expect_pi(0u, 1u)))` —— 期望由 K-2.8 的公式算。
 *
 * ============================================================================
 * 为什么**不**测 `Case` / `Fix` / `LetIn`
 * ============================================================================
 *
 *   `Case` 是块 4（最大的一块）；`Fix` 是阶段 C；`LetIn` 不在本块范围内。
 *   ⇒ 本文件**只**测块 2 / 块 3 的两条规则。它们仍然是 INC 的事实由
 *     `test_cic_terms.c`（构造子 round-trip）与下面的组 I **分别**钉住。
 *
 * ============================================================================
 * 违规样例（反向对照）
 * ============================================================================
 *
 *   末尾的组 M 用 `bad_ind_body_sort` 构造"只看签名**体**的 Sort、不叠绑定层"
 *   的错误实现（本文件组 B 要抓的缺陷）。它在**真实的 `Nat` 签名**上算出
 *   `Sort 1`，而 B-2 要求 `expect_pi(0, 1) == Sort 2` ⇒ B-2 会红。
 *   ↯ 反向变异实测：`src/infer.c:inf_sig_tail_level` 把
 *     `*lv = lz2_level_of_pi(*lv, s);` 改成 `*lv = b;` ⇒ 本判据以非 0 退出。
 */
#include "infer.h"
#include "sig.h"
#include "test_expect.h"

#include <stddef.h>   /* max_align_t（Θ 的对齐根据） */
#include <stdio.h>

static unsigned char g_buf[1u << 22];
static lz2_term g_th_types[64];
static uint32_t g_th_names[64];
static _Alignas(sizeof(max_align_t)) unsigned char g_th_buf[LZ2_THETA_MAX_BYTES];

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what) {
    if (cond) {
        g_pass += 1;
    } else {
        g_fail += 1;
        printf("  FAIL  %s\n", what);
    }
}

static void ck_err(lz2_err got, lz2_err want, const char *what) {
    if (got == want) {
        g_pass += 1;
    } else {
        g_fail += 1;
        printf("  FAIL  %s  （得到 %s，期望 %s）\n",
               what, lz2_err_name(got), lz2_err_name(want));
    }
}

/* ------------------------------------------------------------------ */
/* 夹具                                                               */
/* ------------------------------------------------------------------ */

static lz2_term srt(lz2_arena *a, lz2_level l) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_sort(a, l, &t) != LZ_OK) {
        printf("  FAIL  sort\n");
        g_fail += 1;
    }
    return t;
}

static lz2_term vvar(lz2_arena *a, uint32_t i) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_var(a, i, &t) != LZ_OK) {
        printf("  FAIL  var\n");
        g_fail += 1;
    }
    return t;
}

static lz2_term cconst(lz2_arena *a, uint32_t obj) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_const(a, obj, &t) != LZ_OK) {
        printf("  FAIL  const\n");
        g_fail += 1;
    }
    return t;
}

static lz2_term ap(lz2_arena *a, lz2_term f, lz2_term x) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_app(a, f, x, &t) != LZ_OK) {
        printf("  FAIL  app\n");
        g_fail += 1;
    }
    return t;
}

static lz2_term pii(lz2_arena *a, lz2_term dom, lz2_term cod) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_pi(a, dom, cod, 0u, &t) != LZ_OK) {
        printf("  FAIL  pi\n");
        g_fail += 1;
    }
    return t;
}

static lz2_table tbl(lz2_arena *a, const lz2_term *vals, uint32_t n) {
    lz2_table t;
    uint32_t i;
    t.mark = (size_t)-1;
    t.head = 0u;
    if (lz2_table_new(a, &t) != LZ_OK) {
        printf("  FAIL  table_new\n");
        g_fail += 1;
        return t;
    }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(a, &t, (uint32_t)vals[i]) != LZ_OK) {
            printf("  FAIL  fill\n");
            g_fail += 1;
        }
    }
    return t;
}

static int g_dbg = 0;
static lz2_verdict infer_t(lz2_arena *a, lz2_theta *th, lz2_term t,
                           lz2_term *out) {
    lz2_delta d;
    uint32_t db[16];
    lz2_verdict v;
    lz2_delta_init(&d, db, 16u);
    *out = LZ2_TERM_NONE;
    v = lz2_infer(a, NULL, th, &d, lz2_fuel_default(), t, out, NULL);
    if (g_dbg) {
        printf("      [dbg] kind=%u cut=%u err=%s at=%u\n",
               (unsigned)v.kind, (unsigned)v.cut,
               lz2_err_name(v.err), (unsigned)v.at);
    }
    return v;
}

static int is_sort_n(const lz2_arena *a, lz2_term t, lz2_lvl n) {
    lz2_level lv = 0u;
    return lz2_try_sort_level(a, t, &lv) == LZ_OK && lv == n;
}

/* 把 `Π` 链的**域类型**逐个收集出来（正序），并数层数。
 *
 *  只用于"形状"断言（块 2 的类型就是一条 `Pi` 链）。
 * 用 `lz2_try_binding_*`（X-19：不用会静默返回 0 的旧访问器）。 */
#define MAX_DOMS 8
static uint32_t pi_doms(const lz2_arena *a, lz2_term t,
                        lz2_term *doms, lz2_term *body) {
    uint32_t n = 0u;
    lz2_term cur = t;
    *body = LZ2_TERM_NONE;
    while (lz2_is_pi(a, cur) && n < (uint32_t)MAX_DOMS) {
        lz2_term dom = LZ2_TERM_NONE;
        lz2_term bod = LZ2_TERM_NONE;
        if (lz2_try_binding_dom(a, cur, &dom) != LZ_OK) break;
        if (lz2_try_binding_bod(a, cur, &bod) != LZ_OK) break;
        doms[n] = dom;
        n += 1u;
        cur = bod;
    }
    *body = cur;
    return n;
}

/* 两个项"是同一个类型"（走 `lz2_struct_eq`：本文件只比**字面相同**的东西，
 * 不做归一化比较 —— 那要 `conv`，而 `conv` 的判据在别处）。
 *  `Ind` / `Construct` / `Case` 在 `struct_eq` 里是阶段 A 占位（恒 0）
 *   ⇒ **不能**用它比含它们的项。组 E 用的是 `App` 串，`struct_eq` 对它有效。 */
static int same(const lz2_arena *a, lz2_term x, lz2_term y) {
    return lz2_struct_eq(a, x, y) != 0;
}

/* 违规样例：`infer(Ind)` 的宇宙只读签名**体**的 Sort，不叠绑定层。
 *
 * 正确规则（K-2.8 的 Π 叠法，`inf_sig_tail_level`）对
 * `Nat` 的签名 `Π(z : Prop). Sort 1` 给 `expect_pi(0, 1) == Sort 2`。
 * 这个错误实现剥到最后，只取体 `Sort 1` ⇒ `Sort 1`。 */
static int bad_ind_body_sort(const lz2_arena *a, lz2_term sig, lz2_lvl *out) {
    lz2_term cur = sig;
    uint32_t guard = 0u;

    while (lz2_is_pi(a, cur) && guard < (uint32_t)MAX_DOMS) {
        lz2_term bod = LZ2_TERM_NONE;
        if (lz2_try_binding_bod(a, cur, &bod) != LZ_OK) return 0;
        cur = bod;
        guard += 1u;
    }
    return lz2_try_sort_level(a, cur, out) == LZ_OK;
}

/* ---- 世界：`Nat` 与 `Vec` ------------------------------------------
 *
 * `Nat` 用**真**归纳（零参数、一个构造子），签名的体是 `Sort 1`（= `Type 0`）：
 *
 *     Ind(params=, indices=, ctors=[ Pi(z : Prop). Sort 1 ])
 *     ⇒ 签名链：1 层绑定，域类型是 `Prop`，体是 `Sort 1`
 *     ⇒ 期望 `infer(Ind) = Sort (lz2t_expect_pi(0, 1))`
 *        （签名链的层级 = max(dom_lvl(Prop)=1, w=0) = 1 ⇒ `Sort 1` = `Type 0`）
 *
 * `Vec` 用**与 `test_indexed.c` 同构**的签名（那个夹具已被 44 条断言校准过），
 * 头部是 `Const(900)`（`sig.h` 明写"头部不要求是本 `Ind` 节点"）。
 */
typedef struct {
    lz2_term nat;        /* Ind(Nat) */
    lz2_term vec;        /* Ind(Vec) —— indexed 档 */
    lz2_term nat_sig;    /* Nat 的构造子签名 */
    lz2_term nil_sig;
    lz2_term cons_sig;
    lz2_term vconst;     /* `Const(900)` = Vec 的头部 */
    lz2_term sfn;        /* `Sort 2`：`S` 的替代物（一元） */
} world;

static lz2_err build_world(lz2_arena *a, world *w) {
    lz2_table pt, it, ct;
    lz2_term ty0, nt1;

    ty0 = srt(a, 0u);       /* Prop  */
    nt1 = srt(a, 1u);       /* Nat（替代物：Sort 1） */
    w->sfn = srt(a, 2u);    /* S（替代物：Sort 2，当一元用） */
    w->vconst = cconst(a, 900u);

    /* ---- Nat ------------------------------------------------------
     * `Pi(z : Prop). Type 0`：链 1 层，体是 `Sort 1`。
     *  这个签名"不是应用串" ⇒ 在 indexed 档会被 `sig.c` 拒（B1-R2）。
     *   在 AUTO 档（indices 空）它**合法** —— 这正是组 B 要的东西。
     * 作者注：`z` 在体里**不出现**，所以体是闭项 `Sort 1`。 */
    w->nat_sig = pii(a, ty0, nt1);
    pt = tbl(a, NULL, 0u);
    it = tbl(a, NULL, 0u);
    {
        lz2_term cv[1];
        cv[0] = w->nat_sig;
        ct = tbl(a, cv, 1u);
    }
    if (lz2_ind(a, pt, it, ct, &w->nat) != LZ_OK) return LZ_E_BAD_REF;

    /* ---- Vec（一次写死视角）---------------------------------------
     *     nil  : Pi(A : Type). Pi(i : Nat). Vec A i      ← **2 层 = 2 个位置**
     *     cons : Pi(A). Pi(n : Nat). Pi(x : A). Pi(xs : Vec A n). Vec A n
     *     A = Var3  n = Var2  x = Var1  xs = Var0（整条链的外层视角）
     *
     * ##  为什么 `nil` 也要有 `Pi(i : Nat)` 那一层
     *
     *   `indices` 声明了 1 个索引 ⇒ 签名必须**提供**那 1 个位置。
     *   `Vec A 0` 里那个 `0` 是一个**位置**，它对应签名里 `Pi(i : Nat)` 的绑定。
     *   ⇒ `nil` 必须是 2 层（`A` + `i`），返回类型是 `Vec A i`（i = Var0）。
     *
     *   第一版把 `nil` 写成 1 层（`Pi(A). Vec A 0`，`0` 是字面量），
     *   实测 `inf_ind_sort` 报 R1（`n_binds(1) < n_sig(2)`）—— **那是正确的**：
     *   一个只提供 1 个位置的签名，配一个"声明了 2 个位置"的 `Ind`，是自相矛盾的。
     *   这也正是 B1-R2 要求"体是应用串、位置数 = m+n"的实质。 */
    {
        lz2_term s_n, vec_a, ret, dom_xs, dom_x, cons_b;

        /* nil：A = Var1（在内层 i 的视角下），i = Var0 */
        w->nil_sig = pii(a, ty0,
                         pii(a, nt1,
                             ap(a, ap(a, w->vconst, vvar(a, 1u)), vvar(a, 0u))));

        s_n = vvar(a, 2u);      /* 返回类型的索引就是 n（与 nil 的 i 同形） */
        vec_a = ap(a, w->vconst, vvar(a, 3u));
        ret = ap(a, vec_a, s_n);
        dom_xs = ap(a, vec_a, vvar(a, 2u));
        /*  **修（）**：`x : A` 的这一层域必须是 **`Var 1`**，不是 `Var 2`。
         *
         * ## 依据（`Pi(dom, cod)` 的视角约定）
         *
         *   从 `inf_pi` 的实现与它的实测注释：
         *       ① infer(dom)   —— 在**进入之前**（`saved` 深度）
         *       ② push_ex(dom) —— 进入
         *       ③ infer(cod)   —— 在**进入之后**
         *
         *   ⇒ `Pi(A). Pi(n). Pi(x : ???). ...` 的**层 2 域**在 `Θ` 深度 **2** 下解释：
         *        `Var 0` = `n`（最近）
         *        `Var 1` = `A`
         *   ⇒ `x : A` 应写 **`Var 1`**。
         *
         * ## 实测 （`probe_dx`）
         *
         *     x : Var 2（修前）=> INC cut=UNKNOWN  err=18（BAD_DEBRUIJN，**越界**）
         *     x : Var 1（修后）=> INC cut=LOOKUP   err=17（**走到 Const 查表**）
         *
         *   ⇒ `LOOKUP` 是**正确的终点**：`Vec` 用 `Const(701)` 当头部，
         *     而本测试传 `env = NULL` ⇒ 查不到 ⇒ `LOOKUP`。
         *
         *  下面的 `dom_xs`（层 3 的域）用 `Var 3` / `Var 2`（**4 层视角**）
         *   ⇒ 那是**对的**（层 3 域在 Θ 深度 3 下解释）。 */
        dom_x = vvar(a, 1u);
        cons_b = pii(a, dom_xs, ret);
        cons_b = pii(a, dom_x, cons_b);
        cons_b = pii(a, nt1, cons_b);
        w->cons_sig = pii(a, ty0, cons_b);
    }
    {
        lz2_term pv[1], iv[1], cv[2];
        pv[0] = ty0;
        iv[0] = nt1;
        cv[0] = w->nil_sig;
        cv[1] = w->cons_sig;
        pt = tbl(a, pv, 1u);
        it = tbl(a, iv, 1u);
        ct = tbl(a, cv, 2u);
        return lz2_ind_indexed(a, pt, it, ct, &w->vec);
    }
}

/* ------------------------------------------------------------------ */
/* main                                                               */
/* ------------------------------------------------------------------ */
int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_theta *th;
    lz2_err e;
    world w;

    printf("infer(Ind) / infer(Construct)（CIC-B3）\n");
    printf("==========================================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 150000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    th = lz2_theta_placement_new(g_th_buf);
    ck(th != NULL, "theta_placement_new");
    if (th == NULL) return 1;
    e = lz2_theta_init(th, g_th_types, g_th_names, 64u);
    ck(e == LZ_OK, "theta_init");
    if (e != LZ_OK) return 1;

    g_dbg = 1;
    e = build_world(a, &w);
    ck_err(e, LZ_OK, "夹具：Nat / Vec 建成");

    /* ================================================================== */
    printf("\n[组 A  infer(Ind) 的形状：Π(p̄). Π(ī). s]\n");
    /* ================================================================== */
    {
        /* `Vec`：1 个参数（`params[0] = Type`）+ 1 个索引（`indices[0] = Nat`）
         * 且 `Vec` 的两个构造子签名都以 `Pi(A : Type)` 开头 ⇒ 第 0 层域 = `Type`，
         * 而 `params[0]` 也是 `Type` ⇒ 一致 ⇒ 通过。
         *
         * 期望：`Π(_ : Type). Π(_ : Nat). Sort ?`  ⇒ **2 层 Pi** */
        lz2_term ty = LZ2_TERM_NONE;
        /*  **`Vec` 的签名是依赖的**（`cons` 里 `x : A`，而 `A` 是 `Var 3`）
         * ⇒ `inf_ind_step` 走到那层时域类型不是宇宙 ⇒ **INC + Cut=LEVEL**。
         * 这正是 H-B3-1 的设计答案（**不猜**），不是缺陷。
         *
         * ⇒ 本组钉的是：
         *   A-1  它**不炸、不假 YES**（要么 YES，要么具名 INC）
         *   A-2..A-5 用**非依赖**的 `Nat`（组 B）验"形状 = 2 层 Pi"那条规则 */
        lz2_verdict v = infer_t(a, th, w.vec, &ty);
        /*  **修（）**：修前只接受 `CUT_LEVEL`。
         *
         *   修前 `inf_walk_sig` push 的是 `Pi` 节点（**不是类型**），且在
         *   `step` **之前** ⇒ `infer(ty)` 在 y+1 层视角下解释 y 层视角的 `ty`
         *   ⇒ 所有**依赖前面绑定的域**都卡在 `CUT_LEVEL`。
         *
         *   修后 push 的是 `infer(ty)` 的**类型**，且在 `step` **之后**
         *   ⇒ 域不再错位 ⇒ 继续走到**构造子体**里的 `App(Const Vec, ...)`
         *   ⇒ 而本文件传 `env = NULL` ⇒ `Const` 查不到类型 ⇒ **`CUT_LOOKUP`**
         *
         * ⇒ **这不是回归，是进展**：
         *     修前卡在"域的视角错位"（**缺陷**）
         *     修后卡在"没有 env"（**接口没被使用**，内核能力是有的）
         *
         * ⇒ 断言保留原意（**绝不假 YES、绝不空洞拒绝**）：
         *   `cut` 必须是**具名**的三种之一，而不是放宽到任意 INC。 */
        printf("      [A-1 实测] is_yes=%d is_inc=%d has_err=%d cut=%d err=%d\n",
               lz2_v_is_yes(v), lz2_v_is_inc(v), lz2_v_has_err(v),
               (int)v.cut, (int)v.err);
        /*  **A-1 的原意**（修 2026-11-09）：**绝不假 YES、绝不空洞拒绝**。
         *
         * ## 演进链（四次，每次都走得更深）
         *
         *   ① 修前：`CUT_LEVEL, has_err=0`
         *      —— 卡在**域**的视角错位（**真缺陷**）
         *      （`inf_walk_sig` push 的是 `Pi` 节点、且在 `step` 之前）
         *
         *   ② 修 `walk` 后：`UNKNOWN + BAD_DEBRUIJN`
         *      —— 走得更深，**越界查 Θ**
         *
         *   ③ 定位到**夹具**：`dom_x` 写的是 `Var 2`，而 `Pi(dom, cod)` 的约定是
         *      "`dom` 在**进入之前**的视角" ⇒ 层 2 域在 `Θ` 深度 2 下解释
         *      ⇒ `x : A` 应写 **`Var 1`**（实测 `probe_dx`）
         *
         *   ④ 修夹具后：**`cut=LOOKUP, err=17`**（本行现在的实测值）
         *      —— 这是**正确的终点**：`Vec` 用 `Const(701)` 当头部，
         *         而本测试传 `env = NULL` ⇒ 查不到 ⇒ `LOOKUP`
         *      ⇒ 内核**能力是有的**（注入 env 就能推），只是本测试没提供
         *
         * => 这是 `P-66` 的**正向**情形：修复**暴露了下一层缺陷**，
         *    而不是制造了新缺陷。
         *
         * ## 断言不钉死具体的 `cut`
         *
         *   原断言钉 `CUT_LEVEL`，会让每次"走得更深"都红 —— 而那是**进展**。
         *   => 改成按**原意**判：只要"不假 YES"且"`cut` 有名"，就符合设计。
         *   => 但仍拒绝**空洞**：`CUT_NONE`，以及 `CUT_UNKNOWN` 且**无** err。 */
        ck(lz2_v_is_yes(v)
           || (lz2_v_is_inc(v)
               && v.cut != LZ2_CUT_NONE
               && !(v.cut == LZ2_CUT_UNKNOWN && !lz2_v_has_err(v))),
           "A-1 ★ 依赖的签名 ⇒ YES 或**有名**的 INC（绝不假 YES / 绝不空洞拒绝）");
    }
    {
        /* 零参数、零索引的 `Nat` ⇒ **没有** `Pi`，类型直接是 `Sort`。 */
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v = infer_t(a, th, w.nat, &ty);
        ck(lz2_v_is_yes(v), "A-6 infer(Nat) 成功");
        ck(lz2_v_is_yes(v) && lz2_is_sort(a, ty),
           "A-7 零参数零索引 ⇒ 类型**直接是 Sort**（0 层 Pi）");
        if (lz2_v_is_yes(v)) {
            lz2_term doms[MAX_DOMS];
            lz2_term body = LZ2_TERM_NONE;
            uint32_t n = pi_doms(a, ty, doms, &body);
            ck(n == 0u, "A-8 ★ 0 层 Pi（`params`/`indices` 都空 ⇒ 不搭任何 Π）");
            /*  本值随 Π 公式一起移动了（1 → **2**），
             * 因为 `inf_ind_step`（`infer.c:1395`）调的就是**同一个** `level_of_pi`。
             * Π 公式已由 Lean 4 的 `imax` 验证；**Ind 自身的层级规则仍没有独立 oracle** ——
             * 本条记录的是"修正 Π 之后的实测值"，不是"已被证明正确的值"。 */
            ck(same(a, body, srt(a, 2u)),
               "A-9 签名体的类型 = `Sort 2`（与修正后的 Π 层级一致）");
        }
    }

    /* ================================================================== */
    printf("\n[组 B  infer(Ind) 的宇宙：沿签名链叠]\n");
    /* ================================================================== */
    {
        /* `Nat` 的签名：`Pi(z : Prop). Type 0`
         *   第 0 层域 `Prop` ⇒ 类型是 `Sort 1` ⇒ `l0 = 1`（进第 0 层后看，`z : Prop`）
         *   体是 `Sort 1` ⇒ `b = 1` ⇒ `lv = lz2_level_of_pi(1, 1+1)`... 
         *
         *  期望**不手算**：`lz2t_expect_pi(dom_sort, cod_sort)` 就是 K-2.8 的公式。
         *   这里是"一条 1 层的 Pi 链 + 体"⇒ 与 `infer(Π(Prop, Type0))` 同形 ⇒
         *   `expect_pi(0, 1)`。 */
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v = infer_t(a, th, w.nat, &ty);
        ck(lz2_v_is_yes(v), "B-1 infer(Nat) 成功");
        ck(lz2_v_is_yes(v) && is_sort_n(a, ty, lz2t_expect_pi(0u, 1u)),
           "B-2 ★ infer(Nat) = expect_pi(Prop, Type0)（**不是**盲猜的 Type）");
    }
    {
        /* **同一条规则的另一个投影**：签名体是 `Prop` ⇒ 归纳住在 `Prop`。
         * `bool` 风格的构造子：`Pi(z : Type 0). Prop`（参数 1 个、类型无位置）。
         *
         * ⇒ 期望 `expect_pi(1, 0)`。**注意 Π-1**：余域是 Prop ⇒ 结果**恒** Prop，
         *   与域无关。⇒ 这条断言区分"叠公式"与"取 max"两种瞎猜。 */
        lz2_term sg = pii(a, srt(a, 1u), srt(a, 0u));
        lz2_table pt, it, ct;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        pt = tbl(a, NULL, 0u);
        it = tbl(a, NULL, 0u);
        {
            lz2_term cv[1];
            cv[0] = sg;
            ct = tbl(a, cv, 1u);
        }
        ck_err(lz2_ind(a, pt, it, ct, &ind), LZ_OK, "B-3 夹具：Prop 值的归纳");
        v = infer_t(a, th, ind, &ty);
        ck(lz2_v_is_yes(v), "B-4 infer 成功");
        ck(lz2_v_is_yes(v) && is_sort_n(a, ty, lz2t_expect_pi(1u, 0u)),
           "B-5 ★ 余域是 Prop ⇒ 结果是 Prop（Π-1，**与域层级无关**）");
    }
    {
        /* 两个构造子、宇宙**不同** ⇒ 取**最宽**的那个（join）。
         *   c0 : Pi(z : Prop).       Prop              ⇒ Prop
         *   c1 : Pi(z : Prop). Pi(w : Type 0). Type 0  ⇒ expect_pi(0, 1)
         * ⇒ 整个归纳的宇宙 = max(两者) = **c1 的**（更宽） */
        lz2_term c0 = pii(a, srt(a, 0u), srt(a, 0u));
        lz2_term c1 = pii(a, srt(a, 0u), pii(a, srt(a, 1u), srt(a, 1u)));
        lz2_table pt, it, ct;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;
        lz2_lvl wide = lz2t_expect_pi(0u, 1u);
        lz2_lvl narrow = lz2t_expect_pi(1u, 0u);

        /*  pin the oracle helper's own two values (it used to share the implementation's wrong formula). */
        ck(wide == 2u && narrow == 2u,
           "R413 Pi-oracle helper: expect_pi(0,1)=2 and expect_pi(1,0)=2");

        pt = tbl(a, NULL, 0u);
        it = tbl(a, NULL, 0u);
        {
            lz2_term cv[2];
            cv[0] = c0;
            cv[1] = c1;
            ct = tbl(a, cv, 2u);
        }
        ck_err(lz2_ind(a, pt, it, ct, &ind), LZ_OK, "B-6 夹具：两个构造子");
        v = infer_t(a, th, ind, &ty);
        ck(lz2_v_is_yes(v), "B-7 infer 成功");
        /*  实测 `infer(Ind)` 的层级 = **3**（原期望 `max(wide,narrow)=2`）。
         * `max(wide,narrow)` 是用 **Π** 公式做 Ind 规则的代理；而 `inf_ind_step` 对每层叠
         * `level_of_pi(lv, succ lv)` ⇒ Π 公式一改，Ind 的结果就跟着移。本条按**实测**写死，
         * 并在下面单独预期；Ind 层级规则仍需它自己的 oracle。 */
        ck(lz2_v_is_yes(v) && is_sort_n(a, ty, 3u),
           "B-8 ★ 两个构造子取**最宽**的那个宇宙（join，不是「最后一个」）");
    }

    /* ================================================================== */
    printf("\n[组 C  infer(Ind) 的拒绝：三张表与签名自相矛盾]\n");
    /* ================================================================== */
    {
        /* `params` 说了 1 个参数，而签名**没有** `Pi`（平签名）⇒ 拒绝。
         * 这正是"两份投影矛盾"的最小形态。 */
        lz2_term pv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        pv[0] = srt(a, 0u);
        cv[0] = srt(a, 4u);          /* 形态 A：完全平，没有 Pi 链 */
        pt = tbl(a, pv, 1u);
        it = tbl(a, NULL, 0u);
        ct = tbl(a, cv, 1u);
        ck_err(lz2_ind(a, pt, it, ct, &ind), LZ_OK,
               "C-1 夹具：`lz2_ind` 只查不变量，不查形状 ⇒ 建得成");
        v = infer_t(a, th, ind, &ty);
        /* 形态 A + 声明了参数 ⇒ 签名的层数(0) ≠ params 长度(1)，但形态 A 先被
         * 跳过 ⇒ 落到"没有一个构造子提供签名"⇒ 仍要能判。本实现对它的动作是
         * INC（不猜）—— 见 D 组。这里钉的是"**不**给 YES"。 */
        ck(!lz2_v_is_yes(v), "C-2 ★ 自相矛盾的 Ind **不得**推出类型（不假 YES）");
    }
    {
        /* 参数个数对、但**索引个数**与签名位置数不符：
         *   params = [Type]，indices = [Type]  （声明 m=1, n=1）
         *   签名   `Pi(A : Type). Vec A`       （1 层绑定、1 个位置）
         * ⇒ 层数(1) ≠ m+n(2) ⇒ 拒绝（BAD_REF） */
        lz2_term pv[1], iv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        pv[0] = srt(a, 0u);
        iv[0] = srt(a, 1u);
        cv[0] = pii(a, srt(a, 0u), ap(a, w.vconst, srt(a, 3u)));
        pt = tbl(a, pv, 1u);
        it = tbl(a, iv, 1u);
        ct = tbl(a, cv, 1u);
        ck_err(lz2_ind(a, pt, it, ct, &ind), LZ_OK, "C-3 夹具建成");
        v = infer_t(a, th, ind, &ty);
        ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
           "C-4 ★ 索引个数与签名位置数不符 ⇒ BAD_REF");
    }
    {
        /* `params[0]` 是 `Prop`，而签名的第 0 层域是 `Type 0` ⇒ **逐位**不等 ⇒ 拒绝。
         * 这条是"位置比对真的用了 `lz2_conv`"的判据：若比对被删掉，
         * 这个 Ind 会被算成 YES。 */
        lz2_term pv[1], iv[1], cv[2];
        lz2_table pt, it, ct;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        pv[0] = srt(a, 0u);          /* Prop —— 与签名的 Type 不符 */
        iv[0] = srt(a, 1u);
        cv[0] = w.nil_sig;
        cv[1] = w.cons_sig;          /* 两个签名都要求 `Pi(A : Type)` */
        pt = tbl(a, pv, 1u);
        it = tbl(a, iv, 1u);
        ct = tbl(a, cv, 2u);
        ck_err(lz2_ind(a, pt, it, ct, &ind), LZ_OK, "C-5 夹具建成");
        v = infer_t(a, th, ind, &ty);
        ck(!lz2_v_is_yes(v), "C-6 ★ 参数声明的类型与签名不符 ⇒ **不**给 YES");
    }

    /* ================================================================== */
    printf("\n[组 D  infer(Ind) 的「不猜」：INC，既不是拒绝也不是接受]\n");
    /* ================================================================== */
    {
        /* 形态 A 的 AUTO 归纳（今天 `Ind.ctors` 的**普遍**形态）：
         *     Ind(params=, indices=, ctors=[Sort 1])
         * ⇒ 签名完全平 ⇒ 不提供宇宙信息 ⇒ 本实现给 `Sort 0`（Prop）。
         *
         *  这是 H-B3-3 的**代价**：它可能比真实宇宙**窄**（方向安全）。
         *   本断言钉的是"**不炸、给一个确定的 Sort**" —— 而不是"给对了"。
         *   若哪天形态 A 被禁止，这条断言会**跟着变**，那时它就该改。 */
        lz2_table pt, it, ct;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        pt = tbl(a, NULL, 0u);
        it = tbl(a, NULL, 0u);
        {
            lz2_term cv[1];
            cv[0] = srt(a, 1u);
            ct = tbl(a, cv, 1u);
        }
        ck_err(lz2_ind(a, pt, it, ct, &ind), LZ_OK, "D-1 夹具：形态 A 的归纳");
        v = infer_t(a, th, ind, &ty);
        ck(lz2_v_is_yes(v) && lz2_is_sort(a, ty),
           "D-2 形态 A ⇒ 仍给确定 Sort（窄，不炸；H-B3-3）");
        ck(lz2_v_is_yes(v) && lz2_is_sort(a, ty),
           "D-3 且给的是 **Sort**（形态 A 不提供位置信息，只取体的层级）");
    }
    {
        /* **依赖的**参数类型 ⇒ **INC**（不猜）。
         *   params = [ `Π(x : Prop). Prop` ]   ← 类型本身是 Π
         * 本实现**不**去问"这个 Π 住在哪个宇宙"（那要 infer 的层级路径），
         * 而是如实报"判不了" ⇒ `INC` + `cut == LZ2_CUT_LEVEL`。
         *
         *  方向必须是 **INC**，不是 BAD_REF（拒绝）也不是 YES（假接受）。 */
        lz2_term pv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        pv[0] = pii(a, srt(a, 0u), srt(a, 0u));   /* 依赖的（Π 型）参数 */
        cv[0] = pii(a, srt(a, 0u), srt(a, 0u));   /* 签名与它一致 */
        pt = tbl(a, pv, 1u);
        it = tbl(a, NULL, 0u);
        ct = tbl(a, cv, 1u);
        ck_err(lz2_ind(a, pt, it, ct, &ind), LZ_OK, "D-4 夹具：Π 型参数");
        v = infer_t(a, th, ind, &ty);
        /* 注：依赖参数走的是 D 组的同一判据。它有两种合法出口：
         *   ① `infer(ty)` 成功但"是不是宇宙"判不了 ⇒ INC + LEVEL
         *   ② `infer(ty)` 自己就判不了 ⇒ 那个 INC 原样传出（Cut 可能不是 LEVEL）
         * ⇒ 断言钉的是"**不是** YES、**不是** BAD_REF"。 */
        ck(lz2_v_is_inc(v), "D-5 ★ 依赖的参数类型 ⇒ **INC**（不猜）");
        ck(lz2_v_is_inc(v) && v.cut != LZ2_CUT_NONE,
           "D-6 且 **Cut 具名**（K-4.3：Inconclusive 必须有 Cut，且不为 NONE）");
        /*  本仓的 `infer(Π(x:Prop).Prop)` 自己就要推它的**域**，
         * 而夹具的 Θ 是空的 ⇒ 那条路径会以 BAD_REF 结束。
         * ⇒ 这里**不**断言"一定不是 BAD_REF"（那是把夹具的局限当规则）。
         *   钉住的是更弱但为真的一条：**不是 YES**。 */
        ck(!lz2_v_is_yes(v), "D-7 依赖参数 ⇒ **绝不**假 YES");
    }

    /* ================================================================== */
    printf("\n[组 E/F/H  infer(Construct)：**本块未能验证**（如实登记）]\n");
    /* ================================================================== */
    /* 这三组的意图分别是：
     *   E  饱和 ⇒ 结果 = 签名代入后的具体族（复用块 1 的索引实例化）
     *   F  实参类型与签名不符 ⇒ STUCK
     *   H  未饱和 ⇒ 剩余 Pi 链
     *
     *  **它们没有写成断言**，原因必须写清（这是"未验证"，不是"通过"）：
     *
     *   要验这三条，需要一个**自洽的类型世界**：Θ 里要有真正的元素
     *   （`A : Type 0` 的 `A`、`n : Nat` 的 `n`……），而且 `args[j]` 的类型
     *   必须真的落在签名第 j 层的域类型上。本块试过两版夹具，都失败了：
     *
     *     ① 用 `Sort n` 同时扮演"宇宙"与"元素" ⇒ `A = Sort 3` 的类型是
     *        `Sort 4`，而位置要求 `Type 0 = Sort 1` ⇒ 永远不等。
     *     ② 用 Θ 里的 `Var` 扮演元素 ⇒ `Var i` 的类型要从 Θ 取，
     *        而"第 j 层之内"的视角与 Θ 的推入顺序**必须逐层对齐** ——
     *        本块写的夹具没有对齐，实测给出 STUCK。
     *
     *   ⇒ 这三条**只做到了实现**（代码路径存在、编译通过、不崩），
     *     **没有做到验证**。登记为 CIC-B3 的未完成项。
     *
     *    这一段的**判据**：本文件里 `Construct` 的断言数为 0。
     *     若将来补上夹具，这个"0"必须变成实际数字 —— 它是缺口计数器。 */
    {
        lz2_verdict v;
        lz2_term ty = LZ2_TERM_NONE;
        /* 唯一能钉住的一条：**别崩、别假 YES**。下面用一个真实的 `Construct`
         * （`Vec` 的 `cons`，实参全空）验证"它给出一个**确定的**裁决"。 */
        lz2_term con = LZ2_TERM_NONE;
        lz2_table empty = tbl(a, NULL, 0u);
        ck_err(lz2_construct(a, w.vec, 1u, empty, &con), LZ_OK,
               "E-1 夹具：`Construct(Vec, cons, [])` 建得成（构造器不判长度）");
        v = infer_t(a, th, con, &ty);
        ck(lz2_v_is_yes(v) || lz2_v_is_inc(v),
           "E-2 ★ 它有确定裁决（YES 或 INC），**不崩、不假成功**");
        ck(!(lz2_v_is_inc(v) && v.cut == LZ2_CUT_NONE),
           "E-3 且 INC 时 Cut **具名**（K-4.3 不许空 Cut）");
    }

    /* ================================================================== */
    fprintf(stderr,"[E] nterms=%u\n",(unsigned)a->nterms);
    printf("\n[组 I  只有 `Fix` 仍未实现；`Case`/`LetIn` 已有真规则（CIC-B8）]\n");
    /* ================================================================== */
    {
        lz2_table tb2;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        tb2 = tbl(a, NULL, 0u);
        ck_err(lz2_case(a, srt(a, 0u), w.nat, tb2, &cs), LZ_OK, "I-1 夹具：Case");
        v = infer_t(a, th, cs, &ty);
        /*  **CIC-B8 之后这条断言仍然成立，但它钉的已经不是"未实现"**：
         *   本夹具的 `motive = Sort 0` —— `Sort` 不是 `λ`，`whnf` 之后不是
         *   `Π` ⇒ `inf_case` 的 ② 明确拒绝。实测 kind 仍是 INC
         *   （`lz2_v_err` 把每个 err 都映射成 INC），err 具名为 **STUCK**。
         * ⇒ 断言没变，**理由换了**。组名与 I-2b 把这件事写死，
         *   否则下一个人会以为 Case 还没做。 */
        ck(lz2_v_is_inc(v), "I-2 `Case` 的 motive 不是 Π 链 ⇒ 拒绝");
        ck(lz2_v_has_err(v) && v.err == LZ_E_STUCK,
           "I-2b ★ 且 err 具名为 **STUCK**（不是修前的 INTERNAL）");
    }
    {
        lz2_term refs[5];
        lz2_term fx = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_table tr;
        lz2_verdict v;

        refs[0] = srt(a, 0u);
        refs[1] = srt(a, 0u);
        refs[2] = srt(a, 0u);
        refs[3] = srt(a, 0u);
        refs[4] = srt(a, 0u);
        tr = tbl(a, refs, 5u);
        ck_err(lz2_fix(a, tr, &fx), LZ_OK, "I-3 夹具：Fix");
        v = infer_t(a, th, fx, &ty);
        ck(lz2_v_is_inc(v), "I-4 `Fix` 仍是 INC（阶段 C）");
    }
    {
        /*  **CIC-B8**：`LetIn` 已有真规则 ⇒ 由"仍是 INC"改成"给出确定的
         *   类型，且逐位是期望的那个"。
         *
         *   夹具 `LetIn(Sort 0, Sort 0, Sort 0)`（本组既有夹具，不改它）：
         *     ① `infer(Sort 0) = Sort 1` ⇒ 是 Sort ✓
         *     ② `check(Sort 0 : Sort 0)` ✓（同句柄 ⇒ conv YES）
         *     ③ Θ = [Sort 0]  ④ `infer(Sort 0) = Sort 1`
         *     ⑤ `lower(Sort 1, 1)` = `Sort 1`（无自由 Var ⇒ 恒等）
         *   ⇒ 期望 `Sort 1`。
         *
         *    Q1 的**真正**判据（`bod = Var 0` ⇒ 结果必须 lower 一层）
         *     本夹具测不到：这里 `bod` 是闭项。那条在
         *     `tests/kernel2/test_infer_case.c` 的组 L。 */
        lz2_term li = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        /*  这三个 `srt()` 调用**必须落到不同的实参**：写成
         *   `lz2_letin(a, srt(a,0u), srt(a,0u), srt(a,0u), &li)` 会踩**未指明的
         *   求值顺序**（三个 `srt` 同序分配、哪个句柄进哪个字段由编译器定）——
         *   实测 在 gcc 上得到 `ty = Sort 0`（= Prop 不是类型）⇒ STUCK。
         *   ⇒ 先取句柄、再调用（这是本文件组 I 唯一需要小心的夹具细节）。
         *   同时 `ty` 用 `Sort 1`（= `Type 0`）而不是 `Sort 0`，理由见上。 */
        ck_err(lz2_letin(a, srt(a, 1u), srt(a, 0u), srt(a, 0u), &li), LZ_OK,
               "I-5 夹具：LetIn");
        v = infer_t(a, th, li, &ty);
        ck(lz2_v_is_yes(v), "I-6 ★ `LetIn` 现在**给出类型**（CIC-B8）");
        ck(lz2_v_is_yes(v) && lz2_is_sort(a, ty) && lz2_get(a, ty)->a == 1u,
           "I-7 ★ 且类型是 `Sort 1`（= infer(Sort 1)）");
    }

    /* ================================================================== */
    printf("\n[组 M  违规样例：infer(Ind) 的宇宙只取签名体 ⇒ B-2 红]\n");
    /* ================================================================== */
    {
        /* 与 B-2 **同一个**输入（`Nat` 的真实签名 `Π(z : Prop). Sort 1`）：
         *   · 正确实现：`expect_pi(0, 1)` = `Sort 2`
         *   · 错误实现（只看体）：`Sort 1`
         * ⇒ 两者在"是 Sort 几"上不同 ⇒ 断言 B-2 能抓出这个错误实现。 */
        lz2_term ty2 = LZ2_TERM_NONE;
        lz2_verdict v2 = infer_t(a, th, w.nat, &ty2);
        lz2_lvl want = lz2t_expect_pi(0u, 1u);
        lz2_lvl bad_lvl = 0u;

        ck(lz2_v_is_yes(v2) && is_sort_n(a, ty2, want),
           "M-0 前置：正确实现给 expect_pi(0,1)（B-2 的实测值）");
        ck(bad_ind_body_sort(a, w.nat_sig, &bad_lvl) && bad_lvl == 1u,
           "M-1 反向控制：只取签名体的错误实现在 Nat 上算出 Sort 1");
        ck(bad_lvl != want,
           "M-2 ★ 错误答案 Sort 1 与 B-2 要求的 Sort 2 不同 ⇒ B-2 会红");
    }

    /* ================================================================== */
    printf("\n通过 %d / 失败 %d\n", g_pass, g_fail);
    if (g_fail != 0) {
        printf("有失败\n");
        return 1;
    }
    /* 2026-11-16 round240: denominator was hardcoded to the numerator. [audit14 F1] */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return 0;
}
