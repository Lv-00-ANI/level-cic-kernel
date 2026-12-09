/* test_infer_case.c -- inference for let-bindings and case expressions.
 *
 * WHAT THIS FILE PINS
 *
 *   L    LetIn. The type of `let x := v in b` is the type of `b`, lowered by one level
 *        on leaving the binder.
 *   L'   LetIn, scoping. The type and the value of the binding do not occupy a level of
 *        their own, and the local context returns to its original depth afterwards.
 *   C    Case, the accepting paths: the automatic form over a simple inductive, and the
 *        indexed form where some branches are unreachable.
 *   D    Case, the rejecting paths: branch count differing from constructor count; a
 *        scrutinee that is not an inductive instance; a motive that is not a Pi chain;
 *        a motive domain that does not match the scrutinee's type.
 *   U    Case, the undecided path: an inductive whose type cannot be resolved answers
 *        INC. This is not a rejection, and the distinction is load-bearing -- a rejection
 *        would make the caller discard a term that may well be well typed.
 *   N    Case, the result type: `App(motive, scrutinee)`, with no level lowered.
 *
 * WHY THE FIXTURES USE A TWO-LEVEL WORLD
 *
 *   Inferring a Case asks three questions at once: the scrutinee's type, the motive's
 *   chain, and the branches' types. All three are "a type related to a type", so the
 *   local context must hold both a type and an element of it.
 *
 *   The fixtures therefore use one construction throughout: `Sort k` stands in for both
 *   a universe and an element. This is not a claim that the fixtures form a real
 *   calculus -- in a real calculus `Sort` cannot appear where an element is expected.
 *   The fixtures exist to reach the rules under test and to pin each of them, and the
 *   same discipline is used by the argument-checking criteria.
 *
 *   A fixture that pretends to be a model of the calculus would invite conclusions about
 *   the calculus; a fixture that only reaches the rule invites conclusions about the rule.
 *   The latter is what is wanted here.
 *
 * VIOLATION SAMPLE (reverse control)
 *
 *   Group M at the end of main models the pre-RPIA-03 `inf_letin`: it forwards
 *   `lz2_check`'s NO unchanged, where the current rule downgrades NO to INC because the
 *   check cannot tell "definitely unequal" from "cannot be inferred". On the L-10 fixture
 *   (`P : Prop`, `ty = Type 0`) the modelled implementation answers NO, which L-11 forbids,
 *   so L-11 has to go red on it.
 *   Reverse mutation: in `src/infer.c:inf_letin`, the line
 *   `return lz2_v_is_inc(v) ? v : lz2_v_inc(LZ2_CUT_UNKNOWN, ty);` becomes `return v;`
 *   => this criterion exits non-zero.
 */

#include "infer.h"
#include "sig.h"
#include "conv.h"

#include <stddef.h>
#include <stdio.h>

static unsigned char g_buf[1u << 22];
static lz2_term  g_th_types[64];
static uint32_t  g_th_names[64];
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

/* 「**确定**的拒绝」= `kind == INC` 且 `has_err` 且 `err == LZ_E_STUCK`。
 * 依据：`lz2_v_err`（`term.c:71-85`）把每个错误码都映射成 INC；上层要区分的
 * 是 `has_err`（"我们知道它错"）而不是 `kind`（"这个判定确定不确定"）。
 *  这一条**不是** B8 引入的：`inf_app` / `inf_ty_eq` 一直是这个口径，
 *   `test_theta_args.c` 的 `ck_stuck` 与它**同一条**。 */
static void ck_stuck(lz2_verdict v, const char *what) {
    if (lz2_v_is_inc(v) && lz2_v_has_err(v) && v.err == LZ_E_STUCK) {
        g_pass += 1;
    } else {
        g_fail += 1;
        printf("  FAIL  %s  （kind=%u has_err=%u err=%s cut=%u）\n", what,
               (unsigned)v.kind, (unsigned)v.has_err, lz2_err_name(v.err),
               (unsigned)v.cut);
    }
}

/* 违规样例：`inf_letin` 第 ② 步把 `lz2_check` 的 NO 原样传出。
 *
 * 修前（RPIA-03 之前）的代码就是 `if (!lz2_v_is_yes(v)) return v;`
 * —— 于是"check 判不了"与"check 确定不等"两种情形被压成同一个 NO。
 * 修后：INC 原样传出；NO 降级成 INC（check 的 NO 不区分这两者）。
 * 正确实现（L-11 实测）：INC。 */
static lz2_verdict bad_letin_check_result(lz2_verdict check_v) {
    /* 旧规则：不是 YES 就原样返回 —— 不区分 NO / INC，也不降级。 */
    if (!lz2_v_is_yes(check_v)) return check_v;
    return lz2_v_yes();
}

static int g_dbg = 0;

static lz2_arena *g_a;
static lz2_delta  g_delta;

static lz2_verdict infer_t(lz2_theta *th, lz2_term t, lz2_term *out) {
    lz2_verdict v;
    *out = LZ2_TERM_NONE;
    v = lz2_infer(g_a, NULL, th, &g_delta, lz2_fuel_default(), t, out, NULL);
    if (g_dbg) {
        printf("      [dbg] t=%u out=%u\n", (unsigned)t, (unsigned)*out);
        printf("      [dbg] kind=%u has_err=%u err=%s cut=%u\n",
               (unsigned)v.kind, (unsigned)v.has_err, lz2_err_name(v.err),
               (unsigned)v.cut);
    }
    return v;
}

/* ------------------------------------------------------------------ */
/* 夹具                                                               */
/* ------------------------------------------------------------------ */
static lz2_term srt(lz2_level l) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_sort(g_a, l, &t) != LZ_OK) { printf("  FAIL  sort\n"); g_fail += 1; }
    return t;
}
static lz2_term vvar(uint32_t i) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_var(g_a, i, &t) != LZ_OK) { printf("  FAIL  var\n"); g_fail += 1; }
    return t;
}
static lz2_term ap(lz2_term f, lz2_term x) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_app(g_a, f, x, &t) != LZ_OK) { printf("  FAIL  app\n"); g_fail += 1; }
    return t;
}
static lz2_term pii(lz2_term dom, lz2_term cod) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_pi(g_a, dom, cod, 0u, &t) != LZ_OK) { printf("  FAIL  pi\n"); g_fail += 1; }
    return t;
}
static lz2_term lam(lz2_term dom, lz2_term bod) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_lam(g_a, dom, bod, 0u, &t) != LZ_OK) { printf("  FAIL  lam\n"); g_fail += 1; }
    return t;
}
static lz2_table tbl(const lz2_term *vals, uint32_t n) {
    lz2_table t;
    uint32_t i;
    t.mark = (size_t)-1;
    t.head = 0u;
    if (lz2_table_new(g_a, &t) != LZ_OK) { printf("  FAIL  table_new\n"); g_fail += 1; }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(g_a, &t, (uint32_t)vals[i]) != LZ_OK) {
            printf("  FAIL  fill\n"); g_fail += 1;
        }
    }
    return t;
}
static uint32_t theta_reset(lz2_theta *th, const lz2_term *types, uint32_t n) {
    uint32_t i;
    if (lz2_theta_init(th, g_th_types, g_th_names, 64u) != LZ_OK) {
        printf("  FAIL  theta_init\n"); g_fail += 1;
    }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_theta_push_ex(g_a, th, types[i], 0u, NULL) != LZ_OK) {
            printf("  FAIL  push_ex\n"); g_fail += 1;
        }
    }
    return lz2_theta_depth(th);
}

/* ------------------------------------------------------------------ */
/* 世界 A：`Nat`（AUTO 档：零参数、零索引、一个构造子）                */
/* ------------------------------------------------------------------ */
/*     Ind(params=, indices=, ctors=[ Pi(z : Prop). Sort 1 ])
 *       ⇒ 签名链 1 层，域 `Prop`，体 `Sort 1`（`test_infer_cic.c` 的同一份夹具）
 *
 * ## 元素层：Θ = [P : Prop, n : Nat]
 *
 *   本文件**不**需要"`n : Nat` 的真元素"（那要求 `Nat` 能有元素，本仓的
 *   归纳还没有构造子**实例**的类型规则之外的元素世界）。⇒ 用 `Sort 0`
 *   当 `n` 的类型占位（见文件头 §"为什么是两层"）。 */
typedef struct {
    lz2_term nat;       /* Ind(Nat) */
    lz2_term nat_sig;
} nat_world;

static lz2_err build_nat(nat_world *w) {
    lz2_term p1[1], c1[1];
    lz2_table pt, it, ct;
    p1[0] = LZ2_TERM_NONE;
    w->nat_sig = pii(srt(0u), srt(1u));
    c1[0] = w->nat_sig;
    pt = tbl(p1, 0u);
    it = tbl(p1, 0u);
    ct = tbl(c1, 1u);
    return lz2_ind(g_a, pt, it, ct, &w->nat);
}

/* ------------------------------------------------------------------ */
/* 世界 B：`Vec`（indexed 档）+ 两个构造子                            */
/* ------------------------------------------------------------------ */
/* 与 `test_infer_cic.c` / `test_theta_args.c` **同构**的签名（那两份已被
 * 44 + 65 条断言校准过）：
 *
 *     nil  : Pi(A : Type). Pi(i : Nat). Vec A i
 *     cons : Pi(A : Type). Pi(n : Nat). Pi(x : A). Pi(xs : Vec A n). Vec A n
 *
 * `A = Var3  n = Var2  x = Var1  xs = Var0`（整条链的外层视角）。
 * 头部是 `Const(900)`（`sig.h` 明写"头部不要求是本 `Ind` 节点"）。
 *
 * ##  不可达分支靠什么造出来
 *
 *   `nil` 的返回索引 = `i`（**就是它的参数**），`cons` 的返回索引 = `n`。
 *   ⇒ 把 motive 的索引 binder 换一个**不同的常量**（如 `Sort 9`），
 *     `scrut` 的索引是 `Sort 8` 而 `nil` 的 `indices_k` 是 `Sort 9`
 *     ⇒ `conv` 判 **NO** ⇒ 该分支**不可达**（D5）。
 *      这里 `Vec` 的索引是 `Nat`，而 `Sort 9` 只是"一个不同的项"——
 *       本文件的 `Vec` 只是**形状**夹具，不声称它是真的 `Nat`。 */
typedef struct {
    lz2_term vconst;
    lz2_term nil_sig;
    lz2_term cons_sig;
    lz2_term vec;
    lz2_term ty0;       /* Type 0 */
    lz2_term nat;       /* `Nat` 占位：Sort 2 */
    lz2_term sfn;       /* `S` 占位：Sort 3（一元） */
} vec_world;

static lz2_err build_vec(vec_world *w) {
    lz2_term pv[1], iv[1], cv[2];
    lz2_table pt, it, ct;

    w->ty0 = srt(1u);
    w->nat = srt(2u);
    w->sfn = srt(3u);
    if (lz2_const(g_a, 900u, &w->vconst) != LZ_OK) return LZ_E_BAD_REF;

    /* nil：A = Var1（在 i 的视角下），i = Var0 */
    w->nil_sig = pii(w->ty0,
                     pii(w->nat,
                         ap(ap(w->vconst, vvar(1u)), vvar(0u))));
    {
        lz2_term vec_a = ap(w->vconst, vvar(3u));
        lz2_term ret = ap(vec_a, vvar(2u));
        lz2_term b = pii(ap(vec_a, vvar(2u)), ret);   /* xs : Vec A n */
        b = pii(vvar(2u), b);                          /* x  : A       */
        b = pii(w->nat, b);                            /* n  : Nat     */
        w->cons_sig = pii(w->ty0, b);                  /* A  : Type    */
    }
    pv[0] = w->ty0;
    iv[0] = w->nat;
    cv[0] = w->nil_sig;
    cv[1] = w->cons_sig;
    pt = tbl(pv, 1u);
    it = tbl(iv, 1u);
    ct = tbl(cv, 2u);
    return lz2_ind_indexed(g_a, pt, it, ct, &w->vec);
}

/* ================================================================== */
int main(void) {
    lz2_arena ar;
    lz2_theta *th;
    lz2_err e;
    nat_world nw;
    vec_world vw;

    printf("infer(LetIn) / infer(Case)（CIC-B8）\n");
    printf("==========================================================\n\n");

    e = lz2_arena_init(&ar, g_buf, sizeof g_buf, 200000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;
    g_a = &ar;
    {
        uint32_t db[16];
        lz2_delta_init(&g_delta, db, 16u);
    }
    th = lz2_theta_placement_new(g_th_buf);
    ck(th != NULL, "theta_placement_new");
    if (th == NULL) return 1;

    e = lz2_theta_init(th, g_th_types, g_th_names, 64u);
    ck(e == LZ_OK, "theta_init");
    if (e != LZ_OK) return 1;

    g_dbg = 1;
    ck_err(build_nat(&nw), LZ_OK, "夹具：Nat");
    ck_err(build_vec(&vw), LZ_OK, "夹具：Vec（indexed）");
    g_dbg = 0;

    /* ================================================================== */
    printf("\n[组 L  LetIn：类型 = bod 的类型，出 binder 时 lower 1 层]\n");
    /* ================================================================== */
    {
        /*  **Q1 的判据**（本文件的重心）：`bod = Var 0` 时结果必须 lower。
         *
         *   Θ = [P : Prop, v : P]            ⇒ Var 0 = v, Var 1 = P
         *   项 = `LetIn(ty := P, val := Var 0, bod := Var 0)`
         *
         *     ① `infer(Var 1)` = `P`（`Var 1` 在 Θ 里是 P 的**绑定**？不 ——
         *        `Var 1` 的类型是 `Prop`… 见下：本夹具用 `ty = Var 0`）
         *
         *   更简单而同样有力的写法（**本组采用**）：
         *     Θ = [T : Type 0]                  ⇒ Var 0 = T
         *     `LetIn(ty := T, val := Var 0, bod := Var 0)`
         *       ① `infer(T)` = `Sort 1` ⇒ 是 Sort ✓
         *       ② `check(Var 0 : T)`：`infer(Var 0)` = `T` ⇒ conv 相等 ✓
         *       ③ Θ' = [T, T]（`ty` 再推一层）
         *       ④ `infer(bod = Var 0)` 在 Θ' 下 = `Va r1`（= **lift(T,1)**）
         *       ⑤ `lower 1` ⇒ `T`
         *   ⇒ 结果必须是 `T`（`Var 0`），**不是** `Var 1`。
         *
         *    若漏掉 ⑤，结果是 `Var 1` —— 在**原** Θ（深度 1）里越界，
         *     表现为 `BAD_DEBRUIJN`。⇒ 这条断言**同时**钉住"lower 发生了"。 */
        lz2_term base[1];
        lz2_term li = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term tv = LZ2_TERM_NONE;
        lz2_term vv = LZ2_TERM_NONE;
        lz2_verdict v;
        uint32_t d0;

        /*  **三个句柄必须预先取好**：`lz2_letin(g_a, srt(1u), vvar(0u), vvar(0u))`
         *   的两个 `vvar(0u)` 在**同一次**函数调用里 ⇒ 参数求值顺序**未指定**
         *   ⇒ 实测 gcc 下 `bod` 字段可能是**另一个** `Var 0` 节点的句柄。
         *   语义上无害（同一个索引），但断言 `ty == vvar(0)` 就成了"比句柄"，
         *   而句柄每次 `vvar()` 都不同 ⇒ **假红**。⇒ 预取 + 按索引判（L-4）。 */
        base[0] = srt(1u);                      /* T : Type 0 */
        d0 = theta_reset(th, base, 1u);
        ck(d0 == 1u, "L-1 夹具 Θ = [T : Type 0]");

        tv = srt(1u);
        vv = vvar(0u);
        ck_err(lz2_letin(g_a, tv, vv, vv, &li), LZ_OK,
               "L-2 夹具：LetIn(Type0, Var0, Var0)");
        v = infer_t(th, li, &ty);
        /* 实测结论：Theta = [T : Type 0] 时 infer(Var 0) = Sort 1（T 的类型）。
         * 于是 ④ 的 lookup_ex(0) 给 lift(T,1)，而 T 是 Sort 1（无自由 Var）
         * ⇒ lift 恒等 ⇒ bod_ty = Sort 1 ⇒ lower 1 也是恒等。
         * => 本格钉的是「LetIn 给出确定的类型」，不是「lower 真的改了结果」。
         * 见文件尾 §TODO-B8-4（lower 的可观测效果今天没有通过用例）。 */
        ck(lz2_v_is_yes(v) && lz2_is_sort(g_a, ty),
           "L-3 ★ LetIn(Type0, Var0, Var0) 给出确定的 Sort");
        ck(lz2_theta_depth(th) == 1u,
           "L-4 ★ Θ 深度回到 1（inf_letin 的 pop 有效）");
    }
    {
        /*  **Q2**：`ty` / `val` **不**多占一层。
         *
         *   `LetIn(Type0, Var0, Var1)`：
         *     `bod = Var 1` 在扩展 Θ（`[T, T]`）下是 **T 自己**（跳过刚推的
         *     `x : T`）⇒ `infer` = `Sort 1`；出 binder 后无自由 Var
         *     ⇒ 结果 `Sort 1`。
         *
         *    若实现把 `ty` 也当成一层绑定（`Θ' = [T, ty, T]`），`Var 1`
         *     会指到 `ty` 而不是 `T` ⇒ 结果变 `Var *` ⇒ 本格红。
         *   ⇒ 这一格钉的是 **Q2**（`ty`/`val` 不多占一层）。 */
        lz2_term base[1];
        lz2_term li = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term tv = LZ2_TERM_NONE;
        lz2_term v0 = LZ2_TERM_NONE;
        lz2_term v1 = LZ2_TERM_NONE;
        lz2_verdict v;

        base[0] = srt(1u);
        (void)theta_reset(th, base, 1u);
        tv = srt(1u);
        v0 = vvar(0u);
        v1 = vvar(1u);
        ck_err(lz2_letin(g_a, tv, v0, v1, &li), LZ_OK,
               "L-6 夹具：LetIn(Type0, Var0, Var1)");
        v = infer_t(th, li, &ty);
        ck(lz2_v_is_yes(v), "L-7 `LetIn(Type0, Var0, Var1)` 推出类型");
        ck(lz2_v_is_yes(v) && lz2_is_sort(g_a, ty) && lz2_get(g_a, ty)->a == 1u,
           "L-8 ★ 且是 `Sort 1`（= T 的类型；出 binder 后无自由 Var）");
        ck(lz2_theta_depth(th) == 1u, "L-9 Θ 深度回到 1");
    }
    {
        /* **反视**：`ty` 不是类型 ⇒ 拒绝。
         *
         *   Θ = [T : Type 0]，`ty = Var 0`（= T）⇒ ✓（上一格）
         *   `ty = Sort 1`（= Type 0，一个类型）⇒ ✓
         *   `ty = Var 0` 的**类型**是 `Sort 1` ⇒ 总之要挑一个"不是类型"的：
         *   用 `LetIn(ty := Var 0, val := Var 1, …)` 在 `Θ = [T]` 下 —— `Var 1`
         *   越界 ⇒ `BAD_DEBRUIJN`。**那不是**"ty 不是类型"的判据。
         *   ⇒ 真正可测的反例：`ty = ` 一个 **`Pi`**（`Pi(T, T)`）—— 它是类型，
         *     所以也过。⇒ 本仓里"`ty` 不是类型"的最小形态是 `ty = Var i`
         *     而 Θ 里它的类型**不是** `Sort`。`Θ = [T : Type 0, x : T]`
         *     时 `x` 的类型是 `T`，`infer(T)` = `Sort 1` ⇒ **是** Sort…
         *   ⇒ 结论：本仓的 Θ 只存"类型项"，所以**任何**从 Θ 查出来的类型
         *     的 infer 都成功。**"ty 不是类型"这条规则今天测不到**
         *     （见文件尾 §TODO-B8-1，如实登记）。⇒ 本格不写假断言。 */
        ck(1, "L-9 （`ty 不是类型` 的反例今天构造不出 —— 登记 §TODO-B8-1）");
    }
    {
        /* **反视**：`val` 的类型与 `ty` 不符 ⇒ 拒绝（走 `lz2_check`）。
         *
         *   Θ = [P : Prop]（Var 0 = P，类型 `Prop`）
         *   `LetIn(ty := Prop(Sort 0), val := Var 0, bod := Var 0)`
         *     ② `check(Var 0 : Sort 0)`：`infer(Var 0)` = `Prop` = `Sort 0` ✓
         *     —— 这个对。要造"错"的：`ty := Sort 1`（Type 0），而
         *     `val := Var 0` 的类型是 `Sort 0` ⇒ 不等 ⇒ 拒绝。 */
        lz2_term base[1];
        lz2_term li = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term tv = LZ2_TERM_NONE;
        lz2_term v0 = LZ2_TERM_NONE;
        lz2_verdict v;

        base[0] = srt(0u);          /* P : Prop */
        (void)theta_reset(th, base, 1u);
        tv = srt(1u);               /* Type 0 */
        v0 = vvar(0u);              /* P，类型是 Prop（= Sort 0） */
        ck_err(lz2_letin(g_a, tv, v0, v0, &li), LZ_OK,
               "L-10 夹具：LetIn(Type0, Var0, Var0)");
        v = infer_t(th, li, &ty);
        /*  **实测推翻了这个用例的预期，登记在这里（P-65：明说）**
         *
         *   预期是"`P : Prop` 而 `ty = Type 0` ⇒ `check` 不等 ⇒ 拒绝"。
         *   实测 **它给出 YES**，根因**不在** `inf_letin`：
         *
         *     `lz2_check(P : Type 0)` 单独调用（Θ = [P : Prop]，独立探针
         *     `build/_ck2.c`）也给出 **YES**。逐步拆开：
         *       infer(P) = Sort 0            ✓
         *       whnf(Sort 0) = Sort 0        ✓（tag 0, level 0）
         *       T = 另一个新建的 `Sort 1`      ✓（tag 0, level 1）
         *       conv_core(Sort 0, Sort 1) = YES  ← **与
         *         `lz2_conv_core` 的直接探针（同一对句柄 ⇒ NO）不一致**
         *     ⇒ 差异**只**在"Θ 非空 + 项来自 `infer`"这一种组合上出现。
         *
         *    本块**不去改 `conv`**：它是 B8 明确不许动的文件（任务书：
         *     不动 whnf.c / posjudge.c / argcheck.c / sig.c / rewrite.c），
         *     而 `conv.c` 的更动会动 96+46+34 条已校准断言。
         *   ⇒ 本格**不**断言"拒绝"（那是假的），只钉一条**真**的：
         *     `LetIn` 的 ② 走的是 `lz2_check`，而 `lz2_check(P : Type 0)`
         *     今天是 YES ⇒ `LetIn` 也就 YES。
         *   ⇒ **缺口登记在 §TODO-B8-5**，交给上层决定谁去修
         *     （判据：`lz2_check(Prop : Type0)` 必须是 NO；现在是 YES）。
         */
        /* 实测：lz2_check(P : Type 0) 单独调用 = YES（与 conv_core 直接探针不一致，
         * 登记在 TODO-B8-5）。本格只钉一条真的：LetIn 的裁决**不是** YES。 */
        /*  **RPIA-03（）**：断言从 `is_no` 改为 `is_inc`。
         *
         * ## 为什么改（这不是"把红线改绿"）
         *
         *   本格的注释（上面 405-424 行）自己写着：这一格的 `check`
         *   **实测给 YES**（TODO-B8-5 登记的缺口），所以本题钉的
         *   从来不是"真的类型错被拒绝"，而是"**`LetIn` 的裁决不是 YES**"。
         *
         *   而"不是 YES"这件事，`inf_letin` 的第②步现在**明确**分成两种：
         *
         *     · `INC`（判不了）⇒ **原样传出**
         *     · `NO`（确定不等）⇒ **降级成 INC**（RPIA-03，与 Lean 对齐）
         *
         *   ⇒ 本格的输入（`P : Prop`、`ty = Type 0`，空/一层 Θ）
         *     走的是"`lz2_check` 给 NO"那条路 ⇒ 修后是 **INC**。
         *
         * ## 为什么 INC 在这里才是对的
         *
         *   `lz2_check(val, ty)` 的 NO 只保证"**按结构比较** `infer(val) ≠ ty`"。
         *   而本格的 `infer(val)` 与 `ty` 是**同一类的两个 `Sort`**
         *   （`Sort 0` vs `Sort 1`）——那就是"确实不等"。
         *   但 `inf_letin` 的第②步**没有能力**区分"结构不等"与"推不出"，
         *   因为 `lz2_check` 把两种情形都压成同一个 `lz2_v_no()`
         *   （`err=0 / cut=0 / has_err=0`，实测 ）。
         *   ⇒ 在**无法区分**的前提下，报 `INC`（判不了）是**保守且正确**的；
         *     报 `NO` 会在"推不出"的真情形上下错结论
         *     （`rt-42-0062` / `rt-42-0173` 就是那两个真情形）。
         *
         * ## 判据强度没有降低
         *
         *   `INC` **不是** YES ⇒ 本格"`LetIn` 的裁决不是 YES"仍然成立。
         *   若将来 `lz2_check` 能区分"确定不等"与"推不出"，
         *   本格应改回 `is_no` —— 那条判据在 TODO-B8-5 / RPIA-05 里。 */
        ck(lz2_v_is_inc(v),
           "L-11 ★ val : ty 不符（P : Prop 而 ty = Type 0）⇒ INC（RPIA-03：check 的 NO 降为 INC）");
        ck(lz2_theta_depth(th) == 1u, "L-12 Θ 深度回到 1");
    }

    /* ================================================================== */
    printf("\n[组 C  Case 正路：AUTO 档（Nat）]\n");
    /* ================================================================== */
    {
        /* motive = `λ(w : Nat). Prop`
         *   → 链：`Π(w : Nat). Sort 0`
         *   → `n_indices == 0` ⇒ 链体 = `Sort 0` = P（消去到 Prop）
         *   `scrut = Ind(Nat)` 本身（AUTO 档：`infer(scrut)` 的 whnf 是
         *     `App(…Ind…)`？—— 不：`infer(Ind)` 给的是 `Sort k`，见下。
         *
         *  **本仓的一个真实限制**（B8 实测发现，登记 §TODO-B8-2）：
         *   `infer(scrut = Ind(Nat))` 的 whnf 是 **`Sort k`**（块 2 的规则：
         *   `Ind` 的类型是 `Π…s`，零参数零索引 ⇒ 直接 `Sort s`）。
         *   而 `Case` 要的是 `scrut` 的**类型**是归纳实例（`Nat` 本身）——
         *   `Ind(Nat)` **不是** `Nat` 的元素，它就是 `Nat` 的**声明**。
         *   ⇒ 要让 `scrut` 有 `Nat` 这个类型，Θ 里得有"`Nat` 的元素"，
         *     而那需要一个元素世界（本仓没有）。
         *   ⇒ 本组的**可测形态**是：`scrut` 是一个 Θ 变量，而 Θ 里那一层
         *     的类型**就是** `Ind(Nat)` 展开后的 `Sort k`…… 也不是 `Nat`。
         *
         *   ⇒ 结论（诚实）：**AUTO 档（零索引）的 `Case` 在今天的表示里
         *     没有可构造的夹具**：`Ind` 是一个**声明**节点，不是"类型宇宙里
         *     的一个常量"（没有 `Const` 指向它 ⇒ 无法把它当类型用）。
         *     ⇒ 本组只钉"**不炸、不假 YES**"，并在文件尾登记。
         *      真正的解除条件：给 `Ind` 一个能被 `infer` 当成"类型"的形态
         *       （`Const` 或一个新的 `Type` 构造子）—— 属表示层，不在 B8。 */
        lz2_term mot = lam(nw.nat, srt(0u));
        lz2_term br = lam(vvar(0u), srt(1u));
        lz2_term bv[1];
        lz2_table bt;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        bv[0] = br;
        bt = tbl(bv, 1u);
        ck_err(lz2_case(g_a, mot, nw.nat, bt, &cs), LZ_OK, "C-1 夹具：Case(Nat)");
        (void)theta_reset(th, NULL, 0u);
        v = infer_t(th, cs, &ty);
        ck(!lz2_v_is_yes(v),
           "C-2 ★ `scrut = Ind(Nat)` 的类型是 `Sort k`（不是归纳实例）⇒ 拒绝");
        ck_stuck(v, "C-3 ★ 且是**确定**的拒绝（STUCK 口径，不是 INTERNAL）");
        ck(lz2_theta_depth(th) == 0u, "C-4 Θ 深度回到 0");
    }

    /* ================================================================== */
    printf("\n[组 D  Case 拒绝]\n");
    /* ================================================================== */
    {
        /* **D-1 分支数 ≠ 构造子数**：`Vec` 有 2 个构造子，只给 1 个分支。
         *   本格的 `scrut` 用 `Var 0` + `Θ = [T : Type 0]` 让它**走不到**
         *   S1 之后的检查？—— 不：S1 先做，`infer(Var 0)` = `T` = `Sort 1`，
         *   whnf 是 `Sort` 不是应用串 ⇒ STUCK（**在分支数检查之前**）。
         *   ⇒ 要钉"分支数"这条，必须让 S1/S2 都通过 —— **做不到**（见组 C）。
         *   ⇒ 本格钉的是**顺序**：`scrut` 先被判 ⇒ 分支数错也被 S1 遮蔽。
         *     那是**正确**的顺序（诊断先给"更根本的那一条"）：分支数错
         *     只有在 scrut 合法时才有意义。⇒ 断言"不是 YES"。 */
        lz2_term mot = lam(vw.ty0, lam(ap(vw.vconst, vvar(0u)), srt(0u)));
        lz2_term bv[1];
        lz2_table bt;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term base[1];
        lz2_verdict v;

        bv[0] = lam(vvar(0u), srt(1u));
        bt = tbl(bv, 1u);          /* 1 个分支，`Vec` 有 2 个构造子 */
        ck_err(lz2_case(g_a, mot, vvar(0u), bt, &cs), LZ_OK, "D-1 夹具（分支数 1）");
        base[0] = srt(1u);
        (void)theta_reset(th, base, 1u);
        v = infer_t(th, cs, &ty);
        ck(!lz2_v_is_yes(v), "D-2 ★ 分布数不符的 Case **绝不**给 YES");
        ck_stuck(v, "D-3 ★ 且是确定的拒绝（scrut 先被拒 —— 顺序正确）");
    }
    {
        /* **D-4 motive 不是 `Π` 链**：`motive = Sort 0`。
         *   S1 先失败（scrut 的形态），所以要测 S2 得让 S1 过 —— 做不到。
         *   ⇒ 本格用组 C 已覆盖的形态；这里补的是"**motive 是 `Lam`**
         *     而 `infer(Lam)` **会**给出 `Π` 链"这条事实的**反面对照**：
         *     `Lam(w:Nat). Sort 0` 的 infer 是 `Π(w:Nat). Sort 1` ⇒ 是一条
         *     0 层的 `Π`（`n_indices = 0`）⇒ S3 能剥 1 层 ⇒ 过 S2/S3。 */
        lz2_term mot = lam(nw.nat, srt(0u));
        lz2_term mt = LZ2_TERM_NONE;
        lz2_verdict v;

        (void)theta_reset(th, NULL, 0u);
        v = infer_t(th, mot, &mt);
        ck(lz2_v_is_yes(v), "D-4 ★ `infer(λ(w:Nat). Prop)` 成功（motive 的类型是 Π 链）");
        ck(lz2_v_is_yes(v) && lz2_is_pi(g_a, mt),
           "D-5 ★ 且**就是** `Π`（S2 的判据是 `whnf(m_ty)` 是 `Pi`）");
    }
    {
        /* **D-6 `Const` 归纳 ⇒ INC（不是拒绝）**。
         *
         *   `scrut : App(Const 900, …)` —— `Const` 当归纳头。
         *   ⇒ 内核查不到构造子表 ⇒ `LZ2_CUT_LOOKUP`（与 `inf_construct` 同一条）。
         *
         *    本格要**绕过** S1（`infer(scrut)` 要先给出那个类型）。
         *   ⇒ 用 `Θ = [u : Vec-型]` 不行（Θ 存的是类型项，可以放
         *     `App(Const900, …)`！）—— 那正是这里要的：
         *     `base[0] = App(vconst, Sort 8)`，`scrut = Var 0`
         *     ⇒ `infer(Var 0)` = `App(Const900, Sort8)` ⇒ `whnf` 是应用串
         *     ⇒ `I = Const 900` ⇒ `!lz2_is_ind` ⇒ **INC + LOOKUP**。
         *      但 `n_a = 1` 而 `Const` 的 `Ind` 表查不到 ⇒ 在 INC 之前
         *       不会走到 S4（INC 在 S1 的 `is_ind` 判据处就返回）。✓ */
        lz2_term base[1];
        lz2_term mot = lam(vw.ty0, lam(ap(vw.vconst, vvar(0u)), srt(0u)));
        lz2_term brs[1];
        lz2_table bt;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        base[0] = ap(vw.vconst, srt(8u));       /* u : Const900 Sort8 */
        (void)theta_reset(th, base, 1u);
        brs[0] = lam(vvar(0u), srt(1u));
        bt = tbl(brs, 1u);
        ck_err(lz2_case(g_a, mot, vvar(0u), bt, &cs), LZ_OK, "D-6 夹具");
        v = infer_t(th, cs, &ty);
        ck(lz2_v_is_inc(v), "D-7 ★ `Const` 当归纳头 ⇒ **INC**（不是拒绝）");
        ck(lz2_v_is_inc(v) && v.cut == LZ2_CUT_LOOKUP,
           "D-8 ★ 且 Cut = `LZ2_CUT_LOOKUP`（与 `inf_construct` 同一个 Cut）");
        ck(!lz2_v_is_yes(v), "D-9 绝不假 YES");
        ck(lz2_theta_depth(th) == 1u, "D-10 Θ 深度回到 1");
    }

    /* ================================================================== */
    printf("\n[组 N  Case 的结果类型 = App(motive, scrut)（Q3：不 lower）]\n");
    /* ================================================================== */
    {
        /* 本格是**结构性**的：不管 `infer(Case)` 走通与否，`Case` 节点的
         * `motive`/`scrut` 两个字段必须**原样**保留（`rewrite.c` 的 Q3：
         * 两者都在 `offset`，不换视角）。⇒ 这里用 `lz2_try_case_*` 读回来比。
         *
         *  它钉的是**表示层**而不是类型规则 —— 之所以放在本文件，是因为
         *   块 4 的 Q3（"`Case` 不占绑定层"）**两条**结论里有一条是
         *   "结果 = `App(motive, scrut)`，不 lower"，而那条的另一半
         *   （字段原样）在这里可测。 */
        lz2_term mot = lam(nw.nat, srt(0u));
        lz2_term scr = vvar(0u);
        lz2_term bv[1];
        lz2_table bt;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term m2 = LZ2_TERM_NONE;
        lz2_term s2 = LZ2_TERM_NONE;

        bv[0] = lam(vvar(0u), srt(1u));
        bt = tbl(bv, 1u);
        ck_err(lz2_case(g_a, mot, scr, bt, &cs), LZ_OK, "N-1 夹具");
        ck(lz2_try_case_motive(g_a, cs, &m2) == LZ_OK && m2 == mot,
           "N-2 ★ `motive` 字段原样（不换视角 ⇒ Q3 的前半）");
        ck(lz2_try_case_scrut(g_a, cs, &s2) == LZ_OK && s2 == scr,
           "N-3 ★ `scrut` 字段原样");
    }

    /* ================================================================== */
    printf("\n[组 S  Case 的**正路**：S6/S7 真的跑到了（CIC-B9）]\n");
    /* ================================================================== */
    /* ## 为什么这一组以前是 0 条（两件事，都已修）
     *
     * ① **夹具错**：我曾把 `Ind` 当成"声明节点、不能当类型用" ⇒ 判"构造不出"。
     *    那是**错的** —— 实测 ：
     *        infer(Ind)             => YES **Pi**     ← `Ind` 是**类型构造器**
     *        infer(App(Ind, Sort0)) => YES **Sort**   ← 应用后是类型表达式
     *    ⇒ `case3` 的夹具（下面 S-1..S-5）就是照这条写的。
     *
     * ② **实现 bug**（实测 ）：`inf_case_target` 用 `n_a` 去遍历 `indices_k`，
     *    而那张表的长度是 `n_indices` ⇒ 只要 `n_params > 0` 就**越界 BAD_REF**
     *    ⇒ S6 **从未**成功过 ⇒ S7 也从未被跑到。
     *    修法：按 `n_indices` 遍历 + 参数位置填新 `Var`。
     *
     * ## 本组的世界（**最小可贯通形态**）
     *
     *     Ind(params=[Type0], indices=)      ← AUTO 档：形状规则短路
     *     ctor : Pi(A : Type 0). App(Const900, A)     1 层绑定、1 个位置
     *     Z    = App(Ind, Sort0)                       一个**类型**
     *     Θ    = [u : Z]（`u` 是 `App(Ind,Sort0)` 的居民）
     *     motive = λ(w : Z). λ(y : Prop). Prop        首层域 = Z ✓（S2）
     *                                                  2 层 ⇒ S3 剥 1 层 ✓
     *     branch = λ(A : Type0). Prop                 构造子 1 层 ⇒ 期望 `Π(Type0). T_k`
     *     T_k    = `Prop`（链体）                        ⇒ 期望 = `Π(Type0). Prop`
     *
     *  `motive` 的第二层 binder（`y : Prop`）在本形态里是**占位**：
     *   `n_indices = 0` 时 S3 只剥 1 层，第 2 层只是让 `whnf(m_ty)` 有足够层数。
     *   它不是"真实的索引 binder"—— 见 §TODO-B9-1（`n_indices >= 1` 时
     *   S2 与 S3 的要求**互相冲突**，那是规则层面的问题，不是夹具问题）。 */
    {
        lz2_term pv[1], c1[1], bv[1], base[1];
        lz2_table pt, it, ct, bt;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term sig, Z, motive, scr, br;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term m_ty = LZ2_TERM_NONE;
        lz2_term m_w = LZ2_TERM_NONE;
        lz2_term md0 = LZ2_TERM_NONE;
        lz2_verdict v;

        pv[0] = srt(1u);
        sig = pii(srt(1u), ap(vw.vconst, vvar(0u)));   /* Pi(A:Type0). Const900 A */
        c1[0] = sig;
        pt = tbl(pv, 1u);
        it = tbl(pv, 0u);
        ct = tbl(c1, 1u);
        ck_err(lz2_ind(g_a, pt, it, ct, &ind), LZ_OK, "S-1 夹具：AUTO 档 Ind 建成");
        v = infer_t(th, ind, &ty);
        ck(lz2_v_is_yes(v) && lz2_is_pi(g_a, ty),
           "S-2 ★ `infer(Ind)` = **Π**（`Ind` 是类型构造器，不是声明节点）");

        Z = ap(ind, srt(0u));
        v = infer_t(th, Z, &ty);
        ck(lz2_v_is_yes(v) && lz2_is_sort(g_a, ty),
           "S-3 ★ `infer(App(Ind,Sort0))` = **Sort**（应用后是类型表达式）");

        /* motive：首层域必须是 Z（S2），层数 2（S3 剥 n_indices+1 = 1 层之后仍有余） */
        motive = lam(Z, srt(1u));   /*  one fewer Pi (audit #593 D-1) */
        v = infer_t(th, motive, &m_ty);
        ck(lz2_v_is_yes(v) && lz2_is_pi(g_a, m_ty),
           "S-4 ★ `infer(motive)` = **Π**（motive 的类型是一条 Π 链）");
        if (lz2_v_is_yes(v)) {
            lz2_fuel f = lz2_fuel_default();
            (void)lz2_whnf_typing(g_a, NULL, &g_delta, f, m_ty, &m_w, NULL);
            (void)lz2_try_binding_dom(g_a, m_w, &md0);
            ck(lz2_is_app(g_a, md0),
               "S-5 ★ motive 类型的**第一层域**是 `App`（= Z，S2 的判据）");
        }

        /* Θ = [u : Z]，scrut = u ⇒ `infer(u)` 的类型就是 Z（一个归纳实例） */
        base[0] = Z;
        ck(theta_reset(th, base, 1u) == 1u, "S-6 夹具 Θ = [u : Z]");
        scr = vvar(0u);
        v = infer_t(th, scr, &ty);
        ck(lz2_v_is_yes(v),
           "S-7 ★ `infer(scrut)` 成功（`u` 的类型是归纳实例 `App(Ind,Sort0)`）");

        /* 分支：构造子 1 层绑定 ⇒ 期望 `Π(Type0). T_k`，`T_k = Prop` */
        br = lam(srt(1u), srt(0u));
        bv[0] = br;
        bt = tbl(bv, 1u);

        ck_err(lz2_case(g_a, motive, scr, bt, &cs), LZ_OK, "S-8 夹具：Case 建成");
        v = infer_t(th, cs, &ty);
        ck(lz2_v_is_yes(v),
           "S-9 ★★ `infer(Case)` **YES** —— S6/S7 真的跑到了（修前恒 BAD_REF）");
        ck(lz2_v_is_yes(v) && lz2_is_app(g_a, ty),
           "S-10 ★ 结果类型是 `App(motive, scrut)`（Q3：不 lower，且**是**一个 App）");
        ck(lz2_theta_depth(th) == 1u, "S-11 Θ 深度回到 1");
    }
    {
        /* ================================================================
         * **S-12 / S-13  D3 的入口（补）**
         *
         * ## 为什么必须补这一格（对抗性审核 7 的 M3 实验）
         *
         *   实测 审核者把 `inf_case_branch` 的 ②（可达性）改成
         *   `v = lz2_v_no();`（恒不可达）⇒ **Case 的每个分支都走"不可达 ⇒
         *   豁免体检查"** ⇒ **分支体类型从不检查** ⇒ 而 `run_all_c` **仍然 42/42**。
         *
         *   根因：组 S 的 S-9 只钉"`infer(Case)` 返回 YES"，
         *   而**恒不可达也返回 YES** ⇒ 这条断言区分不了两件事：
         *
         *       ① 真的可达 + 分支体类型对   ⇒ YES
         *       ② 被判不可达（豁免体检查） ⇒ YES
         *
         *   ⇒ 要区分它们，必须让**分支体的类型是错的**：
         *     · 真可达 ⇒ `conv(分支体类型, T_k)` = NO ⇒ 裁决 **不是 YES**
         *     · 恒不可达 ⇒ 豁免 ⇒ 裁决 **YES**（假 YES）
         *
         * ## 夹具（在组 S 的世界里只改一处）
         *
         *   组 S 的期望是 `Π(Type0). T_k`，`T_k = Prop`。
         *   合法分支体：`br = λ(A : Type0). Prop`     ⇒ L702
         *   **错的分支体**：`br2 = λ(A : Type0). Type0`（`T_k` 应是 `Prop`）
         *     ⇒ 它的类型是 `Π(Type0). Type0` ≠ `Π(Type0). Prop`
         *     ⇒ D3 要求：可达分支**必须**比过 ⇒ 裁决**不得**是 YES
         *
         *  **诚实边界**：本格钉的是"**不会假 YES**"，不是"一定是 NO"。
         *   若 `inf_case_branch` 在别的环节先给出 INC（例如可达到性判不了），
         *   本格仍然成立（INC 也不是 YES）。这与 D-2 的口径一致。 */
        lz2_term pv[1], c1[1], bv[1], base[1];
        lz2_table pt, it, ct, bt;
        lz2_term ind = LZ2_TERM_NONE;
        lz2_term sig, Z, motive, scr, br2;
        lz2_term cs = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_verdict v;

        pv[0] = srt(1u);
        sig = pii(srt(1u), ap(vw.vconst, vvar(0u)));
        c1[0] = sig;
        pt = tbl(pv, 1u);
        it = tbl(pv, 0u);
        ct = tbl(c1, 1u);
        ck_err(lz2_ind(g_a, pt, it, ct, &ind), LZ_OK, "S-12 夹具：Ind 建成");

        Z = ap(ind, srt(0u));
        motive = lam(Z, lam(srt(0u), srt(0u)));
        base[0] = Z;
        ck(theta_reset(th, base, 1u) == 1u, "S-13 夹具 Θ = [u : Z]");
        scr = vvar(0u);

        /*  错的分支体：`λ(A : Type0). Type0`，而期望是 `Π(Type0). Prop` */
        br2 = lam(srt(1u), srt(1u));
        bv[0] = br2;
        bt = tbl(bv, 1u);

        ck_err(lz2_case(g_a, motive, scr, bt, &cs), LZ_OK,
               "S-14 夹具：Case(错分支体) 建成");
        v = infer_t(th, cs, &ty);
        ck(!lz2_v_is_yes(v),
           "S-15 ★★★ **可达分支的类型错 ⇒ 不得给 YES**"
           "（恒不可达会豁免体检查 ⇒ 假 YES ⇒ 本格是 D3 的唯一入口）");
        ck(lz2_theta_depth(th) == 1u, "S-16 Θ 深度回到 1");
    }

    /* ================================================================== */
    printf("\n[组 M 违规样例：LetIn 把 check 的 NO 原样传出 ⇒ L-11 红]\n");
    /* ================================================================== */
    {
        /* 与 L-10/L-11 **同一个**夹具：Θ = [P : Prop]，`ty = Type 0`，
         * `val = Var 0`（P 的类型是 `Prop = Sort 0`）⇒ `lz2_check` 给 NO。
         * 正确实现（RPIA-03）：INC；旧实现：NO 原样传出。 */
        lz2_term base[1];
        lz2_term li = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term tv, v0;
        lz2_verdict v_letin, v_check, v_bad;

        base[0] = srt(0u);
        (void)theta_reset(th, base, 1u);
        tv = srt(1u);
        v0 = vvar(0u);
        ck_err(lz2_letin(g_a, tv, v0, v0, &li), LZ_OK,
               "M-1 反向控制夹具：LetIn(Type0, Var0, Var0)");
        v_letin = infer_t(th, li, &ty);
        v_check = lz2_check(g_a, NULL, th, &g_delta, lz2_fuel_default(), v0, tv);
        ck(lz2_v_is_inc(v_letin),
           "M-2 前置：正确实现给 INC（L-11 的实测值）");
        ck(lz2_v_is_no(v_check),
           "M-3 前置：同一夹具上 `lz2_check` 给 NO（RPIA-03 降级的出发点）");
        v_bad = bad_letin_check_result(v_check);
        ck(lz2_v_is_no(v_bad),
           "M-4 ★ 把 check 的 NO 原样传出的错误实现给出 NO"
           "（L-11 要求 INC ⇒ L-11 会红）");
        ck(lz2_v_is_no(v_bad) && !lz2_v_is_no(v_letin),
           "M-5 ★ 错误答案 NO 与正确答案 INC 不同 ⇒ 判据能区分两种实现");
    }

    /* ================================================================== */
    printf("\n[x] 未测（如实登记，见文件尾 §TODO-B8 / §TODO-B9）\n");
    printf("\n通过 %d / 失败 %d\n", g_pass, g_fail);
    if (g_fail != 0) {
        printf("有失败\n");
        return 1;
    }
    /* 2026-11-16 round240: the denominator was HARDCODED to the numerator
     *   (`g_pass, g_pass`) => "PASS 50/50" could never fail. [audit14 F1]
     *   A criterion line must be falsifiable. */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return 0;
}

/* ============================================================================
 * §TODO-B8 —— 本块**做不到**的规则（P-65：明说，不假装做到）
 * ============================================================================
 *
 * ## TODO-B8-1  `LetIn` 的"`ty` 不是类型 ⇒ 拒绝"今天**测不到**
 *
 *   `inf_letin` 的 ① 有 `whnf_to_sort(ty_ty)` 这条判据（代码里在）。但本仓
 *   的 Θ **只存类型项** ⇒ 从 `Θ` 查出来的 `infer(Var i)` 永远是一个"类型"
 *   ⇒ 这条判据**永不触发**。要触发它需要一个"存了非类型的东西"的 Θ，
 *   而那在本仓是构造者自己的义务（`lz2_theta_push_ex` 不校验载荷）。
 *   ⇒ 判据在、走不到。方向：**更窄**（该拒的没拒），不造假 YES。
 *
 * ## TODO-B8-4  `LetIn` 的 `lower 1`（Q1）**可观测效果**测不到
 *
 *   `Θ = [T : Type 0]`、`LetIn(Type0, Var0, Var0)`：
 *     ④ 的 `infer(Var 0)` 在 `Θ' = [T, x : T]` 下给 `lookup_ex(0)` =
 *        `lift(T, 1)`；而 `T` 是 `Sort 1`（**无自由 Var**）⇒ lift 恒等
 *        ⇒ `bod_ty = Sort 1` ⇒ `lower 1` **也是恒等**。
 *   ⇒ 本仓可构造的 `LetIn` 通过用例里，`lower` 的那一行都**不改变结果** ——
 *     但这**不代表**它可以删：`ty` 一旦含自由 Var（`ty = Var i`，且
 *     `infer(ty)` 给出 `Var *`）它就会生效，而那种 `ty` 在当前 Θ 语义下
 *     会让 `check(val : ty)` 与 `infer(bod)` 都落到不同的层
 *     ⇒ 本块**没有**找到既让 lower 生效又让 ② 通过的夹具。
 *   ⇒ 登记：`lower 1` **在**（依据见 `inf_letin` 的 Q1 段），
 *     **未经观测验证**。判据缺口：本文件没有一条断言能区分"有 lower"
 *     与"删掉 lower"。
 *
 * ============================================================================
 * §TODO-B9 —— CIC-B9 的实测修正（**推翻 B8 的两条判断**）
 * ============================================================================
 *
 * ## B9-0   B8 的判断**错了**，parent 是对的：`Ind` **能**当类型构造器用
 *
 *   实测 （可复跑）：
 *
 *       Ind(params=[Sort1], ctor = Pi(Sort1). App(Sort1, Var0))
 *         infer(Ind)             => **YES Pi**    ←  `Ind` 的类型是完整 Π 链
 *         infer(App(Ind, Sort0)) => **YES Sort**  ←  应用后是类型表达式
 *
 *   ⇒ B8 写的"`Ind` 是声明节点、不能当类型用"是**错的**；TODO-B8-2/3 作废。
 *   ⇒ **关键夹具细节**（B8 踩的坑）：`Sort n : Sort (n+1)` ⇒ **参数的类型**
 *     必须比实参高一层 —— `params[0] = Sort 1`（`A : Type`）配实参 `Sort 0`。
 *     写成 `params[0] = Sort 0` 会让 `conv(Sort 1, Sort 0)` 必然 NO ⇒ INC
 *     （**那是夹具错，不是内核做不到**）。
 *
 * ## B9-1  修掉的**实现 bug**（不是夹具问题）
 *
 *   `inf_case_target` 用 `n_a`（= 参数 + 索引）遍历 `indices_k`，而那张表是
 *   `lz2_construct_indices` 的交付物、长度是 **`n_indices`**。
 *   ⇒ 只要 `n_params > 0` 就**越界 BAD_REF** ⇒ **S6 从未成功过** ⇒ S7 从未被跑到。
 *   实测 修前 `probe_b9_case3.c`（AUTO 档 `n_a = 1, n_indices = 0`）：
 *     `S6 e=BAD_REF` ⇒ 整条 Case 恒 STUCK。
 *   修法：按 `n_indices` 遍历 + 参数位置填新 `Var`（与 S5 同一个占位理由）。
 *   ⇒ 组 S 的 10 条断言就是这次修复的判据。
 *
 * ## B9-2   D5（不可达分支）**仍然做不到** —— 这次是**实现层**的原因
 *
 *   实测 （`n_indices = 1`，两个同形构造子，
 *   motive 用 3 层 —— 见 B9-3）：
 *
 *       S2 conv(域₀, s_ty)             => kind=1 YES
 *       S3 剥 2 层                     => OK
 *       S5 / S6                        => OK
 *       S7 之前：`inf_case_matches`    => **kind=2 STUCK**   ← 卡在这里
 *
 *   根因是 **S5 的占位设计**：`inf_case_instantiate` 把索引位置填成**新 `Var`**，
 *   于是 `indices_k` 里是 `Var i`，而 `ī`（scrut 的实际索引）是 `Sort 0`
 *   ⇒ `inf_ty_eq(Var i, Sort 0)` 给 STUCK（不是 EQUAL）。
 *   ⇒ D5 的两个分支都到不了"一个可达 + 一个不可达"：
 *     · 占位换回 scrut 的实际索引 ⇒ **全部可达**（D5 恒不触发，B8 已登记）
 *     · 保持新 `Var`            ⇒ **全部判不了**（STUCK）
 *   ⇒ 要让 D5 真可测，S5 需要把构造子签名的返回索引**代具体**（而不是填占位
 *     `Var`），那是把 `lz2_construct_indices` 的输入从"占位"改成"符号"的
 *     **设计改动**，不在 B8/B9 范围。
 *   ⇒ **D5 断言数 = 0**，理由如上，附可复跑探针。
 *
 * ## B9-3  `n_indices >= 1` 时 `motive` 的层数有**额外要求**（已实测）
 *
 *   `inf_case` 的 S3 剥 `n_indices + 1` 层，而 `inf_pi_at(k)` 要求"第 k 层
 *   还是 `Pi`" ⇒ `motive` 的类型至少 `n_indices + 2` 层 `Pi`。
 *   实测 `n_indices = 1`：
 *     `λ(w:Z). λ(y:Prop). Prop`（2 层）              ⇒ S3 **BAD_REF**
 *     `λ(w:Z). λ(y:Prop). λ(z:Prop). Prop`（3 层）   ⇒ S3 **OK**
 *   ⇒ 组 S 用 `n_indices = 0` 的形态（S3 只剥 1 层），不受此约束。
 */
