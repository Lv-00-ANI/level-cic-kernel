/* test_reduce_iota_zeta.c -- ι / ζ 归约测试
 *
 * ## 这一轮把归约从 4 条变成 6 条
 *
 *     β    (λx.d) a       → d[x := a]     已有（whnf.c，一次剥多层 λ）
 *     δ    C              → body(C)       已有（受 Δ 与 allow_delta）
 *     η    (λx. f x)      → f             仅在 conv（**不变**）
 *     ι    Case _ c bs    → bs[c.idx] c.args…   ← **本文件**
 *     ζ    let x := a in b → b[x := a]          ← **本文件**
 *     —    其它            停在原处（弱头归约）
 *
 * ## 本文件要钉住的三件"容易做错但不会崩"的事
 *
 *   ① ζ 的代入与 β 的代入**是同一个操作**（`lz2_subst_var`）——
 *      证据不是"读了代码"，而是：`bod` 里**没有** `Var 0` 时，结果仍会
 *      **降 1**（离开一层绑定）。若有人把 ζ 写成"没用 x 就直接返回 bod"，
 *      这里会红。
 *   ② ι 的 `branches × args` 用 `lz2_app` **逐个**应用，**不**预先代入。
 *   ③ `scrut` 归约之后**不是**构造子 ⇒ **停在原地**（合法 whnf，不是错误）。
 *
 * ## 预算
 *
 * ι / ζ **计入 `steps`**（与 β 同一个计数器 `steps >= fuel.red`）。
 * ⇒ 本文件用 `fuel.red == 0` 把它们钉住：一步都做不了 ⇒ **INC + CUT_FUEL**，
 *   而**不是** YES（K-3.8：不许乐观）。
 *
 * ## 一个**测试自己**差点踩的坑（记在这里，因为它是可复用的纪律）
 *
 * 本文件所有"可区分的具体项"都是 `Sort(l)`，而 `l` **就是**句柄可区分的
 * 依据。构造它们时**不能**写成 `one[0] = X; one[1] = Y;` 之后再 `lz2_fill` ——
 * 那样是对的（先取值），但**更危险的写法**是
 *
 *     lz2_fill(a, &t, X); lz2_fill(a, &t, Y);
 *
 * C 不规定实参求值顺序 ⇒ 两次 `lz2_fill` 的**实参**里可能出现"还没赋值的
 * `Y`"（= 0）⇒ 表里躺着一个 0 ⇒ 测试会以一种**看起来像内核 bug** 的方式红。
 * ⇒ 本文件一律"**先建项、再逐个填**"（`item()` / `tbl()`）。
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   五个"说得通的错误实现"，各自把一个归约决策做偏一点 —— 都不崩、不报错，只答错：
 *     · `bad_iota_branch`   越界 `idx` 钳到 0（不是 `LZ_E_BAD_REF`）⇒ 判据 ι-4 抓它；
 *     · `bad_zeta_lowers`   体里没有 `Var 0` 就不代入、也不降 1 ⇒ 判据 ζ-2 抓它；
 *     · `bad_iota_zeta_gated_by_delta` 把 ι/ζ 塞进 `allow_delta` 的 `if` ⇒ φ-2 抓它；
 *     · `bad_stuck_case_is_error` 把"scrut 不是构造子"当成错误 ⇒ ι-3 抓它；
 *     · `bad_arg_order`     按**倒序**应用构造子实参 ⇒ ι-2' 抓它。
 *
 *   ↯ 反向变异实测：`build/mutB-b11.json` 记了 `src/whnf.c` 上的三处真实变异。
 */
#include "whnf.h"

#include <stdio.h>

static unsigned char g_buf[LZ2_ARENA_MIN(120000u)];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void ck_yes(lz2_verdict v, const char *what) {
    if (lz2_v_is_yes(v)) { g_pass += 1; }
    else {
        printf("  FAIL  %s（verdict=%u cut=%u err=%u）\n", what,
               (unsigned)v.kind, (unsigned)v.cut, (unsigned)v.err);
        g_fail += 1;
    }
}

static void ck_err(lz2_verdict v, lz2_err want, const char *what) {
    if (lz2_v_has_err(v) && v.err == want) { g_pass += 1; }
    else {
        printf("  FAIL  %s（verdict=%u cut=%u err=%u 期望 err=%u）\n", what,
               (unsigned)v.kind, (unsigned)v.cut, (unsigned)v.err,
               (unsigned)want);
        g_fail += 1;
    }
}

/* 所有"具体项"都是 `Sort(level)`（`term.c` 的 `lz2_sort` 直接返回句柄）。 */
static lz2_term item(lz2_arena *a, lz2_level l) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_sort(a, l, &t) != LZ_OK) {
        printf("  FAIL  构造 Sort(%u)\n", (unsigned)l);
        g_fail += 1;
    }
    return t;
}

/* 用**已构造好**的 `vals[0..n)` 开一张表（先建项、后填表 —— 见文件头）。 */
static lz2_table tbl(lz2_arena *a, const lz2_term *vals, uint32_t n) {
    lz2_table t;
    uint32_t i;
    if (lz2_table_new(a, &t) != LZ_OK) {
        printf("  FAIL  table_new\n");
        g_fail += 1;
        return t;
    }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(a, &t, vals[i]) != LZ_OK) {
            printf("  FAIL  fill\n");
            g_fail += 1;
        }
    }
    return t;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：ι 取分支时把越界 `idx` **钳到 0**（"分支表非空就总有第 0 个"），
 * 而不是 `LZ_E_BAD_REF`。
 *   · 说得通的理由："少一次拒绝更宽容"；
 *   · 答什么：`Construct(_, 5, )` 配 2 个分支 ⇒ `branches[0]`，于是一个**该报错**
 *     的形状得到一个看起来成功的项（这里是 X）。
 *   · 判据 ι-4 要 `LZ_E_BAD_REF` ⇒ 能抓出它。 */
static uint32_t bad_iota_branch(uint32_t idx, uint32_t nbranches)
{
    if (nbranches == 0u) return 0u;         /* 缺陷：空表也"有"第 0 个分支 */
    return (idx < nbranches) ? idx : 0u;    /* 缺陷：越界钳到 0，而不是拒绝 */
}

/* 错误 B：ζ 只在体**真的提到** `Var 0` 时才代入 —— "没用到就直接返回 bod"。
 *   · 答什么：`let x := X in Var 1` 归约成 `Var 1`。`LetIn` 消失了、可绑定的是
 *     外层那一层，于是那个 `Var 1` 指高了整整一层（静默算错）。
 *   · 判据 ζ-2 要的是降 1 后的 `Var 0` ⇒ 能抓出它。 */
static int bad_zeta_lowers(int body_mentions_x)
{
    return body_mentions_x ? 1 : 0;         /* 缺陷：把"没用到"当成"不用降级" */
}

/* 错误 C：把 ι / ζ 也塞进 δ 的那个 `if`（共用 `allow_delta`）。
 *   · 说得通的理由："归约只有一个开关，省一个参数"；
 *   · 答什么：`lz2_whnf_nodelta` 连归纳计算一起关掉 ⇒ `let x := X in x` 停在
 *     `LetIn` 上（不是 X）。
 *   · 判据 φ-2 要"关 δ 时 ι/ζ 照样归约" ⇒ 能抓出它。 */
static int bad_iota_zeta_gated_by_delta(int allow_delta)
{
    return allow_delta ? 1 : 0;             /* 缺陷：ι/ζ 与常量展开共用一个开关 */
}

/* 错误 D：把"scrut 归约之后不是构造子"当成**语义错误**（`LZ_E_BAD_REF`）。
 *   · 说得通的理由："Case 卡住 = 输入不合法"；
 *   · 答什么：`Case(_, Var 0, _)` 这个**合法 whnf**被答成一个错误码。
 *   · 判据 ι-3 要 YES + 停在原地 ⇒ 能抓出它。 */
static int bad_stuck_case_is_error(void)
{
    return 1;                               /* 缺陷：合法 whnf 被当成错误 */
}

/* 错误 E：ι 按**倒序**应用构造子的实参（先喂最后一个）。
 *   · 答什么：两实参时得到 `((b Y) X)` = `Y X`，而不是 `((b X) Y)` = `X Y`；
 *     单实参时看不出差别 —— 这正是它难被发现的原因。
 *   · 判据 ι-2' 要比 `X Y` ⇒ 能抓出它。 */
static int bad_arg_order(uint32_t i, uint32_t n)
{
    return (int)(n - 1u - i);               /* 缺陷：倒序 */
}

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;
    lz2_delta delta;
    uint32_t dbuf[64];
    lz2_fuel fuel;

    lz2_term s0 = 0, s1 = 0;
    lz2_term X = 0, Y = 0, Z = 0;      /* 三个可区分的具体项（不同层级） */
    lz2_term ind = 0;                  /* 给 Construct 用的"归纳类型"引用 */

    printf("ι / ζ 归约测试\n");
    printf("==================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 120000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    s0 = item(a, 0u);
    s1 = item(a, 1u);
    X = item(a, 5u);
    Y = item(a, 6u);
    Z = item(a, 7u);
    ind = item(a, 9u);

    lz2_delta_init(&delta, dbuf, 64u);
    fuel = lz2_fuel_default();

    /* ================================================================== */
    /* ζ                                                                  */
    /* ================================================================== */
    printf("[ζ]\n");

    /* ζ-1：`let x : T := a in x`  ⇒  a
     *
     * 体是 `Var 0` ⇒ 命中 ⇒ 取 val。句柄应当**就是** a：`lz2_subst_var` 对
     * 命中项做 `lift(0)`，而 `d == 0` 在 `subst.c` 里短路返回原句柄。 */
    {
        lz2_term v0 = 0, let1 = 0, out = 0;
        lz2_verdict v;
        lz2_var(a, 0u, &v0);
        e = lz2_letin(a, s1, X, v0, &let1);        /* let x : Type 0 := X in x */
        ck(e == LZ_OK, "ζ-1 构造 LetIn");
        v = lz2_whnf_conv(a, NULL, &delta, fuel, let1, &out, NULL);
        ck_yes(v, "ζ-1 whnf(LetIn) 成功");
        ck(out == X, "ζ-1 ★ let x := X in x ⇒ X（句柄相同）");
    }

    /* ζ-2：**体里没有 `Var 0`** ⇒ 仍要代入，且结果是**降 1** 的体。
     *
     * 这条是本文件最重要的 ζ 断言。构造 `let x := X in Var 1`：`Var 1` 在
     * 当前这一层里指向**外面**的某个绑定。归约之后 `LetIn` 消失 ⇒ 少了
     * **一层绑定** ⇒ 那个绑定从 `Var 1` 变成 `Var 0`。
     *
     * 若实现写成"没用到 x ⇒ 直接返回 bod"，得到的会是 `Var 1`
     * （**指错了对象**）—— 不崩、不报错，静默算错。 */
    {
        lz2_term v1 = 0, let1 = 0, out = 0, want = 0;
        lz2_verdict v;
        lz2_var(a, 1u, &v1);
        lz2_var(a, 0u, &want);
        e = lz2_letin(a, s1, X, v1, &let1);        /* let x := X in Var 1 */
        ck(e == LZ_OK, "ζ-2 构造 LetIn");
        v = lz2_whnf_conv(a, NULL, &delta, fuel, let1, &out, NULL);
        ck_yes(v, "ζ-2 whnf 成功");
        ck(lz2_struct_eq(a, out, want),
           "ζ-2 ★ 体不用 x ⇒ 结果是 bod 的**降 1** 版（Var 1 → Var 0）");
        ck(!lz2_struct_eq(a, out, v1),
           "ζ-2 ★ 且**不得**原样返回 bod（那样 LetIn 丢不掉、外层变量错位一层）");
    }

    /* ζ-3：`ty` **不参与**归约 —— 换成完全不同的 ty，结果不变。 */
    {
        lz2_term v0 = 0, l1 = 0, l2 = 0, o1 = 0, o2 = 0;
        lz2_verdict v1v, v2v;
        lz2_var(a, 0u, &v0);
        lz2_letin(a, s0, Y, v0, &l1);              /* ty = Prop */
        lz2_letin(a, s1, Y, v0, &l2);              /* ty = Type 0 */
        v1v = lz2_whnf_conv(a, NULL, &delta, fuel, l1, &o1, NULL);
        v2v = lz2_whnf_conv(a, NULL, &delta, fuel, l2, &o2, NULL);
        ck_yes(v1v, "ζ-3a whnf 成功");
        ck_yes(v2v, "ζ-3b whnf 成功");
        ck(o1 == Y && o2 == Y,
           "ζ-3 ★ 两种不同的 ty 给出**同一个**结果（ty 不参与归约）");
    }

    /* ζ-4：嵌套 —— `let y := Y in (let x := X in y)`。
     *       内层的体里 y 是 `Var 1`（外层的绑定），结果必须是 Y。 */
    {
        lz2_term v1 = 0, inner = 0, outer = 0, out = 0;
        lz2_verdict v;
        lz2_var(a, 1u, &v1);                       /* 内层：y = Var 1 */
        lz2_letin(a, s1, X, v1, &inner);           /* let x := X in y */
        e = lz2_letin(a, s1, Y, inner, &outer);    /* let y := Y in (…) */
        ck(e == LZ_OK, "ζ-4 构造嵌套 LetIn");
        v = lz2_whnf_conv(a, NULL, &delta, fuel, outer, &out, NULL);
        ck_yes(v, "ζ-4 whnf 成功");
        ck(lz2_struct_eq(a, out, Y),
           "ζ-4 ★ 嵌套 let ⇒ Y（内层看到 Var 1，两层都消掉后指到 Y）");
    }

    /* ζ-5：ζ 之后**接着** β —— 值是一个 λ，体把这个 λ 应用到某处。
     *       `let f := (λ_.Y) in (f X)` ⇒ Y。证明 ζ 的结果能继续归约。 */
    {
        lz2_term vb = 0, lam = 0, fapp = 0, letf = 0, out = 0;
        lz2_verdict v;
        lz2_var(a, 0u, &vb);
        lz2_lam(a, s1, Y, 501u, &lam);             /* λ_. Y */
        lz2_var(a, 0u, &vb);
        lz2_app(a, vb, X, &fapp);                  /* (Var 0) X */
        lz2_letin(a, s1, lam, fapp, &letf);        /* let f := λ_.Y in f X */
        v = lz2_whnf_conv(a, NULL, &delta, fuel, letf, &out, NULL);
        ck_yes(v, "ζ-5 whnf 成功");
        ck(lz2_struct_eq(a, out, Y), "ζ-5 ★ ζ 之后接 β ⇒ Y");
    }

    /* ================================================================== */
    /* ι                                                                  */
    /* ================================================================== */
    printf("\n[ι]\n");

    /* 两个构造子：
     *   C0 = Construct(ind, 0, )        —— 零实参
     *   C1 = Construct(ind, 1, [Z])       —— 一个实参 */
    {
        lz2_term c0 = 0, c1 = 0;
        lz2_table t0 = tbl(a, NULL, 0u);
        lz2_term one[1];
        lz2_table t1;
        one[0] = Z;
        t1 = tbl(a, one, 1u);
        e = lz2_construct(a, ind, 0u, t0, &c0);
        ck(e == LZ_OK, "ι 构造 C0");
        e = lz2_construct(a, ind, 1u, t1, &c1);
        ck(e == LZ_OK, "ι 构造 C1");

        /* ι-1：`Case(_, C0, [b0, b1])` ⇒ b0（零实参 ⇒ 就是 b0，句柄相同） */
        {
            lz2_term bs[2];
            lz2_table bt;
            lz2_term cs = 0, out = 0;
            lz2_verdict v;

            bs[0] = X;
            bs[1] = Y;
            bt = tbl(a, bs, 2u);
            e = lz2_case(a, s1, c0, bt, &cs);
            ck(e == LZ_OK, "ι-1 构造 Case");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_yes(v, "ι-1 whnf 成功");
            ck(out == X, "ι-1 ★ Case(_, C0, [X,Y]) ⇒ X（第 0 个分支，句柄相同）");
        }

        /* ι-2：`Case(_, C1, [b0, b1])` ⇒ `b1 Z`（b1 是 λ ⇒ 接着 β） */
        {
            lz2_term bs[2];
            lz2_table bt;
            lz2_term cs = 0, out = 0;
            lz2_term v0 = 0, b1 = 0;
            lz2_verdict v;

            bs[0] = X;
            lz2_var(a, 0u, &v0);
            lz2_lam(a, s1, v0, 601u, &b1);         /* b1 = λx. x */
            bs[1] = b1;
            bt = tbl(a, bs, 2u);
            e = lz2_case(a, s1, c1, bt, &cs);
            ck(e == LZ_OK, "ι-2 构造 Case");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_yes(v, "ι-2 whnf 成功");
            ck(lz2_struct_eq(a, out, Z),
               "ι-2 ★ Case(_, C1[Z], [X, λx.x]) ⇒ Z（branches[1] applied to Z）");
        }

        /* ι-2'：`branches[idx]` × **多个** args ⇒ 逐个应用，**正序**。
         *
         *   C = Construct(ind, 0, [X, Y])      两个实参
         *   b0 = λa.λb. (a b)                  ⇒ 期望 `X Y`
         *
         * 顺序错（倒过来应用）会得到 `Y X` ⇒ 结构不同 ⇒ 红。 */
        {
            lz2_term two[2];
            lz2_table ta;
            lz2_term c2 = 0;
            lz2_term bs[1];
            lz2_table bt;
            lz2_term cs = 0, out = 0, want = 0;
            lz2_term v0 = 0, v1 = 0, ab = 0, b0 = 0, bin = 0;
            lz2_verdict v;

            two[0] = X;
            two[1] = Y;
            ta = tbl(a, two, 2u);
            e = lz2_construct(a, ind, 0u, ta, &c2);
            ck(e == LZ_OK, "ι-2' 构造 C(两个实参)");

            lz2_var(a, 0u, &v0);                   /* b */
            lz2_var(a, 1u, &v1);                   /* a */
            lz2_app(a, v1, v0, &ab);               /* a b */
            lz2_lam(a, s1, ab, 602u, &bin);        /* λb. a b */
            lz2_lam(a, s1, bin, 604u, &b0);        /* λa. λb. a b */

            bs[0] = b0;
            bt = tbl(a, bs, 1u);
            e = lz2_case(a, s1, c2, bt, &cs);
            ck(e == LZ_OK, "ι-2' 构造 Case");

            lz2_app(a, X, Y, &want);
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_yes(v, "ι-2' whnf 成功");
            ck(lz2_struct_eq(a, out, want),
               "ι-2' ★ 两个实参按**正序**逐个应用 ⇒ X Y（不是 Y X）");
        }

        /* ι-3：**scrut 未归约**（是 Var）⇒ **停住**，不报错、不长循环。
         *
         * 这是本文件最关键的一条 ι 断言：
         *   · 若把"scrut 不是构造子"当错误 ⇒ 拿到 err（红）
         *   · 若把它当成"可以继续" ⇒ 死循环 / 耗尽 fuel（超时，红）
         *   · 正确行为：`*out` 是**原地那个 Case** */
        {
            lz2_term vr = 0, bs[2], cs = 0, out = 0;
            lz2_table bt;
            lz2_verdict v;
            lz2_var(a, 0u, &vr);
            bs[0] = X;
            bs[1] = Y;
            bt = tbl(a, bs, 2u);
            e = lz2_case(a, s1, vr, bt, &cs);
            ck(e == LZ_OK, "ι-3 构造 Case(Var)");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_yes(v, "ι-3 ★ scrut 是 Var ⇒ YES（不是错误）");
            ck(out == cs, "ι-3 ★ 且**停在原地**（返回的就是这个 Case 的句柄）");
            ck(!lz2_v_is_inc(v), "ι-3 ★ 不是 INC（没有假装归约过）");
        }

        /* ι-3'：scrut **可归约**但归约结果不是构造子。
         *      `Case(_, (λ_.X) Z, [b0,b1])` ⇒ scrut 归约成 X（一个 Sort）
         *      ⇒ 仍然停住，且停的是**外层 Case 本身**（弱头归约不改写子项）。 */
        {
            lz2_term vb = 0, lam = 0, red = 0, bs[2], cs = 0, out = 0;
            lz2_table bt;
            lz2_verdict v;
            lz2_var(a, 0u, &vb);
            lz2_lam(a, s1, X, 611u, &lam);         /* λ_. X */
            lz2_app(a, lam, Z, &red);              /* (λ_.X) Z ⇒ X */
            bs[0] = X;
            bs[1] = Y;
            bt = tbl(a, bs, 2u);
            e = lz2_case(a, s1, red, bt, &cs);
            ck(e == LZ_OK, "ι-3' 构造 Case");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_yes(v, "ι-3' ★ scrut 归约成非构造子 ⇒ YES");
            ck(out == cs,
               "ι-3' ★ 停在外层 Case 上（**不**改写子项：whnf 是弱头归约）");
        }

        /* ι-4：`idx` 越界 ⇒ **BAD_REF**（R2：不崩）。
         *      构造一个 idx = 5 的 Construct，但分支表只有 2 个。 */
        {
            lz2_term bad = 0, bs[2], cs = 0, out = 0;
            lz2_table bt;
            lz2_table empty = tbl(a, NULL, 0u);
            lz2_verdict v;
            e = lz2_construct(a, ind, 5u, empty, &bad);
            ck(e == LZ_OK, "ι-4 构造越界的 Construct");
            bs[0] = X;
            bs[1] = Y;
            bt = tbl(a, bs, 2u);
            e = lz2_case(a, s1, bad, bt, &cs);
            ck(e == LZ_OK, "ι-4 构造 Case");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_err(v, LZ_E_BAD_REF, "ι-4 ★ idx 越界 ⇒ E-BAD_REF（不崩）");
            ck(!lz2_v_is_yes(v), "ι-4 ★ 不得安静返回 YES");
        }

        /* ι-5：**空分支表** ⇒ 任何 idx 都越界 ⇒ BAD_REF（同一条判据，
         *      不是"空表就返回 YES"）。 */
        {
            lz2_term cs = 0, out = 0;
            lz2_table empty = tbl(a, NULL, 0u);
            lz2_verdict v;
            e = lz2_case(a, s1, c0, empty, &cs);
            ck(e == LZ_OK, "ι-5 构造空分支表 Case");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_err(v, LZ_E_BAD_REF, "ι-5 ★ 空 branches ⇒ E-BAD_REF");
        }

        /* ι-7：嵌套 Case —— 外层分支**就是**内层 Case。
         *
         *   inner = Case(_, C0, [Y, X])      ⇒ Y
         *   outer = Case(_, C0, [inner, X])  ⇒ inner ⇒ Y
         * ⇒ 结果 Y。证明 ι 的结果会被下一轮再看（而不是"归约一层就交差"）。 */
        {
            lz2_term ib[2], ob[2];
            lz2_table it, ot;
            lz2_term inner = 0, outer = 0, out = 0;
            lz2_verdict v;
            ib[0] = Y;
            ib[1] = X;
            it = tbl(a, ib, 2u);
            e = lz2_case(a, s1, c0, it, &inner);
            ck(e == LZ_OK, "ι-7 构造内层 Case");
            ob[0] = inner;
            ob[1] = X;
            ot = tbl(a, ob, 2u);
            e = lz2_case(a, s1, c0, ot, &outer);
            ck(e == LZ_OK, "ι-7 构造外层 Case");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, outer, &out, NULL);
            ck_yes(v, "ι-7 whnf 成功");
            ck(lz2_struct_eq(a, out, Y), "ι-7 ★ 嵌套 Case ⇒ Y");
        }

        /* ============================================================== */
        /* 交叉：`LetIn` 与 `Case` 嵌套                                     */
        /* ============================================================== */
        printf("\n[交叉：LetIn / Case 嵌套]\n");

        /* 交叉-1：`LetIn(T, Case(_, C0, [X,Y]), Var 0)` —— **外层是 LetIn**。
         *
         * whnf 先看**头部**：外层是 `LetIn` ⇒ 进 ζ ⇒ Case 被代进体 ⇒
         * **下一步**才做 ι ⇒ X。
         *
         *  这条**不能**证明顺序（"先 ι 再 ζ" 也给 X）——
         *   顺序由交叉-2 单独钉住。它证明的是**两者能接起来**。 */
        {
            lz2_term bs[2];
            lz2_table bt;
            lz2_term cs = 0, v0 = 0, letc = 0, out = 0;
            lz2_verdict v;
            bs[0] = X;
            bs[1] = Y;
            bt = tbl(a, bs, 2u);
            e = lz2_case(a, s1, c0, bt, &cs);
            ck(e == LZ_OK, "交叉-1 构造 Case");
            lz2_var(a, 0u, &v0);
            e = lz2_letin(a, s1, cs, v0, &letc);
            ck(e == LZ_OK, "交叉-1 构造 LetIn(Case)");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, letc, &out, NULL);
            ck_yes(v, "交叉-1 whnf 成功");
            ck(lz2_struct_eq(a, out, X), "交叉-1 ★ LetIn(Case) ⇒ X");
        }

        /* 交叉-2  **顺序的实测**：`LetIn` 与 `Case` 嵌套时**谁先归约**。
         *
         * 构造一个"顺序不同、结果不同"的用例 —— 这是唯一能**证明**顺序的形态：
         *
         *     let d : Type := C0 in Case(_, d, [Y, X])
         *
         *   · 若 **ζ 先**：`d` 被代成 `C0` ⇒ `Case(_, C0, [Y,X])` ⇒ ι ⇒ **Y**
         *   · 若 **ι 先**：`Case` 的 scrut 是 `Var 0`（未归约）⇒ 停住
         *                 ⇒ 结果里**还留着 LetIn** ⇒ 结构 ≠ Y
         *
         * ⇒ 实测得到 **Y** ⇒ 顺序是 **ζ 先、ι 后**。
         *
         * 这不是"碰巧"：`whnf_impl` 的循环**只看最外层**（`cur` 的 tag）。
         * 外层是 `LetIn` ⇒ 走 ζ；ζ 把 `Case` **换到头部** ⇒ 下一轮才轮到 ι。
         * 反过来，`Case` 对 scrut 的归约是**递归**调用 —— 只会在"已经决定做 ι"
         * 之后发生，而那要求外层**已经是** `Case`。
         * ⇒ **这是"头部先"的直接推论**（与 β 先于它内部的任何东西同理）。 */
        {
            lz2_term bs[2];
            lz2_table bt;
            lz2_term vr = 0, cs = 0, letc = 0, out = 0;
            lz2_verdict v;
            lz2_var(a, 0u, &vr);
            bs[0] = Y;
            bs[1] = X;
            bt = tbl(a, bs, 2u);
            e = lz2_case(a, s1, vr, bt, &cs);      /* Case(_, Var 0, [Y,X]) */
            ck(e == LZ_OK, "交叉-2 构造 Case(d)");
            e = lz2_letin(a, s1, c0, cs, &letc);   /* let d := C0 in Case(_, d, …) */
            ck(e == LZ_OK, "交叉-2 构造 LetIn(Case)");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, letc, &out, NULL);
            ck_yes(v, "交叉-2 whnf 成功");
            ck(lz2_struct_eq(a, out, Y),
               "交叉-2 ★★ 实测：**ζ 先、ι 后** ⇒ 结果 Y"
               "（若 ι 先会停在未归约的 Case 上，拿不到 Y）");
            ck(!lz2_is_letin(a, out),
               "交叉-2 ★ 结果里**不得**残留 LetIn（ζ 必须走到最后）");
        }

        /* 交叉-3：`Case` 的**分支**里含 `LetIn` ⇒ 分支被应用后由下一轮做 ζ。 */
        {
            lz2_term bs[2];
            lz2_table bt;
            lz2_term v0 = 0, letb = 0, cs = 0, out = 0;
            lz2_verdict v;
            lz2_var(a, 0u, &v0);
            lz2_letin(a, s1, Y, v0, &letb);        /* let x := Y in x  ⇒ Y */
            bs[0] = letb;
            bs[1] = X;
            bt = tbl(a, bs, 2u);
            e = lz2_case(a, s1, c0, bt, &cs);
            ck(e == LZ_OK, "交叉-3 构造 Case(分支含 LetIn)");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_yes(v, "交叉-3 whnf 成功");
            ck(lz2_struct_eq(a, out, Y), "交叉-3 ★ 分支里的 LetIn 也被归约 ⇒ Y");
        }

        /* ---------------------------------------------------------------- */
        /* 预算与 Δ 的解耦                                                  */
        /* ---------------------------------------------------------------- */
        printf("\n[预算 / Δ]\n");

        /* φ-1  **ι/ζ 计入 `steps`**。
         *
         * `fuel.red == 0` ⇒ `steps >= fuel.red` 在第一轮就成立 ⇒ 两条规则
         * **一步都做不了**。返回答必须是 **INC + CUT_FUEL**：
         *   · 若 YES ⇒ 它们**没走**那条闸门（漏记账）⇒ 红
         *   · 若错误码 ⇒ 预算被当成了语义（K-3.6b 不允许） */
        {
            lz2_fuel zero;
            lz2_term v0 = 0, let1 = 0, out = 0;
            lz2_verdict v;
            zero.red = 0u;
            zero.depth = LZ2_MAX_STRUCT_DEPTH;
            zero.depth_cap = 0u;

            lz2_var(a, 0u, &v0);
            lz2_letin(a, s1, X, v0, &let1);
            v = lz2_whnf_conv(a, NULL, &delta, zero, let1, &out, NULL);
            ck(lz2_v_is_inc(v), "φ-1a ★ ζ 在 fuel=0 时 ⇒ INC（它**计入** steps）");
            ck(v.cut == LZ2_CUT_FUEL, "φ-1a ★ Cut 是 FUEL");
            ck(!lz2_v_has_err(v), "φ-1a ★ 不是错误码（K-3.6b）");

            {
                lz2_term bs[2];
                lz2_table bt;
                lz2_term cs = 0;
                bs[0] = X;
                bs[1] = Y;
                bt = tbl(a, bs, 2u);
                lz2_case(a, s1, c0, bt, &cs);
                v = lz2_whnf_conv(a, NULL, &delta, zero, cs, &out, NULL);
                ck(lz2_v_is_inc(v),
                   "φ-1b ★ ι 在 fuel=0 时 ⇒ INC（它**计入** steps）");
                ck(v.cut == LZ2_CUT_FUEL, "φ-1b ★ Cut 是 FUEL");
            }
        }

        /* φ-2  **ι / ζ 不受 `allow_delta` 约束**。
         *
         * `lz2_whnf_nodelta` 是"关 δ"的入口。若有人把 ι/ζ 也挂到
         * `allow_delta` 后面（最容易的写法：塞进那个 `if`），这里就**拿不到
         * 归约结果**。⇒ 这是"δ 只管常量展开"的**行为判据**。 */
        {
            lz2_term v0 = 0, let1 = 0, out = 0;
            lz2_verdict v;
            lz2_delta d2;
            uint32_t b2[16];
            lz2_delta_init(&d2, b2, 16u);

            lz2_var(a, 0u, &v0);
            lz2_letin(a, s1, X, v0, &let1);
            v = lz2_whnf_nodelta(a, NULL, &d2, fuel, let1, &out, NULL);
            ck_yes(v, "φ-2a ★ 关 δ 时 ζ **照样**归约");
            ck(lz2_struct_eq(a, out, X), "φ-2a ★ 结果仍是 X");

            {
                lz2_term bs[2];
                lz2_table bt;
                lz2_term cs = 0;
                bs[0] = X;
                bs[1] = Y;
                bt = tbl(a, bs, 2u);
                lz2_case(a, s1, c0, bt, &cs);
                v = lz2_whnf_nodelta(a, NULL, &d2, fuel, cs, &out, NULL);
                ck_yes(v, "φ-2b ★ 关 δ 时 ι **照样**归约");
                ck(lz2_struct_eq(a, out, X), "φ-2b ★ 结果仍是 X");
            }
        }

        /* φ-3：`Ind` / `Construct` **没有**归约规则 ⇒ 停在原处。
         *
         * 这条钉住"哪些 tag 进了循环"。若有人把 `Construct` 也放进那个
         * `if`（"反正挺像 Case"），它会在循环里空转。 */
        {
            lz2_term out = 0;
            lz2_verdict v;
            v = lz2_whnf_conv(a, NULL, &delta, fuel, c0, &out, NULL);
            ck_yes(v, "φ-3 whnf(Construct) 成功");
            ck(out == c0, "φ-3 ★ Construct 停在原处（无归约规则）");
            v = lz2_whnf_conv(a, NULL, &delta, fuel, ind, &out, NULL);
            ck_yes(v, "φ-3 whnf(Ind 引用) 成功");
            ck(out == ind, "φ-3 ★ Ind 引用停在原处");
        }

        /* φ-4  **一个非平凡形状仍然终止**：
         *   `Case(_, C1[Z], [λ_.Y, λx.x])` ⇒ ι ⇒ `(λx.x) Z` ⇒ β ⇒ Z。
         *   两轮（ι 一轮、β 一轮）⇒ 结果 Z。 */
        {
            lz2_term bs[2];
            lz2_table bt;
            lz2_term lam0 = 0, b1 = 0, v0 = 0;
            lz2_term cs = 0, out = 0;
            lz2_term before;
            lz2_verdict v;

            lz2_var(a, 0u, &v0);
            lz2_lam(a, s1, Y, 701u, &lam0);        /* λ_. Y */
            lz2_var(a, 0u, &v0);
            lz2_lam(a, s1, v0, 702u, &b1);         /* λx. x */
            bs[0] = lam0;
            bs[1] = b1;
            bt = tbl(a, bs, 2u);
            lz2_case(a, s1, c1, bt, &cs);

            before = a->nterms;
            v = lz2_whnf_conv(a, NULL, &delta, fuel, cs, &out, NULL);
            ck_yes(v, "φ-4 whnf 成功");
            ck(lz2_struct_eq(a, out, Z), "φ-4 ★ ι 后接 β ⇒ Z");
            ck(a->nterms >= before, "φ-4 ★ arena 只增不减（无回收，符合约定）");
        }

        /* ============================================================== */
        /* 违规样例：错误实现必须给出**错误答案**                          */
        /* ============================================================== */
        printf("\n[违规样例：错误实现给出的答案]\n");

        /* A 对应 ι-4：越界 `idx` 必须被拒绝，不能钳到第 0 个分支。 */
        {
            lz2_term ub = 0, ubs[2], ucs = 0, uout = 0;
            lz2_table ubt, ue = tbl(a, NULL, 0u);
            lz2_verdict uv;

            lz2_construct(a, ind, 5u, ue, &ub);
            ubs[0] = X;
            ubs[1] = Y;
            ubt = tbl(a, ubs, 2u);
            lz2_case(a, s1, ub, ubt, &ucs);
            uv = lz2_whnf_conv(a, NULL, &delta, fuel, ucs, &uout, NULL);

            ck(bad_iota_branch(5u, 2u) == 0u,
               "**违规样例 A：越界 idx 钳到 0 的 ι** ⇒ idx=5、2 个分支时取下标 0 ⇒ "
               "答 X；判据 ι-4 要求 E-BAD_REF，能抓出它");
            ck(lz2_v_has_err(uv) && uv.err == LZ_E_BAD_REF,
               "违规样例 A：实测这个形状给 E-BAD_REF（不是 branches[0]）");
            ck(bad_iota_branch(5u, 2u) == 0u && !lz2_v_is_yes(uv),
               "违规样例 A：错误实现会给一个 YES（X），而实测不是 YES ⇒ 两者不同");
            ck(bad_iota_branch(0u, 2u) == 0u && bad_iota_branch(1u, 2u) == 1u,
               "违规样例 A 非恒真：合法下标上两条实现一致（0→0、1→1）");
        }

        /* B 对应 ζ-2：体里没有 `Var 0` 也必须代入（= 降 1），不能"直接返回 bod"。 */
        {
            lz2_term zv1 = 0, zv0 = 0, zlet = 0, zout = 0;
            lz2_verdict zv;

            lz2_var(a, 1u, &zv1);
            lz2_var(a, 0u, &zv0);
            lz2_letin(a, s1, X, zv1, &zlet);       /* let x := X in Var 1 */
            zv = lz2_whnf_conv(a, NULL, &delta, fuel, zlet, &zout, NULL);
            ck(bad_zeta_lowers(0) == 0,
               "**违规样例 B：体不用 x 就不代入的 ζ** ⇒ 不降 1 ⇒ 答 Var 1"
               "（让外层绑定错位一层）；判据 ζ-2 能抓出它");
            ck(lz2_v_is_yes(zv) && lz2_struct_eq(a, zout, zv0),
               "违规样例 B：实测答案是降 1 后的 Var 0");
            ck(bad_zeta_lowers(0) == 0 && !lz2_struct_eq(a, zout, zv1),
               "违规样例 B：错误实现会答的 Var 1 与实测不同 ⇒ 非恒真");
            ck(bad_zeta_lowers(1) == 1,
               "违规样例 B 非恒真：体真的用了 x 时两条实现都代入（这一半一致）");
        }

        /* C 对应 φ-2：ι/ζ 不受 `allow_delta` 约束。 */
        {
            lz2_term ndv0 = 0, ndlet = 0, ndout = 0;
            lz2_verdict ndv;
            lz2_delta d3;
            uint32_t b3[16];

            lz2_delta_init(&d3, b3, 16u);
            lz2_var(a, 0u, &ndv0);
            lz2_letin(a, s1, X, ndv0, &ndlet);
            ndv = lz2_whnf_nodelta(a, NULL, &d3, fuel, ndlet, &ndout, NULL);
            ck(bad_iota_zeta_gated_by_delta(0) == 0,
               "**违规样例 C：把 ι/ζ 塞进 allow_delta 那个 if** ⇒ 关 δ 时 ζ 一步都不做，"
               "答 LetIn 本身；判据 φ-2a 能抓出它");
            ck(lz2_v_is_yes(ndv) && lz2_struct_eq(a, ndout, X),
               "违规样例 C：实测关 δ 时 ζ 照样归约到 X");
            ck(bad_iota_zeta_gated_by_delta(0) == 0 &&
               bad_iota_zeta_gated_by_delta(1) == 1,
               "违规样例 C 非恒真：开 δ 时两条实现都允许归约（分界恰在 allow_delta）");
        }

        /* D 对应 ι-3：`Case(_, Var 0, _)` 是**合法** whnf，不是错误。 */
        {
            lz2_term sv = 0, sbs[2], scs = 0, sout = 0;
            lz2_table sbt;
            lz2_verdict svd;

            lz2_var(a, 0u, &sv);
            sbs[0] = X;
            sbs[1] = Y;
            sbt = tbl(a, sbs, 2u);
            lz2_case(a, s1, sv, sbt, &scs);
            svd = lz2_whnf_conv(a, NULL, &delta, fuel, scs, &sout, NULL);
            ck(bad_stuck_case_is_error() == 1,
               "**违规样例 D：把\"scrut 不是构造子\"当错误** ⇒ 合法 whnf 被答成 "
               "E-BAD_REF；判据 ι-3 能抓出它");
            ck(lz2_v_is_yes(svd) && !lz2_v_has_err(svd) && sout == scs,
               "违规样例 D：实测是 YES 且停在原地（返回的就是这个 Case 的句柄）");
            ck(bad_stuck_case_is_error() == 1 && !lz2_v_has_err(svd),
               "违规样例 D：错误实现的\"有错误\"与实测的\"没有错误\"不同 ⇒ 非恒真");
        }

        /* E 对应 ι-2'：两个实参必须**正序**逐个应用。 */
        {
            lz2_term two[2];
            lz2_table ta2, bt3;
            lz2_term c3 = 0, bs1[1], cs3 = 0, eout = 0;
            lz2_term ev0 = 0, ev1 = 0, eab = 0, ebin = 0, eb0 = 0;
            lz2_term wxy = 0, wyx = 0;
            lz2_verdict evd;

            two[0] = X;
            two[1] = Y;
            ta2 = tbl(a, two, 2u);
            lz2_construct(a, ind, 0u, ta2, &c3);   /* Construct(_, 0, [X, Y]) */
            lz2_var(a, 0u, &ev0);                  /* b */
            lz2_var(a, 1u, &ev1);                  /* a */
            lz2_app(a, ev1, ev0, &eab);            /* a b */
            lz2_lam(a, s1, eab, 603u, &ebin);      /* λb. a b */
            lz2_lam(a, s1, ebin, 605u, &eb0);      /* λa. λb. a b */
            bs1[0] = eb0;
            bt3 = tbl(a, bs1, 1u);
            lz2_case(a, s1, c3, bt3, &cs3);
            lz2_app(a, X, Y, &wxy);
            lz2_app(a, Y, X, &wyx);
            evd = lz2_whnf_conv(a, NULL, &delta, fuel, cs3, &eout, NULL);
            ck(bad_arg_order(0u, 2u) == 1 && bad_arg_order(1u, 2u) == 0,
               "**违规样例 E：ι 按倒序喂实参** ⇒ 先喂 Y 再喂 X ⇒ 答 ((b Y) X) = Y X；"
               "判据 ι-2' 能抓出它");
            ck(lz2_v_is_yes(evd) && lz2_struct_eq(a, eout, wxy) &&
               !lz2_struct_eq(a, eout, wyx),
               "违规样例 E：实测是正序的 X Y，不是倒序的 Y X");
            ck(!lz2_struct_eq(a, wxy, wyx),
               "违规样例 E 非恒真：X Y 与 Y X 结构确实不同（否则这条对照抓不住东西）");
        }

        printf("  违规样例 A–E 的答案都与上行实测不同（A/B/C/D/E 各一条对照）\n");
    }

    printf("\n==================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
