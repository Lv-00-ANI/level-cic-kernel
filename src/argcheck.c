/* argcheck.c -- positional checking of constructor arguments.
 *
 * THE ONE QUESTION THIS MODULE ANSWERS
 *
 *   Given a constructor application and the constructor's signature, does every explicit
 *   argument match the corresponding parameter type?
 *
 *   The word doing the work is "positional". Arguments are matched to parameters by
 *   position, one at a time, in order. There is no search, no unification, and no
 *   reordering: an argument that does not match its position is an error, and the checker
 *   reports which position failed rather than attempting to find another arrangement.
 *
 * WHY POSITIONAL AND NOT UNIFYING
 *
 *   A unifying checker would accept more programs, and the extra programs it accepted
 *   would be exactly the ones whose types depend on how the arguments were ordered --
 *   which is not a property the calculus gives. Accepting them would make the kernel
 *   answer "well typed" for terms that no rule justifies.
 *
 *   Refusing to reorder also makes the error report useful: "argument 3 expects Nat but
 *   was Vec" identifies the mistake, whereas "no solution" leaves the author to guess.
 *
 * COMPARISON GOES THROUGH CONVERSION
 *
 *   Matching an argument against a parameter type is definitional equality, so it is
 *   decided by the conversion checker and not by this file. That matters for the failure
 *   direction: conversion can answer "undecided", and an undecided comparison must
 *   propagate as undecided rather than being reported as a mismatch. A checker that
 *   treated "could not decide" as "does not match" would reject well-typed programs
 *   whenever a comparison happened to be expensive.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not check the constructor's own type, and it does not check that the number
 *   of arguments matches the number of parameters. Both are decided before this code is
 *   reached, and duplicating them here would give two places to change and one place to
 *   forget.
 *
 *   It does not descend into the arguments' own structure. Each argument is checked as a
 *   whole against its parameter type; anything inside is the conversion checker's
 *   business.
 */

#include "infer.h"
#include "conv.h"
#include "sig.h"     /* LZ2_SIG_STACK_ARGS（与 sig.c / H-B2-1 **同一条**缓冲上限） */
#include "subst.h"

/* ------------------------------------------------------------------ */
/* 类别守卫                                                            */
/* ------------------------------------------------------------------ */
/* 逐位比较的**类别前提**：两边都必须是"类型"，比较才有意义。
 *
 * 三档（按"越能下结论越靠前"排）：
 *
 *   ① `infer(args[j])` 归一后是 **`Sort l`**（实参自己就是宇宙）
 *      ⇒ 它在该位置上**不可能**是一个元素 ⇒ **STUCK**（这**是**类型错）
 *
 *   ② `args[j]` 本身归一后是 `Sort`（实参是一个**类型**），而签名域不是
 *      `Sort` ⇒ 该位置要"某类型的元素"，实参却是 A 本身 ⇒ **INC**（不猜）
 *
 *   ③ `infer(args[j])` 归一后是 `App`（如 `Vec A n`，一个**类型**），
 *      而域不是 `Sort` ⇒ 两边都在"类型层" ⇒ **INC**（缺元素世界的模型）
 *
 *   其余 ⇒ 同一类别 ⇒ YES，交给 `conv_core` 判等。
 *
 * ## 实测 这一格踩过的三次
 *
 *   · 第一版把 ①②③ 全写成 INC ⇒ 组 A-9（第 1 层放宇宙，期望 STUCK）失败。
 *     B3 的 H-B3-4 说"直接比较让**每个** cons 判成 STUCK"，那句话对的是 ②③。
 *   · 第二版 ② 的 `wa` 被 ① 的结果覆盖（同一个变量先存 args 的 whnf、
 *     再存 dom 的 whnf）⇒ ②/③ 永远拿错项。⇒ 现在三个结果**分开存**
 *     （`wty` / `warg` / `wdom`）。
 *   · 第三版在 `lz2_whnf_typing(..., *fuel, ..., fuel)` 里把 `*fuel` 与 `fuel`
 *     放进**同一个调用的两个实参位置**（入参与出参同格）⇒ 求值顺序未指定 ⇒
 *     读到的是上一次剩下的预算 ⇒ 同一个项的结果随调用历史变化。
 *     ⇒ 一律先拷副本 `b = *fuel;`，入参用副本、出参写回原格。
 *
 * ## 为什么**不**直接裸比
 *
 *   裸比会把"类别错"报成"不等" ⇒ 把"我不该判"说成"你错了"。
 *   那正是 B3 这条登记真正想避免的东西。 */
static lz2_verdict ac_kind_guard(lz2_arena *a, const lz2_env *env,
                                 lz2_delta *delta, lz2_fuel *fuel,
                                 lz2_term arg, lz2_term arg_ty_l, lz2_term dom_l,
                                 lz2_term at) {
    lz2_term wty = LZ2_TERM_NONE;
    lz2_term warg = LZ2_TERM_NONE;
    lz2_term wdom = LZ2_TERM_NONE;
    lz2_fuel b;
    lz2_verdict v;

    /* `infer(args[j])` 归一（**已换到新视角**的那个：`arg_ty_l`） */
    b = *fuel;
    v = lz2_whnf_typing(a, env, delta, b, arg_ty_l, &wty, fuel);
    if (!lz2_v_is_yes(v)) return v;

    /* `args[j]` 自身归一 */
    b = *fuel;
    v = lz2_whnf_typing(a, env, delta, b, arg, &warg, fuel);
    if (!lz2_v_is_yes(v)) return v;

    /* 签名域归一（**分离的变量**：下面两条要的是域，不是 arg 的副本） */
    b = *fuel;
    v = lz2_whnf_typing(a, env, delta, b, dom_l, &wdom, fuel);
    if (!lz2_v_is_yes(v)) return v;

    /* 归类。三个前提的**精确形态**（实测 调出来的一版）：
     *
     * 设 `wty` = `infer(args[j])` 的 whnf、`warg` = `args[j]` 的 whnf、
     * `wdom` = 第 j 层域的 whnf。
     *
     * ① **实参是一个类型，而该位置要一个元素** ⇒ `warg` 是 `Sort`/应用串，
     *    且 `wty` 是一个**宇宙**，且 `wdom` **不是**宇宙。
     *    ⇒ 确定错：`STUCK`。
     *
     *     三个前提缺一不可，各自对应一次真实误判：
     *      · `wdom` **是** `Sort`（`Pi(A : Type 0). …` 的第 0 层）：
     *        `infer(Sort 1) = Sort 2` 正该落在这层域上 ⇒ 合法。
     *      · `wty` **不是** `Sort`（Θ 里的变量 `P : Prop`）：`infer(P) = Prop`
     *        也是域本身 ⇒ 合法（它就是那个类型的元素）。
     *      · `warg` 是**变量**：不是"类型当元素"。
     *
     * ② 其余"域不是宇宙"的两类 ⇒ **INC**（类别不同，判不了）：
     *    `warg` 是 `Sort`（实参是类型）、或 `wty` 是应用串（类型的类型是类型）。
     *
     * 其余 ⇒ YES（交给 conv_core 判等）。 */
    {
        int ty_univ = lz2_is_sort(a, wty);
        int arg_tyish = lz2_is_sort(a, warg) || lz2_is_app(a, warg);
        int dom_univ = lz2_is_sort(a, wdom);
        if (!dom_univ && ty_univ && arg_tyish) {
            return lz2_v_err(LZ_E_STUCK, at);
        }
        /*  只看**实参自身**是不是类型。
         *
         * 旧版还看 `lz2_is_app(a, wty)`（实参的**类型**是应用串）。那是概念错误：
         * `infer` 的返回值**永远是类型**，`xs : Vec A n` 的类型是应用串，只说明
         * "实参是 `Vec A n` 的元素"，**不**说明实参自己是类型。而当实参**确实**是
         * 类型时，它的类型是 `Sort`，由守卫 ① 负责。
         *
         * `[审核实测]` 合法 4 层（`sig = Π(A:Type0).Π(n:Nat).Π(x:A).Π(xs:Vec A n).Vec A (S n)`）
         * 在原版下得 `INC/CUT_LEVEL, used=3`，手算应为 `YES/used=4`。 */
        if (!dom_univ && lz2_is_sort(a, warg)) {
            return lz2_v_inc(LZ2_CUT_LEVEL, at);
        }
    }
    return lz2_v_yes();
}


/* 把 `t` 里最内层的 `k` 个自由 Var 代成**正序**实参的倒序。
 *
 * 倒序**只在这里**：`lz2_subst_var` 的约定是 `sub[0]` 对应最内层绑定, 调用者的 `args` 是正序
 *   （`args[0]` ↔ `x0` 最外层）⇒ 与 `sig.c` 里 `lz2_construct_indices`
 *   的"先倒序再交给代入器"是**同一条**约定。不要改 `subst.h`。 */
static lz2_err ac_subst_prefix(lz2_arena *a, lz2_term t, const lz2_term *args,
                               uint32_t k, lz2_term *out) {
    lz2_term rev[LZ2_SIG_STACK_ARGS];
    uint32_t i;

    *out = t;
    if (k == 0u) return LZ_OK;      /* 最外层视角下没有 x̄ 可代 ⇒ 恒等、不分配 */
    for (i = 0u; i < k; i += 1u) {
        rev[i] = args[k - 1u - i];
    }
    return lz2_subst_var(a, t, k, rev, out);
}

/* ------------------------------------------------------------------ */
/* 公开入口                                                            */
/* ------------------------------------------------------------------ */
lz2_verdict lz2_check_args_against_sig(lz2_arena      *a,
                                       const lz2_env  *env,
                                       lz2_theta      *th,
                                       lz2_delta      *delta,
                                       lz2_fuel        fuel_io,
                                       lz2_term        sig,
                                       const lz2_term *args,
                                       uint32_t        nargs,
                                       uint32_t       *out_used) {
    lz2_term layer = sig;
    lz2_fuel fuel = fuel_io;
    /* 前 j 个实参的类型（= ③ push_ex 的输入）。②' 用它重推回 Θ。
     *
     *  **视图不变量**
     *
     *   `tys[j]` 存的是**调用时刻的视图**（深度 = 函数入口的 `saved`），
     *   不是第 j 层的视图。它的**唯一消费者**是 `lz2_theta_push_ex`，
     *   而 `push_ex` 自己会做那一次 `lift(t, 1)`。
     *
     *   ⇒ 两条路径（③ 当初的 push、②' 的重推）都经 `push_ex` ⇒ **一致**。
     *
     *    **隐患**：若将来有人直接**读**这些单元（如 `lz2_theta_lookup_ex`）
     *     而不经 `push_ex`，它们就少了 `lift j` ⇒ 得到的是**深度 saved 的**项。
     *     `` 把存储值换成 `lift(arg_ty,1)` 后，119 行输出**零**
     *     差异 —— 因为当前没有任何代码读回它。⇒ 今天不可观测，
     *     所以它是**契约**，不是 bug；决定要读回时，必须同时加那一次 lift。 */
    uint32_t saved;
    uint32_t j;
    uint32_t used = 0u;
    lz2_verdict out = lz2_v_yes();

    /* ---- 前置 ---- */
    if (out_used != NULL) *out_used = 0u;
    if (a == NULL || th == NULL) return lz2_v_err(LZ_E_INTERNAL, sig);
    if (nargs > 0u && (args == NULL || sig == LZ2_TERM_NONE)) {
        return lz2_v_err(LZ_E_BAD_REF, sig);
    }
    if (nargs > (uint32_t)LZ2_SIG_STACK_ARGS) {
        /* 缓冲上限，不是语义上限：如实报资源错，**不**静默截断
         * （截断会让 out_used 说谎）。 */
        return lz2_v_err(LZ_E_ARENA_FULL, sig);
    }

    saved = lz2_theta_depth(th);

    /* ====================================================================
     * 逐位循环：每一轮都在"前 j 个已推入"的视角下做
     * ====================================================================
     *
     *   ① 取第 j 层域 Tj（旧视角的句柄）
     *   ② infer(args[j]) —— 在**调用时刻**的 Θ（深度 saved）下推
     *      ②' 推回"前 j 个已推入"（**R529 已删除**：没有读者）
     *   ③ 把 infer(args[j]) 推入 Θ（P0-8：push_ex 负责 lift 1）⇒ 进第 j 层
     *   ④ 两边各自换到新视角：lift(Tj, j) 与 lift(②, j)
     *   ⑤ 两边各自把 x̄ 代掉（§Q1 的恒等式）
     *   ⑥ 类别守卫 → ⑦ conv_core 判等 → ⑧ 域是否仍引用 x_j
     *
     *  ② 的 Θ 必须是**调用时刻**的（深度 saved），②' 才把前 j 层推回来。
     *  所有失败都只是 `break`，出口只有一个（见函数末尾）。 */
    for (j = 0u; j < nargs; j += 1u) {
        lz2_term arg = args[j];
        lz2_term dom = LZ2_TERM_NONE;
            lz2_term arg_ty = LZ2_TERM_NONE;
            lz2_term lhs = LZ2_TERM_NONE;
        lz2_term rhs = LZ2_TERM_NONE;
        lz2_err e;

        /* 签名链不够长 ⇒ **停止**（不是失败） */
        if (layer == LZ2_TERM_NONE || !lz2_is_pi(a, layer)) break;

        /* ① 第 j 层的域 */
        if (lz2_try_binding_dom(a, layer, &dom) != LZ_OK) {
            out = lz2_v_err(LZ_E_BAD_REF, layer);
            break;
        }

        /* ② args[j] 的类型 —— **在调用时刻的 Θ 下推**（§H-B6-ROOT Q2）
         *
         * ```text
         * 实参是**外部项**：它的 Var i 指调用时刻 Θ 的第 i 层。
         * 进入第 j 轮时 Θ 已经扩展了 j 层（③ 推的是 infer 的结果，不是实参）
         * ⇒ 必须**先 pop 回 saved** 再 infer，否则 Var i 会被读成"刚 push 的
         *   第 i 个实参类型" ⇒ 第 j>=1 层恒真 ⇒ **假 YES**。
         * ```
         *
         *  形状是 (i)「pop → infer → 回推」，不是 (ii) 第二把 Θ：
         *   · `lz2_theta` 是不透明类型，**没有**拷贝入口（只有
         *     init/push_ex/pop_to/lookup_ex/depth）⇒ 快照 (iii) **不存在**；
         *   · 第二把 Θ 要管生命周期、还要把 saved 层逐层搬过去 ⇒ 多一份状态；
         *   · pop_to 是"只减"，与 Θ-1 同一条协议；回推（**R529 已删除**：无读者）
         *     （逐层 push_ex 的逆），代价 O(j)，而本函数的 nargs ≤ 64。 */
        if (lz2_theta_pop_to(th, saved) != LZ_OK) {
            out = lz2_v_err(LZ_E_INTERNAL, arg);
            break;
        }
        out = lz2_infer(a, env, th, delta, fuel, arg, &arg_ty, &fuel);
        if (!lz2_v_is_yes(out)) break;

        /*  **②' 重推与 ③ push 已删除** —— 它们**没有读者**。
     *
     * 为什么它们以前看起来必要：旧 ④ 做 `lift(Tj, j)` 再代，那确实需要"x̄ 都在"的视囒。
     * 把 ④ 改成**直接代、不 lift** 之后，循环里只剩两个读者：
     *   · `dom`（做 `ac_subst_prefix`），
     *   · **saved 视囒** 的 `infer(args[j])`。
     * ⇒ 推进去的 `arg_ty` 与重推的 `tys` 只被下一次 `pop_to` 消费。
     *
     * 实测后果：它们只能在 Θ **恰好满** 时把**能判的**输入报成 `INC/CUT_DEPTH`
     * （审核：cap=0 配 1 实参 → 资源错，而答案是 YES）。删除后那一格变 YES。
     *
     * 安全性：本函数只有**一个出口**（循环后无条件 `pop_to(saved)`）⇒ 循环内的 push
     * 从来不影响调用者。`tys` 与 `ac_repush_prefix` 也随之删除。
     *
     * 代价：一个**字典序对齐的测试夹具**（Θ 恰好满 + 有实参）从此走到与以前不同的结论。
     */

    /* ④ 代掉 x̄：**不 lift**。
         *
         * `infer.h` 的"调用者义务"逐字写着：`sig` 与 `args` 全部由调用者在
         * **调用时刻的 Θ** 下解释，公开入口**不做**那个 lift（擅自 lift 会让
         * "调用者已经对齐好"的情形双重错位）。
         *
         * `dom` 在第 j 层是"外部视角 + j 个链上 binder"（链上 binder 就是
         * `Var 0..j-1`），而 `args` 也是外部视角 ⇒ 直接把 args 代进去，结果仍是
         * 外部视角，与 `arg_ty`（外部视角）直接可比。
         *
         * `` 修前这里是 `lift(dom, j)` 再代 —— lift 把链上
         * binder 推到 `Var j..2j-1`，随后的 `ac_subst_prefix(·, args, j)` 就**代不到
         * 它们**，反而代到了"被 lift 后落到 0..j-1 的外部引用" ⇒ 域与实参类型双双被
         * 错改。实测：D1 给**假 YES**（应 NO）、D2 给假拒（应 YES）。
         *
         * ⑤ 只在 j == 0 时天然恒等（无 x̄ 可代），所以这一块对最外层无开销。 */
        e = ac_subst_prefix(a, dom, args, j, &lhs);
        if (e != LZ_OK) {
            out = lz2_v_err(e, dom);
            break;
        }
        rhs = arg_ty;          /* 外部视角，**不代、不 lift** */

        /* ⑥ 类别守卫 */
        out = ac_kind_guard(a, env, delta, &fuel, arg, arg_ty, lhs, arg);

        if (!lz2_v_is_yes(out)) break;

        /* ⑦ 判等：**`lz2_conv_core`**，不是 `lz2_conv`。
         *
         * `lz2_conv` = `conv_rpi || conv_core`，而 `conv_rpi` 在
         * `hooks.type_of == NULL` 时返回 **NO**（`conv.c:304`）；且 `conv_core`
         * 的 Π 分支与每个域的递归都走 `conv_entry = conv_rpi || core`
         * ⇒ 两个 `Pi` 的比较会落到 `conv_rpi` ⇒ **NO**。
         * 实测 第一版用 `lz2_conv`：`Pi(_ : Prop). Prop` 与它自己比给 **NO**。
         *
         * ⇒ 这里比的本来就是**类型**，R-PI 的"用两边的类型再判一次"只会**放宽**，
         *   而放宽的方向在类型检查里是错的方向 ⇒ 结构比较才是正确且更窄的判据。
         *   `fuel` 必须给（`conv.c` 的 `hooks->fuel == NULL` ⇒ INC）。 */
        {
            lz2_conv_hooks hooks;
            lz2_verdict cv;

            hooks.type_of = NULL;
            hooks.is_prop = NULL;
            hooks.ctx = NULL;
            hooks.fuel = &fuel;
            hooks.binders_entered = NULL;

            cv = lz2_conv_core(a, env, delta, &hooks, 0u, rhs, lhs);
            if (lz2_v_is_inc(cv)) { out = cv; break; }
            if (!lz2_v_is_yes(cv)) {
                /* 类型错：与 `inf_app` 对"实参类型与域不等"的处理逐字同形 */
                out = lz2_v_err(LZ_E_STUCK, arg);
                break;
            }
        }

        /* ⑧ **删除**。
         *
         * 旧判据声称"`lhs` 最内层的自由 `Var 0` 只能是 `x_j` ⇒ 依赖域 ⇒ 判不了"。
         * 但 `T_j` 是在**它自己的 binder 之外**求值的 —— 它**永远不可能**引用 `x_j`；
         * `lhs` 里残留的 `Var 0` 只可能是**调用者 Θ 的最内层变量**。
         *
         * 实测 夹具 `Θ = [f : ∀y:Type 0. y, V : Type 0]`、`sig = Π(_ : Var 0). Sort 0`、
         * `args = [f V]`（内核自己接受这个 Π 形状）：修前 `INC/LEVEL`、`used = 0`；
         * 手算 `conv(V, V) = YES` ⇒ 应为 `YES/used = 1`。
         *
         * 这条判据的**名字**（"依赖域"）是对的，被检查的东西错了。真正的"依赖域"
         * 要等 residual（部分应用）那一层才有意义，那里有它自己的检查。 */

        used += 1u;

        /* 下一层的域 */
        if (lz2_try_binding_bod(a, layer, &layer) != LZ_OK) {
            out = lz2_v_err(LZ_E_BAD_REF, layer);
            break;
        }
    }

    /* ====================================================================
     * **唯一出口**：无条件 pop 回 saved（含上面每一处 break 的异常路径）
     * ====================================================================
     *
     * 硬约束 ①：本函数**没有**提前 return —— 循环里每个失败都只是 `break`。
     * ⇒ "忘了 pop" 在这里**写不出来**（不是纪律，是结构）。 */
    (void)lz2_theta_pop_to(th, saved);

    if (out_used != NULL) *out_used = used;
    return out;
}


































