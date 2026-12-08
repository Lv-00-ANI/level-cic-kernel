/* argcheck.c -- positional checking of constructor arguments.
 *
 * THE ONE QUESTION THIS MODULE ANSWERS
 *
 *   Given a constructor application and the constructor's signature, does every explicit
 *   argument match the corresponding parameter type?
 *
 *   The word doing the work is "positional". Arguments are matched to parameters by
 *   position, one at a time, in order. There is no search, no unification, and no
 *   reordering: an argument that does not match its position is an error, and the verdict
 *   names the argument instead of looking for another arrangement.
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
 *   of arguments equals the number of parameters. Both are established by the caller,
 *   which also verifies afterwards that every argument was consumed (`out_used`). If the
 *   signature chain ends before the arguments do, the loop stops and reports how far it
 *   got; deciding that this is an error belongs to the caller.
 *
 *   It does not descend into the arguments' own structure. Each argument is checked as a
 *   whole against its parameter type; anything inside is the conversion checker's
 *   business.
 */

#include "infer.h"
#include "conv.h"
#include "sig.h"     /* `LZ2_SIG_STACK_ARGS`：与 `sig.c` 共用同一条缓冲上限 */
#include "subst.h"

/* ------------------------------------------------------------------ */
/* 类别守卫                                                            */
/* ------------------------------------------------------------------ */
/* 逐位比较的类别前提：只有两边处在同一个"层"上，比较才有意义。
 *
 * 裸比会把"类别错"报成"不等"—— 把"我不该判"说成"你错了"。类型位置上的实参既可以
 * 是元素，也可以是类型本身："类型当元素"是确定的错误，而"两边都在类型层但形态不同"
 * 是判不了的。两者必须分开报，否则错误码不再指向原因。
 *
 * 三档结论由三个 whnf 结果决定：
 *
 *   · 域本身是宇宙（`Sort`）⇒ 该位置要的就是类型，类别不冲突 ⇒ 交给 conv 判等；
 *   · 实参是类型、域不是宇宙、且实参的类型是宇宙 ⇒ 确定的类别错 ⇒ `STUCK`；
 *   · 实参是类型、域不是宇宙、但实参的类型不是宇宙 ⇒ 判不了 ⇒ `INC / CUT_LEVEL`；
 *   · 其余 ⇒ 同一类别 ⇒ 交给 conv 判等。
 *
 * 三个 whnf 结果必须分开存（`wty` / `warg` / `wdom`）：它们描述三个不同的项，复用
 * 一个变量会让后写的覆盖先写的，使条件作用在错误的项上 —— 而这种错不会崩溃，只会
 * 给出一个看起来合理的答案。 */
static lz2_verdict ac_kind_guard(lz2_arena *a, const lz2_env *env,
                                 lz2_delta *delta, lz2_fuel *fuel,
                                 lz2_term arg, lz2_term arg_ty_l, lz2_term dom_l,
                                 lz2_term at) {
    lz2_term wty = LZ2_TERM_NONE;
    lz2_term warg = LZ2_TERM_NONE;
    lz2_term wdom = LZ2_TERM_NONE;
    lz2_fuel b;
    lz2_verdict v;

    /* 实参类型的 whnf */
    b = *fuel;
    v = lz2_whnf_typing(a, env, delta, b, arg_ty_l, &wty, fuel);
    if (!lz2_v_is_yes(v)) return v;

    /* `args[j]` 自身归一 */
    b = *fuel;
    v = lz2_whnf_typing(a, env, delta, b, arg, &warg, fuel);
    if (!lz2_v_is_yes(v)) return v;

    /* 第 j 层域的 whnf（与上面两个分开存：下面两条要的是域，不是实参的副本） */
    b = *fuel;
    v = lz2_whnf_typing(a, env, delta, b, dom_l, &wdom, fuel);
    if (!lz2_v_is_yes(v)) return v;

    /* 归类：设 `wty` = `infer(args[j])` 的 whnf、`warg` = `args[j]` 的 whnf、
     * `wdom` = 第 j 层域的 whnf。
     *
     * ① `!dom_univ && ty_univ && arg_tyish` ⇒ `STUCK`。三个前提缺一不可：
     *      · `wdom` 是 `Sort` 时该位置要的是类型本身，拿一个类型当实参是合法的
     *        （如 `Pi (A : Type 0), …` 的第 0 层）；
     *      · `wty` 不是 `Sort` 时实参自身的类型还不是宇宙，说不上"实参是类型"；
     *      · `warg` 既不是宇宙也不是应用串时，实参不可能是类型。
     * ② `!dom_univ && is_sort(warg)` ⇒ `INC / CUT_LEVEL`：实参是类型而位置要元素，
     *    但实参的类型不是宇宙 ⇒ 判不了，不猜（猜成 `STUCK` 会拒绝合法项）。
     * ③ 其余 ⇒ `YES`，交给调用者的结构比较。 */
    {
        int ty_univ = lz2_is_sort(a, wty);
        int arg_tyish = lz2_is_sort(a, warg) || lz2_is_app(a, warg);
        int dom_univ = lz2_is_sort(a, wdom);
        if (!dom_univ && ty_univ && arg_tyish) {
            return lz2_v_err(LZ_E_STUCK, at);
        }
        /* 只看实参自身是不是类型，不看它的类型是不是应用串。
         *
         * `infer` 的返回值永远是类型，`xs : Vec A n` 的类型是应用串，这只说明 xs 是
         * `Vec A n` 的元素，不说明 xs 自己是类型。而当实参确实是类型时，它的
         * 类型是 `Sort`，由守卫 ① 负责。 */
        if (!dom_univ && lz2_is_sort(a, warg)) {
            return lz2_v_inc(LZ2_CUT_LEVEL, at);
        }
    }
    return lz2_v_yes();
}


/* 把 `t` 里最内层的 `k` 个自由 Var 代成实参，实参按倒序交给代入器。
 *
 * 倒序只在这里做：`lz2_subst_var` 的约定是 `sub[0]` 对应最内层绑定，而调用者的
 * `args` 是正序（`args[0]` 是最外层的第一个参数）⇒ 交给代入器之前必须翻转。
 * `sig.c` 的索引实例化遵守同一条约定，改 `subst.h` 的约定会同时破坏两处。 */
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
/* `args` 与 `sig` 都按调用时刻的 Θ 视角解释：本函数不整体 lift 它们。
 *
 * `infer.h` 的调用者义务逐字写着这一点。擅自 lift 会让"调用者已经对齐好"的情形
 * 双重错位：调用者对齐过，本函数再抬一次，实参里的变量就超出了一层。 */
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
        /* `LZ2_SIG_STACK_ARGS` 是缓冲上限，不是语义上限：如实报资源错，不静默截断。
         * 截断会让 `out_used` 说谎，也会让多出来的实参根本不被检查。 */
        return lz2_v_err(LZ_E_ARENA_FULL, sig);
    }

    saved = lz2_theta_depth(th);

    /* ====================================================================
     * 逐位循环：第 j 轮比较第 j 个实参与第 j 层域
     * ====================================================================
     *
     *   ① 取第 j 层域（`layer` 入口时是整个签名链，每轮取一次 `binding_bod`）
     *   ② 把 Θ 拉回调用时刻的深度，再推实参的类型 `infer(args[j])`
     *   ③ 用前 j 个实参代掉域里的链上绑定（`ac_subst_prefix`）
     *   ④ 类别守卫，再交给结构比较
     *   ⑤ 通过 ⇒ `used += 1`，进入下一层
     *
     * 所有失败都只是 `break`，出口只有一个（见函数末尾）：Θ 的恢复因此不可能被
     * 某条提前 return 跳过。 */
    for (j = 0u; j < nargs; j += 1u) {
        lz2_term arg = args[j];
        lz2_term dom = LZ2_TERM_NONE;
            lz2_term arg_ty = LZ2_TERM_NONE;
            lz2_term lhs = LZ2_TERM_NONE;
        lz2_term rhs = LZ2_TERM_NONE;
        lz2_err e;

        /* 签名链不够长 ⇒ 停止（不是失败） */
        if (layer == LZ2_TERM_NONE || !lz2_is_pi(a, layer)) break;

        /* ① 第 j 层的域 */
        if (lz2_try_binding_dom(a, layer, &dom) != LZ_OK) {
            out = lz2_v_err(LZ_E_BAD_REF, layer);
            break;
        }

        /* ② 实参的类型必须在调用时刻的 Θ 下推。
         *
         * 实参是外部项，它的 `Var i` 指调用时刻 Θ 的第 i 层。本函数自己不推入任何
         * 层，但 `lz2_infer` 会临时推入并在返回前恢复；这条 `pop_to(saved)` 保证每
         * 一轮看到的 Θ 与第 0 轮相同，即使某个子调用在失败路径上留下了层。 */
        if (lz2_theta_pop_to(th, saved) != LZ_OK) {
            out = lz2_v_err(LZ_E_INTERNAL, arg);
            break;
        }
        out = lz2_infer(a, env, th, delta, fuel, arg, &arg_ty, &fuel);
        if (!lz2_v_is_yes(out)) break;



        /* ④ 代掉链上绑定，不 lift 域。
         *
         * `dom` 在第 j 层是"外部视角 + j 个链上 binder"（链上 binder 就是
         * `Var 0..j-1`），而 `args` 也是外部视角 ⇒ 直接把实参代进去，结果仍是外部
         * 视角，与 `arg_ty`（外部视角）可以直接比较。
         *
         * 若先 `lift(dom, j)`，链上 binder 会被推到 `Var j..2j-1`，随后的
         * `ac_subst_prefix(·, args, j)` 就代不到它们，反而改到已经落到 0..j-1 的
         * 外部引用 ⇒ 域与实参类型双双被错改。 */
        e = ac_subst_prefix(a, dom, args, j, &lhs);
        if (e != LZ_OK) {
            out = lz2_v_err(e, dom);
            break;
        }
        rhs = arg_ty;          /* 外部视角，不代、不 lift */

        /* ⑥ 类别守卫 */
        out = ac_kind_guard(a, env, delta, &fuel, arg, arg_ty, lhs, arg);

        if (!lz2_v_is_yes(out)) break;

        /* ⑦ 判等：用 `lz2_conv_core`，不用 `lz2_conv`。
         *
         * 这里比的是两个类型，要的是结构相等。`lz2_conv` 在结构比较之前多做两步：
         * 同一句柄的短路，以及 R-PI（"再用两侧的类型判一次"）。R-PI 是放宽 ——
         * 它只在四条前提都成立时把 NO 变 YES —— 而放宽方向在类型检查里是错的方向，
         * 所以本处按结构比较，得到的是更窄、更可靠的那个答案。
         *
         * 本文件传入的 hooks 只有 `fuel`，`type_of` 与 `is_prop` 均为 NULL，因此
         * R-PI 必定回答"规则不适用"。直接调用 core，让"这里不做 R-PI"由被调函数
         * 表达，而不是依赖"钩子为空时 R-PI 恰好返回 NO"这一实现细节。
         *
         * `fuel` 必须接上：`conv.c` 在 `hooks->fuel == NULL` 时返回 `LZ_E_INTERNAL`。 */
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

        /* 这里不检查"域是否仍引用 x_j"。
         *
         * 那类检查的直觉是：域若依赖刚进入的变量，就必须推迟比较。但 `T_j` 是在它
         * 自己的 binder 之外求值的，它不可能引用 `x_j`；代换之后 `lhs` 里残留的
         * `Var 0` 只可能是调用者 Θ 的最内层变量。把这种残留当成依赖，会拒绝合法的
         * Π 形状。 */

        used += 1u;

        /* 下一层的域 */
        if (lz2_try_binding_bod(a, layer, &layer) != LZ_OK) {
            out = lz2_v_err(LZ_E_BAD_REF, layer);
            break;
        }
    }

    /* ====================================================================
     * 唯一出口：无条件把 Θ 恢复到入口深度
     * ====================================================================
     *
     * 循环里每个失败都只是 `break`，本函数没有提前 return ⇒"忘了恢复"在这里写不
     * 出来。调用者因此可以断言"调用前后 Θ 的深度相同"，`infer.c` 的构造子路径就
     * 这样断言。 */
    (void)lz2_theta_pop_to(th, saved);

    if (out_used != NULL) *out_used = used;
    return out;
}


































