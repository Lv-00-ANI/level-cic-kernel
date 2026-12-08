/* LevelZero 内核 v2 · 构造子实参的**逐位**检查（CIC-B4）
 *
 * 对照：Coq `type_of_constructor` 前的实参检查 / Lean 4 `inductive.cpp` 的
 *       `check_ctor_type`（逐个显式参数做 `is_def_eq`）。
 *
 * ============================================================================
 * ## 本模块回答的唯一问题
 * ============================================================================
 *
 * ```text
 *     Construct(I, idx, args) 的 args[0..n-1] 是否落在签名前 n 层的域上？
 * ```
 *
 * `CIC-B3` 的 H-B3-4 登记了这条缺口，理由写得很准：`args[j] : T_j` 这个比较是
 * **类别错**的 —— 签名第 j 层的域 `T_j` 是**在已推入前 j 个参数**的视角下写的，
 * 而 `args[j]` 的 infer 是在**外部**做的。
 *
 * ## 缺的设施不是"新设施"，是已有四件工具的组合
 *
 * ```text
 * 换视角   lz2_theta_push_ex / lz2_lookup_ex   （P0-8 ↔ P0-11 那一对）
 * 提升     lz2_lift                             （全内核唯一换视角原语）
 * 代换     lz2_subst_var                        （全内核唯一代入实现）
 * 判等     lz2_conv_core                        （conv.c 的结构比较）
 * ```
 *
 * 缺的只是**把它们按顺序串起来的那个循环**，而它的正确形状由一条恒等式固定：
 *
 *     T0          在外部视角  ⇔  infer(args[0])                （同一视角，直接比）
 *     Tj (j ≥ 1)  引用 x0..x(j-1)：把前 j 个实参推进 Θ ⇒ 视角变成"x̄ 都在"，
 *                 `lift(Tj, j)` 与 `lift(infer(args[j]), j)` 里那些 x̄ 的**编号相同**
 *                 ⇒ 两边各自 `subst_var(·, j, rev(args[0..j-1]))` 把 x̄ 同时消掉
 *                 ⇒ 剩下的两个项同一视角、都不含 x̄ ⇒ **可以比**
 *
 * ⇒ 这就是 Q1 的答案 **(c)**：把前 j 个实参**代进**第 j 层域。
 *   (a) "lower 域到外部视角"降下来之后必然**出现引用 x̄ 的自由 Var**，而 x̄ 在
 *       外部**没有名字** ⇒ 还得代换 ⇒ (a) 不是另一条路，是 (c) 的别名。
 *   (b) "lift 实参"会让 args[j] 的 Var 指向错层 ⇒ **错**。
 *   (c') "在扩展后的 Θ 下直接 infer 实参" ⇒ 同样**错**（见下面 §H-B6-ROOT）。
 *
 * ============================================================================
 * ★ H-B6-ROOT：`args[j]` 的 `Var` 编号相对于**什么**（本文件唯一的一套解释）
 * ============================================================================
 *
 * ```text
 * Q1  args[j] 的 Var 编号相对于 **调用时刻的 Θ**（外部环境），
 *     不相对签名链。
 *
 *     依据（三条，不靠直觉）：
 *       · `infer.h:384-389` 的**调用者义务**：`sig` 与 `args` 全部由调用者在
 *         **调用时刻的 Θ** 下解释。`inf_construct` 甚至先把两者一起 lift 到
 *         外部视角（`infer.c:1597/1603`）再调本函数 ⇒ 实参本来就是外部的。
 *       · `Construct(Vec, 1, [A, n, x, xs])` 里的 `A` / `x` 是**用户项**，
 *         引用的是**用户上下文**的绑定 —— 它们与 `cons` 的签名里那个
 *         同名 binder **没有编号关系**。签名链是本函数自己**走进**的。
 *       · ③ 的 `lz2_theta_push_ex` 推入的是 **`infer(args[j])` 的结果**，
 *         那不是实参本身 ⇒ 推入**不改变**任何实参项的编号。
 *
 * Q2  既然实参是外部项 ⇒ ② `infer(args[j])` 必须在**调用时刻的 Θ** 下做
 *     （= `saved = lz2_theta_depth(th)` 那个深度），**不是**扩展后的 Θ。
 *
 *     现状（② 用扩展后 Θ）的后果在 `[实测]` 里已经钉死：
 *
 *          Θ = [Q : Type 0, P : Prop]        Var0 = P, Var1 = Q
 *          sig = Pi(_:Prop). Pi(_:Prop). Prop
 *          args = [Var 0, Var 1]             ← 外部视角：P ✓、Q ✗（Q 的类型是 Sort 1）
 *
 *         · ② 用**扩展** Θ：j=1 时 `infer(Var1)` 在 Θ'=[Q,P,Sort0] 下 = **P**
 *           ⇒ `Sort 0` ⇒ 与域 `Prop` 相等 ⇒ **YES used==2**（假 YES）
 *         · ② 用**调用时刻** Θ：j=1 时 `infer(Var1)` = **Q** ⇒ `Sort 1`
 *           ⇒ 与域 `Prop` 不等 ⇒ **STUCK used==1**（正确）
 *
 * Q3  ③ 的 push **必须**保留：`Tj` 是**签名侧**的项，它引用的 x0..x(j-1)
 *     由 Θ 提供，而 ④ 的 `lift(Tj, j)` + ⑤ 的代换正是建立在这个"x̄ 都在"的
 *     视角上。⇒ 顺序应当是
 *
 *          ① 取 Tj     ② 在 saved 深度上 infer   ②' 推回前 j 层   ③ push arg_ty   ④⑤⑥⑦
 *
 *     "推回前 j 层"为什么不能省：Tj 可以**合法地**引用 x_{j-1}
 *     （`cons : ∀A n x, Vec A n → Vec A (n+1)` 里 `x : A` 的 `A` 就是 θ 的
 *     第 (j-1) 层）。若 infer 完就停在那儿，③ 会把 arg_ty 写到**错误的格子**
 *     （深度对不上，`lz2_theta_depth` 的那行断言会红），而 ④ 的 `lift(Tj, j)`
 *     与代换 `subst_var(·, j, rev(args[0..j-1]))` 也会在越界的 Var 上做 ——
 *     `lift`/`subst` **不报错**，那是静默错位。⇒ 必须显式回推（见
 *     一个"重推前缀"助手）。â‚  R529 已删除那个助手（它没有读者）。
 *
 * ⚠️⚠️ **R527（审核 #522 的 D-3）：上面 Q3 的论证**已过期** —— 它的前提是 ④ 里那个
 * **`lift(Tj, j)`**，而 R205（审核 #13 A1）已把 ④ 改成**直接代、不 lift**（见下方 ④ 的长注释）。
 * ④ 不再 lift ⇒ `Tj` 不需要"@x̄ 都在"的视囒 ⇒ **②' 重推与 ③ push 已经没有任何读者**。
 *
 * 实测（审核）：
 *     · 循环里每轮只用 `dom`（做 `subst(args, j)`）与 **saved 视囒** 的 `infer(args[j])`；
 *       ②' 重推的 `tys[]` 与 ③ 推入的 `arg_ty` 只被"下一次 pop"消费。
 *     · 删掉它们的**镜像变异体**与真模块在 7 个夹具上**逐格同判**，且 94 条断言全过。
 *     · 唯一差异：Θ **恰好满**时，现在会把"能判的"报成 `INC/CUT_DEPTH`
 *       （实测：cap=0 配 1 实参 → `INC/CUT_DEPTH`，而答案是 YES）。
 *
 * ⇒ **不产生错判，只产生多余的资源拒绝**（低优先级）。删除它们是**判据计账的行为变更**，
 * 已登记为工单而非本轮应用。**不要**再拿 Q3 的旧论证当作"必须保留"的理由。
 *
 * ⇒ 两个**错误**方向（本文件曾各写过一段，现已删除，只留这一套解释）：
 *     · "lift 实参 + 用扩展 Θ"：`lift` 让实参的 Var **+j**，而实参的编号
 *       **本来就**是外部的 ⇒ 双重 +j ⇒ 指向外部环境里**不存在**的层
 *       （`[实测]`：扩展夹具 `[Var0, Var2]` 在 SAV 下给 `BAD_DEBRUIJN`）。
 *     · "不 lift + 用扩展 Θ"：实参的编号对，但**读的 Θ 错** ⇒ 取到 Θ' 的
 *       `Var (i)`，而它现在是**刚 push 的上一层实参类型** ⇒ 假 YES。
 *   ⇒ 正确答案是**第三种**：编号不动、Θ 回到 `saved`。两者都错，缺一不可地错。
 *
 * ## 为什么 push 的是**实参的类型**而不是"签名层"
 *
 * Θ 的每一格存**该绑定的类型**。第 j 个位置绑定的变量是 `args[j]`，
 * 所以它的类型就是 `infer(args[j])` —— 但**在哪个视角下推出来的**？
 *
 * ```text
 * 在**调用时刻的 Θ** 下推出来（= 本节的结论）。那为什么不"推到扩展后再推"？
 * 因为实参是外部项：`infer(args[j])` 在 saved 深度上是"args[j] 的类型的
 * **外部含义**"；推入 Θ 时 `push_ex` 自己会把它 lift 1（P0-8），落到新视角。
 * ⇒ **infer 与 push 各管一次位移**，不重复。
 * ```
 *
 * 这与 `inf_lam`（λ 的 binder）用的是**同一个**视角协议：
 * `inf_lam` 也是"在**扩展前**的 Θ 下 infer 域，push 后再 walk 体"。
 *
 * ## 失败方向（硬约束 ④）
 *
 * ```text
 * 相等                 ⇒ YES（且 *out_used == 检查过的层数）
 * 确定不等（类型错）    ⇒ LZ_E_STUCK          ← 与 `inf_app` 同一条约定
 * 判不了 / 类别错       ⇒ INC + 具名 Cut      ← **不**说成"你错了"
 * 签名链短于实参        ⇒ YES + *out_used < nargs（停，不崩）
 * nargs 超缓冲上限      ⇒ LZ_E_ARENA_FULL     ← 与 sig.h 的 H-B2-1 同一条边界
 * ```
 *
 * ## Q2：pop 与「只增不减」（Θ-1）怎么共存
 *
 *   Θ-1 禁的是**看不见的回退**（递归返回后假装绑定还在、又让外层写进同一格）。
 *   本函数用的是与 `inf_pi` / `inf_lam` / `inf_walk_sig` **同一个**协议：
 *
 *       saved = depth   →  若干次 push_ex  →  **一个出口**上 pop_to(saved)
 *
 *   `lz2_theta_depth` 在返回后**必然**回到 `saved`，且 push 不覆盖 `saved` 以下
 *   （只写 `types[sp]`）⇒ 这是栈帧，不是"回退到被改过的上下文"。
 *
 * ## Q3：为什么放在 `argcheck.c` 而不是 `infer.c` 里当 static
 *
 *   `infer.c` 的 `inf_ctx` 是文件私有的；把它交给一个公开入口要**伪造**上下文
 *   （fuel 会与 `inf_construct` 共享的那把断成两把 —— 正是 `inf_conv_is_prop`
 *   注释里警告过的"切断预算"）。而本函数的判断是**外部视角**的：编译器/上层
 *   手里已经有 `sig` + `args`，它只需要公开的 `lz2_infer` / `lz2_conv_core`。
 *   ⇒ 签名的七个参数**全部被用到**（P-56：签名里不出现不用的东西）。
 *
 *   ⚠ 代价（诚实）：`infer.c` 调用它时 fuel 是**另起的一把** ⇒ 只会**更多** INC，
 *     不会放宽判定。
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
 * ## `[实测]` 这一格踩过的三次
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

    /* 归类。三个前提的**精确形态**（`[实测]` 调出来的一版）：
     *
     * 设 `wty` = `infer(args[j])` 的 whnf、`warg` = `args[j]` 的 whnf、
     * `wdom` = 第 j 层域的 whnf。
     *
     * ① **实参是一个类型，而该位置要一个元素** ⇒ `warg` 是 `Sort`/应用串，
     *    且 `wty` 是一个**宇宙**，且 `wdom` **不是**宇宙。
     *    ⇒ 确定错：`STUCK`。
     *
     *    ⚠ 三个前提缺一不可，各自对应一次真实误判：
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
        /* ★ **R238（审核 #17 的 D1）**：只看**实参自身**是不是类型。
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
     * ★ **视图不变量（R219，审核 #14 的"潜伏错"书面化）**
     *
     *   `tys[j]` 存的是**调用时刻的视图**（深度 = 函数入口的 `saved`），
     *   不是第 j 层的视图。它的**唯一消费者**是 `lz2_theta_push_ex`，
     *   而 `push_ex` 自己会做那一次 `lift(t, 1)`。
     *
     *   ⇒ 两条路径（③ 当初的 push、②' 的重推）都经 `push_ex` ⇒ **一致**。
     *
     *   ⚠ **隐患**：若将来有人直接**读**这些单元（如 `lz2_theta_lookup_ex`）
     *     而不经 `push_ex`，它们就少了 `lift j` ⇒ 得到的是**深度 saved 的**项。
     *     `[R215 审核实测]` 把存储值换成 `lift(arg_ty,1)` 后，119 行输出**零**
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
     * ⚠ ② 的 Θ 必须是**调用时刻**的（深度 saved），②' 才把前 j 层推回来。
     * ⚠ 所有失败都只是 `break`，出口只有一个（见函数末尾）。 */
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
         * ⚠ 形状是 (i)「pop → infer → 回推」，不是 (ii) 第二把 Θ：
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

        /* ★★ **R529（审核 #522 的 D-3）**：**②' 重推与 ③ push 已删除** —— 它们**没有读者**。
     *
     * 为什么它们以前看起来必要：旧 ④ 做 `lift(Tj, j)` 再代，那确实需要"x̄ 都在"的视囒。
     * R205（审核 #13 A1）把 ④ 改成**直接代、不 lift** 之后，循环里只剩两个读者：
     *   · `dom`（做 `ac_subst_prefix`），
     *   · **saved 视囒** 的 `infer(args[j])`。
     * ⇒ 推进去的 `arg_ty` 与重推的 `tys[]` 只被下一次 `pop_to` 消费。
     *
     * 实测后果：它们只能在 Θ **恰好满** 时把**能判的**输入报成 `INC/CUT_DEPTH`
     * （审核：cap=0 配 1 实参 → 资源错，而答案是 YES）。删除后那一格变 YES。
     *
     * 安全性：本函数只有**一个出口**（循环后无条件 `pop_to(saved)`）⇒ 循环内的 push
     * 从来不影响调用者。`tys[]` 与 `ac_repush_prefix` 也随之删除。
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
         * `[R205 修，审核 #13 A1]` 修前这里是 `lift(dom, j)` 再代 —— lift 把链上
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
         * `[实测]` 第一版用 `lz2_conv`：`Pi(_ : Prop). Prop` 与它自己比给 **NO**。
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

        /* ⑧ **删除（R212，审核 #14 D2）**。
         *
         * 旧判据声称"`lhs` 最内层的自由 `Var 0` 只能是 `x_j` ⇒ 依赖域 ⇒ 判不了"。
         * 但 `T_j` 是在**它自己的 binder 之外**求值的 —— 它**永远不可能**引用 `x_j`；
         * `lhs` 里残留的 `Var 0` 只可能是**调用者 Θ 的最内层变量**。
         *
         * `[实测]` 夹具 `Θ = [f : ∀y:Type 0. y, V : Type 0]`、`sig = Π(_ : Var 0). Sort 0`、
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


































