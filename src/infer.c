/* infer.c -- type inference.
 *
 * WHAT THIS MODULE DOES
 *
 *   Computes the type of a term. Every term constructor is covered: sorts, variables,
 *   constants, Pi, lambda, application, let, case, fix, and the two inductive forms.
 *
 *   The module also owns the rules that are specific to typing rather than to reduction:
 *
 *     Pi formation        the level arithmetic below
 *     Case                motive matching and branch arity
 *     Fix                 guard checking against the declared inductive
 *     Let                 scoping of the bound value
 *
 * THE LEVEL RULE, STATED ONCE
 *
 *   Let A be a term with its own level l, so that infer(A) is Sort (l+1). Then:
 *
 *       the level of A's TYPE      is  l + 1
 *       the level of A ITSELF      is  l
 *
 *   Pi formation needs the first. Passing the second is off by one, and the mistake is
 *   silent: it produces a well-formed level that is simply wrong. For example
 *   infer(Pi(Prop, Prop)) must be Sort 0; using the domain's own level gives Sort 2.
 *
 *   Because the error cannot be caught by any type check, the rule is expressed exactly
 *   once, in one helper, and no call site re-derives it. A reader who needs the
 *   arithmetic should use that helper rather than reproduce it.
 *
 * THE LOCAL CONTEXT
 *
 *   Theta holds the types of bound variables. It is persistent: extending it does not
 *   modify the structure it extends, so a caller may hold an older Theta and keep using
 *   it. A variable that Theta cannot resolve is reported as LZ_E_BAD_DEBRUIJN; it is
 *   never guessed.
 *
 * RELATION TO CONVERSION
 *
 *   Typing compares types, so it calls the conversion checker. The checker, in turn,
 *   needs types for proof irrelevance. The cycle is cut by passing the capability in
 *   (`lz2_conv_hooks`), not by a shared global and not by one module including the
 *   other in both directions.
 *
 * RESULTS
 *
 *   Three-valued, like the rest of the kernel. Running out of budget yields INC, which
 *   means "retry with a larger budget"; an ill-typed term yields a named error. The two
 *   are never conflated, because a caller that treats INC as an error will reject terms
 *   that are in fact well typed.
 *
 * INCLUDES, AND WHY EACH IS NEEDED
 *
 *   infer.h        the public surface of this module
 *   infer_int.h    declarations of the three hooks defined here, so that a definition
 *                  without a visible declaration cannot drift from its assumption
 *   conv.h         application must check the argument against the domain
 *   subst.h        pushing onto Theta lifts the type term
 *   sig.h          Ind and Construct carry tables; index instantiation lives there
 *   level.c rules  reached through level.h, not duplicated here
 *
 *   All of them are lower layers. No cycle is introduced.
 */

#include "infer.h"
#include "infer_int.h"   /*  T3：本文件**定义**的三个函数（`lz2_inf_case_matches` /
                         *   `lz2_inf_ty_eq` / `lz2_inf_fix`）的**声明**。
                         *   为什么必须 include：去掉 `static` 之后，若定义处看不到声明，
                         *   就没有任何编译器检查能发现"钩子的假定"与定义的漂移
                         *   （`-Wmissing-prototypes` 那一族也只抓得到"完全没声明"）。
                         *    本头**不**含任何 `lz2_theta` 正文 ⇒ 不透明性不受影响。 */
#include "conv.h"    /* P0-3：inf_app 要检查 arg : dom */
#include "rewrite.h" /* 构造子结果实例化：停止于 Ind 节点（见 inf_subst_prefix） */
#include "subst.h"   /* P0-8：theta_push_ex 要 lift 类型项 */
/* **CIC-B3**：`Ind`/`Construct` 的三个字段是**表头**（`lz2_table_*`），
 * 索引实例化在 `sig.c`（块 1 的产物，**必须**复用），
 * 层级规则在 `level.c`。这三个头都是下层头，不引入环。 */
#include "sig.h"
#include "testif.h"  /*  T3：`lz2_testif_note_align` 的声明（③-4 的唯一写点）。
                      *
                      *  这个 include **不在** `#ifdef LZ2_TEST_BUILD` 里 —— 有意：
                      *   `check_modules.py` 判据 (a) 按 `#include` 行扫**文本**，
                      *   看不见预处理条件。若把它藏进 `#ifdef`，依赖图就**少一条边**
                      *   ⇒ 那正是"把门禁改瞎"（K-7A.1 的形态）。
                      *   `testif.h` 里**所有**声明都在 `#ifdef LZ2_TEST_BUILD` 内
                      *   ⇒ 产品构建里这一行**不引入任何符号**，也不改变产品 `.o`。
                      *   唯一的结构效果是模块图多一条 **M8 → MX_TI** 的边
                      *   ⇒ 登记在 `check_modules.py` 的 `ALLOW` 里并写明理由
                      *     （测试构建的写点；**单向**：`MX_TI` 不 include `infer.c`）。 */

#include <string.h>


/* ------------------------------------------------------------------ */
/* Θ —— **实现已下沉到 `theta.c`**（KERNEL.md §7A.1 的 M1T）              */
/* ------------------------------------------------------------------ */
/*  T2：本文件原本 L81-L343 就是 Θ 的实现。那段**逐字**搬到了
 *   `src/kernel2/theta.c`，本文件不再定义任何 `lz2_theta_*`、
 *   也不再定义 `struct lz2_theta`。
 *
 *   ⇒ `lz2_theta` 仍然**不透明**：正文现在在 `theta.c` 里，
 *     任何外部 TU 读 `th->sp` 依然**编译不过**。
 *   ⇒ 本文件继续用 Θ 的方式**一个字都没变**：经 `infer.h` → `theta.h`
 *     拿到声明，调 `_push_ex` / `_lookup_ex`。
 *
 *    为什么 `infer.c` 不 include `theta.c`、也不 include `subst.h` 之外的东西：
 *     `theta.c` 是另一个 TU，把它 include 进来会变成「两个 TU 里都有定义」。
 *     它的声明在 `theta.h`，链接期由构建脚本收齐 `src/kernel2` 下全部 `.c` 时自动带上。 */

/* ------------------------------------------------------------------ */
/* 默认 env                                                            */
/* ------------------------------------------------------------------ */

/*  **T3（）：这里原本有两个 `#ifdef LZ2_TEST_BUILD` 的文件级变量**
 *
 *   ```c
 *   unsigned g_l23_align_calls = 0u;
 *   unsigned g_l23_align_kind = 255u;
 *   ```
 *
 *   它们是 L23 判据的计数量 ⇒ 搬到了 `testif.c`（MX_TI，**整段**
 *   在 `#ifdef LZ2_TEST_BUILD` 里）。`infer.c` 里只剩 ③-4 那一处的
 *   **写点**（一个 `#ifdef LZ2_TEST_BUILD` 下的函数调用，见 `lz2_inf_fix`）——
 *   于是本文件（`lz2_infer` 所在的**产品判定文件**）里**0 处**文件级变量
 *   ⇒ `check_effect_names.py`（P-56）对这两处自然变绿，
 *     而它的**扫描范围一个字节都没改**（`infer.c` 仍在登记表里）。 */

static lz2_lookup no_type(void *c, uint32_t o, lz2_term *out) {
    (void)c; (void)o;
    if (out) *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}
static lz2_lookup no_body(void *c, uint32_t o, lz2_term *out) {
    (void)c; (void)o;
    if (out) *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}
/* 默认 env 的回答是 0（不可展开）。 */
static int no_trans(void *c, uint32_t o) {
    (void)c; (void)o; return 0;
}
static uint32_t no_h(void *c, uint32_t o) { (void)c; (void)o; return 0u; }


static lz2_verdict inf(inf_ctx *c, lz2_term t, lz2_term *out);

/* **CIC-B3**（阶段 B 块 2 / 块 3）：两个新增的类型规则（定义在文件后半）。
 * 为什么前置声明：`inf` 的分派要调它们，而它们要调 `inf`（推类型 / 用 conv
 * 回调）⇒ 互递归。接缝在**同一个文件内部**，与 conv 回调回指 `inf` 同形。 */
static lz2_verdict inf_ind(inf_ctx *c, lz2_term t, lz2_term *out);
static lz2_verdict inf_construct(inf_ctx *c, lz2_term t, lz2_term *out);
/* **CIC-B8**（阶段 B 块 4）：`LetIn` 与 `Case`。同一个理由前置声明：
 * `inf` 的分派要调它们，而它们要调 `inf`（`LetIn` 推 `ty`/`bod`、`Case` 推
 * motive 与分支）⇒ 互递归。 */
static lz2_verdict inf_letin(inf_ctx *c, lz2_term ty, lz2_term val, lz2_term bod,
                             lz2_term *out);
static lz2_verdict inf_case(inf_ctx *c, lz2_term t, lz2_term *out);

/* ------------------------------------------------------------------ */
/* conv 的回调（P0-3 的接线）                                          */
/* ------------------------------------------------------------------ */
/*
 * `conv` 需要「推出 t 的类型」与「判一个类型是不是 Prop」，
 * 而这两件事都在本模块。⇒ 用两个转发函数把 `inf_ctx` 交回去。
 *
 * **为什么用 `void *ctx` 回指 `inf_ctx`**：
 *   `conv.h` 不能包含 `infer.c` 的内部结构（`inf_ctx` 是 static 的）。
 *   这是一个**单向**依赖（infer → conv 的类型，conv → infer 的实例），
 *   靠 `lz2_conv_hooks.ctx` 在运行期接上 ⇒ 编译期依赖仍是单向上行，
 *   没有 `#include "infer.h"` 之外的环。
 *
 *  **这两个回调只影响 R-PI 的**宽窄**，不影响 R-PI 的**正确性**：
 *   即使它们恒失败，conv 也只是退回结构比较（**变窄**），不会假 YES。
 *   见 conv.h 的 hooks 注释与 test_soundness.c 的 P0-7。 */

static int inf_conv_type_of(void *ctx, lz2_term t, lz2_term *out) {
    inf_ctx *c = (inf_ctx *)ctx;
    lz2_verdict v = inf(c, t, out);
    return lz2_v_is_yes(v) ? 1 : 0;
}

static int inf_conv_is_prop(void *ctx, lz2_term T) {
    inf_ctx *c = (inf_ctx *)ctx;
    lz2_term ty = LZ2_TERM_NONE;
    lz2_term w = LZ2_TERM_NONE;
    lz2_verdict v;

    /* 与 `lz2_is_prop`（本文件末尾）**同一判据**：
     *   infer(T) 归一后是 `Sort 0` ⇒ T 是命题（K-4.8 的前提 (a)）。
     *
     * **为什么不直接调 `lz2_is_prop`**：那个函数需要 arena/env/theta/delta
     * 与**独立的 fuel**，会把共享预算切断（R-PI 的锁 ① 就失效了）。
     * ⇒ 这里用同一个判据、同一个 `inf_ctx`（沿用 `c->fuel`）。
     *  这是"同一知识两处实现"的风险点（P-47.1），
     *   所以注释里必须写死"判据与 lz2_is_prop 相同"，并由
     *   test_soundness.c 的 P0-2 前提探针与 P0-7 双向对拍。
     *
     *  **第 22 处（RPIA-02，已登记未实施）**：本函数用 `int` 表达，
     *   于是 `infer`/`whnf` 报 `LZ_E_*` 时这里 `return 0` ——
     *   与"确定不是命题"**不可区分**。`lz2_conv_rpi` 的 (a) 步据此判 NO。
     *   Lean 的 `convEntryH`（Conv.lean:1130-1145）在 (a) 失败时**退回结构比较**。
     *   ⇒ 三态化是**独立设计项**（见 `tools/diff_ledger.tsv` 第 22 处），
     *     因为它会改 R-PI 在"不知道"时的判定，触及 6 条已校准测试。 */
    v = inf(c, T, &ty);
    if (!lz2_v_is_yes(v)) return 0;

    v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel, ty, &w,
                 &c->fuel);
    if (!lz2_v_is_yes(v)) return 0;

    {
        /* **X-19 第二步**：原来的 `lz2_is_sort(...) && lz2_sort_level(...)`
         * 是"守卫 + 取值"分两步写。try 版把它们合并成一步 ——
         * 守卫不再是纪律，而是**返回值**。 */
        lz2_lvl lv = 0u;
        if (lz2_try_sort_level(c->a, w, &lv) != LZ_OK) return 0;
        return (lv == 0u) ? 1 : 0;
    }
}

/* 把一个项归约到 `Sort l` 形态（返回那个已归约的项）。
 *
 * **注意这个函数只做 "whnf + 断言是 Sort"**，
 *   它**不**说"这个层级是什么意思"。
 *   那件事属于 `lz2_level_of_pi_of_types`（P-47.2 的封装）。
 *
 * =====================================================================
 *  CIC-B8：本函数的判据是**最小依赖的**（不是"在 Θ 里"）
 * =====================================================================
 *
 * 修前这里是 `!lz2_is_sort(w) ⇒ STUCK`。它在 `inf_pi` / `inf_lam` 里没问题
 * （那里的调用者**已经有**一个非空的 Θ —— 至少推过一个域）。但 `inf_letin`
 * 的 ① 要判的是 `sort(ty)`，而 `Θ = ` 是**完全合法**的起点：
 *
 *     LetIn(Sort 0, Sort 1, Var 0)      Θ = 
 *       infer(Sort 0) = Sort 1          ← 闭项，**不依赖 Θ**
 *       whnf(Sort 1)  = Sort 1          ⇒ 应该是 YES
 *
 * 而 `conv` 的 **R-PI**（`conv.c:304`，`hooks.type_of == NULL` ⇒ NO）与
 * `lz2_is_prop` 都会去 `infer(sort(ty))`；`Sort n` 是闭项、`infer` 它**从来
 * 不用 Θ** ⇒ 在空 Θ 上也该能判。
 *
 * ⇒ 实测 *
 *     Θ =   项 = LetIn(Sort 0, Sort 1, Var 0)
 *       修前：INC / BAD_REF（`whnf_to_sort(Sort 1)` 被 `conv` 的 R-PI 拖进
 *             `infer(Θ▷…)` ⇒ `Var` 查不到 ⇒ BAD_DEBRUIJN）
 *       修后：YES，结果是 `Sort 0`
 *
 * ⇒ 判据改为：`whnf` 之后是 `Sort` **或者** 它对一个**空 Θ** 仍能推出
 *   `Sort`。后者是"最小依赖"的定义：`infer(t)` 只用到 `Theta[t]`，
 *   空 Θ 能判 ⇒ 每一个非空 Θ 也能判（`lookup_ex` 只多做一次 rebase）。
 *    这不是"绕过 Θ"：真正的依赖判据（`Var i` 要不要在 Θ 里）仍然由
 *     `infer` + `lookup_ex` 回答，本函数只是**换一个更小的 Θ 去问它**。
 *
 * ##  但**空 Θ 不够**：依赖 Θ 的项要用**最小前缀**（B8 实测修正）
 *
 *   空 Θ 能判的只有闭项。而 `LetIn(ty, val, bod)` 的 ⑤ 之后、`Case` 的
 *   分支里，`sort(x)` 常常**合法地**依赖 Θ 的前缀：
 *
 *       Θ = [P : Prop]         项 = `LetIn(Sort 0, Sort 1, Var 0)`
 *         `infer(LetIn)` = `Sort 0`      ← 正确
 *       而**内层** ④ 里 `bod = Var 0` ⇒ `infer` 给 `Var 1` 的类型
 *         （= `Sort 0` 经 `push_ex` 的 lift）⇒ 它是 `Sort 1`…
 *         若 `ty` 写成 `Var 0`，`whnf_to_sort(Var 0)` 的 whnf 是 `Var 0`
 *         本身（不是 `Sort`）；`infer(Sort 0)` 还要 `conv` 一次 ⇒ 空 Θ 判不了。
 *
 *   ⇒ 实测 一个只问空 Θ 的版本让 `LetIn(Var 0 : Prop, …)` 在
 *     `Θ = [P]` 下 FAIL。⇒ 判据必须是**最小前缀**：从 `k = 0` 起逐个
 *     放行 Θ 的**最外层**层，第一个能判的 `k` 就采纳。
 *
 *    为什么"能判的最小 `k`"是**正确**的而不是"碰巧"：
 *     一个项的自由 `Var i` 只要求 Θ 至少有 `i+1` 层（`lookup_ex` 的
 *     `i >= sp ⇒ BAD_DEBRUIJN`）。若某个 `k` 能判出 `Sort`，那么**所有**
 *     `k' > k` 也判得出（多出来的层永远不被查）⇒ 取最小的那个是**最弱
 *     假设**，也就是"它真的只依赖那么多"。这与 Coq 的
 *     `type_of` 在 `Γ` 的最小前缀上跑是同一件事。
 *
 *    代价：最坏是 `sp` 次 `whnf`（每次 `saved` 层）。`sp` 由用户项深度
 *     决定，`Case` 每层最多一次 ⇒ 与 `inf_pi` 的"每层一次 whnf"同阶。
 *     ⇒ 这条只在 `whnf` **已经**不是 `Sort` 时走（快路径不受影响）。 */
static lz2_verdict whnf_to_sort(inf_ctx *c, lz2_term t, lz2_term *out) {
    lz2_term w = LZ2_TERM_NONE;
    lz2_verdict v = lz2_whnf_typing(c->a, c->env, &c->dl,
                             c->fuel, t, &w, &c->fuel);
    /*  **修：删掉这里原来的 `if (!lz2_v_is_yes(v)) return v;`**
     *
     * 缺陷（我读代码时发现）：
     *   那一行让下面"最小前缀扫描"那整块成为**死代码**
     *   （第一个 `if` 已经把非 YES 返回了，第二个 `if` 条件永远为假）。
     *   ⇒ `CIC-B8` 报告的"改成最小前缀扫描"实际**没有生效**。
     *
     * ⇒ 正确形态：**所有**非 YES（含 INC）都交给下面的最小前缀扫描处理。
     *   扫描自己会在①真错误时如实传出，②能找到 `k` 时给出 YES。
     *   ⇒ 删掉那个提前返回，扫描才是可达的。 */
    if (!lz2_v_is_yes(v)) {
        /*  **A14-03（对抗性审核 ③）**：**燃料导致的 INC 必须透传**
         *
         * *
         *   修前这里是"所有非 YES（含 INC）都交给最小前缀扫描"。而扫描：
         *
         *       lz2_fuel f = c->fuel;                     (快照)
         *       for (k = 0 .. saved) {
         *           pop_to(k);
         *           vk = whnf_typing(..., f, ...);        (用**旧**预算重跑)
         *           if (yes && is_sort) return YES;       (← 升级点)
         *       }
         *
         *   于是路径是：**预算不够 ⇒ 换一份预算快照再试 ⇒ 试出来了 ⇒ 报 YES**。
         *   这正是"宁可报错，不给错"被违反的地方：调用者无法区分
         *   "在预算内判定了"与"绕过预算才判定"。
         *
         *   ## WARNING 可达性：目前是潜伏缺陷，不是已触发缺陷（诚实登记）
         *
         *   实测 给 whnf_to_sort 打点统计（探针，
         *   15 种形状 x 101 档 fuel，含 3000 层深链）：
         *
         *       whnf_to_sort 调用 = 394
         *       其中首轮 whnf 非 YES = 0  (FUEL=0, 其它=0)
         *       扫描进入 = 0
         *
         *   原因：三个调用点（inf_pi 的 dom/cod、inf_letin 的 ty、
         *   lz2_inf_fix 的 A）都先要求 inf 给 YES，而传进来的参数是那个类型的
         *   类型。对这种参数，whnf 目前总能给 YES（Var 走快路径 break；
         *   Sort/Pi/Lam 都已是 whnf）。
         *   因此：本轮修第 1 条之前，在 verify_fuel.c 里观察到的
         *   "fuel=N -> YES 且 fuel_out.red==0" 是第 1 条（inf 无闸门）
         *   造成的，不是第 3 条造成的 —— 我最初的归因错了，此处更正。
         *
         *   ## 那为什么仍然要修
         *
         *   - 它是结构性的升级点：一旦某个调用点放松前置条件（例如某天
         *     允许 inf 给 INC 也继续），它立刻变成可触发的假 YES。
         *     "等别人改一行就爆炸"的代码是威胁模型里最该消灭的一类。
         *   - 修法不损失任何能力：非燃料的 INC（LOOKUP/DEPTH 等，那是扫描
         *     本来就要处理的）仍然进扫描（见下）。
         *   - 判据 test_a14_threat_model.c 的 D 段钉住"充足预算仍 YES"，
         *     即修复后扫描没被修死。
         *
         * ## 修法（采纳方案二：保守）
         *
         *   **只有"非燃料原因"的非 YES 才进扫描**。具体分两类：
         *
         *     · `v` 是 INC 且 `cut == LZ2_CUT_FUEL`  ⇒ **原样透传**（不扫描）
         *     · `v` 是 ERR（`has_err`）            ⇒ **原样透传**（真错误不是"判不了"）
         *     · 其余 INC（DEPTH / LEVEL / LOOKUP / RESOURCE / UNKNOWN）
         *                                          ⇒ 进扫描（它们与预算无关）
         *
         *   ## 为什么"其余 INC 进扫描"是对的（不是放宽）
         *
         *     扫描存在的理由是：`whnf` 在 **Θ 前缀过长**时停住（`Var` 查不到），
         *     那是**结构/上下文**问题，**不是**预算问题。
         *     `lookup` 型 INC 尤其如此（K-4.5：查不到就报错）。
         *     若把这一类也禁掉，`CIC-B8` 修好的最小前缀扫描会**变成死代码**
         *     （那正是本轮之前刚修掉的另一个缺陷）。
         *
         *   ## 代价（诚实登记）
         *
         *     燃料耗尽时不再"尽力再试一次" ⇒ 那些用例会返回 INC。
         *     这是**更窄**（更保守），与 K-4.2 的方向一致：
         *     INC 是"判不了"，调用者可以**加预算重试**；
         *     而一个靠偷预算得来的 YES 是**错的答案**，无法被调用者发现。 */
        if (v.has_err != 0u || v.cut == LZ2_CUT_FUEL) {
            return v;
        }

        /* 最小**前缀**（见上面的 §"但空 Θ 不够"）：
         *   k = 0 … saved，第一个能判出 `Sort` 的 `k` 采纳。
         *    每次都**从 0 重新 pop**，不是逐层增量 —— `lz2_theta` 没有
         *     "读到第 k 层"的入口（只有一个 `pop_to`），而 `pop_to(0)` 之后
         *     再把 `saved` 层推回去要重新 lift（`push_ex` 做），代价与
         *     `argcheck.c` 的 `ac_repush_prefix` 同一个量级。
         *
         *    这里**不**重推：`lookup_ex(i)` 只在 `i < sp` 时读
         *     `types[sp-1-i]`，而 `pop_to(k)` 之后 `sp == k` ⇒ 查不到的
         *     层会**如实**给出 `BAD_DEBRUIJN`（K-4.5，不是静默 0）。
         *     ⇒ 这正是"最小前缀"的定义：只放行前 k 层，其余越界即拒。 */
        uint32_t saved = lz2_theta_depth(c->th);
        lz2_fuel f = c->fuel;
        uint32_t k;

        for (k = 0u; k <= saved; k += 1u) {
            lz2_term wk = LZ2_TERM_NONE;
            lz2_verdict vk;

            (void)lz2_theta_pop_to(c->th, k);
            vk = lz2_whnf_typing(c->a, c->env, &c->dl, f, t, &wk, &c->fuel);
            if (lz2_v_is_yes(vk) && lz2_is_sort(c->a, wk)) {
                /* **先把 Θ 换回 saved，再返回** —— 唯一的改状态点在循环里，
                 * 出口只有这一个（与 `inf_pi` 的 saved/pop_to 同一协议）。 */
                (void)lz2_theta_pop_to(c->th, saved);
                *out = wk;
                return lz2_v_yes();
            }
        }
        (void)lz2_theta_pop_to(c->th, saved);
        /*  **P-70**：`t` 是 `Var` 时，"最小前缀扫描"**必然**失败 ——
         * `whnf(Var i)` 对自由变量**停住**（Lean 同语义），永远不是 `Sort`。
         * 修前这里直接 `STUCK`，于是
         *
         *     Θ = [x : A]，A 是**常量**（`A : Sort 1`）
         *     项 = Π(x : A). …
         *       dom_ty  = infer(A) = Sort 1          ← 这一侧一直没问题
         *       而写 `Π(x:A). x` 时 cod_ty = A = **Const**
         *       ⇒ `whnf(A) = A` ⇒ 不是 Sort ⇒ `infer(A)` = Sort 1 ⇒ 这条也过
         *     真正落到这里的形状是 `Π` 的**域**或**余域**是 `Var` 而它的
         *     类型项又**不是** `Sort`（例如 `x : A`、`A` 是常量）：
         *       dom_ty = infer(List 里的 Var) = A（Const）⇒ 不是 Sort
         *     ⇒ 而那正是 H-C1 的 ⑤ 里 `Π(y : A). …` 的第二层。
         *
         * 正确的问法是 `level.c` 已有的那条：「沿 层→层类型项 取 max」
         * （`lz2_level_of_pi_of_var_layer`，CIC-C2 为 `Acc` 写的）⇒ **复用**，
         * 本文件不自己推层级（P-47.2）。
         *
         *  顺序：先最小前缀（它能处理 `Var` 指向 `Sort` 的普通情形），
         *   再 Var 层级。都失败 ⇒ STUCK（与修前同为"推不出来"）。 */
        if (lz2_is_var(c->a, t)) {
            uint32_t vi = 0u;
            lz2_lvl lv = 0u;
            /*  **修（AUDIT-C1 的 ②）**：`scratch` 容量必须跟着 `LZ2_MAX_STRUCT_DEPTH`。
             *
             * *
             *    `lz2_level_of_pi_of_var_layer` 要求 `n_scratch >= 2*theta_depth`
             *    （`level.c:193`），否则返回 `LZ_E_ARENA_FULL`。
             *    修前容量是 `2*256 = 512` ⇒ **Θ 深度 > 256 时必然 ARENA_FULL**。
             *
             *    实测 （AUDIT-C1 的 探针，scratch 512 字）：
             *    ```text
             *        theta_depth=256   n_scratch=512  =>  err=32  (LZ_E_STUCK)
             *        theta_depth=257   n_scratch=512  =>  err=1   (LZ_E_ARENA_FULL)
             *        theta_depth=300   n_scratch=512  =>  err=1   (LZ_E_ARENA_FULL)
             *    ```
             *    ⇒ 阈值恰好 **257**。
             *
             * ## 而 `LZ2_MAX_STRUCT_DEPTH` 是 **1024**
             *
             *    ⇒ 修前：Θ 深 257..1024 的 `Var` 层级**一律推不出**（**假拒绝**）
             *    ⇒ 而下面那一行 `== LZ_OK` 把**容量错**吞成 `STUCK`
             *      ⇒ 语义被静默改写：`ARENA_FULL`（资源不足）伪装成 `STUCK`（判不出来）
             *
             * 用**同族常量**
             *
             *    `limits.h` 里 `LZ2_MAX_TERM_STR_CAP = LZ2_MAX_STRUCT_DEPTH * 2u`
             *    是**同一形状**的先例；其注释原话是"改大改小跟着
             *    `LZ2_MAX_STRUCT_DEPTH` 自动走 ⇒ 常数矩阵只需要验一个源头"。
             *    ⇒ 本处照此办理。 */
            uint32_t scratch[LZ2_MAX_STRUCT_DEPTH * 2u];
            uint32_t ns = (uint32_t)(sizeof scratch / sizeof scratch[0]);
            if (lz2_try_bvar_idx(c->a, t, &vi) == LZ_OK &&
                lz2_level_of_pi_of_var_layer(c->a, c->th, vi,
                                             scratch, ns, &lv) == LZ_OK &&
                lz2_sort_scoped(c->a, c->level_scope, lv, out) == LZ_OK) {
                return lz2_v_yes();
            }
        }
        return lz2_v_err(LZ_E_STUCK, t);
    }
    *out = w;
    return lz2_v_yes();
}

/* ------------------------------------------------------------------ */
/* conv hooks 的**唯一**装配点（CIC-HOOKS-01，2026-11）                 */
/* ------------------------------------------------------------------ */
/* 修前这里有 **4 处**逐字相同的五行（旧 L895 / L1301 / L2525 / L3717）。
 *
 * 它们不是"懒惰"，是"没有这个函数"的必然结果 —— 而代价是可测的：
 *   加一个 hook 字段要改 **4 处**（`binders_entered` 那次就是这么加的，
 *   见 `conv.h` 的 RPIDIAG-01 注释）。
 *
 *  第 4 处传的是 `&c`（一个栈上的 `inf_ctx`），前三处传 `c`（指针）。
 *   ⇒ 本函数收 `inf_ctx *`，两种调用都成立。
 *
 *  `binders_entered` 恒 NULL：它是 **S1-1 / RPIDIAG-01 的只读观测点**，
 *   生产路径不观测。要观测的调用者必须**显式**在拿到 hooks 之后再赋值 ——
 *   那正是"这是个观测点、不是能力"在代码里的形态。 */
static void inf_hooks_set(lz2_conv_hooks *h, inf_ctx *c)
{
    h->type_of = inf_conv_type_of;
    h->is_prop = inf_conv_is_prop;
    h->ctx = c;
    h->fuel = &c->fuel;
    /* S1-1 / RPIDIAG-01：只读观测点；生产路径不观测 ⇒ NULL。 */
    h->binders_entered = NULL;
}

/* ------------------------------------------------------------------ */
/* 六个构造子                                                          */
/* ------------------------------------------------------------------ */

static lz2_verdict inf_sort(inf_ctx *c, lz2_lvl l, lz2_term *out) {
    /* Sort l : Sort (l+1)
     *
     *  **LVL-OVF（修）**：修前这里直接写 `l + 1u`。
     *
     *   `lz2_lvl` 是 `unsigned int` ⇒ `l == 0xFFFFFFFFu` 时 `l + 1u` **回绕成 0**。
     *   实测 ：
     *       lz2_infer(Sort 4294967295)         = YES，推出的类型层级 = **0**
     *       lz2_check(Sort 4294967295 : Prop)  = **YES**
     *   ⇒ **最大的宇宙被判成 Prop**。这是一条**被内核认证的假打字判断**
     *     （`Prop` 之上的一切都成了同一层，正是 `Type:Type` 的入口形态之一）。
     *
     *   方向：回绕**不是**"判不了"，是"算错了"。所以既不能返回 YES，
     *         也不该报 `LZ_E_ARENA_FULL`（arena 根本没满 —— P-51.4「名字是断言」）。
     *   ⇒ 返回 `INC + CUT_LEVEL`：这是**层级**约束无法判定，与 `lz2_cut` 的
     *     六个值里 `LZ2_CUT_LEVEL` 的定义逐字一致（"层级约束无法判定"）。
     *
     *    为什么不是 `LZ_E_*`：K-8.1 是封闭枚举，且"宇宙层级到头了"不是
     *     一个**错误**（输入是合法的 `Sort l`），是**本实现的可判定边界**。
     *     `INC` 让调用者能区分"这个宇宙太大了"与"你的项写错了"。 */
    {
        lz2_lvl s = 0u;
        lz2_err e = lz2_level_succ_ex(c->a, l, &s);
        if (e == LZ2_E_LEVEL_OVERFLOW) return lz2_v_inc(LZ2_CUT_LEVEL, 0u);
        if (e != LZ_OK) return lz2_v_err(e, 0u);
        e = lz2_sort_scoped(c->a, c->level_scope, s, out);
        return e == LZ_OK ? lz2_v_yes() : lz2_v_err(e, 0u);
    }
}

static lz2_verdict inf_var(inf_ctx *c, uint32_t i, lz2_term *out) {
    /* **K-4.5：必须真的查 Θ**。查不到 ⇒ E-BAD-DEBRUIJN
     *
     * **P0-11：必须用 `_ex`（rebase 版）**。Θ 里存的是**推入时刻**的开放项，
     * 而现在读的时候深度更大 ⇒ 直接用旧入口会指错层（见 `lz2_theta_lookup_ex`
     * 的注释与 tools/p0r01_p11_probe.py 的实测表）。
     *
     * 结构判据：本文件里对 `lz2_theta_lookup(`（非 `_ex`）的调用应当只有 0 处。 */
    lz2_err e = lz2_theta_lookup_ex(c->a, c->th, i, out);
    if (e != LZ_OK) return lz2_v_err(e, 0u);
    return lz2_v_yes();
}

static lz2_verdict inf_const(inf_ctx *c, lz2_term t, uint32_t obj,
                             lz2_term *out) {
    /* GAP-1：常量必须能给出**类型**。P4：类型是模板，按声明的 arity 与
     * Const 的层级实参实例化后再返回；arity 查询失败、缺/多实参都不得
     * 默认为空实参。 */
    lz2_term tmpl = LZ2_TERM_NONE;
    lz2_lookup lk = c->env->get_type(c->env->ctx, obj, &tmpl);
    uint32_t arity = 0u;
    uint32_t cnt;
    const struct lz2_tnode *tn;

    if (lk == LZ2_LOOKUP_MISSING) return lz2_v_err(LZ_E_BAD_REF, t);
    if (lk != LZ2_LOOKUP_OK) return lz2_v_err(LZ_E_STUCK, t);

    if (c->env->get_level_arity != NULL) {
        lz2_lookup al = c->env->get_level_arity(c->env->ctx, obj, &arity);
        if (al == LZ2_LOOKUP_MISSING) return lz2_v_err(LZ_E_BAD_REF, t);
        if (al != LZ2_LOOKUP_OK) return lz2_v_err(LZ_E_STUCK, t);
    }
    cnt = lz2_const_level_count(c->a, t);
    if (cnt != arity) return lz2_v_err(LZ_E_BAD_REF, t);
    tn = lz2_get(c->a, t);
    if (tn == NULL) return lz2_v_err(LZ_E_BAD_REF, t);

    if (arity != 0u ||
        (tn->flags & (uint8_t)LZ2_F_CONST_LVLS) != 0u) {
        lz2_lvl cargs[LZ2_MAX_STRUCT_DEPTH];
        lz2_lscope sc;
        uint32_t i;
        lz2_err e;
        lz2_term inst = LZ2_TERM_NONE;
        if (arity > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
            return lz2_v_err(LZ_E_ARENA_FULL, t);
        }
        for (i = 0u; i < arity; i += 1u) {
            e = lz2_const_level_get(c->a, t, i, &cargs[i]);
            if (e != LZ_OK) return lz2_v_err(e, t);
            /* P5: a parameter in an argument belongs to the *current* scope,
             * not to the constant's template scope. */
            e = lz2_level_scope_check(c->a, c->level_scope, cargs[i]);
            if (e != LZ_OK) return lz2_v_err(e, t);
        }
        sc.n_params = arity;
        e = lz2_term_instantiate_levels(c->a, &c->lws, tmpl,
                                        cargs, arity, sc, &inst);
        if (e != LZ_OK) return lz2_v_err(e, t);
        tmpl = inst;
    }
    if (c->level_scope.n_params != 0u || arity != 0u ||
        (tn->flags & (uint8_t)LZ2_F_CONST_LVLS) != 0u) {
        lz2_err se = lz2_term_level_scope_check(c->a, c->level_scope, tmpl);
        if (se != LZ_OK) return lz2_v_err(se, t);
    }
    *out = tmpl;
    return lz2_v_yes();
}

/* Pi：K-2.8 的两分支规则。
 *
 * **规则本身不在这里重复**（P-47.4）：
 *   它在 `lz2_level_of_pi`（level.c）与 `lz2_level_of_pi_of_types`（level.c）。
 *   均衡与类型层级的对应关系也在那里。
 *
 * **本函数只做三件事**：infer(A) → 扩Θ → infer(B) → 调封装。
 *   ⇒ 本文件里**不应出现** `dom_` 开头的局部量（check_dup.py 卡口）
 *
 * 历史：P-17（infer 的 Pi 分支多减了 1）正是因为
 *   本函数曾经**自己推导** “它的第一个参数是什么”，而推导错了。
 *   均衡偏差详见 design/kernel/DUP-AUDIT.md §2 ①。
 */
static lz2_verdict inf_pi(inf_ctx *c, lz2_term dom, lz2_term cod,
                          lz2_term *out) {
    lz2_term dom_ty = LZ2_TERM_NONE;
    lz2_term cod_ty = LZ2_TERM_NONE;
    lz2_verdict v;
    lz2_lvl result_lvl = 0;
    uint32_t saved = lz2_theta_depth(c->th);
    lz2_err e;

    /* 1. infer(A) */
    v = inf(c, dom, &dom_ty);
    if (!lz2_v_is_yes(v)) return v;

    /* 2. 扩 Θ：x : A —— **P0-8：必须 lift**（用 _ex 入口） */
    e = lz2_theta_push_ex(c->a, c->th, dom, 0u, NULL);
    if (e != LZ_OK) return lz2_v_err(e, dom);

    /* 3. infer(B) —— 视角在 `theta_push_ex` 里**已经换过**
     *
     * `theta_push_ex` 把 `dom` 存成了**新视角下的项**（自由 Var 整体 +1），
     * 而 `cod` 也要按同一层变化解释：B 里写着的 `Var i` 现在指向 Θ 的第 i 层，
     * B 里对 A 绑定的引用（按旧视角写的 `Var j`）在新视角下编号 +1。
     *
     * ⇒ **不要在这里再 lift `cod`。** 实测（Θ=[T]，`Π(dom=T, cod=T)`）：
     *
     *     不额外 lift  : YES   ← 正确（cod 的 `Var 0` 在新视角下解到 A 绑定 = T）
     *     额外 lift 1  : BAD_DEBRUIJN（`Var 0`→`Var 1`，落到 Θ 外）
     *
     *  历史：本函数曾经在这里 `lift(cod,1)` + `lower(cod_ty,1)`，
     *   那是给 `inf_lam` 的缺陷做补偿的（P0-8 早期的"手工换视角"写法）。
     *   P0-11 把 rebase 收进 `lz2_theta_lookup_ex` 之后，这一对就成了
     *   **双重换视角** ⇒ 依赖域的 Π 一律 BAD_DEBRUIJN。
     *   ⇒ **判据（tools/check_dup.py）**：`inf_pi` 内不得出现 `lz2_lift(..., cod, ...)`
     *     与 `lz2_lower(..., 1, ...)`。
     *
     * `cod_ty` 是"在扩展后的 Θ 下推出的类型"，与 `dom` 一起构成 Π 时**不需要**
     * 再降层：`dom` 与 `cod_ty` 都在同一（扩展后）视角下，Π 自身不引入新绑定。 */
    v = inf(c, cod, &cod_ty);
    (void)lz2_theta_pop_to(c->th, saved);
    if (!lz2_v_is_yes(v)) return v;

    /* 3b. **`cod_ty` 出 binder：降一层回 Θ 的原视角**（P0-11 的修法）
     *
     * 位移是 `cod` 经过的那一层：进 binder 时 `theta_push_ex` 把 `dom` 存成
     * 新视角，`cod` 也按新视角解释 ⇒ 推出的 `cod_ty` 里的自由 Var 同样带 +1。
     * 而它要和 `dom_ty`（旧视角）一起构成 Π。⇒ **出：`lower(cod_ty, 1)`**。
     *
     *  **CB-1 的降级（XA2-03 之后重写这一节）**
     *
     * 修前这里写着"lower **当前不可观测**：能通过层级检查的 `cod_ty` 都是
     * `Sort`（无自由 Var）⇒ lower 恒等 ⇒ 删掉不改变任何用例"。
     *
     * **那个论证的方向是反的**（P-28 的实例：把"缺陷导致的现象"当成"定律"）：
     *
     *     不是"`cod_ty` 恒为 Sort ⇒ lower 无害"
     *    而是"**因为 `inf_pi` 根本推不出非 Sort 的 `cod_ty`（一律 STUCK），
     *           所以 lower 从未生效**"
     *
     * ⇒ 是**缺陷**让 lower 看起来恒等，不是 lower 真的恒等。
     * ⇒ CB-1 的状态从「覆盖边界」改为「**被缺陷掩盖的真断言**」：
     *   `lz2_lower(cod_ty, 1)` 在 `cod_ty` 含自由（Θ 级）Var 时**确实改变索引**，
     *   而那种 `cod_ty` 现在**真的会被产生**（`XA2-03` 之后依赖余域不再 STUCK）。
     *
     * 实测（修 XA2-03 之后，`tests/kernel2/test_regress_round2.c` 的 (3d)）：
     *
     *     Θ = [T : Type 0]，  Π(x : T). T
     *       infer(dom=T)  = Sort 1                    ⇒ dom_ty   = Sort 1
     *       infer(cod=T)  = 在 x 之内看 = Var 2       ⇒ cod_ty   = Var 2  ← **自由 Var！**
     *       lower(cod_ty, 1) ⇒ Var 1                  ← **lower 在这里真的起作用**
     *
     *  因此**不允许删掉这一步**：删掉后 (3d) 会从 `Sort 1` 变成
     *   `BAD_DEBRUIJN`（`Var 2` 出 Θ）—— 那正是 `tools/check_dup.py` 的
     *   `@in:inf_pi@ lz2_lower` 判据（期望 1）在守的东西，现在它守的是一个
     *   **可观测**的断言，不再是恒等操作。
     *
     *  与它**成对的那个 `lift(cod,1)` 已删除**：`cod` 本来就在 A 的 binder
     *   之下解释，再 lift 就是**双重换视角** —— 那正是 P0-11 第一版的错。
     *   两者不对称：`lift` 错、`lower` 对。 */
    {
        lz2_term ty_back = LZ2_TERM_NONE;
        e = lz2_lower(c->a, cod_ty, 1u, &ty_back);
        if (e != LZ_OK) return lz2_v_err(e, cod);
        cod_ty = ty_back;
    }

    /* 4. Π 的类型层级——**调封装，不自己算**（P-47.2）。
     *
     * **P-17 后的新写法**：
     *
     *   旧：
     *     v = 取层级(c, dom_ty, &lvlA);
     *     局部量 = 取层级(dom_ty);          ← 重新表达了 "那个参数是什么"
     *     v = 取层级(c, cod_ty, &lvlB);
     *     lz2_level_of_pi(局部量A, 局部量B)
     *
     *   新：
     *     lz2_level_of_pi_of_types(dom_ty, cod_ty, &result_lvl)
     *     ↑ 内部做取层级 + 调规则
     *
     *   ⇒ 本函数里**不再出现** `dom_` 开头变量 / "减 1"
     *   ⇒ 由 tools/check_dup.py 的 grep 卡口保证
     *   ⇒ **P-17 从"可能发生"变成"写不出来"**
     *
     *   注意：封装会检查 `A_ty` / `B_ty` 是否为 `Sort`；
     *   若不是（比如 A 本身不是类型），返 LZ_E_STUCK。
     *
     * ====================================================================
     *  XA2-03：**"取层级"必须问 `infer`，而不是问 `whnf`**
     * ====================================================================
     *
     * 修前这里是：
     *
     *     v = whnf_to_sort(c, dom_ty, &dom_ty_w);     // whnf + 断言是 Sort
     *     v = whnf_to_sort(c, cod_ty, &cod_ty_w);     // 同上
     *
     * `whnf_to_sort` 问的是"**这个项**能不能归约成 `Sort n`"。而 K-2.8 的
     * `dom_sort` / `cod_ty_lvl` 要的是"**这个项的类型**的层级"：
     *
     *     dom_ty  = infer(A)          ⇒ Sort la          （A 的类型）
     *     cod_ty  = infer(B)          ⇒ 可能是 Sort lb   （B 的类型）
     *
     * 而 `cod_ty` 在**依赖余域**下**不是** `Sort`，是一个指向绑定的 `Var`：
     *
     *     Θ = [P : Prop]，  Π(x : P). x
     *       infer(P)  = Sort 0                    ⇒ dom_ty = Sort 0
     *       infer(x)  = Var 1（= P，在 x 的 binder 之内看）⇒ cod_ty = Var 1
     *     whnf_to_sort(Var 1) ⇒ **STUCK** ⇒ 整个 Π 推不出类型
     *
     * 这不是病态输入：**任何依赖余域**都会落到这里。修前它的实际后果是
     * "本内核推不出任何依赖 Π 的层级"（`P → P : Prop` 都推不出来）。
     *
     * ⇒ 修法：层级来自 **`infer(dom_ty)` 与 `infer(cod_ty)`**，不再来自 whnf。
     *   `infer(cod_ty)` 对 `Var` 走 Θ（O(1) 查表），对其它形态走各自的规则
     *   ⇒ **一个入口覆盖全部形态**（不像"cod_ty 是 Var 时查 Θ"那样写两个实现）。
     *   递归良基：沿 `cod_ty` 的结构下降；`c->depth` 每层 +1，超限 INC。
     *
     *  **不许**改回 `whnf_to_sort(cod_ty)`：那会让 `P → P` 从 YES 变 STUCK，
     *   而 `test_regress_round2` 的 (3a)(3b)(3c) **就是**这个回退的判据。 */
    {
        lz2_term dom_ty_w = LZ2_TERM_NONE;
        lz2_term cod_ty_w = LZ2_TERM_NONE;

        /* **dom 侧：保持一次 infer + whnf**（不许多走一次 infer）。
         *
         * `dom_ty` **就是** `infer(A)` —— 也就是"`A` 的类型"，而
         * `lean-spec/Level.lean:116` 的 `lA` 正是它的层级。
         * `A = Sort sa ⇒ dom_ty = Sort(sa+1) ⇒ la = sa+1`（一次 infer 即到位）。
         *
         *  曾经在这里再 infer 一次（`infer(dom_ty)`）：那会给出 `la = sa+2`，
         *   实测让 `test_conformance` 的 T-I-6/7/8 与 `test_infer` 的
         *   `expect_pi` 四条全部"实际比期望多 1"（3 vs 2、4 vs 3）。
         *   R-8 的教训：**"层级"这个词在本仓出现了两次，含义不同** ——
         *     · `dom_ty = infer(A)`：**A 的类型**（一个项）
         *     · `la = sort_level(dom_ty)`：**A 的类型的层级**（一个数）
         *   `lz2_level_of_pi_of_types` 自己取 `sort_level`，所以调用方只 supply
         *   `dom_ty` 的**归约形态**，不要再自己提一层。
         *  也不能只 whnf 不 infer：`dom_ty` 可能就是 `Sort sa`，`whnf` 不动它
         *   ⇒ 这一步只是把可能存在的 redex 吃掉（`whnf_to_sort`）。 */
        /*  **修（）：dom 侧与 cod 侧**对称**（按 tag 分支）**
         *
         * *
         *    Θ = [x : Const(900)]（x : A，而 A : Sort 1）
         *    ① `infer(Var 0)` => YES `tag=2(Const)` => `dom_ty = Const(A)`
         *    ② `infer(Pi(Var 0, Sort 1))` => **STUCK**
         *    ⇒ 而语义上完全合法：`x : A` 且 `A : Sort 1` ⇒ `Π(x:A). Type` 合法
         *
         *    根因：`whnf_to_sort(Const(A))` 失败
         *      —— `A` 的 `whnf` 仍是 `Const(A)`（opaque，不展开），它不是 Sort
         *
         * ## 为什么这是"不对称"
         *
         *    `cod` 侧（本函数下方，`XA2-03` 的修法）**早就有**两条路：
         *        ① `whnf(cod_ty)` 是 `Sort lb`  ⇒ 直接用
         *        ② 不是 `Sort`                    ⇒ 求它的类型
         *    ⇒ 而 `dom` 侧只有 ① ⇒ **同一个 bug 的两侧，修了一侧**
         *
         * ## 为什么**不能**无条件 infer（这是 `R2-01` 的历史教训）
         *
         *    本函数上方的注释记录了：无条件再 `infer` 会让
         *    `test_conformance` 的 T-I-6/7/8 与 `test_infer` 的 `expect_pi` 四条
         *    **全部"实际比期望多 1"**（3 vs 2、4 vs 3）
         *    ⇒ 所以必须**按 tag 分支**，只在**不是 `Sort`** 时才 `infer`
         *
         *  风险：那几条对层级**极其敏感** ⇒ 本改动必须跑全套并逐条核对。 */
        {
            lz2_term w = LZ2_TERM_NONE;
            v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel,
                         dom_ty, &w, &c->fuel);
            if (!lz2_v_is_yes(v)) return v;
            if (lz2_is_sort(c->a, w)) {
                dom_ty_w = w;                        /* ① 直接用 */
            } else {
                lz2_term dom_ty_ty = LZ2_TERM_NONE;  /* ② 求它的类型 */
                v = inf(c, dom_ty, &dom_ty_ty);
                if (!lz2_v_is_yes(v)) return v;
                v = whnf_to_sort(c, dom_ty_ty, &dom_ty_w);
                if (!lz2_v_is_yes(v)) return v;
            }
        }

        /* **cod 侧是本条修法**（XA2-03）。分两支，**按 tag 判**，不按错误码：
         *
         *   ① `whnf(cod_ty)` 是 `Sort lb`  ⇒ `lb` 就是"B 的类型的层级"
         *   ② `whnf(cod_ty)` 不是 `Sort`   ⇒ `cod_ty` 不是宇宙（`Var` / `Π` / `App`）
         *      ⇒ 它**没有层级**；有层级的是"它的类型的类型"
         *      ⇒ `infer(cod_ty)` 一次（**这一层是语义上必需的，不是多提**）
         *
         *  **不许**无条件 `infer(cod_ty)`（`Sort(sb+1)` 再 infer ⇒ 每个宇宙多 1 级，
         *   P-31）。 */
        {
            lz2_term w = LZ2_TERM_NONE;
            v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel,
                         cod_ty, &w, &c->fuel);
            if (!lz2_v_is_yes(v)) return v;
            if (lz2_is_sort(c->a, w)) {
                cod_ty_w = w;                       /* ① 直接用 */
            } else {
                lz2_term cod_ty_ty = LZ2_TERM_NONE;  /* ② 求它的类型 */
                v = inf(c, cod_ty, &cod_ty_ty);
                if (!lz2_v_is_yes(v)) return v;
                v = whnf_to_sort(c, cod_ty_ty, &cod_ty_w);
                if (!lz2_v_is_yes(v)) return v;
            }
        }
        {
            lz2_lvl lv_dom = 0u, lv_cod = 0u;
            if (lz2_try_sort_level(c->a, dom_ty_w, &lv_dom) != LZ_OK ||
                lz2_try_sort_level(c->a, cod_ty_w, &lv_cod) != LZ_OK) {
                return lz2_v_err(LZ_E_STUCK, dom);
            }
            /* P5: unified Pi rule imax(dom_sort, cod_sort). */
            e = lz2_level_of_pi_ex(c->a, &c->lws, lv_dom, lv_cod, &result_lvl);
        }
    }
    if (e != LZ_OK) return lz2_v_err(e, dom);

    e = lz2_sort_scoped(c->a, c->level_scope, result_lvl, out);
    return e == LZ_OK ? lz2_v_yes() : lz2_v_err(e, 0u);
}


/* Lam：类型是 Π A B */
static lz2_verdict inf_lam(inf_ctx *c, lz2_term dom, lz2_term bod,
                           uint32_t name, lz2_term *out) {
    lz2_term bod_ty = LZ2_TERM_NONE;
    lz2_term pi = LZ2_TERM_NONE;
    lz2_verdict v;
    uint32_t saved = lz2_theta_depth(c->th);
    lz2_err e;

    /*  **第 22 处差异已修（随机差分测试发现）**
     *
     * 修前这里先推 `dom` 的类型：
     *
     *     lz2_term dom_ty = LZ2_TERM_NONE;
     *     v = inf(c, dom, &dom_ty);
     *     if (!lz2_v_is_yes(v)) return v;      ← 域推不出来 ⇒ 整个 λ 失败
     *
     * ⇒ **空 Θ 下 `inf(Var i)` 恒 BAD_DEBRUIJN**
     *   ⇒ **域里含自由 `Var` 的 λ 一律失败**
     * ⇒ ⇒ 而 **Lean 规范 `Infer.lean:168-174` 的 `.lam` 分支**不推域**：
     *
     *       | .lam x A b =>
     *         match inferCore env isProp m (Ctx.extend ctx x A) b with
     *         | some B => some (.pi x A B)      ← **A 原样放进 Π**
     *
     *     而 `InferExt.lean:4006-4012`（语料用的那个）与规范**逐字一致**。
     *
     * 实测 200 项随机语料（`tests/rand/snapshot/`）：`infer` 有 **6 条**
     *   C=INC / Lean=YES，全是"λ 的域含自由 Var"：
     *     rt-42-0029 域=LetIn(Var 1,…)   rt-42-0060 域=Var 0
     *     rt-42-0081 域=Var 2            rt-42-0114 域=Pi(Var 1,…)
     *     rt-42-0151 域=Pi(Var 0,…)      rt-42-0156 域=App(Var 2,…)
     * ⇒ ⇒ **删掉这一步后，C 向 Lean 规范对齐**（那 6 条从 INC 变成 YES）。
     *
     *  **`dom_ty` 从不进入 Θ**：`lz2_theta_push_ex` 存的是 `dom`
     *   （内部 `lz2_lift(a, type, 1u, …)`，见 `infer.c:169-186`），
     *   与 Lean 的 `pushEx`（`Theta.lean:133-138`）**逐字一致**
     *   ⇒ **删它对体的推断环境零影响**（改前现为 Θ 的内容完全相同）。
     *
     *  **域里的自由 `Var` 仍会在推 `bod` 时被查到** —— 因为 Θ 里存的是 `dom`
     *   **本身**（lift 1 之后），**不是** `dom_ty`。这正是"λ 扩 Θ"的语义所在。
     *
     *  删掉的**唯一**语义：不再要求"域必须可推断"这条前置条件。
     *   剩余风险面已核实：`inf_lam` 是 `static`，唯一调用点是 `LZ2_T_LAM` 分派；
     *   `test_infer.c` 的 P0-11 段（L421-464）的域是**可查的** `Var 0`
     *   ⇒ 删掉后仍 YES（不依赖本条前置条件）。
     *
     * 判据：`tests/kernel2/test_diff_22_inf_lam_domain.c`
     *       （`EXPECT_DOMAIN_INFER_FAILS 0` —— 自我预言已应验，已切到"应给 YES"）
     * 登记：`design/kernel/AXIOMS.md` §「第 22 处差异」 */

    e = lz2_theta_push_ex(c->a, c->th, dom, name, NULL);
    if (e != LZ_OK) return lz2_v_err(e, dom);

    v = inf(c, bod, &bod_ty);
    (void)lz2_theta_pop_to(c->th, saved);
    if (!lz2_v_is_yes(v)) return v;

    /* ====================================================================
     *  XA2-04：余域是 **`bod_ty`**（体的类型），**不是** `dom` 的副本
     * ====================================================================
     *
     * 修前这里是 `lz2_pi(c->a, dom, dom, name, &pi)` —— 余域被写成了域本身。
     * 实测（`test_regress_round2` 的 (4c)）：
     *
     *     Θ = [T : Type 0]，项 = λ(x : Type0). T
     *       修前：infer(λ …) = Π(Type0, **Type0**)
     *       正确：infer(λ …) = Π(Type0, **T**)
     *
     * 这个缺陷之所以长期没被发现，是因为 `test_infer.c` 的用例是 `λ(z:T).z`：
     * 体是 `z`，它的类型**就是** `dom` ⇒ "余域 == 域"在该用例上**恰好**成立
     * （P-5：用例选得太巧）。
     *
     * 影响：`lz2_check` 比较 `infer(f)` 与 `B`。余域写错 ⇒ 一个余域错的 λ
     * 会被判成对的类型 ⇒ **假 YES**（`test_regress_round2` 的 (4f) 钉住它）。
     *
     * ## 为什么不需要像 `inf_pi` 那样 `lower`
     *
     * `inf_pi` 的 `cod_ty` 与 `dom_ty` 要一起构成 Π 的**类型**，而 `cod_ty` 是在
     * 扩展后的 Θ 下推出的 ⇒ 出 binder 要降一层（P0-11）。
     * 这里 `bod_ty` 的角色不同：它是 λ 的**类型**的**余域**，本来就处在
     * "`x : A` 之下"的位置 —— 与 Π 的写法**同构**，**正好**要保留 `x` 的绑定
     * ⇒ **不需要** lower。实测：(4c) 断言余域是 `Var 1`（Π 体内看到的 T），
     * 直接用 `bod_ty` 原样即对；再 lower 一次会变成 `Var 0` ⇒ (4c) 红。 */
    e = lz2_pi(c->a, dom, bod_ty, name, &pi);
    if (e != LZ_OK) return lz2_v_err(e, dom);
    *out = pi;
    return lz2_v_yes();
}

/* App：fn 的类型应是 Π A B，**且 arg : A**，结果类型是 B[x := a]
 *
 * ============================================================================
 *  SF-01（P0-3）：本函数以前**不检查参数类型**
 * ============================================================================
 *
 * 旧行为（`TODO(M4)：检查 arg : A。本模块不做（需要 conv）`）：
 *
 *   infer((λ (x : Prop). x) (λ (y : Type 0). y))  →  YES = Sort 0
 *                                        ↑ 参数类型与域完全不同
 *
 * 根因不是"TODO 没做"，是 **C 与 Lean 规范分叉了**：
 *   `Infer.lean:154-160` 的 `.app` 分支**一直**在做
 *     `inferCore a` 然后 `conv Ta A`
 *   ⇒ 规范里有、C 里没有 ⇒ 这不是"未实现的功能"，是"实现少了一步"。
 *
 * 本节按 `Infer.lean:154-160` 逐行补上（判据 P-47.1）：
 *
 *     match inferCore env isProp m ctx f with
 *     | some (.pi x A B) =>
 *       match inferCore env isProp m ctx a with
 *       | some Ta =>
 *         match conv env isProp m Ta A with     ← **这一步以前缺**
 *         | true  => some (subst x a B)
 *         | false => none
 *
 * ============================================================================
 *  错误码的选择（P-51.4 的诚实说明）
 * ============================================================================
 *
 * 参数类型与域不匹配，语义上是"类型错误"，不是"归约卡住"。
 * 但 `term.h` 的错误码闭集里**没有 `TYPE_MISMATCH`**：
 *
 *   闭集（16 个）：OK / ARENA_FULL / ARENA_ALIGN / DEPTH_EXCEEDED / BAD_REF /
 *                  BAD_DEBRUIJN / STUCK / OBJ_NOT_FOUND / OBJ_READONLY /
 *                  OBJ_BAD_NAME / NOT_INITED / ALREADY_INITED / REENTRANT /
 *                  MOD_CONFLICT / REPORT_AGGREGATED / INTERNAL
 *
 * ⇒ **本处复用 `LZ_E_STUCK`**：它在本文件里已经承担"这是类型错误、
 *   不是预算问题"的角色（`inf_pi` / `inf_app` 用它表示"不是 Sort / 不是 Π"）。
 *
 * ⇒ **这是已知的名字说谎**（P-51.4）：错误码叫 STUCK，实际含义是"类型不匹配"。
 *    它被登记在 `design/kernel/EXTERNAL-REVIEW-FOLLOWUP.md` 的 **P0-9**，
 *    作为"待新增 `LZ_E_TYPE_MISMATCH`"的证据。
 * ⇒ **判据**：读这个错误码的人应当能从这里知道它可能意味着两件事 ——
 *    ① 归约卡住 / 形态不是预期的构造子；② **参数类型与域不匹配**。
 *    新增错误码时要同步改的位置：KERNEL.md §8.2 表格 + term.h 枚举 +
 *    `lz2_err_name`（term.c）+ 12 个 .c 里的 switch。
 *
 * ============================================================================
 *  递归良基（infer → conv → infer）
 * ============================================================================
 *
 *   inf_app ──► lz2_conv ──► lz2_conv_rpi ──► hooks->type_of ──► inf
 *
 * 三把锁（详见 conv.c 的文件头）：
 *   ① `c->fuel` 共享且**只减不增**：conv 每调一次 type_of 前先 `red -= 1`，
 *      而本函数把 `c->fuel` 的地址交给 hooks ⇒ **同一条预算链**。
 *   ② `rpi_depth`（`LZ2_MAX_RPI_DEPTH`）：conv.c 内部的硬闸。
 *   ③ `c->depth`：每层 inf 递归 +1，超 `LZ2_MAX_STRUCT_DEPTH` 即 Cut。
 *   ⇒ 循环每绕一圈 ①②③ 至少各推进一次 ⇒ 不可能无限交替。
 *
 * **fuel 消耗曲线**：旧版 App 分支只消耗 `infer(fn)` + `infer(arg)` 的燃料；
 * 现在多了一次 `conv(Ta, A)`。⇒ 同一输入消耗**更多**燃料（不是更少）。
 * 这不是退化：fuel 是预算，消耗增加只可能让"能判定的更早判不了"，
 * **不可能让不该相等的判成相等**（方向保守）。
 * `test_soundness.c` 的 P0-7 段落断言"传假 ctx 不得让判定变宽"。
 */
static lz2_verdict inf_app(inf_ctx *c, lz2_term fn, lz2_term arg,
                           lz2_term *out) {
    lz2_term fn_ty = LZ2_TERM_NONE;
    lz2_term w = LZ2_TERM_NONE;
    lz2_term arg_ty = LZ2_TERM_NONE;
    lz2_term dom = LZ2_TERM_NONE;
    lz2_verdict v;

    v = inf(c, fn, &fn_ty);
    if (!lz2_v_is_yes(v)) return v;

    /* 归约到一个 Pi */
    v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel,
                 fn_ty, &w, &c->fuel);
    if (!lz2_v_is_yes(v)) return v;
    if (!lz2_is_pi(c->a, w)) return lz2_v_err(LZ_E_STUCK, fn);

    /* ---- Infer.lean:156-158：`inferCore a` 然后 `conv Ta A` ---- */
    {
        lz2_conv_hooks hooks;
        lz2_verdict cv;

        /* **X-19 第二步**：原来靠上面 7 行外的 `if (!lz2_is_pi(...))` 守卫。
         * 7 行的间隙正是 X-19 说的"守卫是纪律、不在类型里"⇒ 改成 try。 */
        if (lz2_try_binding_dom(c->a, w, &dom) != LZ_OK) {
            return lz2_v_err(LZ_E_STUCK, fn);
        }

        /* (1) infer(arg) = Ta */
        v = inf(c, arg, &arg_ty);
        if (!lz2_v_is_yes(v)) return v;

        /* (2) conv(Ta, A) —— **这一步就是 P0-3 的修复** */
        inf_hooks_set(&hooks, c);

        cv = lz2_conv_ws(c->a, c->env, &c->dl, &hooks, &c->lws, arg_ty, dom);

        /* INC 不得当成失败（K-4.2）：超预算时**整个 infer 转 INC**，
         * 而不是说"类型不等"。 */
        if (lz2_v_is_inc(cv)) return cv;
        if (!lz2_v_is_yes(cv)) {
            /* **类型不匹配** ⇒ 拒绝（见上面的"错误码的选择"）。 */
            return lz2_v_err(LZ_E_STUCK, arg);
        }
    }

    /* ---- Infer.lean:159：`subst x a B` ---- */
    {
        /* **X-19 第二步**：与 dom 同理（守卫在 32 行外）。 */
        lz2_term cod = LZ2_TERM_NONE;
        if (lz2_try_binding_bod(c->a, w, &cod) != LZ_OK) {
            return lz2_v_err(LZ_E_STUCK, fn);
        }
        /* 代入：B[x := arg]。用 rewrite 的替换语义（名字无关，按索引）。 */
        {
            extern lz2_err lz2_subst_var(lz2_arena *a, lz2_term body,
                                         uint32_t k, const lz2_term *args,
                                         lz2_term *out);
            /*  **codomain 不提到被绑变量**时，仍需把外层自由变量降一层：
             * 闭项 `lz2_lower` 直接返回原句柄（非依赖 App 脊柱仍为 O(1)）；
             * 含外层变量的依赖类型必须真正 lower，不能把 cod 原样当结果
             * （否则 `Π a:A. B` 在 B 不引用 a 时会把 B 中的 A 索引多留一层）。 */
            if (!lz2_mentions_var(c->a, cod, 0u)) {
                lz2_err e = lz2_lower(c->a, cod, 1u, out);
                if (e != LZ_OK) return lz2_v_err(e, fn);
                return lz2_v_yes();
            }
            {
                lz2_err e = lz2_subst_var(c->a, cod, 1u, &arg, out);
                if (e != LZ_OK) return lz2_v_err(e, fn);
                return lz2_v_yes();
            }
        }
    }
}

/* =====================================================================
 *  CIC-B3（阶段 B 块 2 / 块 3）：`infer(Ind)` 与 `infer(Construct)`
 * =====================================================================
 *
 * ## 先回答 Q1-Q3（它们决定了下面的规则）
 *
 * Q1  `Ind.params` 的元素**是类型**，不是绑定。
 *     `term.h:339` 逐字："每元素是一个**项**（参数的绑定类型，如 `Type 0`）"；
 *     `test_indexed.c:183` 的夹具是 `pv[0] = Sort 0`。
 *     ⇒ `I` 的类型必须由**本文件**搭出 `Π` 链（`Ind` 里没有现成的链）。
 *
 * Q2  `Ind.indices` 同理：元素是**索引的绑定类型项**（`test_indexed.c:184`）。
 *
 * Q3  `Ind` **没有结果 sort 字段**：`lz2_tnode` 只有 3 个 `uint32_t`
 *     （`a`/`b`/`c` = params / indices / ctors 的表头，三个都用掉了）。
 *     三条候选：
 *
 *       候选 a（由 `params` 的 sort 推）  **错**。反例是硬的：
 *            `Nat : Type` 的 `params` 是**空表** ⇒ 推不出 `Type`；
 *            而 `P : Prop` 与 `Q : Type` 在"零参数"下**不可区分**。
 *       候选 b（加字段）                  **不可行**：`lz2_tnode` 是 16 字节，
 *            全仓每个节点共享它的形状（`term.h` 明写"加字段 = 所有节点变大"）。
 *       候选 c（**本实现**）：**构造子签名本身就是那条 `Pi` 链**（`sig.h` 的
 *            B1-R2 已经把它规定成 `Pi` 链 + 体）。于是
 *
 *                sort(Ind) = 沿签名链每层的域类型叠 `lz2_level_of_pi`
 *
 *            零参的 `Nat`（签名是 `Pi(z : Prop). Type 0`）⇒ `Type 0`；
 *            `ctor : … : Prop` ⇒ `Prop`。**不需要新字段，也不需要猜。**
 *
 * ##  诚实边界
 *
 *   H-B3-1  `params` 的元素是**闭类型**，而且**没有名字/占位**：
 *           第 2 个参数的类型里**无法**引用第 1 个参数
 *           ⇒ "参数之间依赖"与"索引依赖参数"这份表示里**表达不出来**。
 *           ⇒ 表达不出来 ⇒ **INC**（不猜），**不**静默接受。
 *            **不补字段**：补字段要动 `lz2_tnode` ⇒ 那是表示层重构。
 *
 *   H-B3-2  `sort(Ind)` 沿**签名链**叠，而不是"各构造子返回类型的 sort 做 join"
 *           （设计 §6.1 B1-3 的措辞）。理由是后者要 `infer(返回类型)`
 *           = `infer(I p̄ ī)`，那**会回到本函数** ⇒ 循环（今天不炸，只因为
 *           `conv` 对 `Ind` 一律 INC）。签名链的域类型是**平坦的** ⇒ 可判。
 *           两者在良构输入上给同一个答案（返回类型的层级由 `infer(Ind)` 定）。
 *
 *   H-B3-3  形态 A（签名完全平，今天 `Ind.ctors` 的普遍形态）不提供宇宙信息
 *           ⇒ 若**所有**构造子都是形态 A，`s` 落到 `Prop`（可能比真实宇宙窄）。
 *           方向安全（窄：更多拒绝/INC，不会造假定理）。
 *
 *   H-B3-4  `Construct` 的**逐位参数类型检查**本块**没有做**（见块 3 那段）。
 *
 * ## 为什么本文件里没有新写任何"层级规则"或"相等性判断"
 *
 *   · 层级：每一步都调 `lz2_level_of_pi`（`level.c` 的唯一实现，P-47.2）
 *   · 相等：一切比较走 `lz2_conv`（`conv.h` 的判定性相等）
 *   · 代入：索引实例化走 `lz2_construct_indices`（`sig.c`，块 1 的产物）
 *   ⇒ 本文件只做"取签名 / 换视角 / 组装"三件琐事。
 */

/* 一张表里第 `i` 个元素，且**它必须是个能读的项**。
 *
 * 为什么不能只用 `lz2_table_get`：它只校验**表**（越界 / 坏链），不校验
 * **载荷**是项句柄。载荷坏了 ⇒ 后面的 `lz2_is_pi` 会静默返回 0
 * （X-19 的同一条纪律：宁可拒绝，不产生"看起来合法"的空值）。 */
static lz2_err inf_tbl_term(const lz2_arena *a, lz2_table t, uint32_t i,
                            lz2_term *out) {
    uint32_t v = 0u;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (lz2_table_get(a, t, i, &v) != LZ_OK) return LZ_E_BAD_REF;
    if (v == (uint32_t)LZ2_TERM_NONE) return LZ_E_BAD_REF;
    if (lz2_get(a, v) == NULL) return LZ_E_BAD_REF;
    *out = v;
    return LZ_OK;
}

/* 读 `Ind` 的三张表 + 三个长度。
 *
 * 为什么合成一个函数：`inf_ind` 与 `inf_construct` 都要读它们，而"先 params
 * 后 indices 后 ctors"这个**顺序**是 `term.h:336-343` 的字段顺序 ——
 * 若两处各写一遍，换顺序会让诊断信息**指错字段**（P-47.1）。 */
static lz2_verdict inf_ind_tables(inf_ctx *c, lz2_term ind, lz2_table *params,
                                  lz2_table *indices, lz2_table *ctors,
                                  uint32_t *n_params, uint32_t *n_indices,
                                  uint32_t *n_ctors) {
    if (lz2_try_ind_params(c->a, ind, params) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, ind);
    }
    if (lz2_try_ind_indices(c->a, ind, indices) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, ind);
    }
    if (lz2_try_ind_ctors(c->a, ind, ctors) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, ind);
    }
    if (lz2_table_len_ex(c->a, *params, n_params) != LZ_OK ||
        lz2_table_len_ex(c->a, *indices, n_indices) != LZ_OK ||
        lz2_table_len_ex(c->a, *ctors, n_ctors) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, ind);
    }
    /*  **`ctors` 可以为空**（`Inductive Empty : Type :=`）。
     *
     *  这里只读表，不判"零构造子合不合法"：合法性由 `lz2_ind_wellformed` 判
     *  （空 ctors + 未声明 arity = 半成品），宇宙由 `inf_ind` 判（零构造子时
     *  只剩 arity 一个来源）。曾经在这里拒绝空表，那会让 `Empty` 无法被推断
     *  —— 而拒绝本身不是"构造子的义务"，是把一条语义判断放在了读者里。 */
    return lz2_v_yes();
}

/* ---------------------------------------------------------------------
 * `Ind` 的 arity（`d`）⇒ 归纳自己的层级
 * ---------------------------------------------------------------------
 *
 * 标准 CIC 的归纳声明带 arity：一个项，其共域是 `Sort`。
 *
 *     `Sort l`                        —— 零参数零索引（`Nat : Type 0` ⇒ `l = 1`）
 *     `Π(p1:P1). … Π(īk). Sort l`     —— 一般形
 *
 * ## 为什么取的是**共域的 Sort 层级**，不是 arity 自己的层级
 *
 *   `I : Π(p̄). Sort l` 时 `I p̄ : Sort l` ⇒ 归纳自己住 `l`，而那句 `Π` 作为
 *   一个**类型**的层级是 `l`（Π 的层级取域/共域类型层级的较大者，共域
 *   `Sort l` 的类型是 `Sort (l+1)`……）。本函数只回答"归纳的结果宇宙是
 *   哪一层"：沿 Π 链走到体，`infer` 出它的类型，再取 `Sort` 的层数。
 *   这一步交给 `lz2_whnf_typing` + `lz2_try_sort_level`（与
 *   `inf_sig_tail_level` 同一条取值路径），不在这里重写层级算术。
 *
 * ## 出口
 *
 *   `arity == LZ2_TERM_NONE` ⇒ `*out_has = 0`，`*out_lvl` / `*out_cod` 无意义
 *   否则                     ⇒ `*out_has = 1`，`*out_lvl = l`，
 *                              `*out_cod` = 归一后的 `Sort l` 项
 *
 *   体的类型归一后不是 `Sort` ⇒ `INC/CUT_LEVEL`（H-B3-1 的"不猜"）：
 *   `arity` 的共域按定义必须是宇宙，取不出来说明这份声明坏或表达不出来。
 *   坏句柄 / Π 链成环       ⇒ `BAD_REF`。
 */
static lz2_verdict inf_arity_level(inf_ctx *c, lz2_term arity,
                                   lz2_lvl *out_lvl, lz2_term *out_cod,
                                   int *out_has) {
    lz2_term cur = arity;
    lz2_term w = LZ2_TERM_NONE;
    uint32_t steps = 0u;
    lz2_verdict v;

    *out_lvl = 0u;
    *out_cod = LZ2_TERM_NONE;
    *out_has = 0;

    if (arity == LZ2_TERM_NONE) return lz2_v_yes();

    /* 沿 Π 链走到体。上限只防"无限长"（每层至少占一个节点），**不是**语义上限。 */
    while (lz2_is_pi(c->a, cur)) {
        lz2_term bod = LZ2_TERM_NONE;
        if (steps >= c->a->nterms) return lz2_v_err(LZ_E_BAD_REF, arity);
        if (lz2_try_binding_bod(c->a, cur, &bod) != LZ_OK ||
            bod == (uint32_t)LZ2_TERM_NONE) {
            return lz2_v_err(LZ_E_BAD_REF, arity);
        }
        cur = bod;
        steps += 1u;
    }

    v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel, cur, &w, &c->fuel);
    if (!lz2_v_is_yes(v)) return v;
    if (lz2_try_sort_level(c->a, w, out_lvl) != LZ_OK) {
        return lz2_v_inc(LZ2_CUT_LEVEL, arity);
    }
    /*  共域的**项**（一个 Sort）也交回去：`inf_ind_step` 的自引用短路要把
     *  "本归纳的类型"push 进 Θ，而不是只记一个层号。取归一后的 `w`（它是
     *  `Sort l`），这样 push 的是解码后的形状，不是原始表达式。 */
    *out_cod = w;
    *out_has = 1;
    return lz2_v_yes();
}

/* ---------------------------------------------------------------------
 * 签名 = `Pi(a1:T1). … Pi(ak:Tk). 体`
 * ---------------------------------------------------------------------
 *
 * 返回：*out_ctor（签名项）、*out_body（链的体）、*out_n_binds（层数 k）、
 *       *out_n_pos（体的位置数；体不是应用串 ⇒ 0）。
 *
 * ##  `n_binds` 与 `n_pos` 是**两件**事（块 1 的 H-B2-3 踩过）
 *
 *   `cons : Pi(A). Pi(n). Pi(x). Pi(xs). Vec A (S n)`
 *   ⇒ **4 层绑定**，但返回类型里只有 **2 个位置**（`x`/`xs` 不出现）
 *   ⇒ 位置数**不能**用来反推绑定数。
 *
 * ## 位置数可以是 0（形态 A）
 *
 *   今天 23 个测试里 `Ind.ctors` 的表元**全部**是形态 A（裸类型）。
 *   合法性由 `sig.c` 在 **indexed** 档负责（P-59：构造时判）；
 *   这里若再判一次，就成了第二份形状规则。 */
static lz2_verdict inf_ctor_sig(inf_ctx *c, lz2_term ind, uint32_t idx,
                                uint32_t n_ctors, lz2_table ctors,
                                lz2_term *out_ctor, lz2_term *out_body,
                                uint32_t *out_n_binds, uint32_t *out_n_pos) {
    lz2_term ctor = LZ2_TERM_NONE;
    lz2_term body = LZ2_TERM_NONE;
    uint32_t n_binds = 0u;
    uint32_t n_pos = 0u;

    /* `term.c` 的 `lz2_construct` 明写"`idx` 的合法性由 infer 判"
     * ⇒ 越界在这里是**输入错**（BAD_REF），不是内部错误。 */
    if (idx >= n_ctors) return lz2_v_err(LZ_E_BAD_REF, ind);
    if (inf_tbl_term(c->a, ctors, idx, &ctor) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, ind);
    }

    {
        lz2_term cur = ctor;
        for (;;) {
            lz2_term bod = LZ2_TERM_NONE;
            if (!lz2_is_pi(c->a, cur)) break;
            /* 上限只防"无限长"（每层至少占一个节点）；**不是**语义上限（U-16）。 */
            if (n_binds >= c->a->nterms) return lz2_v_err(LZ_E_BAD_REF, ctor);
            if (lz2_try_binding_bod(c->a, cur, &bod) != LZ_OK ||
                bod == (uint32_t)LZ2_TERM_NONE) {
                return lz2_v_err(LZ_E_BAD_REF, ctor);
            }
            cur = bod;
            n_binds += 1u;
        }
        body = cur;
    }

    if (lz2_is_app(c->a, body)) {
        uint32_t n = lz2_get_app_num_args(c->a, body);
        if (n == 0u) return lz2_v_err(LZ_E_INTERNAL, body);
        n_pos = n;
    }

    *out_ctor = ctor;
    *out_body = body;
    *out_n_binds = n_binds;
    *out_n_pos = n_pos;
    return lz2_v_yes();
}

/* 作用域检查：结果索引实参里的自由变量必须落在构造子绑定器之内。 */
static int inf_term_scope_ok(const lz2_arena *a, lz2_term t, uint32_t n_binds,
                             uint32_t depth, uint32_t budget) {
    const struct lz2_tnode *n;
    uint32_t i, len;

    if (budget == 0u) return 0;
    if (t == LZ2_TERM_NONE) return 0;
    n = lz2_get(a, t);
    if (n == NULL) return 0;
    switch ((lz2_tag)n->tag) {
    case LZ2_T_SORT:
    case LZ2_T_CONST:
    case LZ2_T_IND:
        return 1;
    case LZ2_T_VAR:
        return ((uint64_t)n->a < (uint64_t)n_binds + (uint64_t)depth) ? 1 : 0;
    case LZ2_T_APP:
        return inf_term_scope_ok(a, (lz2_term)n->a, n_binds, depth, budget - 1u) &&
               inf_term_scope_ok(a, (lz2_term)n->b, n_binds, depth, budget - 1u);
    case LZ2_T_PI:
    case LZ2_T_LAM:
        return inf_term_scope_ok(a, (lz2_term)n->a, n_binds, depth, budget - 1u) &&
               inf_term_scope_ok(a, (lz2_term)n->b, n_binds, depth + 1u,
                                 budget - 1u);
    case LZ2_T_LETIN:
        return inf_term_scope_ok(a, (lz2_term)n->a, n_binds, depth, budget - 1u) &&
               inf_term_scope_ok(a, (lz2_term)n->b, n_binds, depth, budget - 1u) &&
               inf_term_scope_ok(a, (lz2_term)n->c, n_binds, depth + 1u,
                                 budget - 1u);
    case LZ2_T_CONSTRUCT: {
        lz2_table args;
        if (lz2_try_construct_args(a, t, &args) != LZ_OK) return 0;
        if (lz2_table_len_ex(a, args, &len) != LZ_OK) return 0;
        for (i = 0u; i < len; i += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, args, i, &v) != LZ_OK) return 0;
            if (!inf_term_scope_ok(a, (lz2_term)v, n_binds, depth,
                                   budget - 1u)) return 0;
        }
        return 1;
    }
    case LZ2_T_CASE: {
        lz2_term m = LZ2_TERM_NONE, s = LZ2_TERM_NONE;
        lz2_table brs;
        if (lz2_try_case_motive(a, t, &m) != LZ_OK) return 0;
        if (lz2_try_case_scrut(a, t, &s) != LZ_OK) return 0;
        if (lz2_try_case_branches(a, t, &brs) != LZ_OK) return 0;
        if (!inf_term_scope_ok(a, m, n_binds, depth, budget - 1u)) return 0;
        if (!inf_term_scope_ok(a, s, n_binds, depth, budget - 1u)) return 0;
        if (lz2_table_len_ex(a, brs, &len) != LZ_OK) return 0;
        for (i = 0u; i < len; i += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, brs, i, &v) != LZ_OK) return 0;
            if (!inf_term_scope_ok(a, (lz2_term)v, n_binds, depth,
                                   budget - 1u)) return 0;
        }
        return 1;
    }
    case LZ2_T_FIX: {
        lz2_table refs;
        if (lz2_try_fix_refs(a, t, &refs) != LZ_OK) return 0;
        if (lz2_table_len_ex(a, refs, &len) != LZ_OK) return 0;
        for (i = 0u; i < len; i += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, refs, i, &v) != LZ_OK) return 0;
            if (!inf_term_scope_ok(a, (lz2_term)v, n_binds, depth,
                                   budget - 1u)) return 0;
        }
        return 1;
    }
    case LZ2_TAG_COUNT:
        return 0;
    }
    return 0;
}

/* 标准 CIC 构造子结果体的前 `n_params` 个位置必须是参数绑定器本身。
 *
 * 构造子签名 `Pi(b0)...Pi(b{k-1}). I p̄ ī` 里，最外层 `n_params` 个绑定器就是
 * 族的参数（`inf_ind_step` 已把它们的域类型与 params 表对齐）；结果类型的前
 * `n_params` 个实参必须逐位回指这些绑定器（`Var(k-1-j)`）。索引实参不再要求
 * 等于绑定变量 —— 它们可以是依赖参数的任意计算项。 */
static lz2_verdict inf_ctor_param_pos_ok(inf_ctx *c, lz2_term body,
                                         uint32_t n_binds, uint32_t n_params) {
    lz2_term pos[LZ2_SIG_STACK_ARGS];
    lz2_term fn = LZ2_TERM_NONE;
    uint32_t n_pos = 0u;
    uint32_t j;
    int ovf = 0;

    if (n_params == 0u) return lz2_v_yes();
    if (n_binds < n_params) return lz2_v_err(LZ_E_BAD_REF, body);
    if (!lz2_is_app(c->a, body)) return lz2_v_err(LZ_E_BAD_REF, body);
    n_pos = lz2_get_app_num_args(c->a, body);
    if (n_pos < n_params) return lz2_v_err(LZ_E_BAD_REF, body);
    if (n_pos > (uint32_t)LZ2_SIG_STACK_ARGS) {
        return lz2_v_err(LZ_E_ARENA_FULL, body);
    }
    if (lz2_get_app_args(c->a, body, &fn, pos, n_pos, &ovf) != n_pos ||
        ovf != 0) {
        return lz2_v_err(LZ_E_BAD_REF, body);
    }
    for (j = 0u; j < n_params; j += 1u) {
        const struct lz2_tnode *nd = lz2_get(c->a, pos[j]);
        uint32_t want = n_binds - 1u - j;
        if (nd == NULL || nd->tag != (uint8_t)LZ2_T_VAR ||
            (uint32_t)nd->a != want) {
            return lz2_v_err(LZ_E_BAD_REF, body);
        }
    }
    for (j = n_params; j < n_pos; j += 1u) {
        if (!inf_term_scope_ok(c->a, pos[j], n_binds, 0u, 256u)) {
            return lz2_v_err(LZ_E_BAD_REF, body);
        }
    }
    return lz2_v_yes();
}

/* ---------------------------------------------------------------------
 * 块 2 的换视角装置：沿签名链走 k 层，逐层把**域类型**交给 `step`
 * ---------------------------------------------------------------------
 *
 * ## 为什么要一个专门的遍历（而不是 `lz2_for_each`，也不是自己 lift）
 *
 *   `lz2_for_each` 只有在 `x` 是 `Var` 时才以 `x` 调用 `f` —— 它表达不了
 *   "把第 j 层的域类型拿出来"。而 `lz2_lift(T, j)` 会**重建** `T` 的节点
 *   ⇒ 回调拿到的不是 arena 里那个 `T`，而是副本（块 3 要比类型，那就比错了）。
 *
 *   ⇒ 视角的**唯一**实现仍然是 Θ 那一对（P0-8 `push_ex` ↔ P0-11 `lookup_ex`），
 *     本函数只负责"进几层、退几层"。 */
/* 走一层签名链的回调。
 *
 *  **修（）**：加了 `ty_ty_out` 出参。
 *
 *   `step` 内部会 `infer(ty)` 得到"第 y 层域的类型"，而 `walk` 需要
 *   **同一个东西**去 push 进 Θ（修前 `walk` push 的是 `Pi` 节点 —— 不是类型，
 *   且在 `step` 之前 ⇒ 视角错位；见 `inf_walk_sig` 的注释）。
 *
 *   ⇒ 让 `step` 把它交回来，`walk` 负责 push。
 *   ⇒ 分工：**视角归 walk、语义归 step**。
 *
 *  `ty_ty_out` 非 NULL 时**必须**写（成功路径上）；失败路径不必。 */
typedef lz2_verdict (*inf_step_fn)(inf_ctx *c, void *st, uint32_t y,
                                   lz2_term ty, lz2_term *ty_ty_out,
                                   lz2_lvl *lv_io);

static lz2_verdict inf_walk_sig(inf_ctx *c, lz2_term ctor, uint32_t n_layers,
                                inf_step_fn step, void *st, lz2_lvl *lv_io) {
    lz2_term cur = ctor;
    uint32_t y = 0u;
    uint32_t saved = lz2_theta_depth(c->th);

    while (y < n_layers) {
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term ty_ty = LZ2_TERM_NONE;
        lz2_term bod = LZ2_TERM_NONE;
        lz2_verdict v;
        lz2_err e;

        /*  **修（）：push 必须在 `step` **之后**，且 push 的是**类型**。**
         *
         * ## 修前的两个错
         *
         * ```c
         * push_ex(c->a, c->th, cur, ...);      // ① push 的是 `Pi` 节点（不是类型）
         * lz2_try_binding_dom(c->a, cur, &ty);
         * v = step(c, st, y, ty, lv_io);       // ② 在 **y+1 层** 视角下 infer(ty)
         * ```
         *
         * ① `Pi` 节点不是类型 ⇒ `infer(Var j)` 查到它 ⇒ `whnf` 仍是 `Pi`
         *    ⇒ `try_sort_level` 失败 ⇒ `CUT_LEVEL`。
         * ② `ty` 里的 `Var j` 是 **y 层视角**的编号，却在 y+1 层下解释 ⇒ 错位。
         *
         * 实测 （`probe_push`）：`lookup_ex(0)` 返回 `tag=3(Pi)` —— 不是类型。
         * 实测 （`probe_candb`）：改成 push 类型后，层 0 给 `Sort 1`（✓）、
         *           层 1 给 `Var 1`（✓，即 x 的类型 A 经 lift）。
         *
         * ## 修后的顺序（`probe_candb` 已验证）
         *
         *   ① 在 y 层 Θ 下取域 `ty`
         *   ② `step` 在**同一**视角下推 `ty` 的类型（写回 `ty_ty_out`）
         *   ③ push **域 `ty`** ⇒ 现在 y+1 层，条目是新变量的类型
         *   ④ 进入下一层
         *
         * ⇒ 分工：**视角归 walk、语义归 step**。
         *   `step` 不需要知道 Θ 有几层；`walk` 不需要知道类型怎么推。 */

        /* 域类型在**旧**视角下取（`lz2_try_binding_dom` 不换视角）。
         *  不能用旧访问器 `lz2_binding_dom`（X-19：类型不符时静默返回 0）。 */
        if (lz2_try_binding_dom(c->a, cur, &ty) != LZ_OK) {
            (void)lz2_theta_pop_to(c->th, saved);
            return lz2_v_err(LZ_E_BAD_REF, cur);
        }

        ty_ty = LZ2_TERM_NONE;
        v = step(c, st, y, ty, &ty_ty, lv_io);
        if (!lz2_v_is_yes(v)) {
            (void)lz2_theta_pop_to(c->th, saved);
            return v;
        }
        if (ty_ty == LZ2_TERM_NONE) {
            /* `step` 违约：成功却没交回类型 ⇒ 内核不变量坏 */
            (void)lz2_theta_pop_to(c->th, saved);
            return lz2_v_err(LZ_E_INTERNAL, cur);
        }

        /* ③ push **域**（新绑定的类型）⇒ y+1 层。
         * `ty_ty` 只是 dom 的 sort（`ty : ty_ty`），不是新变量的类型。
         * 例如 `α : Sort 2`：新变量类型是 `Sort 2`，不是 `Sort 3`。
         * 把 `ty_ty` 当类型会令下一层对 `α` 的引用多升一级：
         * Array 的构造子字段 `List α` 因 `Sort 3 != Sort 2` 在 conv 处 STUCK。 */
        e = lz2_theta_push_ex(c->a, c->th, ty, 0u, NULL);
        if (e != LZ_OK) {
            (void)lz2_theta_pop_to(c->th, saved);
            return lz2_v_err(e, cur);
        }
        /*  **这是内部不变量断言，不是业务规则**（AUDIT-C1 的分类更正）。
         *
         * `lz2_theta_depth == saved + y + 1u` 只在 `lz2_theta_push_ex` 自身行为
         * 异常时才可能不成立 —— 而它是内核自己的函数，**外部输入无法让它违约**。
         * ⇒ `AUDIT-C1` 的变异（删掉这一行）后 `run_all_c` 仍全绿是**预期行为**，
         *   **不是"零判据"**：这一行是**防御性断言**，价值在"有人改坏 `push_ex`
         *   时立刻报警"，而不是"能从外部输入验证"。
         * ⇒ 若要测它，需要注入一个**违约的 `step`**（测试钩子）；而 `step`
         *   只有 `inf_ind_step` 一个实现 ⇒ 那测的是"断言本身"，不是内核语义。
         * ⇒ **登记在 `AXIOMS.md §6.2d`（内部不变量断言清单）**。 */
        if (lz2_theta_depth(c->th) != saved + y + 1u) {
            (void)lz2_theta_pop_to(c->th, saved);
            return lz2_v_err(LZ_E_INTERNAL, cur);
        }

        if (y + 1u < n_layers) {
            if (lz2_try_binding_bod(c->a, cur, &bod) != LZ_OK ||
                bod == (uint32_t)LZ2_TERM_NONE) {
                (void)lz2_theta_pop_to(c->th, saved);
                return lz2_v_err(LZ_E_BAD_REF, cur);
            }
            cur = bod;
        }
        y += 1u;
    }

    (void)lz2_theta_pop_to(c->th, saved);
    return lz2_v_yes();
}

/* 块 2 每层的状态。 */
typedef struct {
    lz2_table params_t;    /* = Ind.params（**类型**表，Q1） */
    lz2_table indices_t;   /* = Ind.indices（**类型**表，Q2） */
    uint32_t  n_params;
    uint32_t  n_indices;
    /*  ---- 自引用短路所需的四个量（arity 已声明时才有意义）----
     *
     *  递归归纳的构造子域就是归纳自己（`succ : Nat -> Nat` 的域是 `Nat`）。
     *  若对这一格调 `inf(域)`，它会回到 `inf_ind(自己)` ⇒ 深度耗尽
     *  ⇒ `INC/CUT_DEPTH`。但声明了 arity 时它的类型是**已知的**
     *  （arity 的共域），不需要再推。 */
    lz2_term ind;          /* 正在推断的这个 `Ind`（句柄） */
    lz2_term arity_cod;    /* arity 的共域（`Sort l` 项） */
    lz2_lvl   arity_lvl;   /* 那个 Sort 的层数 */
    uint32_t  n_sig;       /* arity 的 Π 层数 = n_params + n_indices */
    int       has_arity;
} inf_ind_st;

/*  `ty` 是不是"本归纳的**饱和**应用串"。
 *
 *    n_sig == 0：`ty` 必须**就是** `ind` 本身（裸归纳，零个实参）。
 *    n_sig >  0：`ty` 必须是以 `ind` 为头的应用串，且**恰好** n_sig 个实参。
 *
 *  为什么要求"恰好"而不是">="：多一个实参的族出现是**畸形声明**；把它当成
 *  饱和出现会静默给它一个类型（arity 的共域），从而放过一份坏声明。
 *  宁可退回旧的 `inf(ty)` 路径（那里会 INC 或拒绝）。
 *
 *  少于 n_sig（部分应用，例如 `Vec` 还没给索引）不走短路：它的类型是 arity
 *  剩下的 Π 链，不是共域 Sort；本函数不构造那个链。 */
static int inf_domain_is_self(inf_ctx *c, lz2_term ty, lz2_term ind,
                              uint32_t n_sig) {
    uint32_t nargs;

    if (n_sig == 0u) return (ty == ind) ? 1 : 0;
    if (!lz2_is_app(c->a, ty)) return 0;
    nargs = lz2_get_app_num_args(c->a, ty);
    if (nargs != n_sig) return 0;
    return (lz2_get_app_fn(c->a, ty) == ind) ? 1 : 0;
}

/* 把一个 `lz2_err` 落地成本文件的**统一裁决口径**（YES 之外的那一半）。
 *
 * =====================================================================
 *  CIC-B8：为什么 16 个构造子里的 `LZ_E_STUCK` **本身就是 INC**
 * =====================================================================
 *
 *   本仓的错误码闭集（`term.h:32-63`）里**没有** `LZ_E_TYPE_MISMATCH`
 *   （`inf_app` 与 `infer.h` 的 `P0-9` 都登记了这个缺口）。于是本文件一直
 *   用 `LZ_E_STUCK` 冒充"类型不匹配"—— 但 `lz2_v_err`（`term.c:71-85`）
 *   把**每个** err 都映射成 `kind = INC`（`has_err = 1` + 一个 Cut）：
 *
 *       LZ_E_STUCK      ⇒ INC, cut = LZ2_CUT_UNKNOWN, has_err = 1
 *       LZ_E_BAD_REF    ⇒ INC, cut = LZ2_CUT_LOOKUP,  has_err = 1
 *
 *   ⇒ 本文件里写 `return lz2_v_err(LZ_E_STUCK, t)` 的地方**语义上**都是
 *     "**确定**不是类型"，而**返回给上层**的是 INC。
 *    这不是 B8 引入的：`inf_app` / `inf_pi` / `lz2_inf_ty_eq` 早就是如此，
 *     判据 `test_soundness` / `test_regress_round2` 也都是按 INC 读的。
 *   ⇒ B8 **不改这个口径**（改它会动 96+46+34 条已校准的断言），
 *     而是把它写成**一处**（P-47.1）：`has_err` 回答"我们**知道**它错"，
 *     `kind` 回答"这个判定是不是确定的"—— 上层要"确定拒绝"就看
 *     `lz2_v_has_err(v) && v.err == LZ_E_STUCK`。
 *
 * ## 这个入口做什么
 *
 *   把一个**具体的** `lz2_err` 换成"同一个 err"的裁决，并有**唯一**一条
 *   映射：`LZ_E_BAD_DEBRUIJN ⇒ LZ_E_STUCK`。
 *
 *   理由：`BAD_DEBRUIJN` 在 `Case` / `LetIn` 的出口上的含义**不是**"内核坏了"
 *   或"越界了"，而是"这个构造子在这一层不接受这个项"—— 与 STUCK 同一类
 *   （`inf_app` 的"实参类型与域不等"也归到这里）。把它留成 `BAD_DEBRUIJN`
 *   会让上层把它读成"句柄越界"（Cut 也不同：LOOKUP vs UNKNOWN），而那不是
 *   本函数想说的话。
 *
 *   `LZ_E_INTERNAL`（"内核不变量坏"）**原样**传出：那一种不该被当成
 *   "用户写错了"，也不该被 STUCK 吞掉。
 *
 *  它**只做这一条**映射，别的 err 一位都不改（`err` 原样进 `v.err`）。
 *   写它是因为 B8 有 6 个出口需要同一个口径，而 6 处各写一遍是 P-47.1
 *   的第二份实现。 */
static lz2_verdict inf_err_or_stuck(lz2_err err, lz2_term at) {
    if (err == LZ_E_BAD_DEBRUIJN) err = LZ_E_STUCK;
    return lz2_v_err(err, at);
}

/* 两个**类型项**是否相等：**复用 `lz2_conv`**（不写新的相等性判断）。
 *
 * 三个出口（K-4.2 / K-4.3）：
 *   相等   ⇒ YES
 *   不等   ⇒ `LZ_E_STUCK`（本文件已把 STUCK 用作"类型不匹配"，见 `inf_app`；
 *            它的 `kind` 仍是 INC —— 见 `inf_err_or_stuck` 的长注释）
 *   判不了 ⇒ INC **原样**传出（超预算不是"不等"）
 *
 *  **T3（）**：本函数与下面两个（`lz2_inf_case_matches` / `lz2_inf_fix`）
 *   从 `static` 改成**外部可见**（`lz2_inf_ty_eq` / `lz2_inf_case_matches` /
 *   `lz2_inf_fix`），因为测试钩子搬到了 `testif.c`（MX_TI）。
 *
 *   · 声明在 `infer_int.h`（**本文件 include 了它** ⇒ 定义处看得到声明）
 *   · 正文**一字未改**（只改了函数名）⇒ 判定逻辑零变化
 *   ·  它们**不是**公开接口：`infer.h` 不声明它们，外部也拿不到合法的
 *     `inf_ctx`（它的建构绑在 `infer_with` 上）⇒「可见」≠「可用」
 *   ·  `check_inc_passthrough.py` 按**名字 `lz2_inf_ty_eq`** 在**本文件**里取函数体
 *     ⇒ 判据仍然指向正文（名字没改，只加前缀 `lz2_`） */
lz2_verdict lz2_inf_ty_eq(inf_ctx *c, lz2_term x, lz2_term y) {
    lz2_conv_hooks hooks;
    lz2_verdict cv;

    if (x == y) return lz2_v_yes();   /* 句柄相同 ⇒ 必然相等（省一次 conv） */

    inf_hooks_set(&hooks, c);

    cv = lz2_conv_ws(c->a, c->env, &c->dl, &hooks, &c->lws, x, y);
    if (lz2_v_is_inc(cv)) return cv;
    if (!lz2_v_is_yes(cv)) return inf_err_or_stuck(LZ_E_STUCK, y);
    return lz2_v_yes();
}

/* 块 2 的第 y 层：把域类型 `Ty` 的层级叠进 `*lv_io`，并把它与**声明的投影**对齐。
 *
 * ## ① 层级：`Ty` 必须是宇宙
 *
 *     `infer(Ty)` ⇒ 一个类型项；它归一后若是 `Sort l` ⇒ `Ty` 自己的层级 = l
 *     否则（`Ty` 是 `Π` / `App` / `Var`）⇒ 它**没有**层级，要问 `infer(它的类型)`
 *     —— 那正是**依赖域** ⇒ 本块**不猜** ⇒ INC + `CZ_CUT_LEVEL`（H-B3-1）。
 *
 * ## ② 与声明对齐：**类型对类型**（层次正确）
 *
 *   第 y 层的**域类型** `ty` 就是第 y 个参数（或索引）的**绑定类型**，
 *    而 `params[y]` / `indices[y - m]` 声明的是同一件事
 *    ⇒ 两者必须 `conv` 相等；不等 ⇒ 这份 `Ind` 的三张表**自相矛盾**。
 *
 *    **不**比"签名体里的位置 vs `params[j]`"：返回类型 `Vec A n` 里的 `A`
 *     是参数**的值**，而 `params[0]` 是它的**类型** ⇒ 那是**类别错**
 *     （第一版就是这么写的，实测 让每个 `Vec` 都判成 STUCK）。
 *
 *    只在 `y < m + n` 时比：再往里的层是构造子自己的实参
 *     （`cons` 的 `x` / `xs`），`params`/`indices` 对它们**没有**声明。
 *
 * ## ③ 叠进累加器
 *
 *   第 0 层直接给 `*lv_io` 赋初值（不叠）；之后每层
 *   `lv = lz2_level_of_pi(lv, l + 1)` —— **层级规则只在 `level.c`**（P-47.2）。 */
static lz2_verdict inf_ind_step(inf_ctx *c, void *stv, uint32_t y,
                                lz2_term ty, lz2_term *ty_ty_out,
                                lz2_lvl *lv_io) {
    inf_ind_st *st = (inf_ind_st *)stv;
    lz2_term ty_ty = LZ2_TERM_NONE;
    lz2_term w = LZ2_TERM_NONE;
    lz2_lvl lv = 0u;
    lz2_verdict v;

    /*  **自引用域短路**：`succ : Nat -> Nat` 的域就是 `Nat`。
     *
     *  对这一格调 `inf(ty)` ⇒ `infer(Nat)` ⇒ `inf_ind(Nat)` ⇒ 又走一遍
     *  `succ` 的签名 ⇒ … ⇒ 深度耗尽 ⇒ `INC/CUT_DEPTH`。这正是修复前递归归纳
     *  无法被类型化的原因。
     *
     *  声明了 arity 时它的类型是**已知的**：`Nat : Sort l`（arity 的共域）。
     *  ⇒ 直接给出 `ty_ty` 与 `lv`，不再重新推断自己。②（与参数声明对齐）与
     *  ③（叠层）仍然照走 —— 短路只替换"这个域的类型从哪来"。
     *
     *  未声明 arity 时 `has_arity == 0` ⇒ 走旧路径（行为逐位不变）。 */
    if (st->has_arity != 0 &&
        inf_domain_is_self(c, ty, st->ind, st->n_sig)) {
        ty_ty = st->arity_cod;
        lv = st->arity_lvl;
    } else {
        v = inf(c, ty, &ty_ty);
        if (!lz2_v_is_yes(v)) return v;

        v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel, ty_ty, &w, &c->fuel);
        if (!lz2_v_is_yes(v)) return v;
        if (lz2_try_sort_level(c->a, w, &lv) != LZ_OK) {
            /* 依赖域 ⇒ H-B3-1：**不猜**。 */
            return lz2_v_inc(LZ2_CUT_LEVEL, ty);
        }
    }
    /*  交回给 `walk`：第 y 层域的**类型**（`walk` 用它 push 进 Θ） */
    if (ty_ty_out != NULL) *ty_ty_out = ty_ty;

    /* ② 与声明的投影对齐（类型 vs 类型）：标准 CIC 的构造子绑定器只绑定
     * params + 字段；前 n_params 层域类型必须逐位等于 params 表，其余层是
     * 构造子字段，不对 indices 表做逐层对齐（索引出现在结果类型里，可以是
     * 计算项）。 */
    if (y < st->n_params) {
        lz2_term want = LZ2_TERM_NONE;
        if (inf_tbl_term(c->a, st->params_t, y, &want) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, ty);
        }
        v = lz2_inf_ty_eq(c, ty, want);
        if (!lz2_v_is_yes(v)) return v;
    }

    /* ③ 叠 */
    if (y == 0u) {
        *lv_io = lv;
    } else {
        /* P5: arity/signature chain uses succ_ex + imax, not concrete +1/max. */
        lz2_lvl s = 0u, m = 0u;
        lz2_err e = lz2_level_succ_ex(c->a, lv, &s);
        if (e == LZ2_E_LEVEL_OVERFLOW) return lz2_v_inc(LZ2_CUT_LEVEL, 0u);
        if (e != LZ_OK) return lz2_v_err(e, 0u);
        e = lz2_level_of_pi_ex(c->a, &c->lws, *lv_io, s, &m);
        if (e != LZ_OK) return lz2_v_err(e, 0u);
        *lv_io = m;
    }
    return lz2_v_yes();
}

/* 签名链**体**的宇宙：`体 = Sort b` ⇒ `lv ← lz2_level_of_pi(lv, b+1)`；
 * 体是应用串（有位置）或裸归纳 ⇒ 用**声明的**归纳层级（见下）。
 *
 *  体是**依赖的**（既不是 Sort 也不是应用串）⇒ INC + LEVEL：那要问
 *   `infer(体)`，而 `infer(App(… I …))` 会回到 `infer(Ind)` ⇒ 循环。
 *
 * ## `has_family_lvl`：尾部按**声明的**层级计算
 *
 *   声明了 arity 时，归纳住哪一层是**已知**的（`family_lvl`）。于是尾部
 *   `I p̄ ī`（应用串）与裸 `Ind` 都贡献这个层级：
 *
 *       `zero : Nat`   ⇒ 没有域层，尾部 `Nat : Sort 1` ⇒ `lv = 1`
 *       `cons : Nat → Nat` ⇒ 域层给 max(...)，尾部再取 max(·, 1)
 *
 *   公式与 `Sort b` 那条同形：体是 `Sort family_lvl` 时它的类型是
 *   `Sort (family_lvl)`（家族本身就有 `Sort family_lvl`），所以传
 *   `lz2_level_of_pi(*lv, family_lvl)` —— 不是 `family_lvl + 1`（那会多抬一级）。
 *
 *   注意这个 `lv` **不**决定归纳自己的宇宙（那是 `inf_ind_sort` 里 arity 的
 *   共域层，权威值）；它的用途是让"这条签名有多高"与声明一致，供校验与将来
 *   的递归器签名使用。
 *
 *   未声明 arity 时保持旧行为：尾部不贡献层级，归纳的宇宙由调用方从
 *   构造子域 join 出来（推不出就给 INC）。 */
static lz2_verdict inf_sig_tail_level(inf_ctx *c, lz2_term body,
                                      int has_family_lvl, lz2_lvl family_lvl,
                                      lz2_lvl *lv, lz2_lvl *tail_lvl) {
    lz2_term w = LZ2_TERM_NONE;
    lz2_lvl b = 0u;
    lz2_verdict v;

    *tail_lvl = 0u;
    if (lz2_is_app(c->a, body)) {
        if (has_family_lvl != 0) {
            lz2_lvl m = 0u;
            lz2_err e = lz2_level_of_pi_ex(c->a, &c->lws, *lv, family_lvl, &m);
            if (e != LZ_OK) return lz2_v_err(e, body);
            *lv = m;
            *tail_lvl = family_lvl;
        }
        return lz2_v_yes();
    }

    /*  **尾部是裸归纳时，行为必须与"应用串"完全一致。**
     *
     *  这个函数的规则是：签名尾部若是归纳应用 `I p̄ ī`，它**不贡献层级** ——
     *  归纳自身的宇宙由声明决定，不由构造子的域逐层推。
     *
     *  一个**零元**归纳（`Nat`、`False` 这类无参数无索引的）的构造子类型就是它自己：
     *  `zero : Nat` 的体是裸 `Ind` 节点。那是**零个实参的应用串**，与上面那条同义，
     *  但 `lz2_is_app` 看不到它（它不是 `App` 节点）⇒ 一路走到下面的 Sort 检查
     *  ⇒ `INC/CUT_LEVEL`。
     *
     *  标准 CIC 里 `zero : Nat` 必须能被类型化，所以这里不是"放松"，是把同一条规则
     *  补到它本来就该覆盖的形状上。声明了 arity 时这个层级是**已知的**；未声明时
     *  本函数仍不引入新层级（旧行为）。 */
    {
        const struct lz2_tnode *nd = lz2_get(c->a, body);

        if (nd != NULL && nd->tag == (uint8_t)LZ2_T_IND) {
            if (has_family_lvl != 0) {
                lz2_lvl m = 0u;
                lz2_err e = lz2_level_of_pi_ex(c->a, &c->lws, *lv, family_lvl, &m);
                if (e != LZ_OK) return lz2_v_err(e, body);
                *lv = m;
                *tail_lvl = family_lvl;
            }
            return lz2_v_yes();
        }
    }

    v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel, body, &w, &c->fuel);
    if (!lz2_v_is_yes(v)) return v;
    if (lz2_try_sort_level(c->a, w, &b) != LZ_OK) {
        return lz2_v_inc(LZ2_CUT_LEVEL, body);
    }
    {
        /* P5: b+1 via succ_ex, then imax. */
        lz2_lvl s = 0u, m = 0u;
        lz2_err e = lz2_level_succ_ex(c->a, b, &s);
        if (e == LZ2_E_LEVEL_OVERFLOW) return lz2_v_inc(LZ2_CUT_LEVEL, body);
        if (e != LZ_OK) return lz2_v_err(e, body);
        e = lz2_level_of_pi_ex(c->a, &c->lws, *lv, s, &m);
        if (e != LZ_OK) return lz2_v_err(e, body);
        *lv = m;
        *tail_lvl = s;
    }
    return lz2_v_yes();
}

/* 块 2 的后半：宇宙 `s`（逐构造子取**最宽**）+ 组装 `Π` 链。
 *
 * ## 组装顺序是**逆序**的（先内后外）
 *
 *   `Π(p1:P1). Π(p2:P2). … Π(i1:I1). … s`
 *   先 `Pi(In, s)`，再 `Pi(I{n-1}, …)`，…，最后 `Pi(P1, …)`。
 *   `lz2_pi(dom, cod)` 的 `cod` 已经是"**进入**这一层之后"的视角
 *   （`term.h` 的 de Bruijn 约定）⇒ 逐层往外套是**唯一**正确的方向。
 *
 * ##  `params` / `indices` 的 `Var` 在这里**不 lift**
 *
 *   它们按"整条链的外层视角"写。第 j 个位置的内层恰好已经有
 *   `m + n - 1 - j` 层绑定 ⇒ 里面的 `Var` 本来就该按那个视角解释。
 *   ⇒ **一次写死 = 正确；再 lift = 错**（与 `inf_pi` 的"不 lift `cod`"同一条）。
 *
 * ## 一致性判据（`params` / `indices` vs 签名）
 *
 *   · `n_binds >= n_sig`：签名**至少**覆盖声明的 m+n 个位置；
 *     多出来的层是构造子自己的实参（`sig.h` H-B2-3）
 *   · `n_sig > 0` 时 `n_pos == n_sig`（位置数恰好 m+n：前 m 参数、后 n 索引）
 *   · 第 y 层的**域类型** ≡ `params[y]` / `indices[y-m]`（`inf_ind_step` ②）
 *
 *   ⇒ 任何一条不满足 ⇒ 那个 `Ind` **自相矛盾** ⇒ 拒绝。
 *    `Ind` 是同一份声明的**三份投影** ⇒ 这个拒绝是**推断时**的义务
 *     （构造时 `lz2_ind` 不查 —— 那是 P-59 的构造时义务，`sig.c` 只管形状）。
 *
 * ## `has_arity` / `arity_lvl`：声明的宇宙是**权威**，不是下界
 *
 *   声明了 arity 时，归纳的**结果宇宙**就是 arity 的共域层（`arity_lvl`）：
 *   `I p̄ ī : Sort arity_lvl`。因此 `best = arity_lvl`，逐构造子的 `lv` **不参与**
 *   `best` 的合成。
 *
 *   为什么不能 join：两个 `lv` 量的单位不同。`arity_lvl` 是**共域** `Sort l` 的
 *   层；而逐构造子的 `lv` 是整条签名（一个 Π 类型）的层级（第 y 层取的是域类型
 *   的层）。`List : Π(A:Sort 1). Sort 1` 的共域层是 1，而 `nil : Π(A:Type). List A`
 *   那条签名的 `lv` 是 2 —— 把 2 拿去当共域层会得到 `List : Π(A). Sort 2`，
 *   与声明的 arity 不是同一个类型。实测（probe）：join 版本给 codlevel=2，
 *   arity 声明的是 Sort 1。
 *
 *   逐构造子的遍历**仍然照走**：`inf_walk_sig` 逐层 `infer(域)` 并与
 *   `params`/`indices` 对齐（②），那是对"这份声明的三张表自洽"的校验。
 *   它只是不再决定宇宙。
 *
 *   零构造子时没有任何 join 项，`best = arity_lvl` 也是唯一可能的答案。
 *   未声明 arity 时 `best` 从 0 起步、逐构造子 join —— 与修改前**逐位相同**。 */
static lz2_verdict inf_ind_sort(inf_ctx *c, lz2_term t, lz2_table params,
                                lz2_table indices, uint32_t n_params,
                                uint32_t n_indices, lz2_table ctors,
                                uint32_t n_ctors, int has_arity,
                                lz2_lvl arity_lvl, lz2_term arity_cod,
                                lz2_term *out) {
    uint32_t n_sig = n_params + n_indices;
    lz2_lvl best = (has_arity != 0) ? arity_lvl : 0u;
    uint32_t ci;
    uint32_t j;
    lz2_verdict v;
    lz2_term s = LZ2_TERM_NONE;
    lz2_term acc = LZ2_TERM_NONE;

    for (ci = 0u; ci < n_ctors; ci += 1u) {
        lz2_term ctor = LZ2_TERM_NONE;
        lz2_term body = LZ2_TERM_NONE;
        uint32_t n_binds = 0u;
        uint32_t n_pos = 0u;
        lz2_lvl lv = 0u;
        lz2_lvl tail_lvl = 0u;
        inf_ind_st st;

        v = inf_ctor_sig(c, t, ci, n_ctors, ctors, &ctor, &body,
                         &n_binds, &n_pos);
        if (!lz2_v_is_yes(v)) return v;

        /*  **合法性先判，再谈"能不能提供宇宙"**（第一版把"形态 A ⇒ 跳过"
         *   写在合法性检查**之前**，于是空表 / 自相矛盾的 `Ind` 一路走到
         *   组装，得到 `Sort 0` —— 一个**假 YES**。实测 修前
         *   `Ind(params=[Prop], ctors=[Sort 4])` 给 YES。） */
        if (n_binds < n_params) return lz2_v_err(LZ_E_BAD_REF, ctor);
        if (n_pos != n_sig) return lz2_v_err(LZ_E_BAD_REF, ctor);
        v = inf_ctor_param_pos_ok(c, body, n_binds, n_params);
        if (!lz2_v_is_yes(v)) return v;

        st.params_t = params;
        st.indices_t = indices;
        st.n_params = n_params;
        st.n_indices = n_indices;
        st.ind = t;
        st.arity_cod = arity_cod;
        st.arity_lvl = arity_lvl;
        st.n_sig = n_sig;
        st.has_arity = has_arity;

        v = inf_walk_sig(c, ctor, n_binds, inf_ind_step, &st, &lv);
        if (!lz2_v_is_yes(v)) return v;

        v = inf_sig_tail_level(c, body, has_arity, arity_lvl, &lv, &tail_lvl);
        if (!lz2_v_is_yes(v)) return v;

        /* P5: the constructor's result type must fit in the declared
         * inductive universe.  Compare only the result-type universe (the
         * tail contribution), not the whole Pi type level.  NO is a definite
         * declaration violation; INC is not folded into it. */
        if (has_arity != 0) {
            lz2_lscope bsc;
            lz2_verdict bv;
            lz2_err be;
            bsc.n_params = 0xFFFFFFFFu;
            be = lz2_level_leq_ex(c->a, &c->lws, bsc, tail_lvl, arity_lvl, &bv);
            if (be != LZ_OK) return lz2_v_err(be, ctor);
            if (lz2_v_is_inc(bv)) {
                if (bv.at == LZ2_TERM_NONE) bv.at = ctor;
                return bv;
            }
            if (lz2_v_is_no(bv)) return lz2_v_no();
        }

        /* join：取**最宽**的（单调性由 `lz2_level_geq` 判，不自己写 `<`）。
         * 起点可能非 0（arity 声明的层），因此第一轮也走 join —— 写成
         * "第一轮直接赋值"会把 arity 覆盖掉。
         *
         * 声明了 arity 时**不 join**：共域层由声明给出（见上面的"权威"说明）。 */
        if (has_arity == 0) {
            lz2_lscope jsc;
            lz2_verdict jv;
            lz2_err je;
            jsc.n_params = 0xFFFFFFFFu;
            je = lz2_level_leq_ex(c->a, &c->lws, jsc, best, lv, &jv);
            if (je != LZ_OK) return lz2_v_err(je, t);
            if (lz2_v_is_inc(jv)) {
                if (jv.at == LZ2_TERM_NONE) jv.at = t;
                return jv;
            }
            /* Only YES widens the join; NO leaves it, and INC never becomes
             * NO (it was returned above). */
            if (lz2_v_is_yes(jv)) best = lv;
        }
    }

    /* ---- 组装 `Π` 链（逆序，见上）---------------------------------- */
    {
        lz2_err se = lz2_sort_scoped(c->a, c->level_scope, best, &s);
        if (se != LZ_OK) return lz2_v_err(se, t);
    }
    acc = s;
    for (j = n_sig; j > 0u; j -= 1u) {
        uint32_t k = j - 1u;
        lz2_table tbl = (k < n_params) ? params : indices;
        uint32_t off = (k < n_params) ? k : (k - n_params);
        lz2_term dom = LZ2_TERM_NONE;
        lz2_term pi = LZ2_TERM_NONE;

        if (inf_tbl_term(c->a, tbl, off, &dom) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, t);
        }
        /* **名字 = 0**：`Ind` 没有名字字段（`term.h:353-358`），于是它绑定的
         * 也**不能**有名字 —— 否则同一个 `Ind` 的两个副本会在"名字参不参与
         * 相等"上分叉。 */
        if (lz2_pi(c->a, dom, acc, 0u, &pi) != LZ_OK) {
            return lz2_v_err(LZ_E_ARENA_FULL, t);
        }
        acc = pi;
    }

    *out = acc;
    return lz2_v_yes();
}

/* =====================================================================
 * 块 2：`infer(Ind)`
 * =====================================================================
 *
 *     I : Π(p1 : P1). … Π(pk : Pk). Π(i1 : I1). … Π(in : In). s
 *
 * ## ① `params` / `indices` 的每个元素**必须能推出类型**
 *
 *   （不要求它是宇宙 —— 标记是 `Var` 时它的类型是 `Prop`，而 `Prop` 归一
 *    成 `Sort 0`；"是不是宇宙"在签名链那边判，那里有层级可用。）
 *
 * ## ② 宇宙与一致性：`inf_ind_sort`
 *
 *   归纳自己的层级有两个来源，优先级不同：
 *     · **arity**（`d`，`lz2_ind_decl` 写入）—— 声明说的就是它，是**下界**
 *     · 构造子签名的**域** —— 没有 arity 时唯一的来源（旧行为）
 *
 *   零构造子把第二来源变成空集：没有构造子可 join。此时只有 arity 能给出
 *   宇宙；没有 arity 就没有任何信息 ⇒ `INC/CUT_LEVEL`（而不是"空 join 得
 *   `Sort 0`"这个**假 YES**）。
 *
 * ## 拒绝 vs INC
 *
 *   `LZ_E_BAD_REF`（**确定**不合法）：坏句柄 / 元素不是项 /
 *     与签名自相矛盾（`inf_ind_sort` 的三条）
 *   `LZ_E_STUCK`（**确定**不是类型）：某层的域类型与声明不等（`lz2_inf_ty_eq`）
 *   INC + `LZ2_CUT_LEVEL`（**不猜**，H-B3-1 / H-B3-3）：依赖域 / 依赖体 /
 *     元素推不出宇宙 / **零构造子且未声明 arity**
 *
 *   ⇒ "INC 不是拒绝"在这里有真实代价：一个依赖归纳会被判成"无法判定"
 *     而不是"非法"。方向**窄**（不造假定理），完备性差。 */
static lz2_verdict inf_ind(inf_ctx *c, lz2_term t, lz2_term *out) {
    lz2_table params;
    lz2_table indices;
    lz2_table ctors;
    lz2_term arity = LZ2_TERM_NONE;
    lz2_term arity_cod = LZ2_TERM_NONE;
    int has_arity = 0;
    lz2_lvl arity_lvl = 0u;
    uint32_t n_params = 0u;
    uint32_t n_indices = 0u;
    uint32_t n_ctors = 0u;
    uint32_t i;
    lz2_verdict v;
    {
        lz2_err se = lz2_term_level_scope_check(c->a, c->level_scope, t);
        if (se != LZ_OK) return lz2_v_err(se, t);
    }

    v = inf_ind_tables(c, t, &params, &indices, &ctors,
                       &n_params, &n_indices, &n_ctors);
    if (!lz2_v_is_yes(v)) return v;

    /*  **工包 1：删掉元素循环**（CIC-C2 的推荐）
     *
     * ## 删掉的是什么
     *
     *   原来这里对 `params[j]` / `indices[j]` 逐个 `inf(ty)`，**在 `Θ = ` 下**。
     *
     * ## 为什么那是类别错
     *
     *   `indices[j]` 是**类型项**，而它的「类型」必须绑定**全部 k 个参数**。
     *   一个参数都没绑 ⇒ `Var m`（最后一个参数）越界
     *   ⇒ `LZ_E_BAD_DEBRUIJN`（err=18）⇒ **整个 `infer(Ind)` 以 18 退出**
     *   ⇒ `inf_ind_sort` 的逐格扫描**根本没被执行到**。
     *
     *   实测 （CIC-C2 的 `probe_content.c`）：`infer(Var m)` 需要
     *   `depth = m+1`；而这里 `depth = 0` ⇒ 恒 18。
     *
     * ## 为什么删掉不丢检查（已实测等价）
     *
     *   下面 `inf_ind_sort` → `inf_walk_sig` → `inf_ind_step` 里，
     *   **第 y 层时 Θ 天然已有 y 层**（`inf_walk_sig` 在 `step` 之前 `push_ex`）。
     *   而 `inf_ind_step` 对每层域做的是：
     *       ① `inf(ty)`（比这里的循环**更严**：还要求结果能 whnf 成 Sort）
     *       ② `lz2_inf_ty_eq(ty, params[y] 或 indices[y-n_params])`（与声明对齐）
     *   ⇒ **这里是 `inf_ind_step` 的真子集**
     *
     *   实测 删掉它 ⇒ **30/30 保持**（等价性已验）。
     *
     * ⇒ 这正是 **P-47.1**：不是"两份数据保持一致"，而是"只需要一份数据"。
     *   备选方案（为签名侧存 Θ 快照）是**第二份真相**，不做。
     *
     *  **验证方式的一次教训**：第一次删掉后报 0/30，我误判为"逻辑失败"；
     *   实际是 `-Werror` 的 `unused variable 'i'`（编译错误）。
     *   ⇒ 0/30 先看**编译输出**，不要先推断根因。 */
    (void)i;
    (void)params;
    (void)indices;

    /*  ---- 读 arity 并取它的共域层级 -------------------------------- */
    if (lz2_try_ind_arity(c->a, t, &arity) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, t);
    }
    v = inf_arity_level(c, arity, &arity_lvl, &arity_cod, &has_arity);
    if (!lz2_v_is_yes(v)) return v;

    /*  零构造子：没有 join 项 ⇒ 宇宙**只能**由 arity 给出。
     *
     *  未声明 arity 时这里必须给 INC，不能继续走下去：`inf_ind_sort` 从 0
     *  起步，空 join 让 `best` 保持 0 ⇒ `Sort 0` ⇒ `Empty : Prop`，那是从一个
     *  空前提推出的结论（假 YES 的一种）。方向必须落在"判不了"上。 */
    if (n_ctors == 0u && has_arity == 0) {
        return lz2_v_inc(LZ2_CUT_LEVEL, t);
    }

    return inf_ind_sort(c, t, params, indices, n_params, n_indices,
                        ctors, n_ctors, has_arity, arity_lvl, arity_cod, out);
}

/* 前缀实例化的遍历回调。
 *
 * `Var(idx)` 在深度 depth 下：
 *   idx < depth                        局部绑定，原样不动
 *   否则 root = idx - depth
 *     root < n_binds                   构造子绑定器 b = n_binds-1-root
 *       b < nargs                      → args[b]（lift 到当前 depth）
 *       否则                            → 保留为剩余绑定器的自由变量（编号不变）
 *     root >= n_binds                  外部上下文变量 → 去掉 nargs 层（idx-nargs）
 *
 * **`Ind` 节点原样返回并停止下降**：它的 params/indices 表里的 Var 是族的声明
 * 内部编号，不是本次代入的构造子绑定器。若让通用代入穿过它，会改写族的参数
 * 表并把它重建成另一个句柄 —— 结果类型就不再是同一个族（连带 Case / conv 失败）。 */
typedef struct {
    uint32_t n_binds;
    uint32_t nargs;
    const lz2_term *args;
    int failed;
} inf_sp_ctx;

static lz2_rewrite_result inf_sp_cb(void *vctx, const lz2_arena *a, lz2_term e,
                                    uint32_t depth) {
    inf_sp_ctx *ctx = (inf_sp_ctx *)vctx;
    lz2_rewrite_result r;
    const struct lz2_tnode *n;

    r.has_result = 0;
    r.out = LZ2_TERM_NONE;
    n = lz2_get(a, e);
    if (n == NULL) return r;
    if (n->tag == (uint8_t)LZ2_T_IND) {
        r.has_result = 1;
        r.out = e;
        return r;
    }
    if (n->tag == (uint8_t)LZ2_T_VAR) {
        uint64_t idx = (uint64_t)n->a;
        uint64_t root;
        if (idx < (uint64_t)depth) return r;
        root = idx - (uint64_t)depth;
        if (root < (uint64_t)ctx->n_binds) {
            uint32_t b = ctx->n_binds - 1u - (uint32_t)root;
            if (b < ctx->nargs) {
                lz2_term repl = LZ2_TERM_NONE;
                r.has_result = 1;
                if (lz2_lift((lz2_arena *)a, ctx->args[b], depth, &repl) != LZ_OK) {
                    ctx->failed = 1;
                    r.out = e;
                } else {
                    r.out = repl;
                }
            }
            return r;
        }
        {
            lz2_term nv = LZ2_TERM_NONE;
            r.has_result = 1;
            if (lz2_var((lz2_arena *)a, (uint32_t)(idx - ctx->nargs), &nv) != LZ_OK) {
                ctx->failed = 1;
                r.out = e;
            } else {
                r.out = nv;
            }
        }
        return r;
    }
    return r;
}

static lz2_err inf_subst_prefix(inf_ctx *c, lz2_term t, uint32_t n_binds,
                                uint32_t nargs, const lz2_term *args,
                                lz2_term *out) {
    inf_sp_ctx ctx;
    lz2_err e;

    if (nargs == 0u) {
        *out = t;
        return LZ_OK;
    }
    if (n_binds > (uint32_t)LZ2_SIG_STACK_ARGS) return LZ_E_ARENA_FULL;
    ctx.n_binds = n_binds;
    ctx.nargs = nargs;
    ctx.args = args;
    ctx.failed = 0;
    e = lz2_rewrite(c->a, t, inf_sp_cb, &ctx, out);
    if (e != LZ_OK) return e;
    if (ctx.failed != 0) return LZ_E_ARENA_FULL;
    return LZ_OK;
}

/* `Construct(I, k, args)` 的类型：
 *
 *   把构造子的 n_binds 个绑定器（params + fields）里已给的 nargs 个实例化；
 *   剩余绑定器以 `Pi` 留在类型里。nargs == n_binds 时结果就是签名体实例化后的
 *   返回类型 `I p̄ ī`（索引 ī 是计算项，不再要求等于 `args` 的某些位置）。
 *
 * 实参个数独立于 `n_sig = n_params + n_indices`：标准 CIC 里索引不是构造子的
 * 绑定器，饱和点是 n_binds。旧式（索引也作为绑定器）的签名同样适用：它的
 * n_binds 更大，前 n_sig 个实参给定时仍是一个未饱和的 Pi 类型。 */

/* P5: a Const ind reference must remain visible in the inferred result type.
 * Resolution only instantiates a raw Ind template for reading tables and
 * signatures; the result type is re-headed with the caller's original
 * expression (e.g. `Const(ind_obj)@{u}`), so the family reference keeps its
 * universe arguments and converts with the recursor templates built from the
 * same Const expression.  Raw Ind inputs have from == to and cost nothing. */
typedef struct inf_rehead_ctx {
    lz2_term from;
    lz2_term to;
} inf_rehead_ctx;

static lz2_rewrite_result inf_rehead_cb(void *vctx, const lz2_arena *a,
                                        lz2_term e, uint32_t offset)
{
    inf_rehead_ctx *ctx = (inf_rehead_ctx *)vctx;
    lz2_rewrite_result r;
    (void)a;
    (void)offset;
    r.has_result = 0;
    r.out = e;
    if (e == ctx->from) {
        r.has_result = 1;
        r.out = ctx->to;
    }
    return r;
}

static lz2_err inf_rehead_type(inf_ctx *c, lz2_term t, lz2_term from,
                               lz2_term to, lz2_term *out)
{
    inf_rehead_ctx ctx;
    if (from == to) { *out = t; return LZ_OK; }
    ctx.from = from;
    ctx.to = to;
    return lz2_rewrite(c->a, t, inf_rehead_cb, &ctx, out);
}

static lz2_verdict inf_construct_residual(inf_ctx *c, lz2_term ind,
                                          lz2_term outer_ind,
                                          lz2_term ctor, lz2_term body,
                                          uint32_t n_binds,
                                          uint32_t nargs, lz2_table args,
                                          lz2_term *out) {
    lz2_term argbuf[LZ2_SIG_STACK_ARGS];
    lz2_term doms[LZ2_SIG_STACK_ARGS];
    lz2_term cur = ctor;
    lz2_term target = LZ2_TERM_NONE;
    uint32_t i;
    lz2_err e;

    if (nargs > n_binds) return lz2_v_err(LZ_E_BAD_REF, ctor);
    if (n_binds > (uint32_t)LZ2_SIG_STACK_ARGS) {
        return lz2_v_err(LZ_E_ARENA_FULL, ctor);
    }
    for (i = 0u; i < nargs; i += 1u) {
        if (inf_tbl_term(c->a, args, i, &argbuf[i]) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, ctor);
        }
    }
    for (i = 0u; i < n_binds; i += 1u) {
        lz2_term bod = LZ2_TERM_NONE;
        if (lz2_try_binding_dom(c->a, cur, &doms[i]) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, cur);
        }
        if (i + 1u < n_binds) {
            if (lz2_try_binding_bod(c->a, cur, &bod) != LZ_OK ||
                bod == (uint32_t)LZ2_TERM_NONE) {
                return lz2_v_err(LZ_E_BAD_REF, cur);
            }
            cur = bod;
        }
    }
    e = inf_subst_prefix(c, body, n_binds, nargs, argbuf, &target);
    if (e != LZ_OK) return lz2_v_err(e, ctor);
    for (i = n_binds; i > nargs; i -= 1u) {
        uint32_t y = i - 1u;
        lz2_term dom = LZ2_TERM_NONE;
        lz2_term pi = LZ2_TERM_NONE;
        e = inf_subst_prefix(c, doms[y], y, nargs, argbuf, &dom);
        if (e != LZ_OK) return lz2_v_err(e, ctor);
        if (lz2_pi(c->a, dom, target, 0u, &pi) != LZ_OK) {
            return lz2_v_err(LZ_E_ARENA_FULL, ctor);
        }
        target = pi;
    }
    if (ind != outer_ind) {
        lz2_term redirected = LZ2_TERM_NONE;
        e = inf_rehead_type(c, target, ind, outer_ind, &redirected);
        if (e != LZ_OK) return lz2_v_err(e, ctor);
        target = redirected;
    }
    *out = target;
    return lz2_v_yes();
}

/* =====================================================================
 * 块 3：`infer(Construct)`
 * =====================================================================
 *
 *     Construct(I, idx, args) 的类型 = 签名体里把各位置换成本次实参的结果
 *
 *   例：`cons : Pi(A). Pi(n). Pi(x). Pi(xs). Vec A (S n)`
 *       `Construct(Vec, cons, [A, n, x, xs]) : Vec A (S n)`
 *
 * ##  复用（硬约束 P-47.1）
 *
 *   索引 = `lz2_construct_indices`（块 1）；相等 = `lz2_conv`。
 *   本函数**不**再写一遍签名代入。
 *
 * ## 两半（`nargs` 不保证等于绑定数）
 *
 *     `nargs == n_sig` ⇒ 饱和：用块 1 算索引，结果 = `App(App(…I…), a0..a_{s-1})`
 *     `nargs <  n_sig` ⇒ 未饱和：本项**还不是一个值**，类型是剩余部分的 `Pi` 链
 *     `nargs >  n_sig` ⇒ 拒绝（多给的实参没有位置可落，与 B1-U0 同方向）
 *
 * ## 拒绝 vs INC
 *
 *   `LZ_E_BAD_REF`  `idx` 越界 / 坏表 / `nargs` 超界
 *   INC + `LZ2_CUT_LOOKUP`  `ind` 是 `Const` ⇒ **内核查不到构造子表**
 *                   （`term.h:366` 明文允许）。P-59：这不是类型错，是"不知道"。
 *   INC + `LZ2_CUT_LEVEL`   签名是形态 A / 依赖体 ⇒ 推不出来 */
/* P5: resolve an inductive reference.  A raw `Ind` is already a template in
 * the current declaration scope.  A `Const` reference may carry universe
 * arguments; the resolver (or, failing that, an inductive-valued get_body)
 * yields the raw Ind template, which is then instantiated with that Const's
 * level arguments.  The result is always a raw Ind. */
static lz2_verdict inf_resolve_ind(inf_ctx *c, lz2_term ind, lz2_term *out) {
    uint32_t cid = 0u;
    uint32_t arity = 0u;
    uint32_t cnt;
    lz2_term raw = LZ2_TERM_NONE;
    lz2_verdict v;

    if (lz2_is_ind(c->a, ind)) { *out = ind; return lz2_v_yes(); }
    if (lz2_try_const_obj(c->a, ind, &cid) != LZ_OK) {
        return lz2_v_inc(LZ2_CUT_LOOKUP, ind);
    }
    if (c->res != NULL && c->res->fn != NULL) {
        v = c->res->fn(c->res->ctx, cid, &raw);
        if (lz2_v_has_err(v)) v = lz2_v_no();
        if (lz2_v_is_inc(v)) return v;
        if (!lz2_v_is_yes(v) || !lz2_is_ind(c->a, raw)) raw = LZ2_TERM_NONE;
    }
    if (raw == LZ2_TERM_NONE && c->env != NULL && c->env->get_body != NULL) {
        lz2_term bod = LZ2_TERM_NONE;
        lz2_lookup lk = c->env->get_body(c->env->ctx, cid, &bod);
        if (lk == LZ2_LOOKUP_OK && lz2_is_ind(c->a, bod)) raw = bod;
    }
    if (raw == LZ2_TERM_NONE) return lz2_v_inc(LZ2_CUT_LOOKUP, ind);

    if (c->env == NULL || c->env->get_level_arity == NULL) {
        arity = 0u;
    } else {
        lz2_lookup al = c->env->get_level_arity(c->env->ctx, cid, &arity);
        if (al == LZ2_LOOKUP_MISSING) return lz2_v_err(LZ_E_BAD_REF, ind);
        if (al != LZ2_LOOKUP_OK) return lz2_v_err(LZ_E_STUCK, ind);
    }
    cnt = lz2_const_level_count(c->a, ind);
    if (cnt != arity) return lz2_v_err(LZ_E_BAD_REF, ind);
    if (arity == 0u) {
        lz2_err se = lz2_term_level_scope_check(c->a, (lz2_lscope){0u}, raw);
        if (se != LZ_OK) return lz2_v_err(se, ind);
        *out = raw;
        return lz2_v_yes();
    } else {
        lz2_lvl cargs[LZ2_MAX_STRUCT_DEPTH];
        lz2_lscope sc;
        lz2_err e;
        uint32_t i;
        lz2_term inst = LZ2_TERM_NONE;
        if (arity > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
            return lz2_v_err(LZ_E_ARENA_FULL, ind);
        }
        for (i = 0u; i < arity; i += 1u) {
            e = lz2_const_level_get(c->a, ind, i, &cargs[i]);
            if (e != LZ_OK) return lz2_v_err(e, ind);
            e = lz2_level_scope_check(c->a, c->level_scope, cargs[i]);
            if (e != LZ_OK) return lz2_v_err(e, ind);
        }
        sc.n_params = arity;
        e = lz2_term_instantiate_levels(c->a, &c->lws, raw,
                                        cargs, arity, sc, &inst);
        if (e != LZ_OK) return lz2_v_err(e, ind);
        *out = inst;
        return lz2_v_yes();
    }
}

static lz2_verdict inf_construct(inf_ctx *c, lz2_term t, lz2_term *out) {
    lz2_term ind = LZ2_TERM_NONE;
    uint32_t idx = 0u;
    lz2_table args;
    lz2_table params;
    lz2_table indices;
    lz2_table ctors;
    lz2_term stackbuf[LZ2_SIG_STACK_ARGS];
    uint32_t n_params = 0u;
    uint32_t n_indices = 0u;
    uint32_t n_ctors = 0u;
    uint32_t n_sig = 0u;
    uint32_t nargs = 0u;
    lz2_term ctor = LZ2_TERM_NONE;
    lz2_term body = LZ2_TERM_NONE;
    lz2_term outer_ind = LZ2_TERM_NONE;
    uint32_t n_binds = 0u;
    uint32_t n_pos = 0u;
    uint32_t k;
    lz2_verdict v;

    if (lz2_try_construct_ind(c->a, t, &ind) != LZ_OK ||
        lz2_try_construct_idx(c->a, t, &idx) != LZ_OK ||
        lz2_try_construct_args(c->a, t, &args) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, t);
    }
    if (lz2_table_len_ex(c->a, args, &nargs) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, t);
    }
    outer_ind = ind;

    /* P5: `ind` may be a Const carrying universe arguments.  Resolve it to
     * the raw Ind template and instantiate the template's tables/arity.
     * Anything that is not an Ind/Const remains an unknown lookup, not a NO. */
    v = inf_resolve_ind(c, ind, &ind);
    if (!lz2_v_is_yes(v)) return v;
    {
        lz2_err se = lz2_term_level_scope_check(c->a, c->level_scope, ind);
        if (se != LZ_OK) return lz2_v_err(se, t);
    }

    v = inf_ind_tables(c, ind, &params, &indices, &ctors,
                       &n_params, &n_indices, &n_ctors);
    if (!lz2_v_is_yes(v)) return v;
    n_sig = n_params + n_indices;

    v = inf_ctor_sig(c, ind, idx, n_ctors, ctors, &ctor, &body,
                     &n_binds, &n_pos);
    if (!lz2_v_is_yes(v)) return v;

    /* 形态 A（签名完全平）⇒ 没有返回类型 ⇒ 推不出来（H-B3-3）。
     * 今天 `Ind.ctors` 的表元全是这种形态，而它们**都不调**本函数。 */
    /*  `ctor == ind`（形态 B 的零元构造子）**不**走这一条 —— 它由下面的
     * `if (ctor == ind)` 处理（那里已在 `nargs` / 可读性校验之后）。
     * R139 审核 D2：早返回必须在校验之后；但**这一条 INC 必须先让路**，
     * 否则 `Construct(Bool,0,)` 会先被这里拒掉（实测 3 条断言变红）。 */
    if (ctor != ind && n_binds == 0u && n_pos == 0u) {
        return lz2_v_inc(LZ2_CUT_LEVEL, ctor);
    }
    if (n_binds < n_params) return lz2_v_err(LZ_E_BAD_REF, ctor);
    /* D5 : `n_pos` must equal `n_sig` UNCONDITIONALLY.
     *
     * The old form `if (n_sig > 0u && n_pos != n_sig)` short-circuited the
     * whole check when `n_sig == 0`, so
     *     set_tables(w, , , [App(w,w)])
     * was accepted and `infer(Construct(w,0,))` returned YES out=w,
     * even though `C : w w` is not a well-formed type at all.
     *
     * A constructor's return type must be `I p1..pm i1..in` with exactly
     * `n_sig = m + n` arguments, whether or not m+n is zero.
     *
     * Safe for all known conventions:
     *     form A  n_pos=0 n_sig=0  => 0 == 0  OK
     *     form B  n_pos=0 n_sig=0  => 0 == 0  OK   (App(ind,i) => n_pos=n_sig)
     *     form C  n_pos=n n_sig=n  => n == n  OK
     *     App(w,w) with n_sig=0    => 1 != 0  BAD_REF  <- closed here
     */
    if (n_pos != n_sig) return lz2_v_err(LZ_E_BAD_REF, ctor);
    v = inf_ctor_param_pos_ok(c, body, n_binds, n_params);
    if (!lz2_v_is_yes(v)) return v;
    if (nargs > n_binds) return lz2_v_err(LZ_E_BAD_REF, t);

    /* 每个实参都**是一个可读的项**（X-19：不让坏载荷流进后面）。 */
    for (k = 0u; k < nargs; k += 1u) {
        lz2_term a = LZ2_TERM_NONE;
        if (inf_tbl_term(c->a, args, k, &a) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, t);
        }
    }
    /*  **CTOR-NULLARY-FORMB***
     * 零元构造子的**形态 B**：`ctors[k] == ind` ⇒ `O : Nat` / `tt : Bool`。
     * 那时 `n_binds = 0`、`n_pos = 0`，而下面那条 `INC/CUT_LEVEL` 会把它当成
     * "形态 A 的平签名"拒掉 ⇒ 必须在它**之前**判。
     *
     * ⛔ **位置必须在上面那些校验之后**：
     *   旧位置在 `nargs > n_sig` 与"实参可读性循环"之**前**
     *   ⇒ `Construct(nat, 0, [Var 999])` 也返回 **YES out=nat**，而 `infer(Var 999)`
     *     本身是 `INC err=BAD_DEBRUIJN`
     *   ⇒ **越界自由变量被赋型为 `nat`** ⇒ 类型安全破坏。
     *
     * ⇒ 现在它在所有校验之后：零元 ctor 必须 `nargs == 0`
     *   （由 `nargs > n_sig` 保证，`n_sig = 0`），且每个实参都已验可读。 */
    if (ctor == ind) {
        *out = outer_ind;
        return lz2_v_yes();
    }


    /* CTOR-RETURN-HEAD .
     *
     * The head of the constructor return type (after stripping App args) may
     * only be one of two things, and neither check is convention-specific:
     *
     *   `ind`   -- form B: the ctor returns THIS inductive by handle
     *   a Var   -- form C: the self reference is `Var(p)` with
     *              `p == Var(n_binds-1-j)` (sig.c:215's 4th rule)
     *
     * Anything else -- notably **another `Ind` handle** -- means the
     * constructor returns a DIFFERENT inductive type. ``
     * `x.ctors=[Pi(S0,y)]` (y is another Ind) used to be accepted and
     * `infer` reported `Pi(S0,x)`; R144 made it honest but still YES.
     * Now it is rejected outright.
     *
     * NOTE: this deliberately does NOT require the head to be `ind`.
     * `test_construct_residual`'s fixture uses form C
     * (`App(App(Var3,Var3),Var2)`), so an `ind`-only check would break it.
     */
    {
        lz2_term hd = body;
        uint32_t guard = 0u;
        for (;;) {
            lz2_term fn = LZ2_TERM_NONE;
            if (lz2_try_app_fn(c->a, hd, &fn) != LZ_OK) break;
            if (fn == hd) break;
            hd = fn;
            guard += 1u;
            if (guard > 256u) break;
        }
        /*  **CTOR-HEAD-SCOPE**：`Var(p)` 还必须 `p < n_binds`。
         *
         * `` `ctors=[Pi(Sort1, Var5)]`（`n_binds=1`）旧代码给 `YES`
         * 且 `out = Pi(Sort1, Var5)` —— **自由 Var 逃进结果类型**
         * ⇒ 空 Θ 下 `infer(out)` = `BAD_DEBRIJN`；Θ 深度 6 时它静默指向
         *   调用者的 binder ⇒ **捕获**。
         *
         * ⇒ Var 必须指向该 ctor **自己的** binder 链。 */
        if (lz2_is_var(c->a, hd)) {
            uint32_t p = 0u;
            if (lz2_try_bvar_idx(c->a, hd, &p) != LZ_OK || p >= n_binds) {
                return lz2_v_err(LZ_E_BAD_REF, ctor);
            }
        }
        if (hd != ind && !lz2_is_var(c->a, hd)) {
            /*  **有意的降窄**：`sig.h` 允许头部是 `Const`
             * （"返回类型同理由对象层解析"），但本函数拿不到
             * `Const ↔ Ind` 登记表（K-7.7：`infer` 不得依赖对象层）
             * ⇒ 只能拒绝，不能"当作同一个归纳"。详见 `sig.h` 的
             * B1-R2 正文（"本层允许 ≠ 全链允许"）。 */
            return lz2_v_err(LZ_E_BAD_REF, ctor);
        }
    }

    /* \u2605\u2605 **CTOR-RESIDUAL\uff082026-11, \uff09**\uff1a\u5c1a\u672a\u9971\u548c \u21d2 \u628a\u5269\u4f59 binders **\u5957\u4e0a\u53bb**\u3002
     *
     * ## \u7f3a\u9677\uff08``\uff09
     *
     * ```text
     * S \u7684\u7c7b\u578b = Pi(Nat, Nat)        \u2014\u2014 \u5143\u6570 1
     * infer(Construct(nat,1,)) = **nat**   \u2190 \u4f46\u5185\u6838\u7ed9\u51fa nat
     * \u21d2 App(S, x) \u6c38\u8fdc\u5931\u8d25\uff08"nat \u4e0d\u662f Pi"\uff09
     * \u21d2 **\u5e26\u5b57\u6bb5\u7684\u6784\u9020\u5b50\u6839\u672c\u6ca1\u6cd5\u5e94\u7528**
     * ```
     *
     * \u6839\u56e0\uff1a`Construct` \u7684 `args` **\u53ea**\u5305\u542b params+indices\uff08\u7ea6\u5b9a (b)\uff0c
     * R119 \u5b9e\u6d4b\uff09\uff0c\u800c\u6784\u9020\u5b50\u81ea\u5df1\u7684**\u5b57\u6bb5 binders** \u6ca1\u6709\u88ab\u5e94\u7528
     * \u21d2 \u5b83\u4eec\u5fc5\u987b\u4ee5 `Pi` \u7684\u5f62\u5f0f**\u7559\u5728\u7ed3\u679c\u7c7b\u578b\u91cc**\u3002
     *
     * `inf_construct_residual`\uff08L1626\uff09**\u6b63\u662f**\u5e72\u8fd9\u4e2a\u7684\uff08\u5b9e\u8bfb\uff1a
     * `acc = ind`\uff1b\u5148 `App` \u5df2\u7ed9\u5b9e\u53c2\uff0c\u518d\u5bf9 `k \u2208 [nargs, n_binds)` \u5957 `Pi`\uff09\u3002
     * \u5b83\u7684\u524d\u7f6e\u662f `nargs < n_binds`\uff08L1635\uff09\u3002
     *
     * \u26a0 \u8fd9\u4e00\u6b65**\u5fc5\u987b\u5728\u8fd4\u56de `I p\u0304 \u012b` \u4e4b\u524d** \u2014\u2014 \u5426\u5219\u90a3\u4e2a\u5b8c\u6574\u7c7b\u578b
     *   \u4f1a\u628a"\u8fd8\u9700\u8981\u5b57\u6bb5\u7684\u6784\u9020\u5b50"\u5192\u5145\u6210"\u5df2\u5b8c\u6210\u7684\u503c"\u3002 */
    /* 饱和点 = n_binds（params + fields），不再是 n_sig。标准 CIC 里索引
     * 不是构造子的绑定器；args 依次给出 params 与 fields。 */
    if (nargs == n_binds) {
        lz2_term sigE = LZ2_TERM_NONE;
        lz2_term argk[LZ2_SIG_STACK_ARGS];
        uint32_t used = 0u;
        uint32_t depth0 = lz2_theta_depth(c->th);
        uint32_t saved;

        if (nargs > (uint32_t)LZ2_SIG_STACK_ARGS) {
            return lz2_v_err(LZ_E_ARENA_FULL, t);
        }
        for (k = 0u; k < nargs; k += 1u) {
            if (inf_tbl_term(c->a, args, k, &stackbuf[k]) != LZ_OK) {
                return lz2_v_err(LZ_E_BAD_REF, t);
            }
        }
        sigE = ctor;
        if (outer_ind != ind) {
            lz2_err re = inf_rehead_type(c, ctor, ind, outer_ind, &sigE);
            if (re != LZ_OK) return lz2_v_err(re, t);
        }
        for (k = 0u; k < nargs; k += 1u) argk[k] = stackbuf[k];
        saved = depth0;
        v = lz2_check_args_against_sig(c->a, c->env, c->th, &c->dl,
                                       lz2_fuel_default(), sigE, argk, nargs,
                                       &used);
        if (lz2_theta_depth(c->th) != saved) {
            return lz2_v_err(LZ_E_INTERNAL, t);
        }
        if (!lz2_v_is_yes(v)) return v;
        if (used != nargs) return lz2_v_err(LZ_E_INTERNAL, t);
    }
    return inf_construct_residual(c, ind, outer_ind, ctor, body, n_binds,
                                  nargs, args, out);
}

/* =====================================================================
 *  CIC-B8（阶段 B 块 4）：`infer(LetIn)` 与 `infer(Case)`
 * =====================================================================
 *
 * ## 先把任务书 Q1-Q5 的答案写在代码前面（它们是下面每一行的依据）
 *
 * Q1  `LetIn` **占**一层绑定，而且**只有 `bod`** 占：
 *     `rewrite.c:670-684` 逐字："`LetIn(ty, val, bod)`：**绑定的体是 `c`** ⇒
 *     `c` 在 `offset + 1` 层，`a` / `b` 在 `offset` 层"。
 *     ⇒ ① `bod` 里的 `Var 0` = `val` 的绑定（`term.h:424-428` 同文）；
 *       ② 推出的 `bod_ty` 在 `bod` 的视角下 ⇒ 出 `LetIn` 时**必须 `lower 1`**
 *          （let 消掉之后它不再占绑定层）。
 *
 * Q2  `ty` / `val` **不**多占一层（同上："`a`/`b` 在 offset"）。
 *     ⇒ 两者的 `infer` 都在**进入 binder 之前**的 Θ 下做，**既不用 lift 也不用
 *       lower**。这不是"少做一步"，是"不该做"：做了就是双重换视角
 *       （与 `inf_pi` 里 `lift(cod)` 的错法同族）。
 *
 * Q3  `Case` **不占**绑定层：`rewrite.c:655-668` 逐字："`motive` / `scrut` 是
 *     **子项**，都在 `offset` 层（`Case` **不是**绑定子 —— 它没有体）"，
 *     且 `branches` 是**表头**、表元**不压 ENTER**（那里明写"压了会让重建多弹
 *     一个结果（形状错误）"）⇒ 分支与 `Case` 处在**同一个视角**。
 *     ⇒ `infer` 侧的三条对应事实：
 *        · `m_ty = infer(motive)` 与 `Case` 同视角 ⇒ motive 的 `Pi` 链链体
 *          推出来的 `P` **不 lower**；
 *        · 分支的 `λ` 自己携带 binder ⇒ 分支链的**体**在"分支 binder + Case"
 *          之下 ⇒ 与 `P[族绑定 := 构造子]** 同视角 ⇒ 可以 `conv`；
 *        · `T = App(motive, scrut)` 与 `Case` 同视角 ⇒ **直接返回，不 lower**。
 *
 * Q4  分支类型的算法见 `inf_case_branch` 上方那段（七步，逐步可对拍）。
 *
 * Q5  不可达分支：见 `lz2_inf_case_matches` 与 `inf_case_branch` 的 §D3 段。
 *
 * ## 本块**没有**新写"相等""层级""索引实例化"中的任何一件
 *
 *   · 相等     ⇒ `lz2_conv`（`lz2_inf_ty_eq` 是它的唯一包装）
 *   · 层级     ⇒ `lz2_level_of_pi` / `lz2_level_of_pi_of_types`（`inf_pi` 已在用）
 *   · 索引     ⇒ `lz2_construct_indices`（块 1）
 *   · 实参检查 ⇒ `lz2_check_args_against_sig`（B4/B6）
 *   · 视角     ⇒ `lz2_theta_push_ex` / `lz2_theta_pop_to`（P0-8 / P0-11）
 *   ⇒ 本块只做"取签名 / 换视角 / 组装"三件琐事（与块 2/3 同一条纪律）。
 */

/* ---------------------------------------------------------------------
 * `LetIn(ty, val, bod)` 的类型
 * ---------------------------------------------------------------------
 *
 *     ① `s = infer(ty)`，且 `whnf(s)` 必须是 `Sort`（否则 ty 不是类型 ⇒ STUCK）
 *     ② `check(val : ty)` —— **复用** `lz2_check`（= infer + conv），
 *        且在**进入 binder 之前**的 Θ 下做（Q2）
 *     ③ `push ty` 进 Θ（P0-8 的 lift 由 `push_ex` 负责）
 *     ④ `bt = infer(bod)` 在扩展 Θ 下
 *     ⑤ 结果 = `lower(bt, 1)`（Q1：出 `LetIn` 就离开那层绑定）
 *
 * ## 为什么 ② 用 `lz2_check` 而不是"infer(val) 再自己 conv"
 *
 *   `lz2_check` 的**定义**就是那两步，且它已经把 conv 的 hooks 接在
 *   `inf_ctx` 上（同一把 fuel、同一个 env）。自己再写一遍就是 P-47.1 的
 *   第二份实现 —— 而且会用一把新的 fuel，让"同一个判定在不同位置不同答案"。
 *
 *    诚实边界 **H-B8-1**：`lz2_check` 是一条**独立入口**（它自己建 `inf_ctx`），
 *     所以这一次 `check` 的 fuel 与 `c->fuel` **不是同一把**（`argcheck.c` 的
 *     文件尾登记着同一个代价）。方向安全：只会**更多 INC**，不会放宽判定。
 *
 * ## 拒绝 vs INC
 *
 *   ① 的 `whnf` 失败 ⇒ **原样传出**（INC 不压成拒绝，K-4.2）
 *   ① 归一后不是 Sort ⇒ `LZ_E_STUCK`（"ty 不是一个类型"是**确定**的类型错）
 *   ② `check` 的裁决按 `inf_err_or_stuck` 的**统一口径**落地（见那里的长注释）
 *   ④ 查不到 `Var` ⇒ `LZ_E_BAD_DEBRUIJN`（K-4.5，Θ 查表给出）
 */
static lz2_verdict inf_letin(inf_ctx *c, lz2_term ty, lz2_term val, lz2_term bod,
                             lz2_term *out) {
    lz2_term ty_ty = LZ2_TERM_NONE;
    lz2_term ty_w = LZ2_TERM_NONE;
    lz2_term bod_ty = LZ2_TERM_NONE;
    lz2_term ty_back = LZ2_TERM_NONE;
    lz2_verdict v;
    uint32_t saved = lz2_theta_depth(c->th);
    lz2_err e;

    /* ① `ty` 必须是一个类型（`sort(ty)` 归一后是 `Sort`） */
    v = inf(c, ty, &ty_ty);
    if (!lz2_v_is_yes(v)) return v;
    v = whnf_to_sort(c, ty_ty, &ty_w);
    if (!lz2_v_is_yes(v)) return v;

    /* ② `val : ty` —— 在**进入 binder 之前**的 Θ 下（Q2：`val` 不多占一层） */
    {
        lz2_fuel f = c->fuel;
        v = lz2_check(c->a, c->env, c->th, &c->dl, f, val, ty);
        /*  **RPIA-03（随机差分测试发现）**：`NO` **降级为 INC**。
         *
         * *
         *   全语料 200 项里，`infer` 的 kind 分布是
         *       `YES=24 / INC=174 / NO=2`
         *   而那 2 条 `NO` **只来自本行**：
         *
         *       `LETIN_CHK val=721 ty=722 kind=0`   ← rt-42-0173
         *       `LETIN_CHK val=143 ty=144 kind=0`   ← rt-42-0062
         *
         *   （`infer_letin` 第②步全语料调用 113 次：**96 次 INC、17 次 NO**。）
         *
         *   完整栈：`inf_letin:2283 → lz2_check → lz2_conv → lz2_conv_rpi:1054
         *            → lz2_conv_core:1000 → conv_core_fuel:662 → conv_default:455`
         *   最终站点是 `conv.c:455` 的 `conv_default`（`tag_t=SORT`、`tag_u=PI`
         *   ⇒ 两侧都不 gated ⇒ `lz2_v_no()`）。
         *
         * ## 为什么那个 NO 是错的
         *
         *   `lz2_check(val, ty)` 内部是 `infer(val)` 再 `conv(infer(val), ty)`。
         *   而空 Θ 下 `infer(Var 0)` 是 `LZ_E_BAD_DEBRUIJN` ——
         *   那是"**我不知道** `Var 0` 的类型"，**不是**"`Var 0` 没有类型"。
         *
         *   `lz2_check` 拿到 `infer` 的 INC 之后仍然做了 `conv`（P0-5 的接线），
         *   而那个 `conv` 用**同一个 `inf_ctx`** ⇒ R-PI 的 `typeOf` 又去 `infer`
         *   ⇒ 又失败 ⇒ `conv_rpi` 的 (d) 步拿到一对推不出的类型 ⇒ `conv_default`
         *   ⇒ **NO**。
         *
         *   ⇒ 于是一个"**推不出**"被 `lz2_check` 转述成"**确定不等**"。
         *   ⇒ 把它报成 `NO` 等于说"**这个 `LetIn` 确定没有类型**"，是错的。
         *
         * ## 与 Lean 对齐（逐字）
         *
         *   `InferExt.lean:84` 的 `infLetIn`：
         *     ```lean
         *     if checkTh th val ty then … else (th, none)   -- false ⇒ none（推不出）
         *     ```
         *   `#eval` 实测：`infLetIn (infer=some) (check=false) ty val bod = none`
         *   ⇒ Lean 给 `none`（= 推不出），C 给 `NO`（= 确定不等）⇒ **真差异**。
         *
         * ## `cut` 为什么用 `LZ2_CUT_UNKNOWN`
         *
         *   实测 `lz2_check` 返回的那个 NO 是 `err=0 / cut=0 / has_err=0`
         *   —— **没有携带任何更具体的信息**（`lz2_v_no()` 只填 `kind`）。
         *   ⇒ 没有"更有信息的 cut"可借 ⇒ `CUT_UNKNOWN`（"不知道是哪类失败"）
         *   正是准确的说法。 `lz2_v_inc` 对 `CUT_NONE` 会自动升级成
         *   `CUT_UNKNOWN`，这里显式写出来，省得读者以为是笔误。
         *
         * ## 范围
         *
         *   **只改本处**。其它 `lz2_check` 调用点不动 —— 实测 语料里
         *   `infer` 的 NO **全部**出自本行（0 例出自别处）。
         *
         *  顺带删除本块**原有的重复行** `if (!lz2_v_is_yes(v)) return v;`
         *   （同一判断连写两遍，第二行永远是死代码）。
         *
         *  登记：`tools/diff_ledger.tsv` **第 23 处**。 */
        if (!lz2_v_is_yes(v)) {
            return lz2_v_is_inc(v) ? v
                                   : lz2_v_inc(LZ2_CUT_UNKNOWN, ty);
        }
    }

    /* ③ 进 binder：x : ty（视角的 lift 在 push_ex 里，只此一处） */
    e = lz2_theta_push_ex(c->a, c->th, ty, 0u, NULL);
    if (e != LZ_OK) return lz2_v_err(e, ty);

    /* ④ bod 在扩展 Θ 下的类型 */
    v = inf(c, bod, &bod_ty);
    (void)lz2_theta_pop_to(c->th, saved);
    if (!lz2_v_is_yes(v)) return v;

    /* ⑤ 出 binder：lower 1（Q1）。lz2_lower 对 d==1 且无自由 Var 的项
     *    仍是恒等（它**重建**节点，但那不影响判等 —— conv 比的是结构）。 */
    e = lz2_lower(c->a, bod_ty, 1u, &ty_back);
    if (e != LZ_OK) return lz2_v_err(e, bod);
    *out = ty_back;
    return lz2_v_yes();
}

/* ---------------------------------------------------------------------
 * `infer(Case)` 的**辅助件**（Q4 的 S5/S6/S7 与 D3/D5 的实现）
 * ---------------------------------------------------------------------
 * 这五个函数与上面 `Q4：分支类型的七步算法` 一一对应：
 *
 *   inf_fresh_var          造一个"位置占位"（S5/S6 的新 `Var`）
 *   inf_pi_at              剥 `Π` 链到第 k 层（S3）
 *   inf_case_instantiate   S5：`indices_k = 构造子签名实例化`
 *   inf_case_target        S6：`T_k = P[y := indices_k][w := Construct]`
 *   inf_case_branch_type   S7：把 `T_k` 套回构造子签名的 `Π` 链
 *   lz2_inf_case_matches       D5：索引可达性（逐位 `conv`）
 *   inf_case_branch        D3：可达 ⇒ 查体；不可达 ⇒ 豁免体检查
 *                          （**但表元可读性 / 分支数 / Case 类型都不豁免**） */

/*  **CIC-B10：`inf_fresh_var` 已删除**（零调用点）。
 *
 * 它原来给 S5 的索引位置与 S6 的参数位置造"位置占位" `Var(theta_depth)`。
 * 两处都已改成**签名自己的绑定**（见 `inf_case_instantiate` 与
 * `inf_case_target` 的长注释）：占位 Var 指不到任何 binder，而
 * `lz2_conv` 只比**编号** ⇒ 那是"靠编号巧合"的 YES（U-18 的形态）。
 *
 * 该守的纪律：零调用点的函数在 `-Wall -Werror` 下就是编译错，而且它的
 * 存在会诱使下一个人继续用它。 ⇒ 删除而不是保留。（P-65：不留死代码。）
 */

/* `Π` 链剥到第 `k` 层：返回那一层的域与体（`k == 0` ⇒ 链头本身）。 */

/* R641 probe: strip `k` lambdas from a TERM and return the body of the last one.
 * (inf_pi_at does this for Pi TYPES; the motive's `P` lives in the TERM.) */
static lz2_err inf_lam_at(lz2_arena *a, lz2_term t, uint32_t k, lz2_term *out_bod) {
    lz2_term cur = t;
    uint32_t i;
    for (i = 0u; i < k; i += 1u) {
        lz2_term b = LZ2_TERM_NONE;
        if (!lz2_is_lam(a, cur)) return LZ_E_BAD_REF;
        if (lz2_try_binding_bod(a, cur, &b) != LZ_OK) return LZ_E_BAD_REF;
        cur = b;
    }
    if (out_bod != NULL) *out_bod = cur;
    return LZ_OK;
}

static lz2_err inf_pi_at(inf_ctx *c, lz2_term pi0, uint32_t k,
                         lz2_term *out_dom, lz2_term *out_bod) {
    lz2_term cur = pi0;
    uint32_t i;
    for (i = 0u; i < k; i += 1u) {
        lz2_term b = LZ2_TERM_NONE;
        if (!lz2_is_pi(c->a, cur)) return LZ_E_BAD_REF;
        if (lz2_try_binding_bod(c->a, cur, &b) != LZ_OK) return LZ_E_BAD_REF;
        cur = b;
    }
    if (!lz2_is_pi(c->a, cur)) return LZ_E_BAD_REF;
    if (lz2_try_binding_dom(c->a, cur, out_dom) != LZ_OK) return LZ_E_BAD_REF;
    if (out_bod != NULL &&
        lz2_try_binding_bod(c->a, cur, out_bod) != LZ_OK) return LZ_E_BAD_REF;
    return LZ_OK;
}

/* S5：构造子 k 的**实参向量** = **全部**填构造子签名自己的绑定（符号实参）。
 *
 * ##  CIC-B10：这里原来是"参数位置填 scrut 的实参、索引位置填新 `Var`"
 *
 * 旧版（B8）把索引位置填成**新 `Var`**（`inf_fresh_var` = `Var(theta_depth)`），
 * 理由写在下面那段"为什么索引位置不填 scrut 的实际索引"里。**那个理由是错的**，
 * 而且错的方向是 soundness：
 *
 *     旧 `Idx_k` = 「每个索引位置都是同一个占位 Var」
 *     ⇒ 这一族**所有构造子拿到同一个索引** ⇒ `Idx_k` **不再是构造子的函数**
 *     ⇒ D5 拿它和 `ī` 比：`conv(Var, 具体项)`
 *     ⇒ 实测 **= NO**（不是 INC！）
 *     ⇒ "确定不可达" ⇒ `inf_case_branch` **豁免所有分支的体**
 *     ⇒ **一个类型错的分支体被静默接受**（H-B10-2，soundness 级）
 *
 * 对比：若是 INC，上层至少能看到"判不了"；而 NO 是"确定跳过检查"。
 *
 * ## 现在的设计（CIC-B10 (d)）
 *
 *     参数位置  ← 签名自己的第 j 个绑定（`Var(n_binds-1-j)`）
 *     索引位置  ← 签名自己的第 (m+j) 个绑定（同上规律）
 *
 * 即：**整条实参向量 = 构造子签名的绑定恒等映射** ⇒
 *
 *     `Idx_k` = 构造子的**返回索引函数本身**（对它的参数而言），
 *     也就是 `lz2_construct_indices` 在"实参 = 签名绑定"下的**自然结果**。
 *
 * 于是 D5 就是那句语义目标：`∃σ. Idx_k[σ] = ī`，而 `σ` 就是这些绑定。
 *
 * ## 为什么"前 `n_params` 个签名绑定 = 这一族的参数"是**事实**而不是猜测
 *
 *   `ctor_shape_ok`（`sig.c`，CIC-B10 的 H-B10-3 补了逐位断言）**强制**：
 *
 *       体 = `App(App(…Ind…, p₁)…, p_m, i₁…i_n)` 且 `p_j` **逐位**是 `Var(k-1-j)`
 *
 *   ⇒ 前 m 个绑定**就是**这一族的 m 个参数 ⇒ 拿它们当实参，是把"scrut 的实参"
 *     换成"同一个东西的另一个名字"，**不是猜测**（B1-U0 禁的是"猜洞"，不是"改名"）。
 *    这一条**依赖** H-B10-3 的断言真的在跑 —— 它是本函数的地基。
 *
 * ## 为什么不违反 B1-U0（"不做方程求解"）
 *
 *   `CIC-B1-INDEXED-DESIGN.md` §4.1 的表有两行：
 *       定向匹配（模式是变量、目标是具体项）⇒ **做**
 *       求解（两边都有变量）              ⇒ 不做
 *   本函数只让 `Idx_k` **保持符号**；判定由 `lz2_inf_case_matches` 的**第 1 层**
 *   （模式变量 ⇒ 恒 YES）与**第 2 层**（conv + 求根守卫）分工落地面。
 *   ⇒ 只用到第一行。求解（`S ?n = 0`）仍然**不做**，那里给 INC。
 *
 * ## 为什么不再需要 `sparams` / `n_params`
 *
 *   scrut 的实参已经**不再进入** `Idx_k`。它们只出现在 `lz2_inf_case_matches` 的
 *   `actual` 一侧，以及 S2 的 `conv(域₀, s_ty)` 里。⇒ 本函数是签名 × 构造子
 *   的**纯函数**，没有任何"这一次的 scrut"信息。
 *
 *  **诚实边界 H-B10-6**：`inf_fresh_var` 仍被 `inf_case_target` 使用（S6 的
 *   `w` 位置的 `ā`）。本函数不再用它 ⇒ 那个 `(void)n_indices` 的旧参数也删了。 */
static lz2_err inf_case_instantiate(inf_ctx *c, lz2_term ind, uint32_t k,
                                    uint32_t n_binds, lz2_table *out_indices) {
    lz2_term buf[LZ2_SIG_STACK_ARGS];
    uint32_t i;

    if (n_binds > (uint32_t)LZ2_SIG_STACK_ARGS) return LZ_E_ARENA_FULL;
    /* 标准 CIC：构造子的全部绑定器（params + fields）都是符号实参；返回
     * 索引是这些实参的函数。旧式（索引也是绑定器）同样在这里被覆盖。 */
    for (i = 0u; i < n_binds; i += 1u) {
        lz2_err e = lz2_var(c->a, n_binds - 1u - i, &buf[i]);
        if (e != LZ_OK) return e;
    }
    return lz2_construct_indices(c->a, ind, k, buf, n_binds, out_indices);
}

/* S6：`T_k = P[ y_i := indices_k[i] ][ w := Construct(I, k, ā) ]`。
 *
 * 两段代入，**都用 `lz2_subst_var`**：
 *   `y`：`k = n_a`，`sub = reverse(indices_k)`（`subst.h` 的 rev 约定）
 *   `w`：`k = 1`，  `sub = [Construct(I, k, ā)]`，`ā` 是新的 `Var`
 *
 *  这与"把 motive 应用于 …"**不是两套语义**：`App(App(…λ…), v)` 的 β 就是
 *   这个两段代入（`whnf.c` 的 β 分支用同一个 `lz2_subst_var`）。
 *   直接建应用串也行，但那要多一次 `conv` 的归约（更多 fuel ⇒ 更多 INC），
 *   而 S7 要的正是"同一个视角下的两个 `Π` 链"。 */
static lz2_err inf_case_target(inf_ctx *c, lz2_term ind, uint32_t k,
                               lz2_term body, lz2_table idxk,
                               uint32_t n_indices, uint32_t n_binds,
                               lz2_term *out) {
    lz2_term vals[LZ2_SIG_STACK_ARGS];
    lz2_term cons = LZ2_TERM_NONE;
    lz2_table targs;
    uint32_t i;
    lz2_err e;

    if (n_indices + 1u > (uint32_t)LZ2_SIG_STACK_ARGS ||
        n_binds > (uint32_t)LZ2_SIG_STACK_ARGS) {
        return LZ_E_ARENA_FULL;
    }
    /*  `Construct(I, k, b̄)`：b̄ 是构造子的全部绑定器变量。 */
    targs.mark = (size_t)-1;
    targs.head = 0u;
    e = lz2_table_new(c->a, &targs);
    if (e != LZ_OK) return e;
    for (i = 0u; i < n_binds; i += 1u) {
        lz2_term fv = LZ2_TERM_NONE;
        e = lz2_var(c->a, n_binds - 1u - i, &fv);
        if (e == LZ_OK) e = lz2_fill(c->a, &targs, fv);
        if (e != LZ_OK) {
            lz2_table_discard(c->a, &targs);
            return e;
        }
    }
    e = lz2_construct(c->a, ind, k, targs, &cons);
    if (e != LZ_OK) {
        lz2_table_discard(c->a, &targs);
        return e;
    }

    /* P 处在 `n_indices + 1` 个绑定器之下（`y_1..y_n, w`，w 最内层）。
     * 按绑定器从外到内给实参：y_j → indices_k[j-1]，w → Construct。 */
    for (i = 0u; i < n_indices; i += 1u) {
        uint32_t v = 0u;
        if (lz2_table_get(c->a, idxk, i, &v) != LZ_OK) return LZ_E_BAD_REF;
        if (v == (uint32_t)LZ2_TERM_NONE) return LZ_E_BAD_REF;
        vals[i] = (lz2_term)v;
    }
    vals[n_indices] = cons;
    return inf_subst_prefix(c, body, n_indices + 1u, n_indices + 1u, vals,
                            out);
}

/* S7：分支 k 的期望类型 = `T_k` 外套构造子签名的 `Π` 链（**逆序**套）。
 *
 *   第 j 层的域 = `sig[j]` 的域，`lift(j)` 之后把前 j 个 `x̄` 代成 `ā`
 *   （`ā` 由**外层**视角看是 `Var(n_binds-1-j)`）。
 *
 *  lift + 代入的依据与 `argcheck.c` 顶部的 §Q1 恒等式**同一条**。
 *   `n_binds == 0`（构造子无参数）⇒ 期望**就是** `T_k`，不套任何 `Pi`。 */
static lz2_err inf_case_branch_type(inf_ctx *c, lz2_term ctor, uint32_t n_binds,
                                    lz2_term target, lz2_term *out) {
    lz2_term doms[LZ2_SIG_STACK_ARGS];
    lz2_term cur = ctor;
    uint32_t j;
    lz2_err e;

    if (n_binds > (uint32_t)LZ2_SIG_STACK_ARGS) return LZ_E_ARENA_FULL;

    for (j = 0u; j < n_binds; j += 1u) {
        lz2_term b = LZ2_TERM_NONE;
        e = lz2_try_binding_dom(c->a, cur, &doms[j]);
        if (e != LZ_OK) return LZ_E_BAD_REF;
        e = lz2_try_binding_bod(c->a, cur, &b);
        if (e != LZ_OK) return LZ_E_BAD_REF;
        cur = b;
    }

    j = n_binds;
    while (j > 0u) {
        uint32_t y = j - 1u;
        lz2_term dom_l = LZ2_TERM_NONE;
        lz2_term pi = LZ2_TERM_NONE;
        lz2_term args[LZ2_SIG_STACK_ARGS];
        uint32_t q;

        e = lz2_lift(c->a, doms[y], y, &dom_l);
        if (e != LZ_OK) return e;
        for (q = 0u; q < y; q += 1u) {
            e = lz2_var(c->a, n_binds - 1u - q, &args[y - 1u - q]);
            if (e != LZ_OK) return e;
        }
        {
            lz2_term sub_dom = LZ2_TERM_NONE;
            e = lz2_subst_var(c->a, dom_l, y, args, &sub_dom);
            if (e != LZ_OK) return e;
            dom_l = sub_dom;
        }
        e = lz2_pi(c->a, dom_l, target, 0u, &pi);
        if (e != LZ_OK) return e;
        target = pi;
        j = y;
    }
    *out = target;
    return LZ_OK;
}

/* 一个项**是不是**构造子/族参数的绑定（= 一个"模式变量"）。
 *
 * 判据只有两条，**都不需要新的相等性**：
 *
 *   ① 归约后是 `Var`
 *   ② 它的编号 < Θ 的深度 —— **并且**它 `>= theta_depth - n_sig`?
 *
 * ## 为什么"编号 < 深度"就够
 *
 *   `inf_case` 在**空 Θ 帧**上跑 S5/S6/D5（`Case` 不占绑定层，Q3），
 *   所以此时的 Θ 深度就是调用者的那个。而 `Idx_k` 里的 Var 编号来自
 *   `lz2_construct_indices` 的"签名绑定恒等映射"（CIC-B10 的 S5）：
 *
 *       签名写的是 `Var(n_binds-1-i)`，而 `lz2_subst_var` 对
 *       `Var(k) < k0`（k0 = 链长）会**再降 k0** ⇒ 代入之后**没有任何**
 *       属于签名的自由 Var 残留（见 `subst.c` 的 `sub_cb`）。
 *
 *   ⇒ 交付物 `Idx_k` 里若出现 `Var`，它只可能来自**外部**（`ī` 里本来就有的
 *     自由 Var，例如 `scrut : Vec A k` 的 `k`）。那些是**刚性**的，不是模式。
 *   ⇒ 于是这里的判据是**反的**：`Idx_k[j]` 里出现 Var ⇒ 它**不是**模式变量
 *     ⇒ 交给第 2 层。
 *
 *  所以第 1 层的判据不是"是 Var ⇒ YES"，而是"**在 S5 之前**它就是签名
 *   自己的绑定 ⇒ YES"。CIC-B10 的实现让这件事**在 S5 里就决定了**：S5 对
 *   每个位置都填了签名绑定，而 `lz2_construct_indices` 的代入把它**结构化**了。
 *   ⇒ 一个位置**是不是**模式变量，由"`Idx_k[j]` 里是否**只剩**一个裸 Var
 *     **且那个 Var 是外部 Var**"决定 —— 那种情形**才是**"求根"。
 *
 * ⇒ 正确的第 1 层判据落在**构造子侧**：索引**是否被构造子约束**。
 *   那正是 `CIC-B1-INDEXED-DESIGN.md` §2.4 A) 的 "relevance" 一问。
 */

/*  **索引里含模式变量时，不能把 `conv = NO` 读成"确定不等"**。
 *
 * 审核实测：`cons : F (S j)`（索引含模式变量）时，`conv(S n, S O) = NO` 只表示**裸编号不同**，
 * 而 `Case` 把它当“确定不等”⇒ **豁免一个可达分支的体检查** ⇒ 类型错的程序被接受；
 * 而 `whnf` 的 ι 还**用了那个未检查的体**。
 *
 * 这里只回答一个极简的问题："这个索引项里**是不是有 Var**"。
 *  **不能**用 `lz2_mentions_var` / `lz2_term_is_closed`：它们对带表形态一律给"未证明"，
 * 会把 `Construct(O,)` 也当成含 Var（审核指出的坑）。⇒ 自己走一次，遇不认识的形状**保守返 1**。
 * 方向保守：它只能把"能判"变成"判不了"（审核实测：该保持 NO 的格仍然 NO）。 */
static int inf_idx_has_var(lz2_arena *a, lz2_term t, uint32_t depth) {
    const struct lz2_tnode *n = lz2_get(a, t);

    if (n == NULL) return 0;                 /* 实证收窄（可读性由 arena 不变式另行保障）*/
    if (depth > 64u) return 0;               /* 深度上限：不再因此判"含 Var" */
    switch ((lz2_tag)n->tag) {
    case LZ2_T_VAR:     return 1;
    case LZ2_T_SORT:
    case LZ2_T_CONST:   return 0;
    case LZ2_T_APP:
        return inf_idx_has_var(a, (lz2_term)n->a, depth + 1u) ||
               inf_idx_has_var(a, (lz2_term)n->b, depth + 1u);
    case LZ2_T_PI:
    case LZ2_T_LAM: {
        const struct lz2_tnode *b = lz2_get(a, (lz2_term)n->b);
        int has;
        if (b == NULL || b->tag != (uint8_t)LZ2_T_VAR) {
            return 1;                        /* 体里的 Var 编号会被 binder 改变 ⇒ 保守 */
        }
        has = inf_idx_has_var(a, (lz2_term)n->a, depth + 1u);
        return has;                          /* 只看域；体里的编号被 binder 改变，故不下潜 */
    }
    case LZ2_T_IND:
        return 0;                            /* 归纳句柄本身不含 Var */
    case LZ2_T_CONSTRUCT: {
        lz2_table args;
        uint32_t len = 0u;
        uint32_t k;

        /* 下潜构造子的实参表（审核警告：若不这样做，`Construct(O,)` 会被误当含 Var，
         * 于是**真正不可达**的分支也拿不到豁免 ⇒ 过保守）。 */
        if (lz2_try_construct_args(a, t, &args) != LZ_OK) return 1;
        if (lz2_table_len_ex(a, args, &len) != LZ_OK) return 1;
        for (k = 0u; k < len; k += 1u) {
            uint32_t v = 0u;
            if (lz2_table_get(a, args, k, &v) != LZ_OK) return 1;
            if (inf_idx_has_var(a, (lz2_term)v, depth + 1u)) return 1;
        }
        return 0;
    }
    case LZ2_T_LETIN:
    case LZ2_T_CASE:
    case LZ2_T_FIX:
        /*  本分派**不得有 `default:`**（W5：18 个 tag 分派必须编译器穷尽、用哨兵）。
         *
         *  ⚠ 这三个曾经返回 0（"不是索引形态 ⇒ 不判含 Var"），而**本函数的契约是
         *  "遇不认识的形状保守返 1"** —— 两者方向相反。
         *
         *  后果：索引项里真的含一个 `LetIn` / `Case` / `Fix` 时，本函数说"不含 Var"
         *  ⇒ 调用方把 `conv = NO` 读成"确定不等" ⇒ **豁免一个可达分支的体检查**。
         *  这正是本函数存在的理由；返 0 等于在该情形下关掉了它。
         *
         *  索引是项，任何 tag 都可能出现 —— "不是索引形态"这个前提不成立。
         *  ⇒ 保守返 1：只会把"能判"变成"判不了"，方向安全。 */
        return 1;
    case LZ2_TAG_COUNT:
        return 1;                            /* tag 写坏 ⇒ 保守 */
    }
    return 1;   /* dispatch 对象是 uint8_t ⇒ 编译器不认为穷尽；哨兵保证新 tag 编译失败 */
}


/* D5：分支 k 是否**可达**。**两层**（CIC-B10）：
 *
 * ============================================================================
 * 第 1 层：**模式变量 ⇒ 恒 YES**
 * ============================================================================
 *
 *   定义（与 `CIC-B1` §2.4 A 同一句）：
 *
 *       索引位置 j 被**构造子约束**  ⟺  `Idx_k[j]` 的**形状**不是 `Var`
 *
 *       未被约束 ⇒ 构造子**全射**到那个位置 ⇒ `∃σ. Idx_k[j][σ] = ī[j]` **恒真**
 *       被约束   ⇒ 要真比：`conv(Idx_k[j], ī[j])`
 *
 * ## 为什么"未被约束 ⇒ 恒 YES"是对的（不是乐观）
 *
 *   `Idx_k[j]` 是签名体里第 (m+j) 个位置代入后的结果。若它是 `Var`，那它
 *   只能是**签名自己的绑定**（`lz2_subst_var` 已经消掉了签名 Var，见
 *   `param_binding` 上方那段）—— 即"这个位置的索引就是构造子的第 r 个参数"
 *   ⇒ 取 `σ.r := ī[j]` 即可 ⇒ **有解**。
 *
 * ## 为什么第 1 层**必须**是显式的（不能靠"句柄恰好相同"）
 *
 *   `lz2_inf_ty_eq` 有 `x == y` 的短路（`infer.c`），所以 S5 用**符号实参**之后，
 *   `Vec A i` 这种构造子的 `Idx_k[j]` 与 `ī[j]` **可能**是同一个句柄 ⇒
 *   `conv` 直接 YES。**但那是巧合**：两个**不同的**句柄可以表示同一个变量，
 *   而 `lz2_conv` 只比编号（`conv.c:146-150`）。
 *   ⇒ 判据写在这一层，短路只当**优化**。**语义不依赖句柄同一性**。
 *
 * ============================================================================
 * 第 2 层：`conv`（YES / NO / INC）+ **求根守卫**
 * ============================================================================
 *
 *   · `conv` YES  ⇒ 该位置满足
 *   · `conv` NO   ⇒ **不可达**（D5-b）——  只在**守卫通过**时成立
 *   · `conv` INC  ⇒ 原样传出（D6：INC 不是 NO）
 *
 * ## 求根守卫（为什么需要它，以及它拦住了什么）
 *
 *   例：`c1 : Pi(A)(j). Vec' A (S j)`，`scrut : Vec' A k`（`k` **自由 Var**）。
 *
 *       第 1 层：`Idx_c1 = S j` 不是 `Var` ⇒ **被约束** ⇒ 下到第 2 层
 *       第 2 层：`conv(S j, k)` ⇒ `APP` vs `VAR` ⇒ **NO** ⇒ 判"不可达"
 *
 *    那个 NO 在语义上是**错的**：`∃j. S j = k` 有解（`k` 若是正常形 `S _`，
 *     取 `j` = 前驱）。⇒ 判它需要**解方程**（求根），而 `B1-U0` **不做**。
 *   ⇒ 守卫：`ī[j]` 是**自由 Var** 且 `Idx_k[j]` **被约束** ⇒ **INC**（D5-c）。
 *
 *   ⇒ 代价如实登记：`Vec A 0` 上判 `cons : Pi(n). Vec A (S n)` **不可达**是
 *     D5-b（`ī` 是闭项 `0`，不是自由 Var），而 `Vec A k`（`k` 自由）上判 `c1`
 *     是 **INC**。两者的区别**只**在 `ī[j]` 是不是自由 Var。
 *
 * ## `NO` 与 `INC` 的区分为什么是 soundness 问题（H-B10-2）
 *
 *   `inf_case_branch` 对 NO **豁免分支体检查**。⇒ 若本函数把"判不了"报成 NO，
 *   一个**类型错的分支体**会被静默接受。⇒ 本函数的**每一个 NO 都必须能说清
 *   "确定无解"**，不能是"conv 说不等"。这就是守卫存在的理由。
 *
 * ## 失败方向汇总
 *
 *   全 YES          ⇒ YES（可达）
 *   任一 NO         ⇒ NO（不可达）—— 且**确定**（守卫已把"不确定"分流）
 *   任一 INC        ⇒ 原样传出（D6）
 *   表/项读不出来   ⇒ `LZ_E_BAD_REF`
 */
lz2_verdict lz2_inf_case_matches(inf_ctx *c, lz2_table idxk, uint32_t n,
                                 const lz2_term *actual) {
    uint32_t theta_d = lz2_theta_depth(c->th);
    uint32_t i;

    for (i = 0u; i < n; i += 1u) {
        uint32_t v = 0u;
        lz2_term pv = LZ2_TERM_NONE;
        lz2_term pw = LZ2_TERM_NONE;
        lz2_term aw = LZ2_TERM_NONE;
        const struct lz2_tnode *np;
        const struct lz2_tnode *na;
        lz2_verdict vv;

        if (lz2_table_get(c->a, idxk, i, &v) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, 0u);
        }
        if (v == (uint32_t)LZ2_TERM_NONE) return lz2_v_err(LZ_E_BAD_REF, 0u);
        pv = (lz2_term)v;

        /* ---- 第 1 层：模式变量 ⇒ 恒 YES ---------------------------- */
        vv = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel, pv, &pw, &c->fuel);
        if (!lz2_v_is_yes(vv)) return vv;
        np = lz2_get(c->a, pw);
        if (np == NULL) return lz2_v_err(LZ_E_BAD_REF, pw);
        if (np->tag == (uint8_t)LZ2_T_VAR) {
            /* `Idx_k[j]` 是构造子自己的绑定（S5 已经把它代入成"构造参数"）
             * ⇒ 全射到该位置 ⇒ **可达**，无需比较。（*为什么"它只可能是签名
             * 绑定"见本函数上方 `param_binding` 的说明：签名 Var 已被
             * `lz2_subst_var` 全部消掉。*） */
            continue;
        }

        /* ---- 第 2 层：求根守卫 + conv ------------------------------ */
        vv = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel, actual[i], &aw,
                             &c->fuel);
        if (!lz2_v_is_yes(vv)) return vv;
        na = lz2_get(c->a, aw);
        if (na == NULL) return lz2_v_err(LZ_E_BAD_REF, aw);

        /* 守卫：`ī[j]` 是**自由** Var（编号 **≥** Θ 深度 ⇒ 不在 Θ 里）而
         * 构造子**约束**了这个位置 ⇒ 这是求根 ⇒ **INC**（不做，B1-U0）。
         *  编号 < 深度的 Var 是"Θ 里的那一层"，它是**固定的未知数**，
         *   结构比较对它是有意义的（与 `conv.c:146-150` 的语义一致）。 */
        if (na->tag == (uint8_t)LZ2_T_VAR && (uint32_t)na->a >= theta_d) {
            if (np->tag != (uint8_t)LZ2_T_VAR) {
                /* D6 口径：**永不**降级成 NO。具名 Cut 尚无（Cut 闭集在
                 * 阶段 E 补），这里用 `CUT_UNKNOWN` 并把**卡住的那个索引项**
                 * 放进 `at`（有位置信息，比空 Cut 好）。 */
                return lz2_v_inc(LZ2_CUT_UNKNOWN, pv);
            }
        }

        /*  索引含模式变量 ⇒ **不能**把后面的 NO 当"确定不等"。审核：
         * `cons : F (S j)`、`actual = S O` 时 `S n` vs `S O` 的 NO 只是裸编号不同，
         * 而豁免会跳过**可达**分支的体检查；whnf 的 ι 还会用那个未检查的体。 */
        if (inf_idx_has_var(c->a, pv, 0u)) {
            return lz2_v_inc(LZ2_CUT_UNKNOWN, pv);
        }

        vv = lz2_inf_ty_eq(c, pv, actual[i]);
        /*  **D5 的错误分类修复**（）
         *
         * `lz2_inf_ty_eq` 的"不等"出口是 `lz2_v_err(LZ_E_STUCK, ...)`，
         * 而 `lz2_v_err` 的 `kind` 是 **INC**（见 `inf_err_or_stuck` 长注释）。
         *
         * ⇒ 修前这里第一行 `if (lz2_v_is_inc(vv)) return vv;` 会把
         *   "**确定不等**"当成"判不了"截获
         * ⇒ `return lz2_v_no()` 的那一行**永远不可达**
         * ⇒ **D5 完全失效**：所有"不等"的分支都不被判为不可达，
         *   而 `Case` 对 INC 的处理是"原样传出" ⇒ 整个 Case 变 INC。
         * 实测 探针 探针：
         *   `Idx=Sort0, actual=Sort1` 给 **INC**（应当 NO）。
         *
         * ⇒ 修法：把"`kind == INC` 但 `err == LZ_E_STUCK`"识别为**确定不等**。
         *    为什么安全：`STUCK` 在本文件里**只**表示"类型不匹配"
         *     （见 `inf_app`），**不**表示预算超支（那是 `LZ2_CUT_FUEL`）。
         *     真正的预算超支仍原样传出。
         *    方向：INC ⇒ NO 是**变窄**（更多"不可达"），
         *     而"不可达"会**豁免**分支体检查 ⇒ 必须确认
         *     `STUCK` 确实只表示"确定不等"，不能包含"判不了"。 */
        if (lz2_v_is_inc(vv)) {
            /*  **D5 的错误分类修复**（）
             *
             * `lz2_inf_ty_eq` 的"不等"出口是 `lz2_v_err(LZ_E_STUCK, ...)`，
             * 而 `lz2_v_err` 的 `kind` 是 **INC**（见 `inf_err_or_stuck`）。
             * ⇒ 修前这里第一行就把"**确定不等**"当"判不了"截获
             * ⇒ `return lz2_v_no()` 那行**永远不可达** ⇒ **D5 完全失效**
             * ⇒ 所有"不等"的分支都不判为不可达
             * ⇒ 而 `Case` 对 INC 是"原样传出" ⇒ 整个 Case 变 INC
             *
             * 实测 探针：
             *   `Idx=Sort0, actual=Sort1` 给 **INC**（应当 NO）。
             *
             * ⇒ 修法：**不走 `lz2_inf_ty_eq`**，直接调 `lz2_conv` ——
             *   它的三态就是"D5 需要的三态"（YES 相等 / NO 不等 / INC 判不了），
             *   而 `lz2_inf_ty_eq` 多出来的那一层 STUCK 映射正是错的地方。
             * ⇒ 仍然**复用** `lz2_conv`（不新写相等性，P-47.1）。 */
            lz2_conv_hooks hooks2;
            lz2_verdict cv;

            inf_hooks_set(&hooks2, c);

            cv = lz2_conv_ws(c->a, c->env, &c->dl, &hooks2, &c->lws, pv, actual[i]);
            if (lz2_v_is_yes(cv)) continue;   /* 相等 ⇒ 可达 */
            if (lz2_v_is_inc(cv)) return cv;  /* **真**判不了 ⇒ 原样传出 */
            return lz2_v_no();                /* 确定不等 ⇒ 不可达 */
        }
        if (!lz2_v_is_yes(vv)) return lz2_v_no();
    }
    return lz2_v_yes();
}

/* D3：逐分支处理。不可达分支**豁免体检查**，但**不**放行其余检查。
 *
 * 四件事，①②**不豁免**、③④ 只对可达分支做：
 *
 *   ① 表元必须是可读的项            —— 不可达分支**也做**（坏句柄 ⇒ BAD_REF）
 *   ② 可达性判定                    —— 不可达分支也要**判出来**
 *   ③ 可达 ⇒ `infer(分支)` + `conv(它与期望)`   ← **D3 豁免的只有这一条**
 *   ④ 不可达 ⇒ 不求类型、不比期望
 *
 * Case 级别的检查（分支数 / motive 形状 / scrut 形态 / 结果类型）
 * **一条都不豁免** —— 它们都不在本函数里。
 *
 *  **为什么"不可达 ⇒ 不查体"是安全的**：ι 只在 `scrut` 归约成
 *   `Construct` 时取 `branches[k]`，而那样的 `scrut` 的索引**一定**等于该
 *   构造子的 `indices_k` ⇒ `k` 必可达。⇒ 不可达的 `branches[k]` 永远不被
 *   归约，它的体不会出现在任何计算结果里。 */
static lz2_verdict inf_case_branch(inf_ctx *c, lz2_table branches, uint32_t k,
                                   lz2_term ctor, uint32_t n_binds,
                                   lz2_term target, lz2_table idxk,
                                   uint32_t n_indices,
                                   const lz2_term *actual,
                                   int force_reach) {
    lz2_term br = LZ2_TERM_NONE;
    lz2_term br_ty = LZ2_TERM_NONE;
    lz2_term want = LZ2_TERM_NONE;
    lz2_verdict v;
    lz2_err e;

    /* ① 表元可读（**不豁免**） */
    if (inf_tbl_term(c->a, branches, k, &br) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, 0u);
    }

    /* ② 可达性（**不豁免**：不可达也要判出来）。
     * 若被消去项本身就是**第 k 个构造子**的实例，这个分支必然可达：即使
     * 索引项含构造子绑定变量、`conv` 对符号索引判不了，也直接检查分支体。
     * 此时其它构造子的分支在该具体实例上永远不被 ι 选中（`force_reach < 0`）。 */
    if (force_reach < 0) return lz2_v_yes();
    if (force_reach == 0) {
        v = lz2_inf_case_matches(c, idxk, n_indices, actual);
        if (!lz2_v_is_yes(v)) {
            /* NO ⇒ 不可达（D5）：Case 类型照常算，本分支不需要类型。
             * INC ⇒ 判不了 ⇒ **原样传出**（D6：INC 不是 NO）。 */
            if (lz2_v_is_inc(v)) return v;
            return lz2_v_yes();
        }
    }

    /* ③ 可达 ⇒ 必须真的是那个类型 */
    v = inf(c, br, &br_ty);
    if (!lz2_v_is_yes(v)) return v;

    e = inf_case_branch_type(c, ctor, n_binds, target, &want);
    if (e != LZ_OK) return lz2_v_err(e, br);

    return lz2_inf_ty_eq(c, br_ty, want);
}

/* ---------------------------------------------------------------------
 * `infer(Case)` 的**尾部**（⑦）：结果 = `App(motive, scrut)`
 * 恢复这一段时踩过一次：本函数的前半（①..⑥）与尾部（⑦）是**同一个函数体**
 * 的两截，截断修复必须两头都对齐，否则会出现"`}` 提前闭合 ⇒ 后面的语句
 * 变成文件级"的编译错（`-Werror` 抓到，不会静默）。
 *
 * 为什么结果**就是**这个应用串：`motive` 是一个 `Π` 链
 * `Π(y₁…y_m). Π(w : I p̄ ȳ). P`，dependent `Case` 的消去结果是
 * `P[ȳ := ī_scrut][w := scrut]` —— 那正是 `App(App(…motive…, ī), scrut)`
 * 经 β 之后的值。⇒ 建应用串、交给 `conv` 自己做 β。
 *    按 `lz2_infer` 的契约"`*out` 可能不是 whnf 形态"是**允许**的
 *     （`infer.h` 的 `lz2_infer` 注释逐字），⇒ 只建一层 `App`，不预归约。
 *    **不 lower**：Q3 —— `Case` 不占绑定层，`App(motive, scrut)` 与
 *     `Case` 同视角。 */
static lz2_verdict inf_case_tail(inf_ctx *c, lz2_term t, lz2_term motive,
                                 const lz2_term *idxs, uint32_t n_idxs,
                                 lz2_term scrut, lz2_term *out) {
    /*  **CASE-IDX（修）**：修前这里只有一句
     *
     *     `lz2_app(c->a, motive, scrut, out);`
     *
     *   而本函数**自己上方**的设计注释（见 L2598-2601）写的是
     *
     *     `P[ȳ := ī_scrut][w := scrut]` = `App(App(…motive…, ī), scrut)`
     *
     *   ⇒ **代码与它自己的设计注释矛盾**：少应用了 `n_indices` 个索引实参。
     *
     *   实测 后果按 `n_indices` 分档：
     *     · `n_indices == 0`（非 indexed 的归纳）⇒ 循环 0 次 ⇒ 与修前**逐位相同**
     *       —— 这就是为什么既有测试一直是绿的
     *     · `n_indices > 0` ⇒ 结果**欠应用**：声明类型是 `Π(剩余层)`，
     *       而 ι 归约得到的是"分支本身" ⇒ 归一后与声明类型 `conv_core = NO`
     *
     *   ⇒ 修法：按设计注释建 `App(App(…motive…, ī), scrut)`。
     *     `ī` = 被消去项的类型 `s_ty` 的应用串里**跳过 params 之后**的那一段
     *     （`scap[n_params .. n_a-1]`，调用方保证 `n_a == n_params + n_indices`）。
     *
     * ====================================================================
     *  **这个修复曾长期"休眠"—— 现在已通（/51）**
     * ====================================================================
     *
     * 【历史】从 到 ，`n_idxs > 0` 这条路径**走不到**：
     *   ① `infer.c` 的 step ① 要求 `s_ty` 的头部是 `Ind` 节点，而 `sig.h`
     *      允许它是 `Const(id)` ⇒ 解析器落地（）之前恒 `INC/LOOKUP`
     *   ② step ② 与 ⑤ 对 motive 形状的假设互相矛盾（修）
     *   ③ 夹具必须恰好满足「`want = Π^{n_binds}. T_k`」（逐行读出）
     *
     * 【现状】实测 两条判据证明它**已通**：
     *
     *     tests/kernel2/test_infer_case_indexed.c   12/12
     *         n_indices = 1 ⇒ out 的应用参数个数 == 2
     *         (= `App(App(motive, ī), scrut)`，即本函数建的那个串)
     *
     *     tests/kernel2/test_infer_case_bare.c       9/9
     *         零参数归纳（AUTO 分支）⇒ 1 个应用参数
     *
     * ⇒ 所以**不要**再按"这段是死代码"来推理它。它今天在两条路径上都被执行。
     *
     *  仍然成立的边界：`n_indices > 0` 要求 `scap` 里有 `n_params + n_indices`
     *   个实参（调用方已保证），且 `ī` 的顺序与 `subst.h` 的 args 约定一致 ——
     *   后者**未被验证**（`n_indices == 1` 时两种顺序同形）。见下方补记。
     *
     *
     * 实测 探针：造一个 1 param + 1 index 的 `Vec`，
     * 用**按设计注释写出的**三层 motive 去 `infer(Case)`：
     *
     *     infer(Case) = INC   err=BAD_REF   cut=CUT_LOOKUP
     *
     * ⇒ **indexed Case 在到达本函数之前就被拒了** ⇒ 本函数的 `n_idxs > 0` 分支
     *   **永远走不到** ⇒ 上面那个修复**没有判据能钉住它**（这正是它六轮没有测试的原因：
     *   不是"懒得写夹具"，是**夹具不可能存在**）。
     *
     * 卡在上游的**至少两处**（探针给的是 `BAD_REF`，说明失败点可能比 step ② 更早，
     * 所以我不声称"step ② 是唯一原因"）：
     *
     *   ① `inf_case` 的 step ②：拿 `motive` 类型的**第一层** `Pi` domain 与 `s_ty` 比
     *      （`inf_ty_eq(c, d0, s_ty)`）。而按设计注释，motive 是
     *      `Π(y₁…y_m). Π(w : I p̄ ȳ). P`（`m = n_indices`）⇒ `n_indices > 0` 时
     *      第一层 domain 是**索引的类型**（如 `Nat`），不是 `s_ty`
     *      ⇒ `conv(Nat, Vec A n) = NO` ⇒ 拒绝。
     *      **正解**：先剥 `n_indices` 层，再拿第 `(m+1)` 层的 domain
     *      **在 `ȳ := ī` 之下**与 `s_ty` 比（需要 `lz2_subst_var`）。
     *
     *   ② 夹具里 motive 的 `w` 那一层的 domain 用的是**绑定变量** `ȳ`，
     *      而 `s_ty` 用的是**实际索引** `ī` ⇒ 即使剥对了层，也还要做替换。
     *
     * ⇒ **S-2 的完整工单** = ① + ②（`inf_case` 的 motive 形状检查）
     *   **然后**本函数的这个修复才第一次可测。
     *   在那之前：`n_idxs == 0` 的路径逐位不变（已由 44 条测试 + 65 条总流程判据保住），
     *   `n_idxs > 0` 的路径**不可达**。 */
    lz2_term cur = motive;
    uint32_t i;

    for (i = 0u; i < n_idxs; i += 1u) {
        lz2_term nx = LZ2_TERM_NONE;
        lz2_err e = lz2_app(c->a, cur, idxs[i], &nx);
        if (e != LZ_OK) return lz2_v_err(e, t);
        cur = nx;
    }
    {
        lz2_err e = lz2_app(c->a, cur, scrut, out);
        if (e != LZ_OK) return lz2_v_err(e, t);
    }
    return lz2_v_yes();
}

/* ---------------------------------------------------------------------
 * `infer(Case)` 主体（Q4 的七步：S1 → S2 → S3 → S4 → S5 → S6 → S7）
 * ---------------------------------------------------------------------
 * 逐步的说明在上面那一大段（`Q4：分支类型的七步算法`）。下面是它的实现，
 * 与那七步**一一对应**（每一步的编号写在注释里）。 */
static lz2_verdict inf_case(inf_ctx *c, lz2_term t, lz2_term *out) {
    lz2_term motive = LZ2_TERM_NONE;
    lz2_term scrut = LZ2_TERM_NONE;
    lz2_table branches;
    uint32_t n_br = 0u;
    lz2_term s_ty = LZ2_TERM_NONE;
    lz2_term s_w = LZ2_TERM_NONE;
    lz2_term ind = LZ2_TERM_NONE;
    lz2_term scap[LZ2_SIG_STACK_ARGS];
    uint32_t n_a = 0u;
    uint32_t i;
    lz2_table params;
    lz2_table indices_t;
    lz2_table ctors;
    uint32_t n_params = 0u;
    uint32_t n_indices = 0u;
    uint32_t n_ctors = 0u;
    int scrut_is_ctor = 0;
    uint32_t scrut_idx = 0u;
    lz2_verdict v;
    lz2_err e;

    /* ---- ① 取三个字段（X-19：只走 try 版） ---------------------------- */
    /*  **CASE-STAGES（方向 ④「`inf_case` 是分阶段 fold」）**
     *
     * ## 修前的编号是乱的
     *
     *   实测 本函数里有**两套**编号并存，且**两套都对不上执行顺序**：
     *
     *     代码里出现的标记        实际执行顺序
     *     S1                      第 2 步
     *     S4（注明"先做"）         第 3 步   ← **编号 4，执行第 3**
     *     S2 / S3（同一段）        第 4 步   ← **两个编号挤一段**
     *     S3（剥层）               第 5 步   ← **S3 出现两次**
     *     K（表长）                第 6 步   ← **K 不在 S 序列里**
     *     ⑥（逐构造子）            第 7 步   ← **阿拉伯圈混进 S 序列**
     *     ⑦（结果）                第 8 步
     *     （①–⑤ **完全不存在**）
     *
     *   ⇒ 读者无法从编号判断"下一步是哪个"，也无法知道"共几步"。
     *
     * **执行顺序编号 ①–⑧**，`S#` 降级为**规格锚点**
     *
     *   `S1..S7` 是 `CIC-B8` 设计文档里的**规格编号**，不能改（否则与规格断链）。
     *   但它们**不表示执行顺序**（S4 必须先算，因为它给出 `m`/`n`）。
     *   ⇒ 因此：**编号 = 执行顺序（①–⑧）**，**括号里保留 `S#` 作规格锚点**。
     *
     * ## 这 8 步就是一个 fold
     *
     *   ①–⑤ 是**前置校验**（每一步都可能提前 return verdict）
     *   ⑥ 是**长度校验**
     *   ⑦ 是**对 i ∈ [0, n_ctors) 的 fold**：
     *        inf_ctor_sig → inf_case_instantiate → inf_case_target → inf_case_branch
     *   ⑧ 是**结果构造**
     *   ⇒ 形态与 `foldl` 一致：`⑦ = fold (λ acc i → step i) () [0..n_ctors)`，
     *     而所有 step 的失败都用**短路**（`return v`）退出 —— 即 `foldM`。
     */
    if (lz2_try_case_motive(c->a, t, &motive) != LZ_OK ||
        lz2_try_case_scrut(c->a, t, &scrut) != LZ_OK ||
        lz2_try_case_branches(c->a, t, &branches) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, t);
    }
    if (lz2_table_len_ex(c->a, branches, &n_br) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, t);
    }

    /* ---- ② (S1)：scrut 的类型必须归约成 `I p̄ ī` ---------------------- */
    v = inf(c, scrut, &s_ty);
    if (!lz2_v_is_yes(v)) return v;
    v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel, s_ty, &s_w, &c->fuel);
    if (!lz2_v_is_yes(v)) return v;
    if (!lz2_is_app(c->a, s_w)) {
        /* AUTO 档（零索引）的实例类型**就是** `Ind` 本身：那时 `Ind` 自己
         * 就是"应用串"的退化形态（`p̄`/`ī` 都空）。 */
        lz2_term bare = s_w;

        /*  **RESOLVER-BARE（对抗性D3）**
         *
         * 实测 修前这里**直接**在 `!is_ind` 时 `STUCK`，解析器**从不被询问**
         * —— 而 `sig.h:52-54` 说「`I` 不要求是本 `Ind` 节点，返回类型同理由
         * 对象层解析」。**零参数归纳**（`Bool := true | false` 形态）的
         * 被消去项类型正是**裸 `Const(id)`**（不是应用串）⇒ 修前那条能力对
         * 它**完全不存在**（探针实测：`resolver 被调用 0 次`，结果与无解析器相同）。
         *
         * ⇒ 在 AUTO 分支里也问一次解析器，语义与 App 分支**逐条相同**：
         *   err ⇒ 归一成 NO（回退）；INC ⇒ 原样上传；YES && is_ind ⇒ 采用。
         *
         *  **实测已确认这条路真的被走到**（*    在 `work/` 的变体里加标记打印，**不进产品代码**）：
         *
         *     [AUTO] enter: bare=1 is_ind=0 res=0x...
         *     [AUTO] resolver -> kind=1 err=-1 brid=2 is_ind=1
         *
         * ⇒ `bare` 不是 `Ind`（`is_ind=0`）⇒ 解析器被问 ⇒ 返回 `YES`
         *   ⇒ `brid=2` 就是那个 `Bool` 形态的 `Ind`（`is_ind=1`）⇒ 采用。
         *
         *  **但零参数 `Case` 仍然不通**（`infer_r = INC/STUCK`），
         *   而 `inf_case` 自己的 **6 处** `STUCK` 站点**一处都没触发**
         *   ⇒ 剩余失败在**下游**（`inf_ctor_sig` / `inf_case_target` /
         *   `inf_case_branch` / `inf_case_tail` 或它们调用的 `conv`）。
         *   ⇒ 下一轮：给那几处打标记，而不是再猜夹具。
         *   → 本行之前我两次猜夹具都失败（/ 46），都**已移除**，
         *     树保持绿；那两次的教训写在 `test_infer_case_indexed.c` 的文件头。 */
        if (!lz2_is_ind(c->a, bare)) {
            lz2_term resolved = LZ2_TERM_NONE;
            lz2_verdict rv = inf_resolve_ind(c, bare, &resolved);
            if (!lz2_v_is_yes(rv)) {
                if (lz2_v_is_inc(rv) && !lz2_v_has_err(rv)) {
                    return inf_err_or_stuck(LZ_E_STUCK, scrut);
                }
                return rv;
            }
            bare = resolved;
        }
        ind = bare;
        n_a = 0u;
    } else {
        lz2_term fn = LZ2_TERM_NONE;
        uint32_t n_pos = lz2_get_app_num_args(c->a, s_w);
        int ovf = 0;
        if (n_pos == 0u) return inf_err_or_stuck(LZ_E_STUCK, scrut);
        if (n_pos > (uint32_t)LZ2_SIG_STACK_ARGS) {
            return lz2_v_inc(LZ2_CUT_RESOURCE, s_w);
        }
        if (lz2_get_app_args(c->a, s_w, &fn, scap, n_pos, &ovf) != n_pos ||
            ovf != 0) {
            return lz2_v_err(LZ_E_BAD_REF, s_w);
        }
        if (!lz2_is_ind(c->a, fn)) {
            /* P5: the head may be a Const carrying universe arguments.  Resolve
             * + instantiate the Ind template; an unknown lookup stays INC (not
             * NO), preserving the resolver contract for errors/NO. */
            lz2_term resolved = LZ2_TERM_NONE;
            lz2_verdict rv = inf_resolve_ind(c, fn, &resolved);
            if (!lz2_v_is_yes(rv)) {
                if (lz2_v_is_inc(rv) && !lz2_v_has_err(rv)) {
                    return lz2_v_inc(LZ2_CUT_LOOKUP, fn);
                }
                return rv;
            }
            fn = resolved;
        }
        ind = fn;
        n_a = n_pos;
    }
    {
        lz2_err se = lz2_term_level_scope_check(c->a, c->level_scope, ind);
        if (se != LZ_OK) return lz2_v_err(se, scrut);
    }

    /* ---- ③ (S4)：取 `m`（索引数）与 `n`（构造子数）—— **必须先做**，因为 ④ 要用 ---- */
    v = inf_ind_tables(c, ind, &params, &indices_t, &ctors,
                       &n_params, &n_indices, &n_ctors);
    if (!lz2_v_is_yes(v)) return v;
    if (n_a != n_params + n_indices) return lz2_v_err(LZ_E_BAD_REF, s_w);

    /* 被消去项若是构造子实例，则它对应的那个分支必然可达；否则符号索引
     * 的可达性由 D5 判（对计算索引可能给 INC）。这保证 `Case` 能消去一个
     * 索引归纳的具体构造子（iota 用的正是该分支）。 */
    {
        lz2_term hd = lz2_get_app_fn(c->a, scrut);
        if (lz2_is_construct(c->a, hd)) {
            lz2_term cind = LZ2_TERM_NONE;
            uint32_t cidx = 0u;
            if (lz2_try_construct_ind(c->a, hd, &cind) == LZ_OK &&
                lz2_try_construct_idx(c->a, hd, &cidx) == LZ_OK &&
                cind == ind) {
                scrut_is_ctor = 1;
                scrut_idx = cidx;
            }
        }
    }

    /* ---- ④ (S2)：motive 的类型必须是一条至少 `m+1` 层的 `Π` 链 -------- */
    {
        lz2_term m_ty = LZ2_TERM_NONE;
        lz2_term m_w = LZ2_TERM_NONE;
        lz2_term d0 = LZ2_TERM_NONE;
        lz2_term body = LZ2_TERM_NONE;

        v = inf(c, motive, &m_ty);
        if (!lz2_v_is_yes(v)) return v;
        v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel, m_ty, &m_w, &c->fuel);
        if (!lz2_v_is_yes(v)) return v;
        if (!lz2_is_pi(c->a, m_w)) return inf_err_or_stuck(LZ_E_STUCK, motive);

        /*  **S2-②（修）**：这里原本是
         *
         *     `lz2_try_binding_dom(c->a, m_w, &d0);`
         *     `v = lz2_inf_ty_eq(c, d0, s_ty);`
         *
         * 即"motive 类型的**第一层** domain 必须等于 `s_ty`"。
         *
         * 实测 那个检查与 ⑤ **互相矛盾**，而且让 indexed Case 永远过不去：
         *
         *   · 设计（见 `inf_case_tail` 上方）说 motive 是
         *     `Π(y₁…y_m). Π(w : I p̄ ȳ). P`（`m = n_indices`）
         *   · ⑤ 按那个形状剥 `n_indices + 1` 层
         *   · 而这里只看**第一层** —— `n_indices > 0` 时第一层是**索引的 binder**
         *     （domain = `Nat` 之类），与 `s_ty = I p̄ ī` 必然不等
         *     ⇒ `conv(Nat, Vec A n) = NO` ⇒ **拒绝**。
         *
         * ⇒ 正确的检查：**先剥掉 `m` 层索引 binder**，那时 `cur` 是
         *   `Π(w : I p̄ ȳ). …`，它的 domain 才是 `I p̄ ȳ`；
         *   再在 **`ȳ := ī`** 之下与 `s_ty` 比。
         *
         *  不能用 ⑤ 的 `d0`：`inf_pi_at(cur, k, &dom, &bod)` 剥 `k` 层后
         *   **再**要求 `cur` 是 Pi，返回的是**第 `k+1` 层**的 domain
         *   （= 结果类型的第一个 domain），不是 `I p̄ ȳ`。
         *   实测 我第一版就是这么写的 ⇒ `test_infer_case` 的 S-9/S-10 立刻红
         *   （那两条是 `n_indices == 0` 的夹具，本该零影响）——
         *   **判据当场抓住了用错对象**。
         *
         *  `n_indices == 0` 时：循环 0 次，`cur == m_w`，domain 就是第一层
         *   ⇒ 与修前**逐位等价**（44 条测试 + S-9/S-10 保住）。
         *
         * ============================================================
         *  **这个改动没有让 indexed Case 通**（必须写明）
         * ============================================================
         *
         * 改完之后 探针 仍然是：
         *
         *     infer(Case) = INC   err=BAD_REF   cut=CUT_LOOKUP
         *
         * ⇒ **失败点不在 ④**。本改动消除的是一处**真实的不一致**
         *   （④ 看第一层，⑤ 按 `n_indices + 1` 剥 —— 两者对 motive 形状的
         *   假设互相矛盾），对齐之后 ④ 与设计注释一致；但 indexed Case
         *   仍在到达 `inf_case_tail` 之前被拒。
         *
         * **下一个怀疑点**（未验证，按 `BAD_REF` 的出现位置排序）：
         *   ① `n_binds < n_params + n_indices` / `n_pos != n_params + n_indices`
         *      （⑦ 里对构造子签名的形状检查）
         *   ② `inf_ctor_sig` / `inf_case_instantiate` 里的 `BAD_REF`
         *   ③ `inf_ind_tables`
         * ⇒ 要定位它，需要一次**带插桩的**运行（在每个 `return BAD_REF` 处打标记）。
         *
         * ============================================================
         * **插桩结果（全模块 58 处 `BAD_REF` + 4 处 `INC/LOOKUP`）**
         * ============================================================
         *
         * 依次排除了三个**假**阻塞（都是探针夹具缺东西，不是内核缺陷）：
         *   · `whnf.c:660` —— `Const(900)` 的 `get_body` 返回 `MISSING`
         *     ⇒ 探针要给它 `LZ2_LOOKUP_NO_BODY`（"存在但不透明"）
         *   · `whnf.c:660` 之后仍需 `get_type` ⇒ 探针要给它 `Vec : Π(A). Π(n). Sort`
         *   · **`infer.c:2784`（**关键**）**：
         *
         *         `if (!lz2_is_ind(c->a, fn)) return lz2_v_inc(LZ2_CUT_LOOKUP, fn);`
         *
         *     ⇒ `Case` 要求**被消去项类型的头部是本 `Ind` 节点**，
         *       而 `App(App(Const900,…),…)` 的 `fn` 是 `Const` ⇒ INC。
         *
         * ##  这一条把整件事归结到同一个根
         *
         *   `s_ty = I p̄ ī` 里的 `I` **必须**是 `Ind` 句柄本身。
         *   而 `I` 的**构造子返回类型**也必须写成 `I p̄ ȳ`（否则 `inf_case_target`
         *   与 `s_ty` 对不上）⇒ **构造子表必须能引用 `I`** ⇒
         *   `term.c` 的 `table_pre_ok`（`v >= self ⇒ BAD_REF`）**禁止**这件事。
         *
         *   ⇒ **`Case` 与"递归/自引用归纳"是同一个表示层缺口的两面。**
         *     `Nat` 表达不出来、indexed `Case` 走不通、正性检查空转 ——
         *     三件事的根都是"项图不能自引用"。
         *
         *   ⇒ **优先级结论**：表示层（允许自引用 / 用层号 / 经对象层 `StableId`）
         *     是这三件事的共同前置。在它落地之前，继续在本文件里找
         *     "下一个 `BAD_REF`" 只是在给一个**不可达**的路径做抛光。
         *
         *  `test_infer_case.c` 的 `§TODO-B9-1`（L648-651）**早就记过**这件事：
         *   「`n_indices >= 1` 时 S2 与 S3 的要求互相冲突，那是规则层面的问题」。
         *   本轮只解决了"互相冲突"这一半（S2 对齐到 S3 的形状假设），
         *   "`n_indices >= 1` 能不能通"这一半**仍未解决**。 */
        {
            lz2_term cur = m_w;
            uint32_t k_idx;
            lz2_term dchk = LZ2_TERM_NONE;

            for (k_idx = 0u; k_idx < n_indices; k_idx += 1u) {
                lz2_term nx = LZ2_TERM_NONE;
                if (!lz2_is_pi(c->a, cur)) return inf_err_or_stuck(LZ_E_STUCK, motive);
                if (lz2_try_binding_bod(c->a, cur, &nx) != LZ_OK) {
                    return lz2_v_err(LZ_E_BAD_REF, motive);
                }
                cur = nx;
            }
            if (!lz2_is_pi(c->a, cur)) return inf_err_or_stuck(LZ_E_STUCK, motive);
            if (lz2_try_binding_dom(c->a, cur, &dchk) != LZ_OK) {
                return lz2_v_err(LZ_E_BAD_REF, motive);
            }

            /* `dchk` = `I p̄ ȳ`，处在 `m` 个索引 binder **之内**；
             * `s_ty = I p̄ ī` 处在**外面** ⇒ 代 `ȳ := ī` 才能比。
             *
                         *  **`lz2_subst_var` 的约定是 `Var(k) ↦ args[k]`**
             *   （`subst.c` 的 `args[vidx - s1]`）。`dchk` 的 `Var 0` 是**最内层**
             *   索引 binder，而 `scap + n_params` 是**源码顺序**的索引
             *   ⇒ 必须先倒序。
             *
             * `` 修前直接传源码顺序：
             *   `n_indices == 1` 时两种顺序同形（所以探针测不出），
             *   `n_indices >= 2` 时**位置被交换** ⇒ 类型比较失败 ⇒ **假拒**
             *   （实测 `INC/LEVEL`，应为 YES）。旧注释依了 `subst.h` 里
             *   自相矛盾文档的**错那一半**；本仓另两处（`sig.c` 的
             *   `rev_args`、`argcheck.c` 的 `ac_subst_prefix`）都是**先倒序**。 */
            if (n_indices > 0u) {
                lz2_term inst = LZ2_TERM_NONE;
                lz2_err se;

                if (n_indices > (uint32_t)LZ2_SIG_STACK_ARGS) {
                    return lz2_v_inc(LZ2_CUT_RESOURCE, motive);
                }
                se = inf_subst_prefix(c, dchk, n_indices, n_indices,
                                      scap + n_params, &inst);
                if (se != LZ_OK) return lz2_v_err(se, motive);
                dchk = inst;
            }
            v = lz2_inf_ty_eq(c, dchk, s_ty);
            if (!lz2_v_is_yes(v)) return v;
        }

        /* ---- ⑤ (S3)：剥 `n_indices + 1` 层（索引的 binder + 族值的 binder） */
        if (n_indices + 1u > c->a->nterms) {
            return lz2_v_inc(LZ2_CUT_RESOURCE, motive);
        }
        /* 按设计的剥离层数（见 R607 的逐行语义）。D-1 已用镜像证明。 */
        /* 按设计的剥离层数*/
        e = inf_pi_at(c, m_w, n_indices, &d0, &body);
        /* `P` 从 motive 的**项**取（抨掉 n_indices+1 层 λ，取余域）。 */
        {
            lz2_term p_term = LZ2_TERM_NONE;

            /*  `inf_lam_at` 失败就是**形状错**，必须拒绝。
             *
             * 若无 `else` ⇒ motive 不是 λ 链（例如 `Var` / `Const`）时 `body` **静默保留** `inf_pi_at` 给的
             * `sort(P)` ⇒ 分支被按**宇宙**而非按 `P` 检查 ⇒ **非法 motive 被当合法**。
             * 审核实测：θ=[f:Π(w:Z).Sort1, w:Z]、`motive=Var1`、`branch=λ(A).Sort0` → **YES**；
             * 手算应得 `T_k = App(f,Construct) : Sort1`，分支须有类型 `Π(A).App(f,·)` ⇒ `conv` = NO ⇒ **应拒绝**。 */
            if (inf_lam_at(c->a, motive, n_indices + 1u, &p_term) != LZ_OK) {
                return inf_err_or_stuck(LZ_E_STUCK, motive);
            }
            body = p_term;
        }
        if (e == LZ_E_BAD_REF) {
            /* 层数不够 ⇒ motive 不是 `λ(y₁…y_m). λ(w). P` 的形状。
             * 这是**确定**的形状错（`Case` 的消除子必须那样写）。 */
            return inf_err_or_stuck(LZ_E_STUCK, motive);
        }
        if (e != LZ_OK) return lz2_v_err(e, motive);

        /* ---- ⑥ (K)：分支表长度必须等于构造子数 ----------------------
         *  **不可达分支也要存在**（B1 的设计）⇒ 这条**不**因可达性豁免。 */
        if (n_br != n_ctors) return lz2_v_err(LZ_E_BAD_REF, t);

        /* ---- ⑦ 逐构造子：**foldM** over [0, n_ctors) ---------------- */
        for (i = 0u; i < n_ctors; i += 1u) {
            lz2_table idxk;
            lz2_term ctor = LZ2_TERM_NONE;
            lz2_term cb = LZ2_TERM_NONE;
            uint32_t n_binds = 0u;
            uint32_t n_pos = 0u;
            lz2_term target = LZ2_TERM_NONE;

            v = inf_ctor_sig(c, ind, i, n_ctors, ctors, &ctor, &cb,
                             &n_binds, &n_pos);
            if (!lz2_v_is_yes(v)) return v;

            /* S5：构造子 k 的**返回索引函数**（实参 = 签名自己的绑定）。
             *  顺序：`n_binds` 来自上面的签名读取 ⇒ S5 **必须**在它之后
             *   （CIC-B10：旧版 S5 不需要绑定数，新版需要 —— 绑定的编号就是
             *    实参向量的编号）。*/
            e = inf_case_instantiate(c, ind, i, n_binds, &idxk);
            if (e != LZ_OK) return lz2_v_err(e, t);
            /* 签名形状与 `Ind` 声明必须自洽（标准 CIC：绑定器只需覆盖
             * params；结果位置数仍需恰好 n_params + n_indices）。 */
            if (n_binds < n_params) {
                return lz2_v_err(LZ_E_BAD_REF, ctor);
            }
            if (n_pos != n_params + n_indices) {
                return lz2_v_err(LZ_E_BAD_REF, ctor);
            }
            v = inf_ctor_param_pos_ok(c, cb, n_binds, n_params);
            if (!lz2_v_is_yes(v)) return v;

            /* S6：`T_k = P[y := indices_k][w := Construct(I,k,b̄)]` */
            e = inf_case_target(c, ind, i, body, idxk, n_indices,
                                n_binds, &target);
            if (e != LZ_OK) return lz2_v_err(e, ctor);

            /* S7 + ⑦ 与分支比（含 D3/D5 的可达性处理） */
            v = inf_case_branch(c, branches, i, ctor, n_binds, target, idxk,
                                n_indices, scap + n_params,
                                (scrut_is_ctor != 0)
                                    ? ((scrut_idx == i) ? 1 : -1)
                                    : 0);
            if (!lz2_v_is_yes(v)) return v;
        }
    }

    /* ---- ⑧ 结果 = `App(App(…motive…, ī), scrut)`（**不 lower**，Q3）----
     * **CASE-IDX**：修前漏了 `ī`（`n_indices` 个索引实参）——见 `inf_case_tail`。 */
    return inf_case_tail(c, t, motive, scap + n_params, n_indices, scrut, out);
}

/* =====================================================================
 *  CIC-C4 / H-C1：`infer(Fix)`
 * =====================================================================
 *
 * 规范形态（`term.h:396-433` 的 5 个字段）：
 *
 *     Fix(A, R, wf, P, F)
 *       A  : Type                         结果类型
 *       R  : A → A → Type                 递减关系（住 Type）
 *       wf : WellFounded R                **G1 的载体**
 *       P  : A → Type                     目标家族
 *       F  : ∀x, (∀y, R y x → P y) → P x  递归算子
 *
 * 本函数检查 ①②④⑤ 四个字段，并组装
 *
 *     结果类型 = Π(x : A). P x
 *
 * ## 为什么 `wf` 的检查**不在**本函数里
 *
 *   `WellFounded` 是**对象层**的名字（`term.h` 里没有这个构造子）。内核只能
 *   经过 `env->get_type` 查"`wf` 的类型"，再拿它与 `App(Const(WellFounded), R)`
 *   做 `conv`。而那个 `conv` 的右边需要 environment 里**存在** `WellFounded`
 *   这个常量 —— 也就是它的类型必须能推出来。
 *
 *   实测 ：本仓**没有**任何 `WellFounded` / `Acc`
 *   的对象层夹具，`h` 传入的 env 里也**没有**它 ⇒ 这一条**今天做不到**。
 *   `P-65`：做不到就说做不到 ⇒ 见 `inf_fix_wf` 的注释与 `LZ2_CUT_LOOKUP`。
 *
 * ## 为什么 `A` / `R` / `P` 的检查写成 `infer` + `lz2_inf_ty_eq` 两步
 *
 *   `R : A → A → Type` 里的 `Type` 是 `Sort 1`（`LZ2_LVL_TYPE0`）。
 *   本文件不新写相等性判断（`P-47.1`）⇒ 期望形状**造出来**，再 `lz2_inf_ty_eq`。
 *
 * ##  `F` 的期望形状 —— **能推**（本节的旧版报"推不出"，那是我的错）
 *
 *   de Bruijn 下（`term.h:540` 的注释 + `Pi` 的"域在进入前、体在进入后"）：
 *
 *       Π(x : A).  Π(_ : Π(y : A). Π(_ : R y x). P y).  P x
 *
 *   视角表：
 *       进入 x 前：0 层
 *       x 之后 ：  1 层   Var0 = x
 *       y 之后 ：  2 层   Var0 = y, Var1 = x
 *       _ 之后 ：  3 层   Var0 = _, Var1 = y, Var2 = x
 *
 *   `P : A → Type` ⇒ `P z` 要求 **`z : A`**（A 的元素），**不是** `R y x` 的证明。
 *   ⇒ 每个 `Var` 必须挑"类型是 `A`"的那一层：
 *
 *       R y x（2 层，**dom**）         = App(App(R, Var0), Var1)   y=0, x=1
 *       P y  （**3 层**，该 Π 的 cod）= App(P, **Var1**)           y=1
 *       P x  （2 层，外层 Π 的 cod）   = App(P, **Var1**)           x=1
 *
 *   实测 （探针，干净 arena，先立基准格）：
 *
 *       基准  Pi(_ : R y x). Var 1        ⇒ YES
 *       基准  Pi(_ : R y x). Sort 1       ⇒ YES
 *       被测  Pi(_ : R y x). P (Var 1)    ⇒ YES
 *       被测  Pi(_ : R y x). P (Var 0)    ⇒ STUCK   ← `P <证明>`，类型错
 *       整条  Pi(x:A). Pi(_ : ihp). P x   ⇒ **YES**
 *
 *   ##  **教训**（同一个错我在这条工包里犯了两次）
 *
 *     · 第一版我把 `P y` 写成 `App(P, Var 0)` —— `Var 0` 在那层是**证明**，
 *       不是 `A` 的元素 ⇒ 形状**本来就不合类型**。
 *     · 我又把"推不出"报成"内核缺口"（P-65 的反面：**不该把"我写错"
 *       报成"内核做不到"**）。
 *     · 另有一处夹具 bug：几支探针把 `term_cap` 设得比 `g_buf` 能装的大
 *       ⇒ 节点写到缓冲区外 ⇒ 出现 `AP(0,0) -> err=17` 这种假象。
 *
 *   ⇒ **纪律**：报"内核断点"之前**先立一个同形、编号已知正确的基准格**；
 *     基准格 YES 而被测格红 ⇒ **先怀疑自己的编号/类型，不先怀疑内核**。
 *     探针 §0 有同一条。
 *
 *  **`out` 在今天的实现里从不被写**：整条规则的最后一个字段是 `wf`，
 *   而它只可能给 INC（没有结果类型可交）。签名保留 `out` 是为了让 ①②④⑤+结果
 *   类型这五件事在**同一个签名**里 —— 一旦 environment 提供 `WellFounded`，
 *   补上的就是"写 `out`"这一句，而不是改签名。
 *
 * ## 结果类型（今天造出来但**不返回**）
 *
 *     `Π(x : A). App(lift(P, 1), Var 0)`
 *
 *   `lift(P,1)` 在这里是**恒等**（`P` 是常量）；写成 lift 是因为 P 可能是
 *   带自由 Var 的项（Θ 非空时）—— 与 `Pi` 的"进 binder 就 +1"同一约定。
 *   实测 probe_hc1 的 [7]：`infer(Π(x:A). P x)` = YES `Sort 1`，
 *   且 `struct_eq(lift(P,1), P)` = 1（闭项的 lift 是恒等）。
 *
 *  本前置声明与 `infer_int.h` 里的那条**逐字同形**（`infer.c` include 了那个头）。
 *   为什么还留一条：`inf` 的分派要调它，而它定义在 `inf` **之后**。
 *   两条声明必须一致 —— 若哪天改了签名而漏改这里，编译器会以
 *   "conflicting types" 报错（这正是"定义处看得到声明"的好处）。 */
lz2_verdict lz2_inf_fix(inf_ctx *c, lz2_term t, lz2_term *out);

/* ------------------------------------------------------------------ */
/* 分派                                                               */
/* ------------------------------------------------------------------ */

static lz2_verdict inf(inf_ctx *c, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n = lz2_get(c->a, t);

    if (n == NULL) return lz2_v_err(LZ_E_BAD_REF, t);

    /*  **A14-01（对抗性审核 ①）**：`infer` 自己的**燃料闸门**。
     *
     * *
     *   修前本函数**没有任何 `fuel.red` 检查** —— 预算只在 `whnf` / `conv`
     *   **内部**生效。实测 （**已固化为** `tests/kernel2/test_infer_fuel_gate.c` 的断言 A/B ——
     原一次性探针 探针 已按 P-79 删除）：
     *
     *       lz2_infer(Sort0, fuel=0) = **YES**  且 fuel_out.red = 0
     *       lz2_check(Sort0 : Sort1, fuel=0) = INC   ← 守住了
     *       lz2_conv (Sort0,Sort1,  fuel=0) = INC   ← 守住了
     *       lz2_whnf (beta-redex,   fuel=0) = INC   ← 守住了
     *
     *   ⇒ **只有 `infer` 漏了**。后果有两层：
     *     ① **护栏失效**：`fuel` 本该是"单次调用的工作量上界"。而一个
     *        **已构造**（不需要归约）的巨大项，`infer` 会**零步**递归到底
     *        ⇒ 调用者声明了 O(1) 预算却跑满整个项 ⇒ 高并发下是 DoS 面。
     *     ② **语义失效**（更重）：调用者**无法**区分"证明了"与"预算用完了"
     *        —— 这正是"宁可报错，不给错"被违反的地方。
     *
     * ## 为什么闸门放在**这一行**（`depth` 检查之后、分派之前）
     *
     *   · 放在 `lz2_get` 之后：坏句柄仍报 `BAD_REF`（更有信息量，且与
     *     `whnf_impl` 的顺序一致：先判引用完整性，再判预算）
     *   · 放在 `depth` 检查之后：深度超限仍报 `CUT_DEPTH`（那是**结构**事实，
     *     与预算无关 —— P-51.4 的"两个量不能合并"）
     *   · 放在分派之前：**每进入一层**记账一次 ⇒ 与 `whnf` 的
     *     `steps >= fuel.red` 同形、同单位（层 ≈ 步）
     *
     * ## 方向
     *
     *   耗尽 ⇒ `INC` + `CUT_FUEL`（**不是** YES，也**不是** ERR）。
     *   INC 是"判不了"，调用者必须自己决定重试 / 放弃；给 YES 就是把
     *   "没算完"伪装成"算完了"。
     *
 * ## 不变量（由 `tests/kernel2/test_infer_fuel_gate.c` 钉住 ——  2026-11 新建；
 *    此前该文件**不存在**，这条"由测试钉住"是**假承诺**，见 docs/C-ARCHITECTURE.md 附录 E）
     *
     *   **`fuel_out.red == 0` ⇒ verdict 不得为 YES**
     *   —— 这条不靠注释，靠测试。 */
    if (c->fuel.red == 0u) {
        return lz2_v_inc(LZ2_CUT_FUEL, t);
    }
    c->fuel.red -= 1u;

    /*  Same two bounds as `conv`: the build-time ceiling, and the caller's
     *  `fuel.depth_cap` (via `lz2_depth_cap`, so 0 means "unset"). `fuel.depth` is a
     *  budget that `whnf` spends, not a ceiling. */
    if (c->depth >= LZ2_MAX_STRUCT_DEPTH ||
        c->depth >= lz2_depth_cap(c->fuel)) {
        return lz2_v_inc(LZ2_CUT_DEPTH, t);
    }
    c->depth += 1u;

    {
        lz2_verdict v;
        switch ((lz2_tag)n->tag) {
            case LZ2_T_SORT: {
                lz2_lvl slv = 0u;
                if (lz2_try_sort_level(c->a, t, &slv) != LZ_OK) {
                    v = lz2_v_err(LZ_E_BAD_REF, t);
                } else {
                    v = inf_sort(c, slv, out);
                }
                break;
            }
            case LZ2_T_VAR:
                v = inf_var(c, n->a, out);
                break;
            case LZ2_T_CONST:
                v = inf_const(c, t, n->a, out);
                break;
            case LZ2_T_PI:
                v = inf_pi(c, n->a, n->b, out);
                break;
            case LZ2_T_LAM:
                v = inf_lam(c, n->a, n->b, n->c, out);
                break;
            case LZ2_T_APP:
                v = inf_app(c, n->a, n->b, out);
                break;
            /* ---- CIC 扩展的 5 个构造子：**暂不支持**（阶段 A 第一步）----
             *
             *  **不是 `default`**（CIC-STANDARD-CHOICE §4 ②）：每个构造子
             *   要有归属的行，阶段 E 补全它们的类型规则。
             * `lz2_v_err(LZ_E_INTERNAL, t)` 会被 `lz2_v_err` 映射成
             * `INC`（Cut = UNKNOWN）⇒ 上层拿到"无法判定"，**不是**一种"类型错"
             * （`LZ_E_STUCK` 才是）。 */
            /*  **CIC-B3（块 2 / 块 3）**：`Ind` 与 `Construct` 已有真规则。
             *  **CIC-B8（块 4）**：`Case` 与 `LetIn` 也已有真规则。
             * 剩下一个是显式的"未实现"（不是遗漏）：
             *   `Fix`   ⇒ 阶段 C（良基递归），不在阶段 B 的范围 */
            case LZ2_T_IND:
                v = inf_ind(c, t, out);
                break;
            case LZ2_T_CONSTRUCT:
                v = inf_construct(c, t, out);
                break;
            case LZ2_T_CASE:
                v = inf_case(c, t, out);
                break;
            case LZ2_T_LETIN:
                v = inf_letin(c, n->a, n->b, n->c, out);
                break;
            case LZ2_T_FIX: {
                /*  **S1（CIC-A5 的设计）**：带**哨兵 `wf`** 的 `Fix`，`infer` 拒绝。
                 *
                 * ## 为什么必须拒绝（而不是"接受然后不算"）
                 *
                 *   类型规则要检查 `refs[2] : WellFounded R`，
                 *   而 `LZ2_TERM_NONE` **没有类型** ⇒ 检查无从下手。
                 *   ⇒ 若"接受"，那就等于**假设**了 `wf` —— 而那是公理（用户裁定禁止）。
                 *
                 * ## 为什么用 `CUT_LOOKUP` 而不是 `STUCK`
                 *
                 *   `wf = NONE` 的语义是"这个证明**还没提供**"（不是"提供了但错了"）
                 *   ⇒ `LOOKUP` 正是"查不到常量的类型/体" ⇒ **同族**
                 *   ⇒ 而 `STUCK` 是"类型不匹配" ⇒ 会**误报**"用户写错了"
                 *
                 *   `[S1 的判据]`：`infer(Fix(A,R,NONE,P,F))` 返回 **INC**，不是 YES ✓
                 *
                 * ## 有真 `wf` 的情形（H-C1，尚未实现）
                 *
                 *   规则应当是"检查 `refs[2] : WellFounded R`"。
                 *   ⇒ 而 `WellFounded` 需要 `Acc`（indexed inductive），
                 *     阶段 B 刚打通（`infer(Acc)` 的依赖索引已能走）
                 *   ⇒ **下一条工包**
                 *   ⇒ 今天给 `CUT_LEVEL`（"层级/类型约束无法判定"），**不猜**
                 *     （P-65：可以做不到，不能假装做到）。
                 *
                 *  用**具名访问器** `lz2_try_fix_wf`，不手工取表 —— P-47.1。 */
                /*  **为什么直接读表元，而不用 `lz2_try_fix_wf`**
                 *
                 *   `lz2_try_fix_wf` 走 `fix_field`，而它的契约是
                 *   "**字段必须是项**"：
                 *       if (!valid_term(a, v)) return LZ_E_BAD_REF;
                 *   ⇒ 哨兵 `LZ2_TERM_NONE`（= 0）**不是项**
                 *   ⇒ 访问器对哨兵态**永远返回 `LZ_E_BAD_REF`**，不返回 NONE
                 *
                 *   ⇒ 而 `LZ_E_BAD_REF` 被 `lz2_v_err` 映射成 `cut = LZ2_CUT_LOOKUP`
                 *   ⇒ **"哨兵"与"坏字段"在访问器层面无法区分**
                 *
                 *   实测 我第一版写 `if (lz2_try_fix_wf(...) != LZ_OK) { BAD_REF }`
                 *   然后 `if (wf_fx == NONE) { LOOKUP }` —— 第二段是**死代码**，
                 *   而测试"通过"是**巧合**（两条路径都落到 LOOKUP）。
                 *   变异（把 LOOKUP 改成 INTERNAL）**不红** ⇒ P-66。
                 *
                 *   ⇒ 哨兵**必须**用表读法：这是**契约**决定的，不是实现偏好
                 *     （`lz2_try_fix_refs` 只要求"是 Fix 且字段表可读"）。 */
                lz2_table refs_fx;
                uint32_t wf_raw = 0u;

                if (lz2_try_fix_refs(c->a, t, &refs_fx) != LZ_OK) {
                    v = lz2_v_err(LZ_E_BAD_REF, t);
                    break;
                }
                if (lz2_table_get(c->a, refs_fx, (uint32_t)LZ2_FIX_WF,
                                  &wf_raw) != LZ_OK) {
                    v = lz2_v_err(LZ_E_BAD_REF, t);
                    break;
                }
                if (wf_raw == (uint32_t)LZ2_TERM_NONE) {
                    /* **S1**：哨兵 wf ⇒ 推不出类型（不是"接受然后不算"）
                     * ⇒ `CUT_LOOKUP`："wf 的类型**还没提供**" */
                    v = lz2_v_inc(LZ2_CUT_LOOKUP, t);
                    break;
                }
                /*  **H-C1（CIC-C4）**：`wf` 不是哨兵 ⇒ 走真规则。
                 *
                 * 修前这里是 `v = lz2_v_inc(LZ2_CUT_LEVEL, t);`（"层级约束
                 * 无法判定"）。今天 `lz2_inf_fix` 把 ①②④⑤ 四个字段真的查了，
                 * 并按规范组装结果类型 `Π(x : A). P x`。
                 *
                 *  `lz2_inf_fix` 查 ①②④⑤，并在环境**显式声明** WellFounded
                 * 常量时完成 ⑥ 的身份检查、写出结果类型 `∀x:A, P x`。没有声明
                 * 时（本仓对象层适配器默认如此）它仍在最后返回 INC·CUT_LOOKUP，
                 * 与旧行为一致（`P-65`：可以做不到，不能假装做到）。
                 *  ⇒ 字段的检查始终在跑：任何一个字段形状不对 ⇒ 在到达 `wf`
                 *   之前就已经返回 STUCK / BAD_DEBRUIJN。 */
                v = lz2_inf_fix(c, t, out);
                break;
            }
            /*  **NO-DEFAULT（判据 `check_infer_catamorphism.py`）**
             *
             * 这里**原来有一个 `default:`**，返回 `lz2_v_err(LZ_E_INTERNAL, t)`
             * （映射成 INC）。而上面 L2908 的注释明写「**不是 `default`**」，
             * `USER-DIRECTIVES.md:305` 也裁定「每个构造子都有归属的判定规则
             * （**不许走 default 分支**）」
             * ⇒ ⇒ **注释承诺了一个不存在的机制**（本路第 4 种保护失效形态）。
             *
             * ## 为什么删掉 `default` 反而更安全
             *
             *   GCC 的 `-Wswitch` **只在没有 `default` 时**才检查枚举覆盖。
             *   有 `default` 时，将来有人加第 12 个构造子却忘了加 `case`，
             *   新构造子会被**无声接纳**（返回 INC，看起来像"无法判定"
             *   而不是"忘记实现"）—— 正是 `CIC-STANDARD-CHOICE §4 ②` 要防的。
             *
             *   删掉之后（`-Werror` 全开）：漏一个 `case` ⇒ **编译直接失败**。
             *   实测 删除后 `-Wswitch` 立刻报
             *     `enumeration value 'LZ2_TAG_COUNT' not handled in switch`
             *   —— 它连**哨兵**都要归位，这正是判据在工作的证据。
             *
             * ## 为什么给 `LZ2_TAG_COUNT` 单独一支
             *
             *   `LZ2_TAG_COUNT = 11` 是**哨兵**（`term.h:93`），不是构造子；
             *   `n->tag` 由构造子函数写入，**永远不会等于它**。
             *   但 `-Wswitch` 不知道这件事 ⇒ 必须给它一支显式的、不可达的分支。
             *   ⇒ 返回 `LZ_E_INTERNAL`（**不是**新构造子的兜底，而是"这不可能发生"）。 */
            case LZ2_TAG_COUNT:
                /* 不可达：`n->tag` 只被 11 个构造子函数写入。 */
                v = lz2_v_err(LZ_E_INTERNAL, t);
                break;
        }
        c->depth -= 1u;
        return v;
    }
}

/* ------------------------------------------------------------------ */
/* `infer(Fix)` —— H-C1 的正文                                         */
/* ------------------------------------------------------------------ */

/* 期望形状的**唯一**构造点：`Pi(dom, cod)` 顺手把"根域是 `Pi`"这条说明写在这里。
 *
 * 为什么它不是新语义：`Pi` 的 dom 在"进入之前"、cod 在"进入之后"是**约定**
 * （教训 ③），下面所有的形状都按那个约定写；本函数只负责"造一个句柄"。 */
static lz2_err inf_fx_pi(inf_ctx *c, lz2_term dom, lz2_term cod,
                         lz2_term *out) {
    return lz2_pi(c->a, dom, cod, 0u, out);
}

/*  **H-C1 的默认出口**：环境没有显式声明 WellFounded 时，`wf : WellFounded R`
 * 仍判不了。
 *
 * ## 为什么它不能用"造一个期望形状 + conv"的办法
 *
 *   其它四个字段的期望形状都是**语法项**，本文件自己就能造出来：
 *
 *       R 的期望 = `Π(_:A). Π(_:A). Sort 1`
 *       P 的期望 = `Π(_:A). Sort 1`
 *       F 的期望 = `Π(x:A). (Π(y:A). R y x → P y) → P x`
 *
 *   而 `wf` 的期望是 **`App(Const(WellFounded), R)`** —— 左边是一个**常量**。
 *   `conv` 要判 `App(Const(WF), R)` 这一侧，就必须**知道 `WF` 是什么**：
 *   `whnf` 的不动点、`conv` 的 App 分支、以及 R-PI 的 prop 判定都会回到
 *   `env->get_type(Const WF)`。
 *
 * ## 什么时候走到这个出口
 *
 *   `env == NULL`，或 `env->is_well_founded == NULL`（本仓对象层适配器就是
 *   这一种）。此时环境**没有声明**哪个常量是 WellFounded，内核不能自己指
 *   一个常量号 —— 那是**猜**（`P-65`：可以做不到，不能假装做到）。
 *
 *   返回 `INC` + `LZ2_CUT_LOOKUP`：与 S1（哨兵 `wf`）**同一个 Cut**，因为
 *   语义是同一件事 —— "`wf` 的类型**没有来源**"。区别只在"谁没提供"：
 *
 *       S1：调用者把 `wf` 填成了哨兵（`LZ2_TERM_NONE`）
 *       这里：调用者填了真 `wf`，而环境没有声明 WellFounded 常量
 *
 * ## 有声明时
 *
 *   环境通过 `is_well_founded(ctx, cid)` 显式声明那个常量；`lz2_inf_fix`
 *   在 ⑤ 之后按该回调的答案决定 YES / STUCK / INC（见那里的 ⑥），并构造
 *   结果类型 `∀x:A, P x`。回调与 `get_type` 一起构成完整环境：前者给身份，
 *   后者给 `WellFounded` 自身的类型；内核不从类型形状猜身份。 */
static lz2_verdict inf_fix_wf_unavailable(inf_ctx *c, lz2_term t,
                                           lz2_term r_field) {
    (void)c;
    (void)r_field;
    return lz2_v_inc(LZ2_CUT_LOOKUP, t);
}

lz2_verdict lz2_inf_fix(inf_ctx *c, lz2_term t, lz2_term *out) {
    lz2_term fa = LZ2_TERM_NONE;   /* A  */
    lz2_term fr = LZ2_TERM_NONE;   /* R  */
    lz2_term fwf = LZ2_TERM_NONE;  /* wf */
    lz2_term fp = LZ2_TERM_NONE;   /* P  */
    lz2_term ff = LZ2_TERM_NONE;   /* F  */
    lz2_term a_ty = LZ2_TERM_NONE;
    lz2_term wf_head = LZ2_TERM_NONE;   /* ④ 取出：`wf` 类型的谓词头 */
    lz2_verdict v;
    lz2_err e;

    /* ---- ➀ 取 4 个字段（`wf` 已在外层判过哨兵，见分派处的注释） ----
     *
     *  顺序：先 `refs` 表读法判哨兵（外层），再这里用具名访问器。
     *   两者不重复：外层回答"是不是哨兵"，这里回答"字段是不是项"。
     *
     * `lz2_try_fix_*` 的契约是"字段必须是项" ⇒ 对哨兵态返回 `BAD_REF`。
     * 那正是外层已经排除的形状 ⇒ 走到这里还失败 ⇒ 真的是坏节点。 */
    if (lz2_try_fix_a(c->a, t, &fa) != LZ_OK ||
        lz2_try_fix_r(c->a, t, &fr) != LZ_OK ||
        lz2_try_fix_wf(c->a, t, &fwf) != LZ_OK ||
        lz2_try_fix_p(c->a, t, &fp) != LZ_OK ||
        lz2_try_fix_f(c->a, t, &ff) != LZ_OK) {
        return lz2_v_err(LZ_E_BAD_REF, t);
    }

    /* ---- ① `A` 是类型：`infer(A)` 必须给出某个 `Sort` ----------------
     *
     *  这里**只**要 `infer(A)` 成功并**归约成 `Sort`**，不要求是某个
     *   **具体**层级（`A : Sort l` 对任意 `l` 都是"类型"）。
     *
     *  用 `whnf_to_sort` 而不是"`infer(A)` 是 yes 就行"：
     *   `infer(Var i)` 对 `x : A`（A 是常量）给 `A`，而 `A` **不是 Sort**
     *   ⇒ 只看 YES 会放过"`A` 被写成一个绑定的值"这种形状。
     *   `whnf_to_sort` 已经在 `inf_pi` 里修过两次对称性（dom/cod 两侧），
     *   它的 `Var` 分支走 `lz2_level_of_pi_of_var_layer`（`P-70`）⇒ **不会再
     *   引入**"只接受字面 `Sort`"那种不对称（教训 ①）。 */
    v = inf(c, fa, &a_ty);
    if (!lz2_v_is_yes(v)) return v;
    {
        lz2_term a_sort = LZ2_TERM_NONE;
        v = whnf_to_sort(c, a_ty, &a_sort);
        /*  本函数其余三个 `whnf_to_sort` 调用点
         * （`691`/`716`/`2166`）都写 `if (!lz2_v_is_yes(v)) return v;`，**唯此处**吞成 STUCK；
         * 而 `whnf_to_sort` 自己明确**保留**燃料 INC。⇒ 先透传 INC；`NO` 仍走 STUCK（保留原意图）。 */
        if (lz2_v_is_inc(v)) return v;
        if (!lz2_v_is_yes(v)) {
            return inf_err_or_stuck(LZ_E_STUCK, fa);
        }
    }

    /* ---- ② `R : A → A → Type` ----------------------------------------
     *
     * 期望 `Π(_ : A). Π(_ : A). Sort 1`。
     *
     *  **第二层 `A` 不 lift**：`Pi` 的"cod 在进入之后"只影响**我们写进
     *   cod 的 `Var`**，不影响一个现成的项 `A`。`A` 是 `Const` / `Sort` /
     *   任何闭项时它没有自由 Var ⇒ 原样放进去（教训 ③）。
     *   实测 （probe_hc1 的 (2b)/(2c)）：`check(R : A→A→Sort1)` = YES，
     *   把内层换成 `Sort 0` 的同形项 = NO（**不是**"恒 YES"）。 */
    {
        lz2_term t_type0 = LZ2_TERM_NONE;
        lz2_term inner = LZ2_TERM_NONE;
        lz2_term expect = LZ2_TERM_NONE;
        lz2_term r_ty = LZ2_TERM_NONE;

        e = lz2_sort(c->a, LZ2_LVL_TYPE0, &t_type0);
        if (e != LZ_OK) return lz2_v_err(e, t);
        e = inf_fx_pi(c, fa, t_type0, &inner);
        if (e != LZ_OK) return lz2_v_err(e, t);
        e = inf_fx_pi(c, fa, inner, &expect);
        if (e != LZ_OK) return lz2_v_err(e, t);

        v = inf(c, fr, &r_ty);
        if (!lz2_v_is_yes(v)) return v;
        v = lz2_inf_ty_eq(c, r_ty, expect);
        if (!lz2_v_is_yes(v)) return v;
    }

    /* ---- ③ `P : A → Type` --------------------------------------------
     *
     * 期望 `Π(_ : A). Sort 1`。理由同 ②。 */
    {
        lz2_term t_type0 = LZ2_TERM_NONE;
        lz2_term expect = LZ2_TERM_NONE;
        lz2_term p_ty = LZ2_TERM_NONE;

        e = lz2_sort(c->a, LZ2_LVL_TYPE0, &t_type0);
        if (e != LZ_OK) return lz2_v_err(e, t);
        e = inf_fx_pi(c, fa, t_type0, &expect);
        if (e != LZ_OK) return lz2_v_err(e, t);

        v = inf(c, fp, &p_ty);
        if (!lz2_v_is_yes(v)) return v;
        v = lz2_inf_ty_eq(c, p_ty, expect);
        if (!lz2_v_is_yes(v)) return v;
    }

    /* ---- ④ `wf` 的类型：必须是"**关于 R 的一元谓词应用**" ----------------
     *
     * ## 检查什么（这一步**做得到**）
     *
     * ```
     *   infer(wf) ⇒ 它的类型 `wf_ty`
     *   ⇒ `wf_ty` 的 whnf 必须形如 `App(c, R')`
     *   ⇒ 且 `conv(R', R)`（与 `Fix` 的 `R` 字段对齐）
     * ```
     *
     * 实测 （`probe_wf_shape`）：
     * ```
     *   infer(App(WF1, R))  [WF1 : (A→A→Type)→Type]  ⇒ **YES Sort 1**
     *   infer(App(WF2, R))  [WF2 : (A→Type)→Type]    ⇒ **INC err=32**
     * ```
     * ⇒ 形状可查、有区分力。
     *
     *  **这段注释极易被误读**（AUDIT-C1 与我本人都误读过一次）：
     *   上面测的是 **`App(WF1, R)` 这个项**的类型（`Sort 1`）；
     *   而本步 ③ 检查的是 **`wf` 这个项**的类型 —— 它应当是 `App(WF, R)`。
     *   ⇒ **两者不是同一个项**，不矛盾。
     *   ⇒ `wf : App(WF,R)` 时 `infer(wf)` = `App(WF,R)`，其 whnf（`WF` opaque）仍是
     *      `App(WF,R)` ⇒ `is_app = 1` ⇒ 走到下面的 `lz2_inf_ty_eq`。
     *
     * ## 检查**不了**什么（必须登记，不能宣称"已实现终止性"）
     *
     * ```
     * ✗ 不能检查"c 恰好是 `WellFounded`"
     *   ⇒ 那需要**对象层语义**，而内核**不知道** `WellFounded` 是什么
     *   ⇒ 本仓**没有**任何"对象层约定 id"的位置（只有 `LZ_E_OBJ_*` 错误码）
     *   ⇒ **那个"没有"本身就是设计信号**
     * ```
     *
     * ⇒ 所以 `wf : AnyPredicate R` **仍不能保证** R 良基
     *   ⇒ **`Fix` 的 whnf 展开（β 类）仍然做不了**
     *   ⇒ AUTO 档只能靠哨兵（不计算）；MANUAL 档由调用者负责
     *     （那是**用户的信任**，不是内核的 —— 与 `Quot.sound` 同级，需登记）
     *
     *  方向：这一步让 `Fix` 从"**永远** INC·LOOKUP"变成
     *   "**要么** STUCK（wf 形状错/不对齐 R），**要么** 继续"。
     *   ⇒ **不造假定理**（形状错的一定被拒），但**仍不完整**。 */
    {
        lz2_term wf_ty = LZ2_TERM_NONE;
        lz2_term wf_ty_w = LZ2_TERM_NONE;
        lz2_term wf_fn = LZ2_TERM_NONE;
        lz2_term wf_arg = LZ2_TERM_NONE;

        v = inf(c, fwf, &wf_ty);
        if (!lz2_v_is_yes(v)) return v;

        v = lz2_whnf_typing(c->a, c->env, &c->dl, c->fuel,
                            wf_ty, &wf_ty_w, &c->fuel);
        if (!lz2_v_is_yes(v)) return v;

        /* 必须是 `App(c, R')` —— 一元谓词应用 */
        if (!lz2_is_app(c->a, wf_ty_w)) {
            /* `wf` 的类型不是谓词应用 ⇒ **确定不是**"关于 R 的谓词" ⇒ STUCK */
            return lz2_v_err(LZ_E_STUCK, fwf);
        }
        if (lz2_try_app_fn(c->a, wf_ty_w, &wf_fn) != LZ_OK ||
            lz2_try_app_arg(c->a, wf_ty_w, &wf_arg) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, fwf);
        }
        wf_head = wf_fn;

        /* `R' ≡ R`（与 Fix 的 R 字段对齐） */
        v = lz2_inf_ty_eq(c, wf_arg, fr);
#ifdef LZ2_TEST_BUILD
        /*  判据（AUDIT-C1 #4）：记录 `lz2_inf_ty_eq` 的**实际返回值**。
         *   ⇒ 变异「③ 恒真」（把上面这行换成常量）⇒ 本行记录的是**哨兵 255**
         *     ⇒ 测试断言「A ⇒ 1 / B ⇒ 2」必红。
         *    不能只计数（在调用**之前** +1）：那样变异时计数照样增加，抓不到。
         *
         *  **T3（）**：修前这里是
         *     `g_l23_align_calls += 1u;  g_l23_align_kind = (unsigned)v.kind;`
         *   —— 直接写**本文件的文件级变量**。那正是 P-56 ② 的
         *   "判定函数能读到、而签名里没有"的隐蔽入口（`infer.c` 里 2/3 处欠账）。
         *
         *   现在写点仍然是**这里**（它必须在 `lz2_inf_ty_eq` 那一行旁边，
         *   搬走就等于搬走判据），但目标搬到了 `testif.c` 的两个计数器，
         *   而这两个计数器**只经一个函数出入口**读写 ⇒ 那条路在签名上可见。
         *
         *   ⇒ `infer.c`（`lz2_infer` 所在的产品判定文件）里**0 处**文件级变量。
         *   ⇒ 产品构建里这一整段不存在（`#ifdef`）⇒ 产品符号表与行为不变。 */
        lz2_testif_note_align(v);
#endif
        if (!lz2_v_is_yes(v)) {
            /* 不对齐 ⇒ 这个 wf 是关于**别的**关系的 ⇒ STUCK */
            return lz2_v_is_inc(v) ? v : lz2_v_err(LZ_E_STUCK, fwf);
        }
    }
    /* ---- ⑤ `F : ∀x, (∀y, R y x → P y) → P x` -------------------------
     *
     * ## 形状（de Bruijn，`term.h:540` 的注释 + `Pi` 的两侧视角）
     *
     *      Π(x : A).  Π( _ : Π(y : A). Π(_ : R y x). P y ).  P x
     *      \______/   \___________________________________/  \__/
     *       外层                     归纳假设             目标
     *
     * ## 视角表（**每层都要核 `Var` 的类型是不是 `A`**）
     *
     *      进入 x 前：0 层
     *      x 之后 ：  1 层   Var0 = x
     *      y 之后 ：  2 层   Var0 = y, Var1 = x
     *      _ 之后 ：  3 层   Var0 = _, Var1 = y, Var2 = x   （`_ : R y x` 是**证明**）
     *
     *   而 `P : A → Type` ⇒ `P z` 要求 **`z : A`**（z 是 A 的元素），
     *   **不是** `R y x` 的证明。⇒ 每个 `Var` 都要挑"类型是 `A`"的那一层：
     *
     *      R y x  （2 层，**dom**）        = App(App(R, Var0), Var1)   y=0, x=1 ✓
     *      P y    （**3 层**，那个 Π 的 cod）= App(P, **Var1**)         y=1    ✓
     *      P x    （2 层，外层 Π 的 cod）  = App(P, **Var1**)           x=1    ✓
     *
     * ## 实测 （探针，干净 arena，先立基准格）
     *
     *      基准  Pi(_ : R y x). Var 1        ⇒ YES
     *      基准  Pi(_ : R y x). Sort 1       ⇒ YES
     *      被测  Pi(_ : R y x). P (Var 1)    ⇒ YES     ← 正确
     *      被测  Pi(_ : R y x). P (Var 0)    ⇒ STUCK   ← `P <证明>`，类型错
     *      整条  Pi(x:A). Pi(_ : ihp). P x   ⇒ **YES** ← 就是下面这个 expect
     *
     *    本函数第一版把 `P y` 写成 `App(P, Var0)` —— 那是 `P <证明>`，
     *     类型错。**那是我的错，不是内核缺陷**（`P-65` 的反面：
     *     不该把"我写错"报成"内核做不到"）。
     *
     * ##  这一段**不**先 `infer(期望形状)`
     *
     *   `lz2_inf_ty_eq` 走 `lz2_conv`，`conv` 自己会 `whnf` 两侧并对**绑定**
     *   递归 —— 它**不需要**先把期望形状当成一个项去 `infer`。
     *   ⇒ 一切比较都交给 `conv`，本文件不自己判"这是不是一个类型"
     *     （那正是教训 ①：不要引入"只接受 Sort"那类不对称）。 */
    {
        lz2_term v0 = LZ2_TERM_NONE;
        lz2_term v1 = LZ2_TERM_NONE;
        lz2_term r_y = LZ2_TERM_NONE;
        lz2_term r_y_x = LZ2_TERM_NONE;
        lz2_term p_y = LZ2_TERM_NONE;
        lz2_term p_x = LZ2_TERM_NONE;
        lz2_term ih = LZ2_TERM_NONE;
        lz2_term ih_pi = LZ2_TERM_NONE;
        lz2_term step = LZ2_TERM_NONE;
        lz2_term expect = LZ2_TERM_NONE;
        lz2_term f_ty = LZ2_TERM_NONE;

        e = lz2_var(c->a, 0u, &v0);
        if (e != LZ_OK) return lz2_v_err(e, t);
        e = lz2_var(c->a, 1u, &v1);
        if (e != LZ_OK) return lz2_v_err(e, t);

        /* R y x = App(App(R, Var0), Var1) —— 2 层视角（这个 Π 的 **dom**，
         * 也就是"进入那个新绑定之前"）⇒ y = Var0, x = Var1。
         *
         *  **顺序**：先 `App(R, Var0)`（R y），再 `App(·, Var1)`（R y x）。
         *   本函数第一版把第一步写成了 `App(R, Var1)` —— 那是 `R x`，
         *   实测 它的类型推不出（R : A→A→Type 要有**两个**参数）。
         *   探针 `probe_fcheck2.c` 的 [1] 里 `r_y` 少了 `Var 0` 就是这个错。 */
        e = lz2_app(c->a, fr, v0, &r_y);
        if (e != LZ_OK) return lz2_v_err(e, t);
        e = lz2_app(c->a, r_y, v1, &r_y_x);
        if (e != LZ_OK) return lz2_v_err(e, t);

        /* `P y` 是那个 Π 的 **cod**（**进入之后**）⇒ 视角比 dom 多一层：
         *     Var0 = 新绑定（`: R y x`，**证明**）
         *     Var1 = y（A 的元素）✓
         * ⇒ **必须写 `App(P, Var1)`**。
         *
         * 实测 ：
         *     Pi(_ : R y x). P (Var 1)  ⇒ **YES**
         *     Pi(_ : R y x). P (Var 0)  ⇒ STUCK   ← `P <证明>`，类型错
         *   （基准格 `Pi(_:R y x). Var 1` 与 `Pi(_:R y x). Sort 1` 都 YES ⇒
         *    对照成立 ⇒ **不是内核问题，是编号问题**。） */
        e = lz2_app(c->a, fp, v1, &p_y);
        if (e != LZ_OK) return lz2_v_err(e, t);

        /* `P x` 是**外层** Π 的 cod（进入 `h` 之后，2 层视角）：
         *     Var0 = h（`: Π(y:A). R y x → P y`）
         *     Var1 = x（A 的元素）✓
         * 实测 ：
         *     Pi(_ : ihp). P (Var 0) @d=1 ⇒ no
         *     Pi(_ : ihp). P (Var 1) @d=1 ⇒ **YES**
         *     Pi(_ : ihp). P (Var 2) @d=1 ⇒ no  ⇒ 唯一正确的就是 1。 */
        e = lz2_app(c->a, fp, v1, &p_x);
        if (e != LZ_OK) return lz2_v_err(e, t);

        /* `R y x → P y` —— Π 的 dom 就是 `R y x`（**不**写成"函数"箭头） */
        e = inf_fx_pi(c, r_y_x, p_y, &ih);
        if (e != LZ_OK) return lz2_v_err(e, t);

        /* `∀y. (R y x → P y)` = `Π(y : A). ih` */
        e = inf_fx_pi(c, fa, ih, &ih_pi);
        if (e != LZ_OK) return lz2_v_err(e, t);

        /* `(∀y …) → P x` */
        e = inf_fx_pi(c, ih_pi, p_x, &step);
        if (e != LZ_OK) return lz2_v_err(e, t);

        /* `∀x. …` */
        e = inf_fx_pi(c, fa, step, &expect);
        if (e != LZ_OK) return lz2_v_err(e, t);

        /*  **顺序是有意的**：先 `lz2_inf_ty_eq(infer(P), expect_P)` 已经在 ④ 做过
         *   了；这里对 F 做同一件事。
         *
         * 实测 **规范的 F 今天在这里给 STUCK**（不是 YES）。三个已定位的
         * 层级：① `infer(F)` 本身失败（F 的域是 `ihp`，见 §「CIC-C4 的最终
         * 实测」）；② `conv(infer(F), expect)` 在 `infer(F)` 失败时走不到；
         * ③ `infer(expect)` 也失败（`inf_pi` 的 cod 侧）。
         * ⇒ 这个 STUCK **不是** `lz2_inf_fix` 的判据**误报**：`F` 的**类型**
         *   确实推不出来，而"推不出来"在本文件的出口口径里就是 STUCK。
         * ⇒ 详见 `test_cic_fix_typing.c` 的 (6k)：那是**登记格**。 */
        v = inf(c, ff, &f_ty);
        if (!lz2_v_is_yes(v)) return v;
        v = lz2_inf_ty_eq(c, f_ty, expect);
        if (!lz2_v_is_yes(v)) return v;
    }


    /* ---- ⑥ `wf : WellFounded R` 的常量身份 --------------------------------
     *
     * ④ 已经确认 `infer(wf)` 的 whnf 是 `App(c, R')` 且 `R' ≡ R`。这里只回答
     * `c` 是不是**环境明确声明**的那个 WellFounded 常量：
     *
     *   env == NULL 或 env->is_well_founded == NULL
     *       ⇒ 环境没有声明 WellFounded（默认情况）⇒ 保持原有 INC/CUT_LOOKUP。
     *   c 不是 Const（被 δ 展开成了别的头）
     *       ⇒ 不可能是“被声明的常量”⇒ STUCK。
     *   callback(c) == DECLARED   ⇒ 通过。
     *   callback(c) == NOT_DECLARED ⇒ 明确不是 ⇒ STUCK。
     *   callback(c) == UNKNOWN    ⇒ 不猜 ⇒ INC/CUT_LOOKUP。
     *
     * 绝不按“类型形状对”猜：形状已经由 ④ 查过，而一个任意谓词 `P` 也能有
     * `A → A → Sort 1` 的型和 `wf : App(P, R)`。只有显式声明才把 `c` 当作
     * WellFounded；否则 ④ 之后仍然不是 YES。
     *
     * 一个边界：声明常量若被 δ 展开（transparent 且有体），④ 的 whnf 会看到
     * 展开后的头，`wf_head` 便不是 Const，本步只能给 STUCK。WellFounded 常量
     * 应作为 opaque（或至少保持 Const 头）由环境提供；这里不绕过 whnf。 */
    {
        lz2_wf_answer ans;

        if (c->env == NULL || c->env->is_well_founded == NULL) {
            return inf_fix_wf_unavailable(c, t, fr);
        }
        if (!lz2_is_const(c->a, wf_head)) {
            return lz2_v_err(LZ_E_STUCK, fwf);
        }
        {
            uint32_t cid = 0u;
            if (lz2_try_const_obj(c->a, wf_head, &cid) != LZ_OK) {
                return lz2_v_err(LZ_E_BAD_REF, fwf);
            }
            ans = c->env->is_well_founded(c->env->ctx, cid);
        }
        if (ans == LZ2_WF_UNKNOWN) {
            return lz2_v_inc(LZ2_CUT_LOOKUP, t);
        }
        if (ans != LZ2_WF_DECLARED) {
            return lz2_v_err(LZ_E_STUCK, fwf);
        }
    }

    /* ---- ⑦ 结果类型 `∀x : A. P x` ----------------------------------------
     *
     * `out` 在 `Pi` 的 cod 中视角 +1，所以 `P` 要按层号 lift 一次，再应用到
     * 新绑定的 `Var 0`。`A` 是 `Pi` 的 dom，进入绑定之前，按约定**不** lift。
     * `P` 是闭项时 `lz2_lift` 是恒等，不必特判。 */
    {
        lz2_term p_l = LZ2_TERM_NONE;
        lz2_term vx = LZ2_TERM_NONE;
        lz2_term p_x = LZ2_TERM_NONE;
        lz2_term res = LZ2_TERM_NONE;

        e = lz2_lift(c->a, fp, 1u, &p_l);
        if (e != LZ_OK) return lz2_v_err(e, t);
        e = lz2_var(c->a, 0u, &vx);
        if (e != LZ_OK) return lz2_v_err(e, t);
        e = lz2_app(c->a, p_l, vx, &p_x);
        if (e != LZ_OK) return lz2_v_err(e, t);
        e = lz2_pi(c->a, fa, p_x, 0u, &res);
        if (e != LZ_OK) return lz2_v_err(e, t);
        if (out != NULL) *out = res;
        return lz2_v_yes();
    }
}

/* ------------------------------------------------------------------ */
/* 公开接口                                                            */
/* ------------------------------------------------------------------ */

void lz2_inf_fill_env(const lz2_env *env, lz2_env *tmp) {
    if (env != NULL) {
        tmp->get_type = env->get_type ? env->get_type : no_type;
        tmp->get_body = env->get_body ? env->get_body : no_body;
        /* **A2**：缺回调时补的是 `no_trans`（回答 UNKNOWN），**不是**一个
         * 回答 NEVER 的函数。两者在 δ 闸门下行为相同（都不展开），
         * 但把"没有来源"写成"明确答否"会让任何**将来**要区分二者的读者
         * 拿到错误的前提。 */
        tmp->is_transparent = env->is_transparent ? env->is_transparent
                                                  : no_trans;
        tmp->get_height = env->get_height ? env->get_height : no_h;
        /* P4: arity callback stays NULL when the environment did not supply
         * one; it is not replaced by a fabricated callback. */
        tmp->get_level_arity = env->get_level_arity;
        /* **默认不变**：没有显式提供 WellFounded 声明时保持 NULL，`infer(Fix)`
         * 的出口仍是原来的 INC/CUT_LOOKUP。 */
        tmp->is_well_founded = env->is_well_founded;
        /* Recursor iota must be visible through the environment copies used
         * by infer's own whnf calls.  NULL stays NULL: an old environment does
         * not gain recursor reduction by accident. */
        tmp->get_recursor = env->get_recursor;
        tmp->get_recursor_rule = env->get_recursor_rule;
        tmp->ctx = env->ctx;
    } else {
        tmp->get_type = no_type;
        tmp->get_body = no_body;
        tmp->is_transparent = no_trans;
        tmp->get_height = no_h;
        tmp->get_level_arity = NULL;
        tmp->is_well_founded = NULL;
        tmp->get_recursor = NULL;
        tmp->get_recursor_rule = NULL;
        tmp->ctx = NULL;
    }
}

/* 内部入口：**把填好的 `inf_ctx` 交出去**（P0-5 的接缝）。
 *
 * `c_out` 由**调用者**提供 ⇒ 它的生命周期足以覆盖到 `lz2_conv` 返回。
 *  不许改成 static，也不许返回指向本函数栈的指针（P-27）。
 *
 * ## 这个签名是**判据**，不是风格
 *
 *     static lz2_verdict infer_with(inf_ctx *c_out, ...);
 *                                    ^^^^^ 调用者拥有它
 *
 * · `inf_ctx` 是**第一个**参数 ⇒ "我借用你的一块地方填东西"在调用点就能看到，
 *   不必读函数体。
 * · 若改成静态单例（S-16 的形态）或返回一个指向本函数栈的指针，
 *   `lz2_check` 拿到的 `env` 在 `lz2_conv` 用它的时候**已经失效**
 *   ⇒ 那正是 P-27：**生命周期不由签名表达**。
 * · 本函数**不**把 `c_out` 存进任何活得更久的地方；`lz2_conv` 只在本函数
 *   返回之后、由**调用者的栈帧**覆盖的那段时间里使用它。
 *   ⇒ 这件事 `-Wshadow` / `-Wconversion` 都编不出来，只能由签名 + 这条注释表达。
 */

static lz2_verdict infer_with(inf_ctx       *c_out,
                              lz2_arena     *a,
                              const lz2_env *env,
                              lz2_theta     *th,
                              lz2_delta     *delta,
                              lz2_fuel       fuel_io,
                              lz2_term       t,
                              lz2_term      *out,
                              const lz2_resolver *res,
                              lz2_lscope     lsc) {
    if (a == NULL || th == NULL || out == NULL || c_out == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    c_out->level_scope = lsc;
    lz2_inf_fill_env(env, &c_out->env_buf);

    c_out->a = a;
    c_out->env = &c_out->env_buf;
    c_out->th = th;
    /*  **无条件赋值** ⇒ `inf_ctx.res` 不会有未初始化垃圾。
     * NULL ⇒ `inf_case` 的 step ① 走原路（INC/LOOKUP）。 */
    c_out->res = res;
    /*  **P-67**：Δ 是**本次推断私有**的抄本（见 `inf_ctx::dl` 的长注释）。
     *
     * 三态与 `lz2_inf_fill_env` 对 `env` 的处理同一协议（P-56 ②）：
     *   给了 Δ 且容量 > 0 ⇒ 照抄（调用者的"已展开过"是输入语义）
     *   NULL / 容量 0      ⇒ **空 Δ**（本上下文不做 δ；方向安全：更多 STUCK）
     *
     *  抄本用**调用者的缓冲区**吗？不。`c_out->dl` 需要一块自己的存储，
     *   而 `lz2_delta` 的 `ids` 是指针 ⇒ 抄本必须有一块**本上下文生命周期内**
     *   的内存。这里用 `inf_ctx` 自带的定长块（`delta_buf`，见结构体定义）：
     *   它是 `inf_ctx` 的成员 ⇒ 生命周期与 `c_out` 完全一致（P-27 同一条理由）。 */
    {
        uint32_t k = 0u;
        uint32_t n = 0u;
        uint32_t cap = (uint32_t)NE_MAX_DELTA;

        if (delta == NULL || delta->ids == NULL || delta->cap == 0u) {
            n = 0u;
        } else {
            n = delta->n;
            if (n > cap) n = cap;      /* 截断：方向安全（更少 δ ⇒ 更多 STUCK） */
        }
        lz2_delta_init(&c_out->dl, c_out->delta_buf, cap);
        for (k = 0u; k < n; k += 1u) {
            /* 抄不进去（重复 / 容量）不影响正确性：对重复项返错但不改变语义
             * （集合语义）⇒ 忽略返回值，**不静默改判**。签名随条目一起抄，
             * 否则同一对象的不同 universe 实例会在本上下文里被错误合并。 */
            uint32_t sg = (k < (uint32_t)LZ2_DELTA_SIG_CAP) ? delta->sigs[k] : 0u;
            (void)lz2_delta_add_sig(&c_out->dl, delta->ids[k], sg);
        }
    }
    c_out->fuel = fuel_io;
    c_out->depth = 0u;
    if (lz2_lvl_ws_init(&c_out->lws, c_out->lws_buf,
                        sizeof c_out->lws_buf) != LZ_OK) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }

    return inf(c_out, t, out);
}

lz2_verdict lz2_infer(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_theta     *th,
                      lz2_delta     *delta,
                      lz2_fuel       fuel_io,
                      lz2_term       t,
                      lz2_term      *out,
                      lz2_fuel      *fuel_out) {
    inf_ctx c;
    lz2_verdict v;

    if (a == NULL || th == NULL || out == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }

    v = infer_with(&c, a, env, th, delta, fuel_io, t, out, NULL,
                   (lz2_lscope){0u});

    if (fuel_out != NULL) *fuel_out = c.fuel;
    /* P-67：Δ 是调用时的**副本**，出口丢弃（不写回调用者的表）。 */
    lz2_delta_clear(&c.dl);
    return v;
}

/* `lz2_infer` 的**带解析器版本**（加性：旧入口不变）。 */
lz2_verdict lz2_infer_r(lz2_arena     *a,
                        const lz2_env *env,
                        lz2_theta     *th,
                        lz2_delta     *delta,
                        lz2_fuel       fuel_io,
                        lz2_term       t,
                        lz2_term      *out,
                        lz2_fuel      *fuel_out,
                        const lz2_resolver *res) {
    inf_ctx c;
    lz2_verdict v;

    if (a == NULL || th == NULL || out == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    v = infer_with(&c, a, env, th, delta, fuel_io, t, out, res,
                   (lz2_lscope){0u});
    if (fuel_out != NULL) *fuel_out = c.fuel;
    lz2_delta_clear(&c.dl);
    return v;
}

lz2_verdict lz2_infer_r_scoped(lz2_arena     *a,
                               const lz2_env *env,
                               lz2_theta     *th,
                               lz2_delta     *delta,
                               lz2_fuel       fuel_io,
                               lz2_lscope     sc,
                               lz2_term       t,
                               lz2_term      *out,
                               lz2_fuel      *fuel_out,
                               const lz2_resolver *res) {
    inf_ctx c;
    lz2_verdict v;
    if (a == NULL || th == NULL || out == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    v = infer_with(&c, a, env, th, delta, fuel_io, t, out, res, sc);
    if (fuel_out != NULL) *fuel_out = c.fuel;
    lz2_delta_clear(&c.dl);
    return v;
}

lz2_verdict lz2_infer_scoped(lz2_arena     *a,
                             const lz2_env *env,
                             lz2_theta     *th,
                             lz2_delta     *delta,
                             lz2_fuel       fuel_io,
                             lz2_lscope     sc,
                             lz2_term       t,
                             lz2_term      *out,
                             lz2_fuel      *fuel_out) {
    return lz2_infer_r_scoped(a, env, th, delta, fuel_io, sc, t, out,
                              fuel_out, NULL);
}

static lz2_verdict check_fuel_impl(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_theta     *th,
                                   lz2_delta     *delta,
                                   lz2_fuel       fuel_io,
                                   lz2_term       t,
                                   lz2_term       T,
                                   lz2_fuel      *fuel_out,
                                   lz2_lscope     sc) {
    inf_ctx c;
    lz2_conv_hooks h;
    lz2_term inferred = LZ2_TERM_NONE;
    lz2_verdict v;

    /* ========================================================================
     * **P0-5：`check(t : T)` = infer(t) 然后 **conv**(infer(t), T)**
     * ========================================================================
     *
     * 这是 `infer.h` 一直写着、而本函数一直没做到的语义
     * （`infer.h` 的注释："内部是 infer(t) 然后 conv(infer(t), T)"）。
     *
     * ## 修前（whnf + struct_eq）
     *
     *     whnf(inferred) 与 whnf(T) 逐字段比较
     *
     * `whnf` 只推到**头部**，`struct_eq` 逐字段 ⇒ 有一类定义等价的类型被判不等：
     *
     *     id  : Π(x:Prop). Prop
     *     P1  = Π(x : Prop). ((λ y : Prop. y) Prop)     ← **体内**有 β-redex
     *     P2  = Π(x : Prop). Prop
     *
     *     whnf(P1) = Pi（体仍是 App）  whnf(P2) = Pi（体是 Sort）
     *     struct_eq(整体) = 0  ⇒ 修前 `check(id : P1)` 给 **NO**
     *     但两边的**体**各自 whnf 后相等 ⇒ 它们是**同一个类型**
     *
     * `conv` 的 Π 分支对两侧递归，而递归的 `conv_core` 会对每个项先 `whnf`
     * ⇒ 体内 β 被吃掉 ⇒ `conv(P1, P2) = YES`。
     *
     * ## 为什么这是**唯一**的一类
     *
     * `tools/p0r05_probe5.py` 系统搜索了 6 种形态（头归约 / β 嵌套 / η / 体内 β…），
     * **只有"Π 的体里有 β"这一对**区分两种实现。
     * ⇒ P0-5 是**一个**缺陷，不多不少（不是"whnf 太弱"那一整类）。
     *
     * ## 接线（为什么能拿到 inf_ctx）
     *
     * `conv` 的两个回调 `inf_conv_type_of` / `inf_conv_is_prop` 都回指 `inf_ctx`
     * （见本文件顶部的注释）。`infer_with` 把填好的 `inf_ctx` 交出来，
     * 它的 `env_buf` 在结构内部 ⇒ 生命周期覆盖到 `lz2_conv` 返回（P-27）。
     *
     * **fuel 共享**：`h.fuel` 指向 `c.fuel`，与 `inf_app` 里判参数类型时**同一把**
     * 预算 —— 两处判等用各自的预算会让"同一个判定在不同位置给出不同答案"。
     *
     * ## 三值原样返回（K-4.2）
     *
     * `conv` 的 Verdict **原样**返回：INC 不得被压成 NO（超预算不是"不等"）。
     * ⇒ 只有 conv 明确说 NO 时本函数才说 NO。 */
    /* P-23：这里曾经写着"完整的检查由 M4 的 `lz2_check_full` 提供（见 M4）"，
     * 而 `lz2_check_full` **从未存在**（`grep -rn lz2_check_full src/` == 0）。
     * ⇒ 那句承诺已删除。下面是它的**替换句**（承诺 → 事实）：
     *
     * 完整的检查由本函数自身通过 lz2_conv 承担（P0-5 之前它是 whnf + struct_eq，
     * 那是不完整的；现在等于 K-4.2 的"判定性相等"）。
     *
     * ⇒ P-23 的判据：注释里"由 X 承担 / 见 X / X 提供"，X 必须能 grep 到实现。
     *   本句里的 `lz2_conv` 在 `src/kernel2/conv.c` 有定义、在 `conv.h` 有声明。 */
    v = infer_with(&c, a, env, th, delta, fuel_io, t, &inferred, NULL,
                   sc);
    if (!lz2_v_is_yes(v)) {
        lz2_delta_clear(&c.dl);
        /*  **两条返回路径都必须交预算**。修前只交了最后那条 ——
         * 早退（infer 失败）时 `*fuel_out` 保持调用者传进来的旧值，
         * 而 `kernel_flow` 的 `spent` 正是用它算的 ⇒ 会算出**负数后归 0**。
         * `[判据]` `test_kernel_flow.c` 的 `[D2]` 段：check 失败时 spent 也必须有意义。 */
        if (fuel_out != NULL) *fuel_out = c.fuel;
        return v;
    }

    inf_hooks_set(&h, &c);

    /*  **P-67**：`conv` 用的是**本上下文**的 Δ（`c.dl`），不是调用者的那张表。
     * 理由与 `whnf` / `lz2_inf_ty_eq` 完全相同 —— 它们都在同一个 `inf_ctx` 上。 */
    v = lz2_conv_ws(a, c.env, &c.dl, &h, &c.lws, inferred, T);
    lz2_delta_clear(&c.dl);
    if (fuel_out != NULL) *fuel_out = c.fuel;
    return v;
}

lz2_verdict lz2_check_fuel(lz2_arena     *a,
                           const lz2_env *env,
                           lz2_theta     *th,
                           lz2_delta     *delta,
                           lz2_fuel       fuel_io,
                           lz2_term       t,
                           lz2_term       T,
                           lz2_fuel      *fuel_out)
{
    return check_fuel_impl(a, env, th, delta, fuel_io, t, T, fuel_out,
                           (lz2_lscope){0u});
}

lz2_verdict lz2_check_fuel_scoped(lz2_arena     *a,
                                  const lz2_env *env,
                                  lz2_theta     *th,
                                  lz2_delta     *delta,
                                  lz2_fuel       fuel_io,
                                  lz2_lscope     sc,
                                  lz2_term       t,
                                  lz2_term       T,
                                  lz2_fuel      *fuel_out)
{
    return check_fuel_impl(a, env, th, delta, fuel_io, t, T, fuel_out, sc);
}

/* 薄包装：旧签名没有预算出口，等价于"不关心剩余量"。 */
lz2_verdict lz2_check(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_theta     *th,
                      lz2_delta     *delta,
                      lz2_fuel       fuel_io,
                      lz2_term       t,
                      lz2_term       T) {
    return lz2_check_fuel(a, env, th, delta, fuel_io, t, T, NULL);
}

lz2_verdict lz2_check_scoped(lz2_arena     *a,
                             const lz2_env *env,
                             lz2_theta     *th,
                             lz2_delta     *delta,
                             lz2_fuel       fuel_io,
                             lz2_lscope     sc,
                             lz2_term       t,
                             lz2_term       T) {
    return lz2_check_fuel_scoped(a, env, th, delta, fuel_io, sc, t, T, NULL);
}

lz2_verdict lz2_is_prop(lz2_arena     *a,
                        const lz2_env *env,
                        lz2_theta     *th,
                        lz2_delta     *delta,
                        lz2_fuel       fuel_io,
                        lz2_term       T,
                        int           *out_is_prop) {
    lz2_term ty = LZ2_TERM_NONE;
    lz2_term w = LZ2_TERM_NONE;
    lz2_fuel fuel = fuel_io;
    lz2_verdict v;

    /*  **A14-02（对抗性审核 ②）**：NULL 检查**必须在解引用之前**。
     *
     * 修前这一行是 `*out_is_prop = 0;` —— **首行直接解引用**，没有任何检查。
     * 实测 （**已固化为** `tests/kernel2/test_null_contract.c` 断言 B ——
     原一次性探针 探针 已按 P-79 删除）：
     *     lz2_is_prop(&A, NULL, th, &d, fuel, T, NULL)
     *         ⇒ 退出码 0xC0000005（访问违规）
     *
     * 契约与 `lz2_infer` / `lz2_check` 一致（它们的首行就是
     * `if (a == NULL || th == NULL || out == NULL) return lz2_v_err(...)`）：
     * 缺参 ⇒ `INC` + `has_err` + `LZ_E_INTERNAL`，**不崩溃、不静默**。
     *  顺序：**先检查、再写 0** —— 这正是本缺陷的形态
     *   （"写 0"作为初始化写在检查之前）。 */
    if (out_is_prop == NULL) return lz2_v_err(LZ_E_INTERNAL, T);

    *out_is_prop = 0;

    /* **K-4.8：判的是 T 的类型是不是 Prop，不是 T 是不是 Prop。**
     *
     * 若（S-04）判 T ≡ Prop：
     *   conv(Type5, Type6, T=Prop) → YES   ← 两个不同宇宙判相等
     *   conv(p, q, T=P)            → NO    ← 真 R-PI 失效
     *
     * 正确：
     *   infer(T) 若（归一后）等于 Sort 0 ⇒ T 是命题 ⇒ R-PI 生效 */
    v = lz2_infer(a, env, th, delta, fuel, T, &ty, &fuel);
    if (!lz2_v_is_yes(v)) return v;

    v = lz2_whnf_typing(a, env, delta, fuel, ty, &w, &fuel);
    if (!lz2_v_is_yes(v)) return v;

    {
        /* **X-19 第二步**：守卫 + 取值合并。 */
        lz2_lvl lv = 0u;
        if (lz2_try_sort_level(a, w, &lv) == LZ_OK && lv == 0u) {
            *out_is_prop = 1;
        }
    }
    return lz2_v_yes();
}
