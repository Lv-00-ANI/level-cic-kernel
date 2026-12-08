/* infer.h -- type inference, and the local context it reads.
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   lz2_infer computes the type of a term. All six constructors are covered:
 *   Sort, Var, Const, Pi, Lam, App -- plus the case, fix, let and inductive forms
 *   declared below.
 *
 *   The local context Theta is consulted for every Var. A variable that cannot be
 *   found in Theta is reported as LZ_E_BAD_DEBRUIJN, never guessed at. Theta is a
 *   persistent structure: extending it does not modify the structure it extends, so a
 *   caller may keep an older Theta and continue to use it.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   That inference succeeds. Running out of budget yields INC, and an ill-typed term
 *   yields a named error. A caller must distinguish the two: INC means "retry with a
 *   larger budget", an error means "this term is not well typed".
 *
 *   That a type is unique. Definitional equality is up to conversion (conv.h), so two
 *   inferred types may differ syntactically while being the same type.
 *
 * THE ONE INVARIANT THAT MATTERS: THE LEVEL CONVENTION
 *
 *   This is the single most error-prone point in the module, and it is a convention
 *   rather than a theorem. Read it before touching any level arithmetic.
 *
 *   Let A be a term and let l be A's OWN level, so that infer(A) = Sort (l + 1).
 *   Then:
 *
 *       lz2_sort_level(infer(A))   ==   l + 1        the level of A's TYPE
 *       the level of A itself      ==   l            one less
 *
 *   lz2_level_of_pi takes the FIRST of these: the level of the domain's type, that is
 *   l + 1. Passing A's own level instead is off by one, and the mistake is silent --
 *   it produces a well-formed level that is simply wrong. Concretely:
 *
 *       infer(Pi(Prop, Prop)) must yield Sort 0.
 *       Computing the domain's own level gives Sort 1, hence Sort 2 for the whole Pi.
 *
 *   Because the error is silent, this rule is stated once here and expressed once in
 *   the implementation; no call site re-derives it.
 *
 * SCOPE
 *
 *   Minimal inference only. Six constructors are fully covered, and the module
 *   deliberately omits:
 *
 *     - coercions;
 *     - higher-order unification (requires metavariables, which this kernel does not
 *       represent);
 *     - inductive type construction beyond the declaration forms below.
 *
 * RELATIONSHIP TO NEIGHBOURS
 *
 *   Depends on term.h, whnf.h and theta.h. Calls conv.h, and conv.h calls back into
 *   this module through the type_of hook -- the cycle is broken by passing the
 *   capability in, not by a global. Theta's type and API live in theta.h rather than
 *   here, so that level.c can use Theta without including infer.h, which would
 *   reintroduce the cycle.
 */
#ifndef LZ2_INFER_H
#define LZ2_INFER_H

#include "term.h"
#include "level.h"
#include "whnf.h"

#include "theta.h"

/* ------------------------------------------------------------------ */
/* Inference context                                                  */
/* ------------------------------------------------------------------ */
/* The context is public because the functions that fill it and the entry points that
 * read it are compiled separately; keeping it anonymous would make them unable to see
 * its fields. It is a plain struct with no invariants of its own -- every field is
 * supplied by the caller. */

/* ------------------------------------------------------------------ */
/* 推断上下文（★ ARCH-M8-01：从 `infer.c` 的私有 typedef 挑出来）            */
/* ------------------------------------------------------------------ */

/* ★ T1（ARCH-M8-01）：`inf_ctx` 从 `infer.c` 的**文件内 typedef** 挑到这里。
 *
 * ## 为什么（与上一轮 ARCH-M1-01 同一个理由）
 *
 *   抽任何一块出 `infer.c`（`whnf_to_sort` / `fill_env` / 测试入口）
 *   都需要读 `c->a` / `c->th` / `c->fuel` / `c->dl`。
 *   而 `inf_ctx` 是本 TU 的**匿名 typedef**（`typedef struct { ... } inf_ctx;`）
 *   ⇒ 别的 TU 连它的字段都看不到。
 *
 * ## 一字未改
 *
 *   字段、顺序、对齐、注释全部原样搬过来 —— 这是**零行移动**。
 *
 *   ★★ **2026-11 更正（Round 31/41，对抗性审核 agent-11 的 D4）**
 *      上面那句"零行移动"是**当时**（搬 `inf_ctx` 那一次）的事实，
 *      它**不再是当前状态**：Round 31 为了让 `inf_case` 能解析 `Const(id)`，
 *      在 `env` 与 `th` 之间插入了 `const lz2_resolver *res;`
 *      ⇒ `sizeof` **352 → 360**，`th` 起的**每个字段偏移 +8**。
 *
 *      `[实测]` 用"当前结构 vs 去掉 `res` 的镜像"在编译期算 offset 得到。
 *
 *      ⇒ **本头文件现在允许 `inf_ctx` 的布局变化**，但换来的是一条**新硬规则**：
 *
 *        **CTX-ZERO**：任何**手工构造** `inf_ctx` 的地方**必须** `memset(&c,0,sizeof c)`。
 *        理由：`infer_with` 是逐字段赋值、**不 memset**；漏掉的字段在
 *        手工构造处会是栈上垃圾。`[实测]` 本轮的 `res` 就是这样让
 *        `lz2_test_fix_wf_align` 崩在 `inf_case`（`0xC0000005`，5/5 复现）。
 *        `[判据]` `test_fix_wf_align` 在 `-ftrivial-auto-var-init=pattern` 下必须 16/0。
 *
 *   重命名为**具名** `struct lz2_inf_ctx` 只为了让前置声明可写（匿名 struct 没法前置声明）。
 *
 * ⚠ 他人不应手写 `inf_ctx c;` —— 它的建构与生命周期由 `infer_with` / `lz2_infer` /… 绑定。
 *   这个头只把它变成**可见**，不把它变成**可随意构造**。 */
struct lz2_conv_hooks;   /* 前置：本文件不 include `conv.h`（后者已 include 本文件） */
/* ------------------------------------------------------------------ */
/* 内部上下文                                                          */
/* ------------------------------------------------------------------ */

/* ★ **常量到归纳的解析器**（§7B.3 env_adapter，2026-11）
 *
 * `inf_case` 的 step ① 要求"被消去项类型的头部是 `Ind` 节点"，
 * 而 `sig.h` 允许构造子头部是 `Const(id)` ⇒ 给上层一个可选解析器。
 *
 *   YES      ⇒ `*out_ind` 是一个 `Ind` 句柄
 *   INC      ⇒ 判不了 ⇒ 上层原样上传
 *   NO / err ⇒ **当作没解析出来** ⇒ 回退到原行为
 *
 * ⚠ **默认 NULL** ⇒ 行为与修前逐位相同。 */
typedef lz2_verdict (*lz2_ind_resolver_fn)(void *ctx, uint32_t const_id,
                                           lz2_term *out_ind);

typedef struct lz2_resolver {
    lz2_ind_resolver_fn fn;
    void               *ctx;
} lz2_resolver;

struct lz2_inf_ctx {
    lz2_arena     *a;
    /* **P-27：`env` 指向本结构内的 `env_buf`，不指向任何栈局部。**
     *
     * 为什么不是 `const lz2_env *env` 直接指向调用者的 tmp：
     *   `lz2_check` 要把这个 `inf_ctx` 交给 `lz2_conv` 的回调（`inf_conv_type_of`
     *   与 `inf_conv_is_prop` 都会回指它）。若 `env` 指向 `infer_with` 的栈局部，
     *   conv 用它的时候那个局部**已经死亡** ⇒ 悬空指针。
     *   ⇒ 把它搬进 `inf_ctx` ⇒ 生命周期 = 调用者给的 `inf_ctx` 的生命周期，
     *     而这件事**在签名上是可见的**（参数 `inf_ctx *c_out`）。
     * ⇒ 同族的坑：S-16（静态单例）/ g_conv_depth（文件级 static）
     *   —— 都是"状态的生命周期不由签名表达"。 */
    lz2_env        env_buf;
    const lz2_env *env;
    /* ★ 可选的 `Const -> Ind` 解析器（NULL = 不解析）。
     * **由 `infer_with` 无条件赋值** ⇒ 不会有未初始化垃圾。 */
    const lz2_resolver *res;
    lz2_theta     *th;
    /* ========================================================================
     * ★ P-67：**Δ 是本次推断私有的**，不是调用者那份
     * ========================================================================
     *
     * 修前这里是 `lz2_delta *delta;`（直接指向 `infer_with` 的参数），
     * 而 `lz2_delta` 的语义是 **K-3.3 的 R-δ-ONCE**：*一次调用内*已展开的常量。
     * 把调用者的那张表交给每一次 `whnf` / `conv` ⇒ 那条"一次"的边界
     * 被**跨推断**共享了：
     *
     *     第一次 infer 展开 `c` ⇒ Δ 里记上 `c`
     *     第二次 infer（同一张 Δ）想展开 `c` ⇒ `lz2_delta_has` 为真 ⇒ **不再展开**
     *     ⇒ 同一个常量，第一次算出 `Type 0`、第二次算出 `c` 自己
     *
     * `[实测]`（`work/cic_c2b/probe6.c`）：把 `A/R/P` 声明成**有类型但无体**的
     * 常量之后，**第 2 次**及以后的 `infer` 一律 STUCK，第 1 次正常。
     * 这正是 H-C1 的 ②④⑤ 三条检查**全部**为 STUCK 的原因 ——
     * 它们都要对同一个 `A` 连着判好几次。
     *
     * ⇒ 修法：`inf_ctx` 自带一份 Δ 的**抄本**（`dl`），由 `infer_with` 从调用者
     *   那份**拷贝**而来。不引入新语义：仍是"一次调用"，只是"调用"由
     *   `infer_with` 界定（与 `lz2_fuel` 的 `fuel_io → c->fuel → 调用者`
     *   同一条协议）。调用者那份 `delta` 仍然被**读**（它的内容就是
     *   "调用者已经展开过什么"），只是不再被内核**写入**。
     *
     * ## 两条边界（诚实登记）
     *
     *   ① `c->dl.cap == 0` ⇒ 本上下文**不做 δ**（`lz2_delta_has` 对空表恒 0，
     *      `lz2_delta_add` 会因容量为 0 失败）。方向上安全：只会更多 STUCK/INC。
     *   ② 调用者给的 Δ 非空时，它的元素被**照抄**进来 —— 那是调用者的语义
     *      （"这些常量已经展开过"），不是内核新加的假设。
     */
    lz2_delta      dl;
    /* 上面那个 Δ 副本的存储（**inf_ctx 自己的成员** ⇒ 生命周期由签名表达，P-27）。
     *
     * 大小 = 调用者能给的 Δ 容量（`NE_MAX_DELTA`，与 `tests/` 里所有夹具一致）。
     * 超出 ⇒ `infer_with` **截断**（保留前 `NE_MAX_DELTA` 个）⇒ 方向安全：
     *   少一个"已展开"标记只会让 `lz2_delta_has` 更少命中 ⇒ 更多 δ ⇒ 更多轮，
     *   而不是"把没展开的当成展开过"。 */
    uint32_t       delta_buf[NE_MAX_DELTA];
    lz2_fuel       fuel;
    uint32_t       depth;
};

typedef struct lz2_inf_ctx inf_ctx;
/* ------------------------------------------------------------------ */
/* 推断                                                               */
/* ------------------------------------------------------------------ */

/* 推断 t 的类型。*out 是类型项（可能不是 whnf 形态）。
 *
 * 返回值：
 *   YES + 无错  ⇒ 成功，*out 是类型
 *   INC + cut   ⇒ 超预算 / 栈深，*out 无效
 *   INC + err   ⇒ 类型错误（E-BAD-DEBRUIJN / E-BAD_REF / E_STUCK） */
/* **带解析器的 `lz2_infer`**（加性：旧入口不变）。
 *
 * `res == NULL` ⇒ 与 `lz2_infer` **逐位相同**。 */
lz2_verdict lz2_infer_r(lz2_arena     *a,
                        const lz2_env *env,
                        lz2_theta     *th,
                        lz2_delta     *delta,
                        lz2_fuel       fuel_io,
                        lz2_term       t,
                        lz2_term      *out,
                        lz2_fuel      *fuel_out,
                        /* ★ **OBJ-HEIGHT-RESERVED（R236，审核 #15 的 F）**：`env.get_height` **已接线、零消费者**。
 *
 * 实测：在 `src/kernel2` 全目录 grep `get_height`，只有三类命中——`env_adapter.c` 提供它、
 * `infer.c:3976/3982` 把它拷进临时 env（两处都是**赋值**）、`testif.c` 提供一个测试版。
 * **没有任何一处调用它。**
 *
 * 为什么：Lean 的 `compare hints` 用高度决定**先展开哪一个常量**（归约策略）。
 * 本仓的 `whnf` **没有**那个策略（`whnf.h` 的 ops 结构里连 `get_height`
 * 字段都没有），所以高度只能存、不能用。
 *
 * ⇒ 当前状态是**有意的预留**，不是错误；但"接了线却从不被调用"必须写在这里，
 *   否则读代码的人会以为它已经参与归约。
 *   要真正用上它 ⇒ 先给 `whnf` 定义"两个 δ 候选谁先"的策略（并为此写判据），
 *   而**不是**拿着它去改现有测试。 */

const lz2_resolver *res);

lz2_verdict lz2_infer(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_theta     *th,
                      lz2_delta     *delta,
                      lz2_fuel       fuel_io,
                      lz2_term       t,
                      lz2_term      *out,
                      lz2_fuel      *fuel_out);

/* 检查 t : T。内部是 infer(t) 然后 **conv**(infer(t), T)。
 *
 * **这是 K4（check）的唯一实现**。
 *
 * ## 三次实现的历史（每一步都是"名字与实现不符"）
 *
 * ```
 * ①  lz_k_check = conv(t, t, T)            ⇒ 恒 Yes（F-3）
 * ②  whnf(infer(t)) 与 whnf(T) 做 struct_eq
 *    ⇒ **P0-5**：whnf 只到头部，体内有 β 的类型被判不等（假否定）
 * ③  本版：conv(infer(t), T)               ⇒ 与 infer.h 的这句话一致
 * ```
 *
 * ## ② 的一个实例（P0-5 的钉子，见 test_infer 的 P0-5 段）
 *
 * ```
 *   id : Π(x:Prop). Prop
 *   P1 = Π(x : Prop). ((λ y : Prop. y) Prop)   ← 体内有 β
 *   whnf(P1) = Pi（体是 App）  whnf(P2) = Pi（体是 Sort）
 *   ⇒ ② 给 NO，③ 给 YES
 * ```
 *
 * ## 三值（K-4.2）
 *
 * `conv` 的 Verdict **原样**返回：
 *   YES ⇒ YES；NO ⇒ NO；**INC 不压成 NO**（超预算不是"不等"）。
 *
 * ## P-23 的记录
 *
 * ② 的注释曾承诺"完整的检查由 M4 的 `lz2_check_full` 提供（见 M4）"。
 * **那个函数从未存在**（`grep lz2_check_full src/` == 0）。
 * ⇒ 本版删掉了那句承诺，而不是补一个函数：
 *   `conv` 已经在 M4 里，②的理由（"为避免循环"）**前提已消失**。
 * ⇒ 判据（P-23）：**注释承诺的函数 / 文件 / 机制，要么存在，要么标"未实现"。** */
/* **`lz2_check` 的带预算出口版本**（D2，2026-11）。
 *
 * 与 `lz2_check` 逐位相同的语义，只是多一个 `fuel_out`（可为 NULL）：
 *
 *     `*fuel_out` = 本次调用**之后**的剩余预算
 *
 * ## 为什么需要它
 *   `lz2_check` 的签名没有出口 ⇒ 调用者（`kernel_flow` 的 `spent`）
 *   **无法知道**一次 check 花了多少预算。`[实测]` 5 次 check 之后
 *   `spent` 恒为 0（而 `infer` 那条路能报）。
 *
 * ## 为什么不改 `lz2_check` 的签名
 *   它已经有十几个调用者（`tests/` + `infer.c` 内部）。加一个**兄弟函数**
 *   是零破坏的；改签名会让每一处调用点都要动，而它们**都不需要**这个出口。
 *   ⇒ "能力按需加在**新名字**上"（DUP-AUDIT 终审一：一个接口只做一件事）。 */
lz2_verdict lz2_check_fuel(lz2_arena     *a,
                           const lz2_env *env,
                           lz2_theta     *th,
                           lz2_delta     *delta,
                           lz2_fuel       fuel_io,
                           lz2_term       t,
                           lz2_term       T,
                           lz2_fuel      *fuel_out);

lz2_verdict lz2_check(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_theta     *th,
                      lz2_delta     *delta,
                      lz2_fuel       fuel_io,
                      lz2_term       t,
                      lz2_term       T);

/* K-4.8 的判据：**判 T 的类型是不是 Prop**，不是判 T 是不是 Prop。
 *
 * 这是 R-PI 的前提，也是 D-3 要求的「具名判据、只此一处」。
 *
 * **这个函数是 M4 需要的唯一东西**（见下方关于依赖方向的说明）。 */
lz2_verdict lz2_is_prop(lz2_arena     *a,
                        const lz2_env *env,
                        lz2_theta     *th,
                        lz2_delta     *delta,
                        lz2_fuel       fuel_io,
                        lz2_term       T,
                        int           *out_is_prop);

/* ------------------------------------------------------------------ */
/* 构造子实参的**逐位**检查（CIC-B4：补 H-B3-4 的缺口）                */
/* ------------------------------------------------------------------ */
/* 按**顺序**检查 `args[0..nargs-1]` 是否落在签名 `sig` 的前 `nargs` 层域上。
 *
 * ============================================================================
 * ★ Q1 为什么是「把前 j 个实参**代进**第 j 层域」（而不是 lift/lower）
 * ============================================================================
 *
 * `sig` 是 `Pi(x0:T0). … Pi(xk:Tk). R`（B1-R2），而 `args` 是**外部视角**的项。
 * 两个视角之间的墙**只能靠代换穿过**：
 *
 *     T0                 在 Θ 里**本来就是外部视角** ⇒ 逐字比较
 *     Tj (j ≥ 1)         引用了 x0..x(j-1) ⇒ 先在 Θ 里推入前 j 个实参，得到
 *                        Tj' = lift(Tj, j)（在扩展视角下、且**不再引用** x̄），
 *                        再 `lift(infer(args[j]), j)` ⇒ 两边同一视角、都没有 x̄
 *                        ⇒ 可以比
 *
 *   (a) **lower 域**：Tj 降到外部视角后会出现"引用 x̄"的自由 Var，
 *       而 x̄ 在外部**没有名字** ⇒ 必须代换。⇒ (a) 不是另一条路，它是 (c) 的别名。
 *   (b) **lift 实参**：args[j] 的 Var 指向外部绑定，lift 让它们指错层 ⇒ **错**。
 *   (c) **代入**：就是上面第 2 步。`lz2_subst_var` 是那条代换的唯一实现。
 *
 * ⚠ 为什么第 2 步**只代入实参**、**不**再 `lower`：第 2 步里
 *   `lift(infer(args[j]), j)` 已经把它换到 `saved + j` 的视角，而
 *   `lift(Tj, j)` 在**同一**视角 ⇒ 两边的 x̄ **编号相同** ⇒ 代入
 *   `subst_var(·, j, rev(args[0..j-1]))` 把两边同时消掉。`[实测]` 探针：
 *   `whnf(Var i)` 对 `fvar` **停住**（Lean 的 whnf 语义），所以
 *   `infer(Var i)` = `lz2_theta_lookup_ex(th, i)`（在 saved 深度上）。
 *
 * ============================================================================
 * ★ CIC-B6：`infer(args[j])` 用的是**调用时刻**的 Θ，不是扩展后的
 * ============================================================================
 *
 * ```text
 * args 是**外部项**：`args[j]` 的 `Var i` 指**调用时刻** Θ 的第 i 层
 * （见本头文件的「调用者义务」）。
 * 而 j >= 1 时 Θ 已经扩展了 j 层（前面每轮都 push 了 infer 的结果）
 * ⇒ 若直接在扩展后的 Θ 上 infer，`Var i` 会被读成"刚 push 的第 i 个实参类型"
 *   ⇒ 第 j >= 1 层恒真 ⇒ **假 YES**。
 * ⇒ `argcheck.c` 的 ② 先 `pop_to(saved)`、infer，再 ②' 把前 j 层**重推**
 *   回去（`ac_repush_prefix`，数据来源是调用者记下的那些 push_ex 输入）。
 * ```
 *
 * ⇒ 两个错误方向（各修一半都错）：
 *      · "lift 实参 + 扩展 Θ"    编号错（双重 +j）⇒ BAD_DEBRUIJN
 *      · "不 lift + 扩展 Θ"      Θ 错（读成刚 push 的类型）⇒ 假 YES
 *   正确：**编号不动、Θ 回到 saved**。
 *
 * ============================================================================
 * ★ 失败方向（硬约束 ④）
 * ============================================================================
 *
 *   相等            ⇒ YES
 *   明确不等        ⇒ `LZ_E_STUCK`（本文件与 `inf_app` 同一条约定：类型错）
 *   判不了 / 签名不够 / 资源 ⇒ **INC 原样传出**，`*out_used` 报告检查到第几个
 *   **任何情况下都不返回假 YES**：`YES` 只在每一层都 `YES` 时出现，
 *   且 `*out_used` 必须等于 `min(nargs, 签名层数)`。
 *
 * ⚠ **类别守卫（本设施最要紧的一条）**：比较只在"两边都是**类型**"时有意义。
 *   `args[j]` 若自己就是宇宙、或签名第 j 层域是 `Pi`/`Lam`/`Ind`/`Case`/`Fix`
 *   ⇒ 那是拿"类型"去对"类型的类型" ⇒ **INC + `LZ2_CUT_LEVEL`**（不猜），
 *   **不是** STUCK。少了这条守卫，`Construct(Vec, cons, [Type0, Nat, Nat, …])`
 *   会给出 STUCK（把"我不该判"说成"你错了"）。`[实测]` 见
 *   `tests/kernel2/test_theta_args.c` 组 E。
 *
 * ============================================================================
 * ★ Q2 pop 与「只增不减」（Θ-1）怎么共存
 * ============================================================================
 *
 *   Θ-1 说的是**看不见的回退**：不能在递归返回后假装忘了绑定还在、
 *   又让外层继续把新绑定写进同一格（那会让 Θ-2 的"无别名"一起破）。
 *   本函数用的是与 `inf_pi` / `inf_lam` / `inf_walk_sig` **同一个**协议：
 *
 *       saved = depth   →  n 次 push_ex  →  **一个出口**上 pop_to(saved)
 *
 *   · 可见性：`lz2_theta_depth` 在返回后**必然**回到 `saved`
 *   · 不复用：push 不覆盖 `saved` 及以下（`push_ex` 只写 `types[sp]`）
 *   ⇒ 这是"栈帧"，不是"回退到被修改过的上下文"。
 *
 * ⚠ **无条件 pop**：所有出口（YES / STUCK / INC）都经过函数末尾**唯一**的那次
 *   `lz2_theta_pop_to`。**没有**提前 return —— 本设施让"忘了 pop"在结构上写不出来。
 *
 * ⚠ 失败时**不回滚 arena**：这里不是事务。`lz2_theta` 只存句柄，
 *   被 lift 出来的那些项属于 arena、被遗忘即可（与 `inf_pi` 同一条做法）。
 *
 * ============================================================================
 * ★ 调用者义务（**必须是内部**视角的项）
 * ============================================================================
 *
 *   `sig` 与 `args` 全部由调用者在**调用时刻的 Θ** 下解释。
 *   `infer_construct`（`infer.c`）在调用它之前先把签名链 `lift(total_depth)`
 *   到外部视角 —— 那一步在**内核内部**，因为 `sig` 在 arena 里是外部的。
 *   公开入口**不做**那个 lift：擅自 lift 会让"调用者已经对齐好"的情形双重错位。
 *
 * 边界（诚实登记）：
 *   · `nargs > LZ2_SIG_STACK_ARGS` ⇒ `LZ_E_ARENA_FULL`（与 `sig.h` 的 H-B2-1 同一条边界）
 *   · 签名链比 `nargs` 短 ⇒ 检查到链尾，`*out_used` < `nargs`，返回 **YES**（不崩）
 *   · 签名链在 `nargs` 之内就断了、某项不是 `Pi` ⇒ **与上一条同一个结果**：停在链尾，
 *     `*out_used` < `nargs`，返 **YES**。审核 #433 的 D5 指出旧文字说 `LZ_E_BAD_REF`，与代码
 *     （与 `test_theta_args` 组 C、与产品调用方 `infer.c:2047` 的 `used != nargs` 检查）**矛盾**。
 *     代码是既定行为 ⇒ 改的是这句话。**调用方必须自己比较 `used != nargs`**。 */
lz2_verdict lz2_check_args_against_sig(lz2_arena     *a,
                                       const lz2_env *env,
                                       lz2_theta     *th,
                                       lz2_delta     *delta,
                                       lz2_fuel       fuel_io,
                                       lz2_term       sig,
                                       const lz2_term *args,
                                       uint32_t       nargs,
                                       uint32_t      *out_used);

#endif /* LZ2_INFER_H */

/* ★ **T3（2026-11-13）**：本文件原来在守卫**外面**追加了一段
 *「测试钩子」声明（`lz2_test_case_matches` / `lz2_test_fix_wf_align` /
 *`lz2_test_inf_fix_wf_align` / `_calls()` / `_kind()`）。
 *
 * 那五个入口的**实现**与声明现在都在独立模块 `testif.h` / `testif.c`
 *（KERNEL.md §7A.1 的 MX_TI）：它们整段在 `#ifdef LZ2_TEST_BUILD` 里，
 *用测试的 `#include "testif.h"`。
 *
 * 为什么不在本文件给一个转发声明：那会让
 *   ① `infer.h`（产品接口）导入一个只在测试构建里存在的模块名，
 *   ② `check_effect_names.py`（P-56）的定位变含糊——判据要能**指向唯一**一个实现位置。
 * ⇒ 一个声明只在一个头里（P-47.1）。 */
