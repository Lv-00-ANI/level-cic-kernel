/* whnf.h -- weak head normal form, and the environment the reducer consults.
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   lz2_whnf reduces a term until its HEAD is in normal form, and stops there. "Head"
 *   means the outermost node only: the arguments of an application are left alone, and
 *   the body of a lambda is left alone. That is exactly as much reduction as the
 *   conversion checker needs, and no more.
 *
 *   Reduction rules applied here are the four that can fire on a head:
 *
 *       beta    (\x. b) a          -> b[x := a]         one or more arguments at once
 *       delta   Const c            -> its body         only if the environment has one
 *       zeta    let x := v in b    -> b[x := v]
 *       iota    Case (Ctor i ...)  -> the matching branch
 *
 *   Anything else is already a head normal form: sorts, variables, parameters, lambdas
 *   whose head is a lambda, applications whose head is a variable, and constants the
 *   environment declines to unfold.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   Full normalisation. This function does not descend into arguments or bodies; a
 *   caller that needs a normal form must traverse the structure itself.
 *
 *   Termination by itself. The number of steps is bounded by the budget passed in
 *   lz2_fuel, and running out yields INC rather than a wrong answer. The kernel's
 *   soundness does not rest on this function terminating; it rests on callers treating
 *   INC as "undecided".
 *
 * THE ONE INVARIANT THAT MATTERS
 *
 *   No existing node is ever modified. Substitution allocates new nodes; the input term
 *   keeps its handle and its contents. Consequently:
 *
 *     - "the result has the same handle as the input" means no rule fired;
 *     - two callers may hold the same term without coordinating, because neither can
 *       observe a change made by the other.
 *
 * RELATIONSHIP TO NEIGHBOURS
 *
 *   Depends on term.h. Called by conv.h and infer.h. The environment is a set of
 *   callbacks, so this module never reaches into the object layer directly: the only
 *   way a constant acquires a body is through the caller's get_body hook.
 *
 *   A get_body hook that answers "missing" is NOT silently ignored. A constant that the
 *   environment cannot resolve is reported as LZ_E_BAD_REF, because treating it as
 *   opaque would make a reference to a non-existent constant look like a legitimate
 *   opaque constant.
 */
#ifndef LZ2_WHNF_H
#define LZ2_WHNF_H

#include "term.h"
#include "whnf_cache.h"

/* A node-count bound kept for callers that still want one.
 *
 * Not used by this module's decision path. It is derived from the slot capacity of
 * lz2_struct_eq rather than written as a literal: an earlier version hardcoded a
 * literal together with a stated budget, the budget later changed, and the bound
 * silently went stale -- with the failure direction pointing the wrong way (terms that
 * could not be compared were treated as definitely different).
 *
 * See lz2_struct_eq_decided in term.h for the mechanism that replaced it. */
#define LZ2_WHNF_EQ_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))
_Static_assert((LZ2_MAX_TERM_STR_CAP) >= 2u,
               "LZ2_WHNF_EQ_NODES must leave at least one slot of headroom for struct_eq");
#include "level.h"

/* ------------------------------------------------------------------ */
/* 对象层回调（**GAP-1：四个**）                                        */
/* ------------------------------------------------------------------ */

/* GAP-2：查体必须三态 */
typedef enum {
    LZ2_LOOKUP_OK      = 0,   /* 有体 */
    LZ2_LOOKUP_NO_BODY = 1,   /* 有常量但无体（opaque / assume / 只有签名） */
    LZ2_LOOKUP_MISSING = 2    /* **无此常量** ⇒ 必须报 E-BAD_REF */
} lz2_lookup;

typedef struct lz2_env {
    /* GAP-1-1：常量的**类型**（infer(Const) 需要） */
    lz2_lookup (*get_type)(void *ctx, uint32_t obj, lz2_term *out);

    /* GAP-1-2：常量的**体**（whnf 的 δ 需要）。三态，见 LZ2_LOOKUP_* */
    lz2_lookup (*get_body)(void *ctx, uint32_t obj, lz2_term *out);

    /* GAP-1-3：是否可展开（derive 的结果，**必须是纯函数**，DIS-1） */
    int        (*is_transparent)(void *ctx, uint32_t obj);

    /* GAP-1-4：声明的高度（良基序用；不参与 whnf） */
    uint32_t   (*get_height)(void *ctx, uint32_t obj);

    void *ctx;
} lz2_env;

/* ------------------------------------------------------------------ */
/* Δ 集合与 fuel                                                       */
/* ------------------------------------------------------------------ */

/* Δ：本次调用内已展开的常量（K-3.3 的 R-δ-ONCE）。
 *
 * **K-3.5：调用结束即丢弃** —— 所以 Δ 属于**一次调用**，不是内核状态。
 * 旧实现把 Δ 挂在 conv_ctx 上跨调用不清零（S-03）。 */
typedef struct lz2_delta {
    uint32_t *ids;
    uint32_t  cap;
    uint32_t  n;
} lz2_delta;

void      lz2_delta_init(lz2_delta *d, uint32_t *buf, uint32_t cap);
void      lz2_delta_clear(lz2_delta *d);
int       lz2_delta_has(const lz2_delta *d, uint32_t obj);
lz2_err   lz2_delta_add(lz2_delta *d, uint32_t obj);

/* 归约预算。**不是语义**（K-3.6）。 */
typedef struct lz2_fuel {
    uint32_t red;    /* 总归约步数 */
    uint32_t depth;  /* 栈深（走 instantiate 时用） */
} lz2_fuel;

lz2_fuel lz2_fuel_default(void);

/* ------------------------------------------------------------------ */
/* whnf                                                               */
/* ------------------------------------------------------------------ */

/* 弱头归约。
 *
 * **K-3.6b**：超预算返回 INC（带 Cut），**不是错误码**。
 * **K-3.8**：超预算**不得**乐观返回 YES。
 *
 * ## 这里曾经有一个"进入感受器"—— 已删（VIS-03 步 B3）
 *
 * 修前这里还有一个只有两个取值的枚举（"判等用的可见集" / "判型用的可见集"）。
 * 它本身就是 K-4.7 明文禁止的形状（"整体可见 / 整体不可见"的二元开关）——
 * 后来它被换成位集，位集又被 540 格穷举证伪。
 *
 * **⇒ 现在归约没有"感受器"这个参数**：只由 `allow_delta` 决定，
 *   而 `allow_delta` 不是一个参数，是**三个具名入口的选择**（见本文件下方）。
 *
 * ## 为什么"五个面"里一个都不在类型里（诚实边界，保留原论证）
 *
 * KERNEL.md 原文列了五个面：面 1 ProofBody / 面 2 TypeBody /
 * 面 3 StrongReduction / 面 4 Conv / 面 5 Down。
 *
 *   面 1 ProofBody  管「体是否进入产物」（audit / 提取 / 打印）
 *     ⇒ `src/kernel2` 下 audit / extract / dump / ProofBody 全部 **0 命中**
 *     ⇒ **没有消费者**
 *
 *   面 5 Down       管「能否被下层展开」（跨模块 / 跨声明点的可见性闭包）
 *     ⇒ 本仓的 `lz2_env`（GAP-1）只有 get_type / get_body / is_transparent /
 *       get_height ⇒ **没有"下层"这个概念**
 *     ⇒ **没有消费者**
 *     ⚠ `lz2_lower`（subst.h:68-84）是 de Bruijn 的**降层**（lift 的逆），
 *       与面 5 毫无关系 —— 这是一个**同名陷阱**，不要混。
 *
 *   面 2 / 面 3 / 面 4  归约上有消费者，但**彼此不可区分**：
 *     test_faces_equiv 的 540 格（面间差异 0 处）+ 62/62 红探针
 *     ⇒ `(vis & face)` 对三个面完全对称 ⇒ 三个位 = 一个布尔量。
 *
 * ⇒ 五面里两个没有对象、三个不可区分 ⇒ **一个都不进类型**，
 *   改用"三个具名入口"表达（KENREL.md §4.3 的 K-4.6' / K-4.7'）。
 *   ⚠ 去掉的那份实现**曾经是**下面的位布局 + 5 条 `#error`；它们
 *   一并删除，不是保留为兼容层 —— 一个恒真的闸门不是"控制"，是"装饰"（P-53）。 */

/* 位布局：**空**（VIS-03 步 B3 删除）。原处是六个位宏 + 两组"全部/空"宏。
 *
 * 它们唯一的读者是 whnf.c 的 `(vis & face)` 闸门；闸门已随 540 格一起删除。
 * 留下的**唯一事实**：归约只有 `allow_delta` 一个布尔量（K-4.6'）。 */

/* 编译期断言：**空**（VIS-03 步 B3 删除，共 5 条 `#error` 中的 3 条在这里）。
 *
 * 它们钉的是"位布局恰好三位、且就是面 2/3/4"。位集删除后没有位布局可钉。
 *
 * ⚠ **删掉的是"位布局守卫"，不是"位集不许复活"这个性质**：
 *   后者现在是**两条**判据 ——
 *     · check_dup.py 的登记（`whnf.h 内不得出现位集符号`，文件级 grep）
 *     · test_whnf_entrypoints 的 (X2)（运行时读本文件全文，不依赖宏表）
 *   ⇒ 性质有人守，而且守得更紧（旧断言只能看见"值不对"，
 *     看不见"有人又写回一个同名的东西"）。 */

/* ⚠ **XA2-01 的语义变更（保留结论，删掉"面"的说法）**：
 *
 * "裸 `Const` 在开 δ 时**必须**展开"这条语义**仍在**，而且是 conv 正确性的前提
 * （修前它只在 `App(Const c, …)` 形态上成立，于是 `conv(c, body(c))` 永远 NO）。
 * 修完之后它由 `allow_delta` **单独**决定 —— 不再有"它在这一面可见"这层条件。
 *
 * 这与"弱头归约不展开裸常量"不冲突：`allow_delta == 0` 的那条路仍然是 `break`，
 * 也就是 Lean `whnf_core` 对 `Const` 直接 return 的那个语义。
 * 见 `src/kernel2/whnf.c` 快路径处的长注释与 `tests/kernel2/test_regress_round2.c`。 */

/* 拼可见集的宏与它的函数：**空**（VIS-03 步 B3 删除）。
 *
 * 修前这里有一个宏和一个函数，把一串"面"拼成一个位集，还有"三个面全部可见"
 * 的快捷写法。三者唯一的读者是那个收 face+vis 的旧入口（也已删除）。
 * ⇒ 没有位集 ⇒ 没有可拼的东西。`-Werror` 不会替我们
 *    发现这类残留 —— 它们是**死代码而非死宏**，必须主动删。
 */

/* 旧入口 `lz2_whnf_vis`：**已删除**（VIS-03 步 B3）。
 *
 * 修前它是"本模块的正门"，收 `face` 与 `vis` 两个参数。而 `face` 与 `vis`
 * 在**所有**真实调用下都被传成"同一个位 ⊆ 同一个位"，于是 `(vis & face)` 恒真。
 * ⇒ 两个参数从未产生过任何可观测差异（540 格，见 KERNEL.md §4.3）。
 *
 * ⇒ 归约的门现在只有三个**具名**入口，见下。 */

/* ================================================================== */
/* 三个**具名入口**（VIS-01 步 A / REFERENCE-KOKA-ANDROMEDA §1.2.4 候选 B） */
/* ================================================================== */
/*
 * ## 为什么要它们（实测，不是意见）
 *
 * `tests/kernel2/test_faces_equiv.c` 用 60 个项（六构造子全覆盖 + 10 步 ε 链
 * + 自引用常量 + opaque + NO_BODY + MISSING + 5 元应用串）× 面 2/3/4 ×
 * {单元素 vis / 全集 / 空集} = **540 格**穷举，结论：
 *
 *     面间差异 = **0 处**；单元素 vis 与全集在同一下差异 = 0；
 *     KAPPA 与 NU 在 60/60 项上结果相同。
 *     而把 face 与 vis 故意错配 ⇒ **62/62 格全部命中差异**（测试有效）。
 *
 * ⇒ **`(vis & face)` 对三个面完全对称**（`EXTERNAL-REVIEW-ROUND3.md:943`
 *   早就说过）。三个位在语义上就是**一个布尔量**：
 *
 *     常量 c 在这一面可见  ⟺  `(vis & face) != 0`
 *                          ⟺  `vis != 0 && face != 0`（在两个真实读者下）
 *
 * ⇒ 位集 + `face` 参数 + 变参拼装宏 + 编译期断言一起，
 *   是**一个开关戴了三个名字**。REFERENCE-KOKA-ANDROMEDA 的叫法：
 *   「假的效应系统」——它会对审查者**显示**出"已经处理了五个面"。
 *
 *   ⚠ **VIS-03 步 B3：上面这些东西已经全部从本文件删掉了**，
 *     这一段保留为"为什么删"的证据。现在没有位集可误用。
 *
 * ## 这三个入口的差异是**真实的**，而且只有三种
 *
 *     入口                  δ 允许？
 *     lz2_whnf_typing        是     ← 面 2 的读者（isProp / 判型）
 *     lz2_whnf_conv          是     ← 面 4 的读者（判等）
 *     lz2_whnf_nodelta       否     ← 不展开（正性判据 K-5.5）
 *
 * `typing` 与 `conv` 今天**行为等价**（上面 540 格），但它们**不是同一个
 * 概念**：将来若真需要分开，缺口在这里，而**不在**位集里 —— 位集给不了
 * 任何 `typing`/`conv` 之间还不存在的东西，它只是把"它们相同"这件事
 * 写成了 7 个位宏。
 *
 * ## 它们**不**经过位集
 *
 * 三个函数都直接调 `whnf_impl(a, ops, ctx, allow_delta=1 或 0, ...)` 的
 * **新形态**。**步 B3 之后连兼容层也没有了**：那套位集类型已从本文件删除。
 * ⇒ 新代码永远不需要拼可见集、不需要选"哪一面" —— 因为已经没有这两样东西。
 *
 * ## 面 3（Strong）没有入口，这是**有意为之**
 *
 * 面 3（强归约）在 `src/` 下**零个归约读者**（只有合法性检查与注释）。
 * 540 格穷举表明：若给它一个入口，它的行为与 `typing`/`conv` **逐位相同**
 * ⇒ 那会再造一个"戴名字的开关"。⇒ **不给入口**；它若要有，必须先有
 * 一个**只有它能满足**的可观测差异（REFERENCE §4.1 的 (a) 判据）。 */
lz2_verdict lz2_whnf_typing(lz2_arena      *a,
                            const lz2_env  *env,
                            lz2_delta      *delta,
                            lz2_fuel        fuel_io,
                            lz2_term        t,
                            lz2_term       *out,
                            lz2_fuel       *fuel_out);

lz2_verdict lz2_whnf_conv(lz2_arena      *a,
                          const lz2_env  *env,
                          lz2_delta      *delta,
                          lz2_fuel        fuel_io,
                          lz2_term        t,
                          lz2_term       *out,
                          lz2_fuel       *fuel_out);

/* 第三个具名入口：**关 δ**。签名与上两个逐一对应，唯一的差别是
 * `whnf_named(..., allow_delta = 0, ...)`。
 *
 * 它存在的理由不是"少一个参数"，而是**可测性**：
 * 「有 env 且关 δ」这个组合，在步 A 之后只有一个无 env、无 Δ、无 fuel 出参的
 * 简化版 `lz2_whnf_no_delta`（本文件下方）。于是 test_red_coverage 的 (5c) 与
 * test_regress_round2 的 (1e)（"面不可见 ⇒ 不展开、不进 Δ"）只能靠位集通道
 * 传**空可见集**那条通道表达。位集删除后那两处**没有对应物**——
 * 覆盖会**真的减少**。⇒ 补齐本入口，让那两条断言迁到"第三扇门"上。 */
/* ★ **R756**：带记忆化的转换侧入口。
 * 除接受一块调用者提供的缓存表外，与 lz2_whnf_conv 逐字等价（cache == NULL时）。
 *
 * 缓存的**生存期必须等于一次判定**：键含 delta 的长度，而该长度在判定边界被清零。
 * 跨越一次清零的缓存会把上一次判定的结果用在这一次上。 */
lz2_verdict lz2_whnf_conv_cached(lz2_arena      *a,
                                 const lz2_env  *env,
                                 lz2_delta      *delta,
                                 lz2_fuel        fuel_io,
                                 lz2_term        t,
                                 lz2_term       *out,
                                 lz2_fuel       *fuel_out,
                                 lz2_whnf_cache *cache);

lz2_verdict lz2_whnf_nodelta(lz2_arena      *a,
                             const lz2_env  *env,
                             lz2_delta      *delta,
                             lz2_fuel        fuel_io,
                             lz2_term        t,
                             lz2_term       *out,
                             lz2_fuel       *fuel_out);

/* 旧过渡入口 `lz2_whnf`：**已删除**（VIS-03 步 B3）。
 *
 * 修前它收一个二元开关，再用 switch 把它映射成 `face` + `vis` 传给旧入口。
 * `infer` / `name_eval` / `conv` 的调用点已在步 A / VIS-02 全部迁到三个具名
 * 入口 ⇒ 本仓 `src/` 与 `tests/` 下**零个**调用点可留。
 *
 * ⇒ 它连同那个二元开关的枚举类型一起删除。**不留兼容层**：
 *   留一个"能编过但没人调"的入口，等于给下一个人一个更省事的选择。
 *
 * ⚠ 上面那段"两个值都比无条件 δ 更窄（单向收窄）"的说法也随之作废 ——
 *   它不是被推翻，而是**失去了指称对象**：现在只有"开 δ / 关 δ"两种模式。 */

/* 不展开 δ 的 whnf（用于正性模块的纯度判据 K-5.5）。
 *
 * **XA2-06**：按名字实现 —— 走 `allow_delta = 0` 的那条路，
 * **不是**靠 `Δ` 的容量为 0（那会让 δ 变成 `LZ_E_ARENA_FULL`）。
 * ⇒ 对任何可展开的裸常量都返回"停在常量上"，不返回错误。 */
lz2_verdict lz2_whnf_no_delta(lz2_arena *a, lz2_term t, lz2_term *out);

#endif /* LZ2_WHNF_H */

/* ============================================================================
 * REDUCTION PRECONDITION: the input must be a WELL-TYPED term (R160)
 * ============================================================================
 *
 * Every entry in this header (`lz2_whnf_typing` / `lz2_whnf_conv` /
 * `lz2_whnf_nodelta` / `lz2_whnf_no_delta`) ASSUMES `t` is well typed.
 * That is not a shortcut: it is the standard CIC kernel division of labour.
 * The type checker (`infer.c`) rejects bad terms; the reducer is correct on
 * good ones. Coq's cbv/lazy and Lean's whnf make the same assumption.
 *
 * ## Three KNOWN out-of-domain shapes (undefined, not bugs)
 *
 * `[R155 audit]` measured these; all three are reachable ONLY from an entry
 * that does not type check (`infer` returns INC/STUCK for every one of them):
 *
 *   (1) OVER-application   `Case(mot, ((S O) O), brs)`
 *         => the extra argument is applied to the branch => a meaningless App.
 *   (2) UNDER-application  `Case(mot, S, brs)`  (S not applied)
 *         => `na = 0` => the whole `Case` collapses to the branch itself (a Lam).
 *   (3) CROSS-inductive    `Case(Nat motive, OtherInd ctor, Nat branches)`
 *         => takes Nat's branch, which does not apply to OtherInd.
 *
 * ## Why the reducer cannot close them (three attempts, all measured)
 *
 * (1)(2) need the constructor's ARITY `n_binds`. A `Construct` node stores only
 * `ind` (a handle); `[R159 measured]` on the existing fixtures that handle does
 * NOT lead to a usable ctors table, so the signature (hence the arity) is not
 * recoverable from the term.
 * (3) needs an INDUCTIVE IDENTITY on the `Case` node; it has none.
 *
 * => All three are REPRESENTATION gaps (store an `n_binds`, or an inductive
 *    handle on `Case`), not reduction-algorithm mistakes. Until that
 *    representation changes, this header promises correctness only on
 *    well-typed terms.
 *
 * NOTE: this is NOT a claim that they are fixed. It is a BOUNDARY: out-of-domain
 * behaviour is undefined, but it must still NOT CRASH (the R157 `fuel.depth`
 * guard exists for exactly that). To define them properly, change the
 * representation first -- and write the criterion BEFORE the change.
 */