/* whnf.c -- weak head normal form.
 *
 * WHAT THIS MODULE DOES
 *
 *   Reduces a term until its head is in normal form, and stops there. Arguments and
 *   abstraction bodies are left untouched, because that is exactly as much reduction as
 *   the conversion checker needs.
 *
 *   Four rules can fire on a head: beta, delta, zeta, iota. Everything else is already
 *   a head normal form.
 *
 * SHAPE OF THE LOOP
 *
 *   A head loop, not a recursion. A term is decomposed into its application spine, the
 *   head is reduced, and the spine is rebuilt. This shape is what makes "reduce to whnf"
 *   cost time proportional to the spine rather than to the whole term.
 *
 *   Beta eliminates several lambdas at once and substitutes in a batch. Handling one
 *   lambda per step is simpler to write and wrong in an observable way: a spine of the
 *   form App(App(Lam, a), b) would come back only partly reduced. One call must consume
 *   the whole spine.
 *
 * SUBSTITUTION GOES THROUGH THE REWRITE ENGINE
 *
 *   There is no hand-written substitution here. Substitution is the one operation that
 *   must have a single implementation, because two implementations of it differ in
 *   exactly the corner cases -- shadowing, lifting, capture -- that are hardest to test.
 *   The rewrite engine is that single implementation; this file calls it.
 *
 * DELTA AND THE DELTA SET
 *
 *   Delta unfolding is not just a flag. Unfolding a constant records it in a set, so the
 *   same constant is not unfolded twice. That set is passed in by the caller and is
 *   shared across a judgment, which has two consequences worth stating:
 *
 *     - "more unfolding permitted" is not "more reduction". A larger set means fewer
 *       constants remain unfoldable, so it is a different reduction, not a deeper one.
 *     - a whnf result is only valid for the delta state it was computed under. This is
 *       why the memo table keys on the set's length.
 *
 * MISSING CONSTANTS ARE AN ERROR, NOT AN OPAQUE TERM
 *
 *   When the environment cannot resolve a constant, this file reports LZ_E_BAD_REF
 *   rather than treating the constant as opaque. The distinction matters: an opaque
 *   constant is a declaration the environment chose not to unfold, while a missing one
 *   is a reference to something that does not exist. Silently treating the second as the
 *   first makes a broken environment look like a working one.
 *
 * NO NODE IS EVER MODIFIED
 *
 *   Reduction allocates new nodes. The input keeps its handle and its contents, so "the
 *   result has the same handle" means no rule fired, and two callers may hold the same
 *   term without coordinating.
 */

#include "whnf.h"
#include "whnf_cache.h"
#include "rewrite.h"

#include <string.h>

/* ------------------------------------------------------------------ */
/* 两个表操作件（ι 与 ζ 共用 —— P-47.1）                                */
/* ------------------------------------------------------------------ */
/* ## 为什么它们在这里，而不在 `subst.c` 或 `term.c`
 *
 * `subst.c` **不是**"表操作"模块：它是"**离 binder 之后**的项改写"
 * （`lz2_subst_var` / `lz2_lift` / `lz2_lower`），**全部**由 de Bruijn 的
 * 位移语义定义。`term.c` 也**不是**：它是表示层（存取一个节点/一张表），
 * 而下面是**归约策略**（"把实参贴上去"是 ι/β/δ 共有的**组合动作**，
 * 不是表示层能回答的问题 —— 表示层不知道"一次归约是一步"）。
 *
 *     `arg_at`    在一张 arena 表里取第 i 个元素**并校验它是有效项**（纯读）
 *     `apply_args` 把 n 个项逐个 `lz2_app` 贴到一个头项上（纯写/分配）
 *
 * ⇒ 放在本文件是因为 **ι 与 β/δ 的"贴参数"是同一段**：
 *   一个执行 `apply_args(branch, args_of(construct))`，
 *   另一个执行 `apply_args(inst, 剩余参数)` —— **同一个组合动作**。
 *
 *  它们**不是**一份新的"代入"实现：代入仍然只有 `lz2_subst_var` 一处。
 *  **表视图**（"把一个表头当 `lz2_table` 读"）**不在这里** ——
 *   那是表示层的契约，已收敛到 `term.h` 的 `lz2_table_view`（CIC-A4 任务 4）。
 *   `arg_at` 收的**已经是** `lz2_table`，它不造视图。 */

/* 取 `t` 里面第 `i` 个**元素**（0-based，**正序**：0 = 最先 `lz2_fill` 的），
 * 并**校验它是有效项句柄**。
 *
 * 为什么不是"直接 `lz2_table_get`"：`lz2_table_get` 的契约是"表元的值是
 * 32 位"，**不保证它是有效句柄**（表是外部可构造的）。`arg_at` 多问一句
 * "它是不是本 arena 的项"，于是坏节点**在这里**被拒，而不是在下一个读者
 * 手里变成一个"看起来合法的句柄"（X-19 的形态）。
 *
 * `i` 越界 ⇒ `LZ_E_BAD_REF`（R2：不崩）。这就是 ι 的"`idx` 越界"判据 ——
 * `branches` 的长度是 arena 里**唯一**的真相，不在这里另存一份。 */
static lz2_err arg_at(const lz2_arena *a, lz2_table t, uint32_t i,
                      lz2_term *out) {
    uint32_t v = 0u;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = lz2_table_get(a, t, i, &v);
    if (e != LZ_OK) return e;
    if (v == LZ2_TERM_NONE || v > a->nterms) return LZ_E_BAD_REF;
    *out = v;
    return LZ_OK;
}

/* `head a[0] a[1] … a[n-1]`（**正序**：`args[0]` 是最外层的第一个实参）。
 *
 * 每一次 `lz2_app` 都可能失败（arena 满 / 深度超限）⇒ **必须**把错误传出去；
 * 静默返回"贴了一半"的项是 P0-8 的形态（P-51.4 的"静默降级"）。 */
static lz2_err apply_args(lz2_arena *a, lz2_term head,
                          const lz2_term *args, uint32_t n, lz2_term *out) {
    lz2_term cur = head;
    uint32_t i;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    for (i = 0u; i < n; i += 1u) {
        lz2_term nxt = LZ2_TERM_NONE;
        lz2_err e = lz2_app(a, cur, args[i], &nxt);
        if (e != LZ_OK) return e;
        cur = nxt;
    }
    *out = cur;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* Δ                                                                  */
/* ------------------------------------------------------------------ */

/*  四个原语**恢复 v1 的 NULL 守卫**。
 *
 * 若从 v1（`v1 的 src/kernel/reduce.c（五条守卫那一段）`）退化来的抄本：五条守卫全丢。审核实测：
 *   `add(NULL,·)` / `has(NULL,·)` / `clear(NULL)` / `init(NULL,·,·)` 均 **0xC0000005**；
 *   `init(&d,NULL,4)` 后 `add` 也崩（`ids=NULL` 被静默接受）；
 * 而最重要：它经**公开** `lz2_conv` 可达 —— `conv.c` 已明写 `delta != NULL` 的分支，
 * 即 **NULL Δ = 空 Δ 语义**，所以 `conv(Const7, Sort0, delta=NULL)` 崩溃是接口层的真缺陷。
 *
 * ⇒ 这里恢复守卫，且 **比 v1 多一条**：`ids == NULL` 也当空Δ（v1 只在 `init` 里把 cap 置 0）。 */
void lz2_delta_init(lz2_delta *d, uint32_t *buf, uint32_t cap) {
    if (d == NULL) return;
    d->ids = buf;
    d->cap = (buf == NULL) ? 0u : cap;
    d->n = 0u;
}

void lz2_delta_clear(lz2_delta *d) {
    if (d == NULL) return;
    d->n = 0u;
}

int lz2_delta_has(const lz2_delta *d, uint32_t obj) {
    uint32_t i;
    if (d == NULL || d->ids == NULL) return 0;      /* 无 Δ ⇒ 什么都没记下 */
    for (i = 0u; i < d->n; i += 1u) {
        if (d->ids[i] == obj) return 1;
    }
    return 0;
}

lz2_err lz2_delta_add(lz2_delta *d, uint32_t obj) {
    if (d == NULL || d->ids == NULL) return LZ_E_INTERNAL;
    if (d->n >= d->cap) return LZ_E_ARENA_FULL;
    d->ids[d->n] = obj;
    d->n += 1u;
    return LZ_OK;
}

lz2_fuel lz2_fuel_default(void) {
    lz2_fuel f;
    f.red = 100000u;
    f.depth = LZ2_MAX_STRUCT_DEPTH;
    return f;
}

/* ------------------------------------------------------------------ */
/* 代入：把 body 里索引为 [0, k) 的 Var 依次换成 args[0..k-1]           */
/* ------------------------------------------------------------------ */

/* 代入走 subst.c 的公开实现（D-3：全内核唯一一处）。
 * 若（src/kernel）把替换写在 reduce.c，infer 需要时只能再写一遍
 * —— 那是"同一语义两处实现"的来源之一。 */
#include "subst.h"
#define instantiate(a, body, k, args, out)  lz2_subst_var((a), (body), (k), (args), (out))

/* ------------------------------------------------------------------ */
/* 默认 env（什么都不展开）                                             */
/* ------------------------------------------------------------------ */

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

static int no_trans(void *c, uint32_t o) { (void)c; (void)o; return 0; }

/* ------------------------------------------------------------------ */
/* 旧「可见集」的位置：**空**                                          */
/* ------------------------------------------------------------------ */
/* 这里原来是拼可见集的函数（把一串"面"或成一个位集）。
 *
 * **它被删了，不是被搬走**（VIS-03 步 B2）：拼接函数只对"有多个面"这件事
 * 有意义，而 540 格穷举（test_faces_equiv）证明 `(vis & face)` 对三个面
 * 完全对称 —— 三个位在语义上就是**一个布尔量**。
 * ⇒ 一个用来拼"一个布尔量"的函数，是**装饰**（P-53）。
 * ⇒ 见 KERNEL.md §4.3 的 K-4.6'（三个具名入口，无可见面）。
 *
 * 判据：`whnf.h` 内不得再出现位集符号（check_dup.py 登记 + (X2) 运行时探针）。 */

/* ------------------------------------------------------------------ */
/* whnf 主循环                                                         */
/* ------------------------------------------------------------------ */

typedef struct {
    lz2_lookup (*get_type)(void *ctx, uint32_t obj, lz2_term *out);
    lz2_lookup (*get_body)(void *ctx, uint32_t obj, lz2_term *out);
    int        (*is_transparent)(void *ctx, uint32_t obj);
} whnf_ops;

/*  **引用完整性的唯一实现。
 *
 * 若两份**：① 查"循环当前的整个项"（裸 `Const` 走它），
 * ①' 查"这一轮真正要用的那个头部常量"（`App(Const c, …)` 走它）。
 * 两份的注释都写着同一句话（“GAP-2 / K-7.1b.2：引用不存在的常量必须报错”），
 * 而且已经**漂移过**：审核实测 `App(Const9, junk)` 在 `allow_delta=0` 下答 **YES**、
 * 在 `conv` 里答 **E-BAD_REF** —— 同一个项在两条路上得到不同答案。
 *
 * ⇒ 现在只有一个实现；两个调用点只差"查哪个节点"。
 * 它不能合并的部分是**返回的见证**（① 报 `cur`、①' 报 `head`）—— 那一点留在调用点。 */
static int ref_missing(const whnf_ops *ops, void *env_ctx, const struct lz2_tnode *nd)
{
    lz2_term bod = LZ2_TERM_NONE;

    return ops->get_body(env_ctx, nd->a, &bod) == LZ2_LOOKUP_MISSING;
}

/* 前置声明：**ι 要递归归约 `scrut`**，而递归的入口就是这个函数本身
 * （同一个 `ops` / 同一个 `allow_delta` / **同一份 Δ**）。
 * 为什么不另写一个"只归约 scrut 的"函数：那会是一份**第二套**归约语义
 * （P-47.1），而两者之间的任何一处差异都会变成"Case 里的子项和外面归约得不一样"。 */
static lz2_verdict whnf_impl(lz2_arena      *a,
                             const whnf_ops  *ops,
                             void           *env_ctx,
                             int             have_env,
                             int             allow_delta,
                             lz2_delta      *delta,
                             lz2_fuel        fuel_io,
                             lz2_term        t,
                             lz2_term       *out,
                             lz2_fuel       *fuel_out,
                             lz2_whnf_cache *cache);

static lz2_verdict whnf_impl(lz2_arena      *a,
                             const whnf_ops  *ops,
                             void           *env_ctx,
                             int             have_env,   /* 有对象层？⇒ ① 引用完整性生效 */
                             int             allow_delta,
                             lz2_delta      *delta,
                             lz2_fuel        fuel_io,
                             lz2_term        t,
                             lz2_term       *out,
                             lz2_fuel       *fuel_out,
                             lz2_whnf_cache *cache) {
    lz2_term cur = t;
    lz2_fuel fuel = fuel_io;
    uint32_t steps = 0u;

    if (a == NULL || out == NULL) return lz2_v_err(LZ_E_INTERNAL, t);

    for (;;) {
        const struct lz2_tnode *n = lz2_get(a, cur);

        if (n == NULL) return lz2_v_err(LZ_E_BAD_REF, cur);

        /* ====================================================================
         * ① 引用完整性：**无条件** —— 必须**先于**快路径
         * ====================================================================
         * 看到一个 `Const`，它**必须存在**。这与"这一次要不要展开它"是
         * **两件不同的事**，必须分开：
         *
         *     ① 引用完整性   无条件：c 存在吗？           ⇒ K-2.6 / K-7.1b.2
         *     ② 是否需要 δ   有条件：这一次允许展开吗？   ⇒ allow_delta
         *
         * **本轮缺陷（REFINT-01 修）**：VIS-02 的修法把 ① 挪出了 `allow_delta`
         * 闸门，但挪进的是**应用串循环内部** —— 于是它只覆盖
         * `App(Const c, …)`，**漏掉了裸 `Const c`**：裸常量在下面这条快路径上
         * 就 `break` 了，永远走不到那个检查。实测（`build/_refint_probe.c`）：
         *
         *     const  c(对象层 MISSING)
         *     conv    => INC + E-BAD_REF(17)  get_body 被调 1 次
         *     nodelta => YES                  get_body **一次都没被调**
         *              => 同一棵树，两个入口给出不同的合法性判断
         *
         * ⇒ ① 的唯一正确位置是**快路径之前**：这里 `allow_delta` 尚未参与任何
         *   判断，而 `cur` 正是本轮的头部项。
         *
         *  **只有 `MISSING` 才是"引用不存在"**（`whnf.h` 的三态）：
         *     LZ2_LOOKUP_OK       有体            ⇒ 合法
         *     LZ2_LOOKUP_NO_BODY  有常量但无体    ⇒ **合法**（opaque / assume /
         *                                           只有签名），只是不可展开
         *     LZ2_LOOKUP_MISSING  **无此常量**    ⇒ 必须报 E-BAD_REF
         *   ⇒ 把 NO_BODY 也当错误会让 opaque 无法通过 whnf。
         *
         *  **"没有对象层"的唯一判据是 `env == NULL`**（即 `have_env == 0`）。
         *
         *   `env != NULL` 但 `env->get_body == NULL` **不算**"没有对象层"：
         *   本文件第 399 行的 `env->get_body ? env->get_body : no_body` 已经
         *   规定了这个情形 —— **兜底成 `no_body`，而 `no_body` 恒回 `MISSING`**。
         *   ⇒ 那种 env 回答不了"这个常量存在吗"，而**它被要求回答**（它是
         *     一个具体的对象层 ctx，只是没装查体通道）。此时把 `MISSING`
         *     当"无此常量"报 E-BAD_REF 是对的：调用方装了 env 却拿不出表。
         *   ⇒ `test_whnf` 的 GAP-2 段正是按这个契约写的（`get_body = NULL`
         *     注释为"→ no_body：恒回 MISSING"，断言 E-BAD_REF）。
         *
         *   为什么要这么较真：若把 `get_body == NULL` 也当作"不查"，那么
         *   一个**漏装回调的 env** 就会把**所有**常量静默当合法 —— 那正是
         *   本轮要消灭的"安静成功"。⇒ 宁可在这里报错 exposed，也不要静默。
         *
         * **开销（Q1）**：`get_body` 是对象层回调，本仓实现均为 O(1) 直接下标
         * （`go[o]` / `tab[o]`）。每个**被访问到的** Const 至多 **1** 次；
         * `App(Const c, …)` 的头部会被 ① 与 ①' 各查一次（② 再查一次用于取体），
         * 即每个 redex 至多 3 次 O(1) —— 与 δ 展开本身相比可忽略。
         * ⇒ 关 δ 时新增 O(1) × 每个被访问的 Const，**不是** O(n) 全项遍历。 */
        if (have_env && n->tag == (uint8_t)LZ2_T_CONST && ref_missing(ops, env_ctx, n)) {
            /* **GAP-2 / K-7.1b.2**：引用不存在的常量必须报错，
             * 不能安静成功 —— **与 allow_delta 无关**。 */
            if (fuel_out) *fuel_out = fuel;
            return lz2_v_err(LZ_E_BAD_REF, cur);
        }

        /* 快路径：非 App 且**不满足 δ 前提**的裸项已是 whnf。
         *
         * ====================================================================
         *  XA2-01：**裸 Const 必须走到下面的 δ 闸门**
         * ====================================================================
         *
         * 修前这里是 `if (n->tag != LZ2_T_APP) break;`，注释写的是
         * "裸 Const 按 whnf 定义不展开（Lean: whnf_core 对 Const 直接 return）"。
         *
         * **那句话对 Lean 是真的**（`whnf_core` 的快路径对 Const 直接返回），
         * 但它**推不出**"本仓的 whnf 也不该展开裸 Const"：
         *
         *   ① 本仓的 whnf 有**两个**入口语义（`whnf.h:211` 的 K-4.6 承诺）：
         *      常量 c 在这一面可见 ⇔ `vis` 含该位 **且** 对象层说 c 可展开。
         *      这条承诺**没有**"仅当 c 带参数"的限定。
         *   ② `conv` 需要的正是这个（面 4）：没有 δ，`check(id : c)` 里
         *      `infer(id) = Π(x:Prop).Prop` 与 `whnf(c) = c` 永远不相等
         *      ⇒ **假 NO**（`lz2_check` 因此有系统性假否定）。
         *   ③ 弱头归约的"裸常量是 whnf"在**别的读者**（面 2 / 面 3）下仍然成立：
         *      它们的 `vis` 里没有面 4 的位，走的就是下面的 `break`。
         *
         * ⇒ 快路径的判据从"是不是 App"精确化成
         *   "是不是 App **或** 是不是一个'可展开'的常量"。
         *   `allow_delta == 0`（`lz2_whnf_nodelta` / `lz2_whnf_no_delta` 与
         *   `env == NULL`）时**两者都不成立** ⇒ 与修前逐位相同。
         *
         *  **VIS-03 步 B2：`vis`/`face` 已从本函数删除**（K-4.6'）。
         *   修前的条件是 `allow_delta && (vis & face) != 0`；而 540 格穷举
         *   证明后者在**所有**真实入口下恒真 ⇒ 它对行为**从未**有过贡献，
         *   删掉它是**逐位等价**，不是放松。
         *   ⇒ 剩下的唯一开关是 `allow_delta`（K-4.6'："差异只有 allow_delta"）。
         *
         *  不许把这条改成"裸 Const 一律展开"：那会把 (1e)/(D3)/(B4) 三条
         *   负向断言连同 opaque 的语义一起丢掉。
         *
         * ====================================================================
         *  CIC-A4：快路径**再多两个"有归约规则"的形状** —— `LetIn` / `Case`
         * ====================================================================
         *
         * 修前只有 `App` 与"可展开的裸 Const"能过这条闸门 ⇒ `LetIn` / `Case`
         * 与 `Ind` / `Construct` / `Fix` 一起**一律 `break`**（安全但无计算）。
         * 现在六条归约里多出两条（`β/δ/η` + **ι/ζ**）：
         *
         *     ζ   `LetIn(ty, val, bod)`  →  `bod[x := val]`      ← 有 val/bod 就能走
         *     ι   `Case(_, scrut, br)`   →  `br[idx] args…`      ← 要先看 scrut 归约成什么
         *
         * ⇒ **它们必须进循环**，否则下面两个 `case` 永远不可达。
         *   `Ind` / `Construct` / `Fix` **不进**：它们**没有**归约规则（whnf 上
         *   就是"停在原处"），让它们进循环只会白白消耗 `steps`。
         *
         *  **它们不受 `allow_delta` 约束**（`allow_delta` 只管"常量能否展开"）：
         *   `lz2_whnf_nodelta` 也必须做 ι/ζ —— 否则"关 δ"会顺手关掉归纳计算，
         *   而那是**两件不同的事**（与 ① 引用完整性的分家同理）。 */
        if (n->tag != (uint8_t)LZ2_T_APP &&
            n->tag != (uint8_t)LZ2_T_LETIN &&
            n->tag != (uint8_t)LZ2_T_CASE &&
            !(n->tag == (uint8_t)LZ2_T_CONST && allow_delta)) {
            /* 
             *  **这里没有 ε 例外**：`LetIn` / `Case` **一律**进循环，
             *   由下面的分支自己决定"能不能归约"。
             *
             * 【实测踩过的一条错路】我一度在这里加过"scrut 已经不会变 ⇒ `break`"
             * 的快路径（`case_is_stuck`）。它把一个**伪**条件当成了判据：
             * 判据必须回答"**这一轮会不会真的少做事**"，而 `Case(_, Var 0, _)`
             * 进循环之后的行为是"**递归**归约 scrut（返回自己）+ 发现不是构造子
             * + 停在 `cur`"—— 结果与 `break` **逐位相同**，但**路径**不同。
             *
             * 而那次实验真实地暴露了代价：`case_is_stuck` 返回 1 时
             * `Case(_, Var 0, _)` 走 `break`，`*out = cur` —— 看起来没错；
             * 但在 `let d := C0 in Case(_, d, _)` 这条链上，ζ 把 `Var 0` 换成
             * `C0` 之后**本应**继续做 ι，而快路径把它判成"stuck" ⇒ 停住 ⇒
             * **静默少归约一步**。⇒ 判据越接近实现，越容易**只**对一半输入正确
             * （P-51.4 的"名字是断言"）。
             *
             * ⇒ 现在**删掉它**：唯一来源是 `break`（真・不可归约的写法）
             *   与下面两条分支（ι / ζ）。少了"分类"这层，就没有"分类错"这回事。 */
            break;
        }

        if (steps >= fuel.red) {
            /* **K-3.6b / K-3.8**：超预算是 Inconclusive，不是 Yes */
            if (fuel_out) *fuel_out = fuel;
            return lz2_v_inc(LZ2_CUT_FUEL, cur);
        }

        /* ------------------------------------------------------------------
         * ζ：`LetIn(ty, val, bod)` → `bod[0 := val]`
         * ------------------------------------------------------------------
         * **代入的是 1 个变量、位置是 0**，与 β 的"重贴实参"是**同一个操作**
         * （`lz2_subst_var(体, 1, 实参表)`）⇒ 这里只是"实参表"的来源不同：
         *
         *     β  : 实参来自**应用串**（`args`，从外面剥下来）
         *     ζ  : 实参来自**节点字段**（`n->b`，就地一个）
         *
         * 于是下面这段与 β 分支共用**两个**件：`lz2_subst_var`（代入，唯一实现）
         * 与 `apply_args`（重贴剩余参数，见本文件顶部）。**没有**第二份代入。
         *
         *  **`ty` 不参与归约**：`LetIn` 的计算规则只有一条
         *   （`let x : T := v in b  ≡  b[x := v]`），`T` 是**从属类型标注**，
         *   它既不进入结果、也不被检查（检查是 `infer` 的事）。
         *   ⇒ 这里**不读** `n->a`。读它会让"改了一个无关字段"改变归约结果，
         *     而那正是 P-51.4 的"名字是断言、断言是假的"形态。
         *
         *  **`bod` 里没有 `Var 0` 也要代入**：`lz2_subst_var` 对
         *   "不命中"的变量做的是**降 1**（`v >= k` ⇒ `Var(v-k)`）—— 这不是
         *   "什么都没发生"，而是**离开一层绑定**。⇒ 归约**必须**执行到底，
         *   否则 `LetIn` 消失之后外层变量会整体错位一层（静默算错，不是报错）。
         *   判据：`test_reduce_iota_zeta` 的 ζ-2（`bod` 不用 `x`，结果是 `bod`
         *   **的降 1 版**）。 */
        if (n->tag == (uint8_t)LZ2_T_LETIN) {
            lz2_term val = LZ2_TERM_NONE;
            lz2_term bod = LZ2_TERM_NONE;
            lz2_term inst = LZ2_TERM_NONE;
            lz2_err ez;

            /*  **必须先取 `val`，再取 `bod`** —— 而且两个都必须在这里取。
             *
             * `lz2_subst_var` 内部会 `lz2_rewrite`，而 rewrite **分配新节点**
             * （`lz2_lam` / `lz2_letin` …）⇒ `a->terms` 可能**被重分配**
             * （`lz2_alloc` 扩容时）。**句柄是下标，不是指针** ⇒ 句柄本身
             * 仍然有效；但如果先取 `bod`、再在两者之间插入任何一次 rewrite，
             * 那么"用旧句柄 + 新 arena"是安全的，**反过来**（缓存 `const` 节点指针）
             * 才是危险的 —— 本函数用的是 `lz2_get` 的**返回指针**，所以
             * **绝不能在 rewrite 之后继续用 `n`**。
             *
             * 实测 这条纪律在 `lz2_try_letin_*` 上是安全的（它们每次都
             * 重新 `lz2_get`）。真正踩到的坑在别处：我一度把 `val` / `bod`
             * 的取法写成"用 `n->b` / `n->c` **在 rewrite 之后**"——
             * 那会读到**已被覆盖**的节点（arena 扩容 + 句柄复用）。
             * ⇒ 纪律：**一次取完字段，之后只用句柄**。 */
            ez = lz2_try_letin_val(a, cur, &val);
            if (ez != LZ_OK) {
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_err(ez, cur);
            }
            ez = lz2_try_letin_bod(a, cur, &bod);
            if (ez != LZ_OK) {
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_err(ez, cur);
            }
            /*  `n` **从这里开始不再使用**：`lz2_subst_var` 会分配节点，
             *   `n` 指向的 `a->terms` 段可能已经搬走。 */
            (void)n;

            /* **与 β 同一个代入**：1 个变量、位置 0、实参表只有一个元素。
             * （`instantiate` 的 args 是 Lean 的 rev 顺序；k == 1 时正序 =
             *   倒序，所以直接取地址就是对的 —— 这不是巧合，是 k == 1 的算术语义。）
             *
             *  **`args` 里放的是 `LetIn.val`，它可以是任意项**（包括 `Case` /
             *   `Construct` —— 交叉-1 / 交叉-2 正是这种形状）。
             *   `lz2_subst_var` 对**命中**的 `args[i]` 会调 `lz2_lift(…, offset)`，
             *   而 `offset == 0` 时那是**恒等短路**（`subst.c`，A1 判据）
             *   ⇒ 不会进 `lz2_rewrite` ⇒ **不需要 `Case` 在白名单里**。
             *   实测 我最初把 ζ 实现成"先把 val 归约出来"，于是隐含要求
             *   `lift(val)` 走 rewrite —— 那才需要白名单，而那是**没必要**的收紧。
             *   ⇒ 现在按定义走：**只代一次，不预先归约 `val`**（下一轮 whnf
             *     会自己归约它，与 β 的实参一样）。
             *
             *    **"下一轮会归约它"有例外**（实测）：若 `val` 变成应用串的头部
             *   **且那个头是 `CASE`**，本循环会 `break`（CASE 头不在头部派发里），于是
             *   `whnf` 返回的项**不是** whnf。这是**既有**的不完整性（直接写的
             *   `App(Case…, x)` 同样卡住）；conv 侧由 `app_head_gated` 的 CASE 臂守成 INC。 */
            ez = instantiate(a, bod, 1u, &val, &inst);
            if (ez != LZ_OK) {
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_err(ez, cur);
            }

            cur = inst;
            steps += 1u;
            continue;
        }

        /* ------------------------------------------------------------------
         * ι：`Case(_, scrut, branches)`，`scrut` 归约到 `Construct(ind, idx, as)`
         *     ⇒ `branches[idx] a_s0 … a_s(n-1)`
         * ------------------------------------------------------------------
         * ## 三件必须分开的事
         *
         *   ① **scrut 先归约到 whnf**（递归走本函数的**公开语义**）——
         *      ι 的前提是"scrut 已经是一个构造子"，而不是"scrut 长得像什么"。
         *   ② whnf 之后**不是** `Construct` ⇒ **停在原地**，`break`。
         *      这不是错误：`Case(_, x, _)` 里 `x` 是变量 ⇒ 它是**合法的 whnf**
         *      （CIC 的 ι 只在构造子上触发，与 `App` 的头部不是 λ 时必须停住
         *      完全同构）。⇒ **不报错、不消耗步骤、不长循环**。
         *   ③ 是 `Construct` ⇒ 取 `branches[idx]`，把它的实参**逐个应用**上去。
         *
         * ## `branches × args` 怎么组合
         *
         * `branches[idx]` 是一个**项**（那个分支的函数），`construct.args` 是
         * **另一张表**里的项。组合方式就是逐个 `lz2_app`（`apply_args`）：
         *
         *     Case(m, C(i, [a0,a1]), [b0,b1,…])  ⇒  ((b_i a0) a1)
         *
         * ⇒ **不需要新设施**：`lz2_app` 已经是"建应用"的唯一入口，
         *   而 β/δ 分支"重贴剩余参数"用的**就是**这个函数。
         *    不用 `lz2_subst_var`：这里没有绑定要消 —— 分支的 λ 会在下一次
         *     循环迭代里由 β 自己消（**一次归约只做一件事**，与 Lean 的
         *     whnf 逐步推进一致）。
         *
         * ## motive 不参与
         *
         * 与 ζ 的 `ty` 同理：`motive` 是消去子的**类型标注**，不是计算的内容。
         * ⇒ 这里**不读** `n->a`。
         *
         * ## `idx` 越界
         *
         * `branches` 的长度是唯一真相 ⇒ 交给 `arg_at` → `lz2_table_get`
         * ⇒ **`LZ_E_BAD_REF`**（R2：外部不可信输入不能崩）。 */
        if (n->tag == (uint8_t)LZ2_T_CASE) {
            lz2_term scrut = LZ2_TERM_NONE;
            lz2_term sw = LZ2_TERM_NONE;
            lz2_verdict vs;
            lz2_err ec;

            ec = lz2_try_case_scrut(a, cur, &scrut);
            if (ec != LZ_OK) {
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_err(ec, cur);
            }

            /* ① scrut 归约到 whnf。**走同一个 whnf_impl**（同一个 `ops`、
             * 同一个 `allow_delta`、**同一份 Δ**）——
             * ι 不受 Δ 约束，但 scrut 里面的 δ **受**（Δ 是"本次调用内已展开
             * 的常量"，它是**调用级**的不变量，不是某条规则的开关）。
             *  本实现的 `fuel.red`
             * 是**每一帧**的步数预算，**不是**跨递归的总步数：`steps` 是 `whnf_impl` 的
             * 局部量，子调用（scrut / Fix 实参）拿到的是**未扣减**的 `fuel`。
             *
             *  审核实测：2 步的项、以及深度 5 的 Case 链，`first YES` 的 `red` 都是 **1**。
             * 改成"总步数"试过三次，都回退了：
             * 子调用**在父帧扣费之前**就拿到预算 ⇒ 输送必须"下降前预留"，
             * 那是**设计**（每个调用点都成了潜在出口），不是一个宏能解决的。
             *
             * ⇒ **裁定取实现**：本注释从此陈述**每帧**语义（`red` = 这一层的步数上界）。
             * 它是安全的（每层都有上界）但**不是**总工作量上界 —— 若将来要总量，
             * 请按"下降前预留一步 + 扣费后判耗尽"一步做完（并重推 48 个文件的阈值）。 */
            /* WHNF-DEPTH : this is the ONLY recursive
             * call. `fuel.depth` was DEAD CODE before: `lz2_fuel_default`
             * set it to LZ2_MAX_STRUCT_DEPTH (1024) at whnf.c:113 and
             * nothing ever read it.
             *
             * `` consequence: nesting had no bound at all --
             *     Case(Case(... 260 deep)) => 0xC00000FD (STATUS_STACK_OVERFLOW)
             * while the documented structural limit is 1024. `sizeof` the
             * whnf_impl frame is ~8624 B (-O0), so 2 MiB of stack holds only
             * ~243 levels: the nominal 1024 can NEVER fit.
             *
             * => bound by a value derived from the STACK, not from the
             *    nominal structural limit. 128 leaves a ~2x margin over the
             *    measured ~243-level limit.
             *
             * NOTE: real code never nests deeper than 1 (``
             * instrumentation over the whole test suite measured depth 1),
             * so this bound costs nothing real and removes a crash.
             */
            /* depth == 0 means the caller did NOT set a budget => use the
             * default bound. It must NOT mean "exhausted": callers that
             * legitimately pass 0 would otherwise start failing
             * (R156 regression: test_a13_case_conv went 10/15 -> red). */
            /* D7 : a depth of 0 here means the budget is SPENT.
             * The old line REFILLED it to 64, so the counter never
             * bounded anything and ~240-level nesting still crashed with
             * STATUS_STACK_OVERFLOW (measured on unmodified src).
             * The "caller did not set a budget" case is normalised ONCE at
             * the public entry (`whnf_named`), so 0 can mean "spent" here. */
            if (fuel.depth == 0u) {
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_inc(LZ2_CUT_DEPTH, cur);
            }
            fuel.depth -= 1u;
            vs = whnf_impl(a, ops, env_ctx, have_env, allow_delta, delta,
                           fuel, scrut, &sw, &fuel, cache);
            if (lz2_v_has_err(vs)) {
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_err(vs.err, cur);
            }
            if (lz2_v_is_inc(vs)) {
                /* scrut 自己没跑完 ⇒ ι 也**不能**判 ⇒ 把 INC 传出去
                 * （K-3.8：不许乐观）。`at` 仍然指向**本轮的 Case**
                 * —— 那是"卡在哪"的正确答案，scrut 只是它的子项。 */
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_inc(vs.cut, cur);
            }

            /* ② scrut 不是构造子 ⇒ 停在原地（合法 whnf，非错误）。 */
            {
                const struct lz2_tnode *pn = lz2_get(a, sw);
                if (pn == NULL) {
                    if (fuel_out) *fuel_out = fuel;
                    return lz2_v_err(LZ_E_BAD_REF, cur);
                }
                /* CTOR-APP : an APPLIED constructor has tag APP, not
                 * CONSTRUCT, so the check below used to give up and the Case
                 * stayed stuck:
                 *     O   = Construct(nat,0,)          tag CONSTRUCT -> ok
                 *     S O = App(Construct(nat,1,), O)  tag APP       -> stuck
                 * Per convention (b) a ctor's FIELDS live in App nodes;
                 * the ctor's own table holds params+indices only. */
                uint32_t n_app = 0u;
                lz2_term app_buf[LZ2_MAX_STRUCT_DEPTH];
                if (pn->tag == (uint8_t)LZ2_T_APP) {
                    lz2_term appf = LZ2_TERM_NONE;
                    int ovf2 = 0;
                    uint32_t got = lz2_get_app_args(
                        a, sw, &appf, app_buf,
                        (uint32_t)LZ2_MAX_STRUCT_DEPTH, &ovf2);
                    if (ovf2 || got == LZ2_APP_ARGS_OVERFLOW) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_inc(LZ2_CUT_DEPTH, cur);
                    }
                    {
                        const struct lz2_tnode *hn2 = lz2_get(a, appf);
                        if (hn2 != NULL &&
                            hn2->tag == (uint8_t)LZ2_T_CONSTRUCT) {
                            sw = appf;
                            pn = hn2;
                            n_app = got;
                        }
                    }
                }
                if (pn->tag != (uint8_t)LZ2_T_CONSTRUCT) {
                    /* 归约**停在** `Case(_, sw, _)` 上吗？
                     *
                     *  这是一个**判断**，不是随便写写：
                     *   把 `cur` 改成"scrut 已归约的 Case"是**更强**的 whnf
                     *   （它会改写 Case 的子项），而**归约的定义是"头部"** ——
                     *   弱头归约只在**头位置**推进。若 scrut 是变量，那
                     *   `Case(_, x, _)` 与 `App(x, _)` 一样是**不可归约的 whnf**：
                     *   改写它的内部会：(a) 让 `whnf` 不再是弱头归约，
                     *   (b) 让每一步都重新分配 Case 节点 ⇒ 无变化时**仍**消耗 arena，
                     *   (c) 破坏"whnf(t) 的结构等于 t 的子项"这条**不用证明**的性质。
                     *   ⇒ **停在 `cur`**（未改写的 Case）。 */
                    break;
                }

                {
                    /* ③ 取 `branches[idx]` × `construct.args` */
                    uint32_t idx = 0u;
                    lz2_table branches;
                    lz2_table sargs;
                    lz2_term br = LZ2_TERM_NONE;
                    lz2_term rebuilt = LZ2_TERM_NONE;
                    uint32_t n_sargs = 0u;
                    uint32_t na = 0u;
                    uint32_t i;

                    ec = lz2_try_construct_idx(a, sw, &idx);
                    if (ec != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ec, cur);
                    }
                    ec = lz2_try_construct_args(a, sw, &sargs);
                    if (ec != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ec, cur);
                    }
                    ec = lz2_try_case_branches(a, cur, &branches);
                    if (ec != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ec, cur);
                    }

                    /* `idx` 越界 ⇒ BAD_REF（**在这一行**，不是稍后的崩） */
                    ec = arg_at(a, branches, idx, &br);
                    if (ec != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ec, cur);
                    }

                    ec = lz2_table_len_ex(a, sargs, &n_sargs);
                    if (ec != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ec, cur);
                    }
                    /* D1 : CONCATENATE, do not replace.
                     *
                     * `na = n_app` DROPPED the ctor's own table args
                     * (params+indices). For
                     *     Construct(list, cons, [A])  applied to  x
                     * the branch got only `x` instead of `[A, x]`, i.e. a
                     * WRONG reduct where it used to be stuck (safe), and
                     * `infer` accepts that item as YES.
                     *
                     * Branch contract is `Pi^{n_binds}`; table args come FIRST
                     * (params+indices), App fields come LAST.
                     * For Nat (n_sargs == 0) this is bit-identical. */
                    na = n_sargs + n_app;

                    /* **逐项顺序应用**：`((br a0) a1) …`。
                     *  不能用 `lz2_subst_var(br, na, …)` 代替：
                     *   那样要求分支自己先被归约成 λ（**多做了归约**），
                     *   而 β 会在下一轮做那件事。一次一步，预算才对得上。 */
                    {
                        lz2_term buf[LZ2_MAX_STRUCT_DEPTH];
                        if (na > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
                            if (fuel_out) *fuel_out = fuel;
                            return lz2_v_inc(LZ2_CUT_DEPTH, cur);
                        }
                        for (i = 0u; i < na; i += 1u) {
                            if (i < n_sargs) {
                                ec = arg_at(a, sargs, i, &buf[i]);
                                if (ec != LZ_OK) {
                                    if (fuel_out) *fuel_out = fuel;
                                    return lz2_v_err(ec, cur);
                                }
                            } else {
                                buf[i] = app_buf[i - n_sargs];
                            }
                            if (ec != LZ_OK) {
                                if (fuel_out) *fuel_out = fuel;
                                return lz2_v_err(ec, cur);
                            }
                        }
                        ec = apply_args(a, br, buf, na, &rebuilt);
                        if (ec != LZ_OK) {
                            if (fuel_out) *fuel_out = fuel;
                            return lz2_v_err(ec, cur);
                        }
                    }

                    cur = rebuilt;
                    steps += 1u;
                    continue;
                }
            }
        }

        /* --- 剥应用串（D-2）--- */
        {
            lz2_term args[LZ2_MAX_STRUCT_DEPTH];
            lz2_term f0 = LZ2_TERM_NONE;
            uint32_t num_args;
            int ovf = 0;

            num_args = lz2_get_app_args(a, cur, &f0, args,
                                        (uint32_t)LZ2_MAX_STRUCT_DEPTH, &ovf);
            if (ovf || num_args == LZ2_APP_ARGS_OVERFLOW) {
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_inc(LZ2_CUT_DEPTH, cur);
            }

            /* FIX-UNFOLD : GUARDED unfolding of `Fix`.
             *
             * `` the reducer had NO rule for `Fix` at all:
             * `whnf(App(Fix(...), v))` returned itself. A recursive function
             * therefore type-checked and then never computed.
             *
             * The rule here is the standard **one-step guarded** unfolding:
             *
             *     Fix(_,_,_,_,F) @ v  ->  F @ Fix(_,_,_,_,F) @ v
             *
             * and it may fire ONLY when `v` is CONSTRUCTOR-HEADED. That is
             * the guard: recursion then descends on a subterm, so unfolding
             * is structurally decreasing and cannot loop forever.
             *
             * Scope note : `whnf` assumes a WELL-TYPED term,
             * i.e. `infer` has already accepted the `Fix`. Guard CHECKING thus
             * belongs to `infer`, not here. If a badly-guarded `Fix` ever
             * reaches this rule, `fuel` bounds the work -- it cannot hang.
             * `` the `Fix` guard check in infer is not yet audited; that
             * remains open and must be closed before claiming soundness.
             */
            if (num_args >= 1u) {
                const struct lz2_tnode *fxh = lz2_get(a, f0);
                if (fxh != NULL && fxh->tag == (uint8_t)LZ2_T_FIX) {
                    lz2_term fR = LZ2_TERM_NONE;
                    lz2_term fwf = LZ2_TERM_NONE;
                    lz2_term fA = LZ2_TERM_NONE;
                    lz2_term vred = args[0];
                    int auto_sentinel = 0;
                    lz2_err ge = LZ_OK;

                    /* D5 : the AUTO sentinel
                     * `Fix(A, R=NONE, wf=NONE, P, F)` must NOT compute.
                     * Conservative: if the two fields cannot even be READ,
                     * we also refuse to compute -- "cannot verify" is not
                     * "verified good". */
                    if (lz2_try_fix_r(a, f0, &fR) != LZ_OK ||
                        lz2_try_fix_wf(a, f0, &fwf) != LZ_OK ||
                        fR == LZ2_TERM_NONE ||
                        fwf == LZ2_TERM_NONE) {
                        auto_sentinel = 1;
                    }
                    if (lz2_try_fix_a(a, f0, &fA) != LZ_OK) ge = LZ_E_BAD_REF;

                    /* D4/[4c] : the guard spec says "AFTER
                     * REDUCTION". The first version tested the SYNTAX of
                     * `args[0]`, so `Fix @ (Case ... )` stayed stuck even when
                     * the `Case` reduces to a constructor. Reduce it first,
                     * with the same recursive call the iota rule uses. */
                    if (ge == LZ_OK && !auto_sentinel) {
                        /*  **这里必须有 depth 守卫**。
                         *
                         * 上面 Case 的 scrutinee 递归（本文件更早处）已有 `fuel.depth == 0` 守卫
                         * + 递减，而这条 **Fix 实参递归是后来新增的第二处递归调用**，
                         * 当初忘了守卫 ⇒ 审核实测：嵌套 `Fix @ (Fix @ …)` 链 **≥243 层 ⇒ `0xC00000FD`
                         * STATUS_STACK_OVERFLOW**；同形状的 `Case` 链到 1600 层只返 `INC/CUT_DEPTH`。
                         * 这正是 R155/R157 当初修掉的那个崩溃，被新路径**原样引回**。
                         * `whnf.h` 对域外形状明文承诺"must still NOT CRASH"。 */
                        if (fuel.depth == 0u) {
                            if (fuel_out) *fuel_out = fuel;
                            return lz2_v_inc(LZ2_CUT_DEPTH, cur);
                        }
                        fuel.depth -= 1u;
                        lz2_verdict vv2 = whnf_impl(a, ops, env_ctx, have_env,
                                                    allow_delta, delta, fuel,
                                                    args[0], &vred, &fuel, cache);
                        if (!lz2_v_is_yes(vv2)) {
                            /* 实参归约未完成 ⇒ 守卫**不可判** ⇒
                             * **把它的 verdict 传出去**（不能落回 stuck 而报 YES）。
                             * 与 iota 对 scrut 的处理同一形式。 */
                            if (fuel_out) *fuel_out = fuel;
                            return vv2;
                        }
                    }
                    if (ge == LZ_OK && !auto_sentinel) {
                        lz2_term ahd = vred;
                        lz2_term abuf[LZ2_MAX_STRUCT_DEPTH];
                        int ovf3 = 0;
                        uint32_t na3 = lz2_get_app_args(
                            a, vred, &ahd, abuf,
                            (uint32_t)LZ2_MAX_STRUCT_DEPTH, &ovf3);
                        (void)na3;
                        if (!ovf3 && na3 != LZ2_APP_ARGS_OVERFLOW) {
                            const struct lz2_tnode *ahn = lz2_get(a, ahd);
                            if (ahn != NULL &&
                                ahn->tag == (uint8_t)LZ2_T_CONSTRUCT) {
                                lz2_term cind = LZ2_TERM_NONE;
                                if (lz2_try_construct_ind(a, ahd, &cind) == LZ_OK) {
                                    /*  a 0 from `lz2_struct_eq` means
                                     * "different" **or** "ran out of steps / slot stack".
                                     * 实测 with `Fix.A`'s params table at 2047 entries the
                                     * guard fires (struct_eq == 1); at 2048 it does NOT, the
                                     * loop breaks out and reports **YES** on a term that still
                                     * contains a reducible `Fix @ ctor`.
                                     *
                                     * => a 0 is trustworthy ONLY when both sides are provably
                                     *    small (<= 1024 nodes => struct_eq's 16384-step and
                                     *    2048-slot budgets cannot be exhausted). Otherwise the
                                     *    honest verdict is INC, never YES. */
                                    int eq_ok = 0;
                                    int undecided = 0;

                                    if (cind == fA) {
                                        eq_ok = 1;
                                    } else if (lz2_struct_eq(a, cind, fA) != 0) {
                                        /* A POSITIVE answer is always sound, however big
                                         * the terms are: only a 0 is ambiguous. */
                                        eq_ok = 1;
                                    } else {
                                        /* The 0 may mean "different" or "unknown". It is
                                         * only trustworthy when both sides are provably
                                         * small. */
                                        uint32_t sza = 0u;
                                        uint32_t szb = 0u;
                                        int ka = lz2_struct_size_bounded(
                                            a, cind, LZ2_WHNF_EQ_NODES, &sza);
                                        int kb = lz2_struct_size_bounded(
                                            a, fA, LZ2_WHNF_EQ_NODES, &szb);

                                        if (ka != 0 && kb != 0) {
                                            eq_ok = 0;          /* genuinely different */
                                        } else {
                                            undecided = 1;
                                        }
                                    }
                                    if (undecided != 0) {
                                        if (fuel_out) *fuel_out = fuel;
                                        return lz2_v_inc(LZ2_CUT_RESOURCE, cur);
                                    }
                                    if (eq_ok != 0) {
                                    lz2_term fbody = LZ2_TERM_NONE;
                                    lz2_term acc = LZ2_TERM_NONE;
                                    lz2_err fe2 = lz2_try_fix_f(a, f0, &fbody);
                                    uint32_t k2 = 0u;
                                    /* D1 : `F @ v @ Fix` -- x first, then
                                     * the recursive hypothesis. */
                                    if (fe2 == LZ_OK) {
                                        fe2 = lz2_app(a, fbody, vred, &acc);
                                    }
                                    if (fe2 == LZ_OK) {
                                        fe2 = lz2_app(a, acc, f0, &acc);
                                    }
                                    for (k2 = 1u; fe2 == LZ_OK && k2 < num_args;
                                         k2 += 1u) {
                                        fe2 = lz2_app(a, acc, args[k2], &acc);
                                    }
                                    /* D3 : never swallow an allocation
                                     * failure -- that produced a FALSE YES. */
                                    if (fe2 != LZ_OK) {
                                        if (fuel_out) *fuel_out = fuel;
                                        return lz2_v_err(fe2, cur);
                                    }
                                    cur = acc;
                                    /*  这一步重贴了**整个实参向量**，
                                     * 而 `steps += 1` 只记"展开了一次" ⇒ `fuel` 是步数上界、**不是工作量**上界
                                     * （实测：2 倍 fuel ⇒ 4 倍 节点，Θ(fuel²)）。现在把实参个数也计入。 */
                                    steps += (num_args > 0u) ? num_args : 1u;
                                    continue;
                                }
                                    }
                            }
                        }
                    }
                }
            }

            /* 头部归约一层（非递归：只对 f0 再做一次快路径判断） */
            {
                lz2_term head = f0;
                const struct lz2_tnode *hn = lz2_get(a, head);
                if (hn == NULL) return lz2_v_err(LZ_E_BAD_REF, head);

                /* ------------------------------------------------------------------
                 * ①' 引用完整性：**App 的头部**也要查（与上面 ① 同一件事）
                 * ------------------------------------------------------------------
                 *  **这是 ① 的一半，不是第二套规则**。上面的 ① 查的是 `n`
                 * （循环当前的整个项），而 `n` 是 `App(Const c, …)` 时 tag 是 APP
                 * ⇒ ① 不触发；真正被当作"头部常量"使用的 `c` 从来没被查过。
                 *
                 * 【实测踩过】（VIS-02，180 格）：漏掉这一半时，
                 *     #50 App(Const9, junk)  与  #53 App(Const1, App(Const9, junk))
                 * 在 nodelta 下仍然返回 YES，而 conv 报 E-BAD_REF ⇒
                 * 引用完整性**仍然受 δ 影响**，缺陷只修好了一半。
                 *
                 * ⇒ 判据位置必须在这里：`head` 是"这一轮真正要用的那个 Const"。
                 *   放在剥应用串之后、λ/δ 分派之前 ⇒ 与"要不要展开它"彻底解耦。 */
                /*  **CIC-A4 的边界 + R322 之后的事实（实测钉住，不是推论）**：
                 *
                 * `hn` 是**剥掉应用串之后**的头部。本段只判 `tag == CONST`：
                 *
                 *   · λ 情况只在 `hn->tag == LAM` 时进 ⇒ 不会误用；
                 *   · δ 情况只判 `hn->tag == CONST` ⇒ 也不会误用；
                 *   · ζ（`LETIN` 头）与 ι（**裸** `CASE` 头）由**各自的块**处理，不在这里。
                 *
                 *  **R322 改了 `LETIN` 的命运**：ζ 现在作为**头部规则**就地执行（本函数的 ζ 块，
                 *   用 `apply_args` 正序重贴实参）⇒ `App(LetIn…)` **不再**停在这里。所以下面关于
                 *   "不能对 `hn` 递归 whnf" 的论证**只适用于其余非可应用的头**（例如非归纳应用的
                 *   `Const`）；ζ 不属于"对 `hn` 递归"，它是**就地代入**（不深入子项）。
                 *
                 *  **`CASE` 头仍然停在这里**（实测：`App(Case(ctor,[…]), x)` 原样返回）—— 这是
                 *   **既有的不完整性**，不是 ζ 引入的；conv 侧由 `app_head_gated` 守成 INC。
                 *
                 * ⇒ 剩下的分派都不成立时仍 `break`（停在 whnf）。**那个 `break` 对这个头是对的**：
                 *   它的归约必须先归约**那个节点**，而它在**子项位置**（与 `App(Var, a)` 停在 whnf
                 *   同构）。
                 *
                 *  **这里绝不能改成"对 `hn` 递归 whnf"**：那会让这类应用变成"内层先归约"，与弱头归约
                 *   的定义相反；而且会把头部换成一个**新分配的**展开体 ⇒ "头部不变"这条性质丢掉 ⇒
                 *   应用串的**实参顺序**会错位（`cur` 与 `args` 就来自同一个剥皮动作，两者必须同源）。
                 *
                 * ⇒ **只有 CONST 头部才在这里查引用完整性**。其余头部的**子项**由各自的分支递归检查
                 *   —— 不重复、不遗漏。
                 *
                 *  这与 ① 的分工：① 查"循环当前的整个项"（裸 `Const` 走这里），
                 *   ①' 查"这一轮真正要用的那个头部常量"（`App(Const c, …)` 走这里）。 */
                if (have_env && hn->tag == (uint8_t)LZ2_T_CONST && ref_missing(ops, env_ctx, hn)) {
                    if (fuel_out) *fuel_out = fuel;
                    return lz2_v_err(LZ_E_BAD_REF, head);
                }

                /* 情况 1：头部是 Lambda ⇒ β（**一次剥多层**，照 Lean:504-513） */
                if (hn->tag == (uint8_t)LZ2_T_LAM) {
                    /* args 已经是正序（a1 … an）；instantiate 要倒序 */
                    uint32_t m = 1u;
                    lz2_term body = hn->b;

                    /* **Lean 用 get_app_rev_args（倒序）**：
                     * 我们的 lz2_get_app_args 给正序，这里反转成倒序，
                     * 以便与 instantiate 的 args[vidx - s1] 语义一致。
                     *
                     * 例：((λx.λy.x) X) Y  =>  rev = [Y, X]
                     *     body = Var1（x），s1=0
                     *     1 < 0+2 ⇒ 命中 ⇒ rev[1] = X  ✓ */
                    {
                        uint32_t lo = 0u;
                        uint32_t hi = (num_args == 0u) ? 0u : (num_args - 1u);
                        while (lo < hi) {
                            lz2_term tmp = args[lo];
                            args[lo] = args[hi];
                            args[hi] = tmp;
                            lo += 1u;
                            hi -= 1u;
                        }
                    }

                    /* 剥到最内层 lambda，最多剥 num_args 层 */
                    while (m < num_args) {
                        const struct lz2_tnode *bn = lz2_get(a, body);
                        if (bn == NULL) break;
                        if (bn->tag != (uint8_t)LZ2_T_LAM) break;
                        body = bn->b;
                        m += 1u;
                    }

                    /* rev[i] = args[num_args-1-i] */

                    {
                        lz2_term inst = LZ2_TERM_NONE;
                        lz2_term rebuilt = LZ2_TERM_NONE;
                        lz2_err e;

                        /* 代入**被 m 个 lambda 消耗的那 m 个参数**。
                         *
                         *  **BETA-ARGSLICE（修）**：若*   `instantiate(a, body, m, args, &inst)`，即取 rev 的**头部**。
                         *   那只在 `m == num_args`（恰好用完全部实参）时才对。
                         *
                         *   实测 过度应用（m < num_args）**整体反序**：
                         *     ((λx.x) S5) S6      => (S6 S5)   应为 (S5 S6)
                         *     (λx.λy.x) S5 S6 S7   => (S7 S5)   应为 (S5 S7)
                         *     (λx.S2) S5 S6        => (S2 S5)   应为 (S2 S6)
                         *   而 `test_whnf.c` 的三个 β 用例**全是 m == num_args**
                         *   ⇒ 42/42 全绿而 β 本身是错的。
                         *
                         * ## 正确的切片（与 Lean `whnf_core` 逐字对齐）
                         *
                         *   Lean：`instantiate(b, m, args.data() + num_args - m)`
                         *         `mk_rev_app(inst, args, num_args - m)`
                         *
                         *   `args` 是 rev 序（见上方反转）。rev[i] = 第 (num_args-1-i) 个
                         *   应用的参数 ⇒ **前 m 个应用**的参数 = rev 的**尾部**
                         *   `rev[num_args-m .. num_args-1]`。
                         *
                         *   ⇒ 代入取**尾部**；剩下的 `rev[0 .. num_args-m-1]`
                         *     按**逆序**贴回（因为 rev 是反的，逆着贴还原应用顺序）。
                         *
                         *  不要把"反转整个数组"改成"只反转前 m 个" —— 那只是把
                         *   `((λx.x) A) B` 碰巧改对，`(λx.λy.x) A B C` 仍然错。
                         *   **唯一正确形态是切片。** */
                        e = instantiate(a, body, m, args + (num_args - m), &inst);
                        if (e != LZ_OK) {
                            if (fuel_out) *fuel_out = fuel;
                            return lz2_v_err(e, cur);
                        }

                        /* 剩下的 num_args - m 个参数贴回去（rev 逆序 ⇒ 还原应用顺序） */
                        if (num_args > m) {
                            uint32_t j = num_args - m;
                            rebuilt = inst;
                            while (j > 0u) {
                                lz2_term nxt = LZ2_TERM_NONE;
                                j -= 1u;
                                e = lz2_app(a, rebuilt, args[j], &nxt);
                                if (e != LZ_OK) {
                                    if (fuel_out) *fuel_out = fuel;
                                    return lz2_v_err(e, cur);
                                }
                                rebuilt = nxt;
                            }
                        } else {
                            rebuilt = inst;
                        }

                        cur = rebuilt;
                        steps += 1u;
                        continue;
                    }
                }

                /*  * **ζ 是一条 weak-head 规则**。旧注释说"`LetIn` 头不是可应用的
                 * 东西"——那把"不是 λ/δ redex"与"不是头部规则"混为一谈；CIC 里
                 * `whnf (LetIn _ v b) = whnf (b[v/0])`。
                 *
                 * 代入形状由 探针 实测：`lz2_subst_var(bod, **k = 1**, [val])` 对
                 * `Lam(S0,Ind)` 结果**结构相等**（被 λ 绑定的 `Var 0` 不动），对自由 `Var 1`
                 * 降位成 `Var 0`。R320 的失败原因就是传了 `k = 0`（该值是**恒等**）。
                 *
                 * 与紧邻的 β 块同形：代入 → 把已收集的实参重贴 → `continue`。 */
                if (hn->tag == (uint8_t)LZ2_T_LETIN) {
                    lz2_term zres = LZ2_TERM_NONE;
                    lz2_term zreb = LZ2_TERM_NONE;
                    lz2_term zarg[1];
                    lz2_err ze;

                    zarg[0] = (lz2_term)hn->b;
                    ze = lz2_subst_var(a, (lz2_term)hn->c, 1u, zarg, &zres);
                    if (ze != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ze, cur);
                    }
                    /*  `args` 是**正序**（`lz2_get_app_args`
                     * 已经反转成正序）。β 块之所以能用倒序循环，是因为它**先就地
                     * 反转了数组**；R322 照拄了循环形状却漏了那次反转 ⇒ `num_args ≥ 2` 时
                     * 实参**倒序**贴回 ⇒ `whnf` 返回错误的 reduct（同时造成假 NO 与假 YES）。
                     * ⇒ 改用本文件**已有的唯一**组合动作 `apply_args`，不再写第四份贴实参的循环。 */
                    ze = apply_args(a, zres, args, num_args, &zreb);
                    if (ze != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ze, cur);
                    }
                    cur = zreb;
                    steps += 1u;
                    continue;
                }

                /* ------------------------------------------------------------------
                 * ① 引用完整性已在本轮循环**顶部**无条件完成（见上方注释），
                 *    这里**不再重复**：`hn` 就是本轮的 `cur`，同一个常量不查两次。
                 * ------------------------------------------------------------------ */

                /* ------------------------------------------------------------------
                 * ② 需要 δ 吗：**有条件**（allow_delta ∧ 可展开 ∧ 不在 Δ）
                 * ------------------------------------------------------------------
                 *  VIS-03 步 B2：修前这里还有一项 `(vis & face) != 0`。
                 *   它不是"被简化"，而是**被证伪**：test_faces_equiv 的 540 格
                 *   面间差异 0 处、62/62 红探针全中 ⇒ 那一项在所有真实入口下
                 *   恒真，一个恒真的闸门不控制任何东西（P-53 / K-4.7' 的删除理由）。 */
                if (hn->tag == (uint8_t)LZ2_T_CONST && allow_delta &&
                    ops->is_transparent != NULL &&
                    ops->get_body != NULL &&
                    ops->is_transparent(env_ctx, hn->a) &&
                    !lz2_delta_has(delta, hn->a)) {
                    lz2_term bod = LZ2_TERM_NONE;
                    lz2_lookup lk = ops->get_body(env_ctx, hn->a, &bod);

                    if (lk == LZ2_LOOKUP_MISSING) {
                        /* 不可达（上面 ① 已拦）：留着是**纵深防御**，不是冗余逻辑。
                         * 若哪天有人把 ① 删了，这里仍然挡住最坏情况。 */
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(LZ_E_BAD_REF, cur);
                    }
                    if (lk == LZ2_LOOKUP_OK) {
                        lz2_err e = lz2_delta_add(delta, hn->a);   /* R-δ-ONCE的「记」那一半*/
                        if (e != LZ_OK) {
                            if (fuel_out) *fuel_out = fuel;
                            return lz2_v_err(e, cur);
                        }
                        /* 展开后把参数贴回去 */
                        {
                            lz2_term rebuilt = bod;
                            uint32_t i;
                            lz2_err e2;
                            for (i = 0u; i < num_args; i += 1u) {
                                lz2_term nxt = LZ2_TERM_NONE;
                                e2 = lz2_app(a, rebuilt, args[i], &nxt);
                                if (e2 != LZ_OK) {
                                    if (fuel_out) *fuel_out = fuel;
                                    return lz2_v_err(e2, cur);
                                }
                                rebuilt = nxt;
                            }
                            cur = rebuilt;
                        }
                        steps += 1u;
                        continue;
                    }
                    /* LZ2_LOOKUP_NO_BODY：有常量但无体 ⇒ 停在 whnf */
                }
            }

            /* 头部不能归约 ⇒ 已是 whnf */
            break;
        }
    }

    if (fuel_out) *fuel_out = fuel;
    *out = cur;
    return lz2_v_yes();
}

/* ------------------------------------------------------------------ */
/* 旧入口的位置：**空**（VIS-03 步 B2 删除）                            */
/* ------------------------------------------------------------------ */
/* 这里原来有两个函数：
 *
 *   lz2_whnf_vis(…, face, vis, …)   位集入口（"本模块的正门"）
 *   lz2_whnf(…, p, …)               过渡期入口：p 是二元开关，被映射成 face+vis
 *
 * **为什么删**：
 *   · 两者都**只**用来把"面"喂给 `whnf_impl` 的闸门，而闸门本身已被证伪
 *     （540 格 / 62 格红探针，见 KERNEL.md §4.3 的 K-4.7'）。
 *   · 它们的读者从来只有一个：过渡入口的 switch 只是把二元开关换名成
 *     位集，位集再被闸门与"全部"做与 —— 转了一圈仍是那个二元开关。
 *   · `infer` / `name_eval` / `conv` 的调用点已迁到三个具名入口（步 A / VIS-02），
 *     `src/` 与 `tests/` 下**零个**剩余调用点（见 CHECK 的符号清单）。
 *
 * ⇒ 现在归约**只有一个概念**：`allow_delta`。它由三个具名入口表达，
 *   一个都不经过本文件之外的位置。 */

/* 前置声明：`lz2_whnf_no_delta`（定义在本文件上方）要调它，
 * 而它的定义在下方（三个具名入口段）。VIS-02 步 B 之后两者共用
 * **同一个** whnf_named，delta 语义只有一处（见该函数的注释）。 */
static lz2_verdict whnf_named(lz2_arena      *a,
                              const lz2_env  *env,
                              int             allow_delta,
                              lz2_delta      *delta,
                              lz2_fuel        fuel_io,
                              lz2_term        t,
                              lz2_term       *out,
                              lz2_fuel       *fuel_out,
                              lz2_whnf_cache *cache);

/* 「不展开 δ 的 whnf」——**按名字实现**（XA2-06 / P-51.4）。
 *
 * 修前这里靠 `lz2_delta_init(&d, buf, 0u)` 让"容量 0 ⇒ 记不了 Δ ⇒ δ 不触发"。
 * 那**不是**"不展开"，而是"把 δ 变成错误"：`whnf_impl` 在 δ 之前先
 * `lz2_delta_add`，容量 0 时它返回 `LZ_E_ARENA_FULL` ⇒ 整个 whnf 报错。
 *
 * XA2-01 修好之后（裸 `Const` 也走 δ 闸门）这条路径**第一次可达**：
 * 任何可展开的裸常量都会让本函数返回 ARENA_FULL 而不是"停在常量上"。
 *
 * ⇒ 现在传 `allow_delta = 0`：`whnf_impl` 的 δ 闸门直接不成立，
 *   本函数**不可能**展开任何常量。
 *   （VIS-03 步 B2 之前这里还写着"与面 2 的可见集叠加"—— 那一半已随位集
 *     一起删除；**结论不变且更强**：现在只有 `allow_delta` 一个因子。）
 *   Δ 仍然初始化（`whnf_impl` 在 `allow_delta == 0` 时不碰它），
 *   保留它是为了让"没有 Δ 时行为如何"不被隐式依赖。 */
lz2_verdict lz2_whnf_no_delta(lz2_arena *a, lz2_term t, lz2_term *out) {
    lz2_delta d;
    uint32_t buf[1];
    lz2_fuel f = lz2_fuel_default();
    lz2_delta_init(&d, buf, 1u);
    return whnf_named(a, NULL, 0, &d, f, t, out, NULL, NULL);
}

/* ================================================================== */
/* 三个具名入口（VIS-01 步 A）                                          */
/* ================================================================== */
/*
 * ## 为什么这三个函数体长得一样，却不是重复代码
 *
 * 它们**确实**都落到同一个 `whnf_impl(..., allow_delta, ...)`。区别只有两条：
 *
 *     typing  : allow_delta = 1
 *     conv    : allow_delta = 1
 *     nodelta : allow_delta = 0
 *
 * 这正是 §4.1 的结论：**归约策略只有两个取值**（开 δ / 关 δ）。
 * `typing` 与 `conv` 的"名字不同、行为相同"**不是缺陷**，而是把
 * "面 2 与面 4 在归约上不可区分"这件**已被 540 格穷举钉住的事实**
 * 写在签名里 —— 比藏在 3 个位 + 1 个 face 参数里诚实得多。
 *
 * ## 它们**不**碰旧位集（VIS-03 步 B2 之后：位集本身已不存在）
 *
 * 修前这里传的是"全部可见"那个常量，好让闸门 `(vis & face)` 恒真。
 * 步 B2 把闸门连同它的两个形参一起删了 ⇒ **不再需要**"恒真"这个技巧：
 * δ 只由 `allow_delta` 决定，这一点现在由**签名**直接表达。
 * ⇒ 新代码里**没有"面"这个概念**，只有一个布尔量。 */
static lz2_verdict whnf_named(lz2_arena      *a,
                              const lz2_env  *env,
                              int             allow_delta,
                              lz2_delta      *delta,
                              lz2_fuel        fuel_io,
                              lz2_term        t,
                              lz2_term       *out,
                              lz2_fuel       *fuel_out,
                              lz2_whnf_cache *cache) {
    whnf_ops ops;

    if (a == NULL || out == NULL) return lz2_v_err(LZ_E_INTERNAL, t);

    /* D7 : normalise the depth budget ONCE, here. Callers that pass
     * 0 (a legitimate "no budget set") get the default 64; anything above
     * the stack-derived bound is clamped. Deeper recursion then only
     * DECREMENTS, and 0 means spent (see the recursion site). */
    if (fuel_io.depth == 0u || fuel_io.depth > 64u) fuel_io.depth = 64u;

    if (env != NULL) {
        ops.get_type = env->get_type ? env->get_type : no_type;
        ops.get_body = env->get_body ? env->get_body : no_body;
        ops.is_transparent = env->is_transparent ? env->is_transparent : no_trans;
        return whnf_impl(a, &ops, env->ctx, 1, allow_delta,
                         delta, fuel_io, t, out, fuel_out, cache);
    }
    ops.get_type = no_type;
    ops.get_body = no_body;
    ops.is_transparent = no_trans;
    return whnf_impl(a, &ops, NULL, 0, 0,
                     delta, fuel_io, t, out, fuel_out, cache);
}

lz2_verdict lz2_whnf_typing(lz2_arena      *a,
                            const lz2_env  *env,
                            lz2_delta      *delta,
                            lz2_fuel        fuel_io,
                            lz2_term        t,
                            lz2_term       *out,
                            lz2_fuel       *fuel_out) {
    return whnf_named(a, env, 1, delta, fuel_io, t, out, fuel_out, NULL);
}

lz2_verdict lz2_whnf_conv(lz2_arena      *a,
                          const lz2_env  *env,
                          lz2_delta      *delta,
                          lz2_fuel        fuel_io,
                          lz2_term        t,
                          lz2_term       *out,
                          lz2_fuel       *fuel_out) {
    return whnf_named(a, env, 1, delta, fuel_io, t, out, fuel_out, NULL);
}

/* 第三个具名入口（VIS-02 步 B 补登）。
 *
 * 步 A 只落了 typing / conv 两个**全签名**入口，而 nodelta 只有一个
 * 无 env、无 Δ、无 fuel 出参的简化版 `lz2_whnf_no_delta`。后果是：
 * 想测"有 env 且关 δ"这件事**没有入口可用** —— test_red_coverage 的 (5c)
 * 与 test_regress_round2 的 (1e) 当时只能靠**旧位集入口**传空可见集
 * 那条通道表达。位集一删，这两处就没有对应物了。
 *
 * ⇒ 补齐它，让「开 δ / 关 δ」成为**两个同名参数的具名入口**，
 *   而不是让关 δ 只剩一个无 env 的简化版。语义与 `lz2_whnf_no_delta` 相同，
 *   但**收 env 与 Δ**：Δ 仍然初始化（`whnf_impl` 在 allow_delta == 0 时不碰它），
 *   保留它是为了让"没有 Δ 时行为如何"不被隐式依赖（XA2-06）。 */

/*  带缓存的转换侧归约入口。
 *
 * 与 `lz2_whnf_conv` 的唯一差别是它接受一块调用者提供的记忆化表。缓存的**生存期必须
 * 等于一次判定**：键里含 `delta` 的长度，而该长度在判定边界被清零，跨越一次清零的
 * 缓存会把上一次判定的结果用在这一次上。
 *
 * `cache == NULL` 时与 `lz2_whnf_conv` 逐字等价。
 *
 *  缓存只在 `ldelta` 的长度于本次计算期间未改变时写入条目（见
 * `lz2_whnf_cache_should_insert`）：Δ 记录"哪些常量已展开过"，因此展开更多不是
 * "归约更彻底"，而是另一种归约。 */
lz2_verdict lz2_whnf_conv_cached(lz2_arena        *a,
                                 const lz2_env    *env,
                                 lz2_delta        *delta,
                                 lz2_fuel          fuel_io,
                                 lz2_term          t,
                                 lz2_term         *out,
                                 lz2_fuel         *fuel_out,
                                 lz2_whnf_cache   *cache) {
    return whnf_named(a, env, 1, delta, fuel_io, t, out, fuel_out, cache);
}

lz2_verdict lz2_whnf_nodelta(lz2_arena      *a,
                             const lz2_env  *env,
                             lz2_delta      *delta,
                             lz2_fuel        fuel_io,
                             lz2_term        t,
                             lz2_term       *out,
                             lz2_fuel       *fuel_out) {
    return whnf_named(a, env, 0, delta, fuel_io, t, out, fuel_out, NULL);
}
