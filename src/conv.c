/* conv.c -- decidable equality (the three-valued conversion judgment).
 *
 * WHAT THIS MODULE DOES
 *
 *   Decides whether two terms are convertible. The decision is per
 *   constructor and mirrors design/kernel/lean-spec/Conv.lean; every branch
 *   cites the Conv.lean lines it transcribes. Proof-irrelevance (R-PI) is
 *   attempted at every entry point, and structural comparison is the fallback
 *   when R-PI neither proves nor refutes anything.
 *
 *   Every answer is YES, NO or INC, and the NO/INC distinction is load-bearing:
 *   NO asserts non-convertibility, INC says only that this call could not
 *   decide. Folding INC into NO makes the caller reject well-typed terms;
 *   folding INC into YES admits ill-typed ones.
 *
 *   What is not here: reduction (whnf), typing (infer), and any decision about
 *   open terms beyond what the caller-supplied hooks justify.
 *
 * R-PI REQUIRES ONE SHARED PROP TYPE, NOT TWO PROPS
 *
 *   The premises are: typeOf t = Tp, typeOf u = Tq, Tp == Tq decided by
 *   conv_core, and isProp Tp. Testing "t is a Prop and u is a Prop" instead is
 *   the weaker test: it accepts two inhabitants of different propositions,
 *   which are not convertible.
 *
 *   Tp == Tq is decided by conv_core, not by conv. That comparison is between
 *   types, so it is not a proof-irrelevance question; and recursing through
 *   conv would make R-PI self-recursive and complicate termination.
 *
 * TERMINATION RESTS ON THREE INDEPENDENT LOCKS
 *
 *   (1) fuel strictly decreases on every recursive step (up to three units per
 *       R-PI round);
 *   (2) rpi_depth increases on every R-PI expansion and is capped at
 *       LZ2_MAX_RPI_DEPTH -> LZ_E_DEPTH_EXCEEDED;
 *   (3) structural depth is capped at LZ2_MAX_STRUCT_DEPTH -> LZ2_CUT_DEPTH.
 *
 *   (1) and (2) are not redundant: they measure different things, a budget and
 *   a nesting depth. Dropping either one leaves a bound that the other cannot
 *   substitute.
 *
 * SYMMETRY: ONE FACT MUST NOT HAVE TWO ANSWERS
 *
 *   Conversion is an equivalence relation, so conv(t,u) and conv(u,t) must
 *   return the same verdict. A NO on one path and an INC on the other are
 *   different answers, and a caller that reads NO as "definitely unequal" will
 *   skip a check it should have run. Hence exactly one NO/INC exit
 *   (conv_default); every other NO decides two canonical forms of one
 *   constructor.
 *
 * WHAT IS GIVEN UP
 *
 *   R-PI is unavailable when the hooks are missing, and it charges three units
 *   of budget before it can prove anything. Neither loss is compensated
 *   elsewhere: a missing hook means proof irrelevance is simply not available,
 *   and exhaustion is reported as INC rather than guessed.
 *
 * HONEST BOUNDARY
 *
 *   R-PI does not fire on open terms: when the type of a Var is not in the
 *   captured context the premises fail, and conv degrades to a structural
 *   comparison, which answers NO. That is the conservative direction and can
 *   never say YES by accident (Inconclusive must not be read as equality).
 *   The same conservatism governs budget exhaustion: the answer there is INC,
 *   never NO.
 *
 *   The depth locks bound one comparison, not the infer/conv cycle: a type_of
 *   callback that re-enters lz2_conv starts a fresh top-level comparison, so a
 *   chain of such calls is not bounded here. lz2_conv_rpi records that limit.
 */
#include "conv.h"

#include "posjudge.h"   /* lz2_eta_contract -- eta contraction, Conv.lean:170-210 */

/* ------------------------------------------------------------------ */
/* 构造子分类："这个 tag 归约能停住吗"                                  */
/* ------------------------------------------------------------------ */
/* 分类函数返回**枚举**而不是布尔。
 *
 * 它回答的问题是"这个 tag 属于哪一类"，而"哪一类"有两个以上的答案。
 * 用布尔表达时，调用点只能写成 `f(t) || f(u)`，同一句话于是在文件里有了两种形状，
 * 并且读者无法从名字判断被问的是哪一类。
 *
 * 对外可见性不变：只有本文件使用（`static`），`conv.h` 不受影响。
 *
 * 值必须钉住：`LZ2_CONV_GATED == 1` 与 `LZ2_CONV_CANONICAL == 0` 由下面的
 * `_Static_assert` 固定，因为兼容包装 `conv_form_gated` 以
 * `conv_class(tag) == LZ2_CONV_GATED` 表达"gated"。若有人把枚举改成两个非零值，
 * 那个包装就会静默出错 —— 这是断言存在的唯一理由。 */
typedef enum {
    LZ2_CONV_CANONICAL = 0,   /* 规范形式：比较能给出确定答案 */
    LZ2_CONV_GATED = 1        /* 可能停住：比较可能判不了 */
} lz2_conv_class;

/* 分类是**穷举**的（只有两类）⇒ `CANONICAL` 必须是 0 且是唯一的 0 值；
 * `GATED` 必须是 1 ⇒ "非 CANONICAL 即 GATED" 与"== GATED"等价。 */
_Static_assert((int)LZ2_CONV_CANONICAL == 0, "LZ2_CONV_CANONICAL 必须是 0");
_Static_assert((int)LZ2_CONV_GATED == 1, "LZ2_CONV_GATED 必须是 1");

/* ------------------------------------------------------------------ */
/* Conv.lean:134-241 -- convCore                                       */
/* ------------------------------------------------------------------ */

/*  记忆化表的槽数：本文件私有，**不进头文件**。
 *
 *  两条约束都来自 `whnf_cache.h`：容量必须是 2 的幂（开放寻址用 `cap - 1` 取
 *  模），且载满一半即拒插 ⇒ 256 个槽最多记 128 条。
 *
 *  为什么是 256：表放在 `lz2_conv` 的**栈**上，而 `lz2_conv` 会被 `infer` 的
 *  `type_of` 回调重入（见本文件头"TERMINATION"与 `lz2_conv_rpi` 的边界说明）
 *  ⇒ 每多一层重入就多一块。3 × 256 × 4 + 256 = 3.25 KiB 一帧。
 *  128 条相对一次判定的 whnf 次数（深度 32 的负载约 130 次，重复率 44–48%）
 *  有富余；更深的负载会让表先满，那只是**少命中**，不是错答案
 *  （`lz2_whnf_cache_put` 满时拒插且从不驱逐）。
 *
 *  这个数**不是** `whnf_cache.c` 的契约：那个模块只要求"2 的幂且 ≥ 2"。 */
#define LZ2_CACHE_CAP 256u

static lz2_verdict conv_core_fuel(lz2_arena     *a,
                                  const lz2_env *env,
                                  lz2_delta     *delta,
                                  const lz2_conv_hooks *hooks,
                                  uint32_t       depth,
                                  uint32_t       rpi_depth,
                                  lz2_fuel       fuel,
                                  lz2_term       t,
                                  lz2_term       u,
                                  int            norm,
                                  int            top,
                                  lz2_whnf_cache *cache, lz2_lvl_ws *lws);

/*  R-PI 的**本体**，比公开入口 `lz2_conv_rpi` 多一个 `cache` 形参。
 *
 *  为什么要它：`conv_entry` 在**每一层**都先试 R-PI，而 R-PI 内部的两次
 *  `conv_core_fuel`（类型比较与回退结构比较）同样要调 whnf。若它们拿不到表，
 *  装了 `type_of`/`is_prop` 钩子的判定（即 `infer` 的真实路径）会**整段**失去
 *  记忆化。公开入口保持原签名（`conv.h` 不改）⇒ 它固定传 `NULL`，行为与接线前
 *  逐字相同。 */
static lz2_verdict conv_rpi_impl(lz2_arena     *a,
                                 const lz2_env *env,
                                 lz2_delta     *delta,
                                 const lz2_conv_hooks *hooks,
                                 uint32_t       rpi_depth,
                                 lz2_term       t,
                                 lz2_term       u,
                                 lz2_whnf_cache *cache, lz2_lvl_ws *lws);

/* 结构递归：`depth`（结构深度）与 `rpi_depth`（R-PI 嵌套）**都**透传。
 *
 *  `rpi_depth` 是 R-PI 展开的深度，必须由调用者在每次展开时递增（Π 与 λ 的
 *  体各 +1）。若它不作为参数透传，调用点就拿不到它、无法递增，
 *  `LZ2_MAX_RPI_DEPTH` 的上限检查于是永远不会触发 —— 一个写了却恒为假的边界。
 *  它现在作为参数，那个上限因此真正生效。 */
static lz2_verdict conv_core_rec(lz2_arena     *a,
                                 const lz2_env *env,
                                 lz2_delta     *delta,
                                 const lz2_conv_hooks *hooks,
                                 uint32_t       depth,
                                 uint32_t       rpi_depth,
                                 lz2_fuel       fuel,
                                 lz2_term       t,
                                 lz2_term       u,
                                 int            norm,
                                 lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    /* Lock (3): structural depth gate. */
    /*  Two bounds, both must hold:
     *    ① the build-time ceiling (the explicit stacks were sized for it)
     *    ② uel.depth_cap, which lets a caller ask for LESS
     *
     *  uel.depth is not consulted here: it is a decrementing budget that whnf
     *  spends on its own sub-calls, so by the time this runs it may already be smaller
     *  than the depth we are at. Reading it as a ceiling is what made this gate
     *  intermittently report CUT_DEPTH on a value somebody else had spent. */
    if (depth >= LZ2_MAX_STRUCT_DEPTH ||
        depth >= lz2_depth_cap(fuel)) {
        return lz2_v_inc(LZ2_CUT_DEPTH, t);
    }
    return conv_core_fuel(a, env, delta, hooks, depth + 1u, rpi_depth, fuel,
                          t, u, norm, 0, cache, lws);
}

/*  一个 conv "进入点" = R-PI 然后结构比较。
 *
 *  R-PI 在**每个 conv 进入点**检查，不是只在顶层检查。`conv_core` 的 Π / λ
 *  分支的两次递归**就是**进入点 ⇒ 必须走这个函数，而不是直接 `conv_core_rec`。
 *
 *  为什么这不会放宽判据：R-PI 的宽度由**四项前提**决定
 *  （typeOf t / typeOf u / Tp == Tq / isProp Tp），前提不全成立时它返回 NO，
 *  接着结构比较兜底 ⇒ "加 R-PI"只可能把 NO 变 YES，**且**只在那四项都成立时。
 *  两个不同命题的居民仍然 NO；`Π(z:Prop).Prop` 与 `Π(z:Prop).Type0` 仍然 NO。
 *  这两条由 `test_regress_round2` 的 (2c) 与 (2d) 钉住方向。 */
/* P4: handle-identity reflexivity is still YES for an ordinary term, but a
 * Const whose environment arity does not match its level-argument count is a
 * malformed reference: the documented answer is INC, not a reflexive YES. */
static lz2_verdict conv_const_reflexive(const lz2_arena *a, const lz2_env *env,
                                        lz2_term t, uint32_t rpi_depth)
{
    const struct lz2_tnode *n = lz2_get(a, t);
    uint32_t arity = 0u;
    if (n == NULL || n->tag != (uint8_t)LZ2_T_CONST) return lz2_v_yes();
    if (env != NULL && env->get_level_arity != NULL) {
        lz2_lookup lk = env->get_level_arity(env->ctx, n->a, &arity);
        if (lk != LZ2_LOOKUP_OK) {
            (void)rpi_depth;
            return lz2_v_inc(LZ2_CUT_LEVEL, t);
        }
    }
    if (lz2_const_level_count(a, t) != arity) {
        return lz2_v_inc(LZ2_CUT_LEVEL, t);
    }
    (void)rpi_depth;
    return lz2_v_yes();
}

static lz2_verdict conv_entry(lz2_arena     *a,
                              const lz2_env *env,
                              lz2_delta     *delta,
                              const lz2_conv_hooks *hooks,
                              uint32_t       depth,
                              uint32_t       rpi_depth,
                              lz2_fuel       fuel,
                              lz2_term       t,
                              lz2_term       u,
                              lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    /*  **内层入口的自反短路**。公开入口有"`t == u` 且预算非空 ⇒ YES"
     * （见 `lz2_conv`），**内层入口没有** —— 而 `infer` 的回调路径可以从
     * 内层进来 ⇒ "自己与自己比"还往下走，在 conv ↔ infer 互递归里反复重入
     * ⇒ 在一类不合式的 indexed `Case` 上耗尽 C 栈（**0xC00000FD**）。 */
    if (t == u && hooks->fuel->red > 0u && lz2_get(a, t) != NULL) {
        return conv_const_reflexive(a, env, t, rpi_depth);
    }

    {
        lz2_verdict r = conv_rpi_impl(a, env, delta, hooks, rpi_depth, t, u, cache, lws);
        if (lz2_v_is_inc(r)) return r;      /* Inconclusive 不是 No */
        if (lz2_v_is_yes(r)) return r;
    }
    return conv_core_rec(a, env, delta, hooks, depth, rpi_depth, fuel, t, u, 0, cache, lws);
}


/*  与 `conv_entry` 的守卫相同（除自反短路外），但告诉 `conv_core_fuel`
 * "两边已在 whnf"。**只用在两个子项确实已 normal 的地方**（目前只有 APP 的 fn）。 */
static lz2_verdict conv_entry_norm(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       fuel,
                                   lz2_term       t,
                                   lz2_term       u,
                                   lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    lz2_verdict r = conv_rpi_impl(a, env, delta, hooks, rpi_depth, t, u, cache, lws);
    if (lz2_v_is_inc(r)) return r;
    if (lz2_v_is_yes(r)) return r;
    return conv_core_rec(a, env, delta, hooks, depth, rpi_depth, fuel, t, u, 1, cache, lws);
}

/* ------------------------------------------------------------------ */
/* `Case` / `Fix` 的逐字段比较                                          */
/* ------------------------------------------------------------------ */
/*
 * `Case(motive, scrut, branches)`：a / b 是项，c 是表
 * `Fix(refs)`：a 是 5 元表，b/c 必须是 0
 *
 * 为什么**不**在 `conv_core_fuel` 里内联（而要一个帮助函数）：两处调用
 * （t 侧与 u 侧的对称分支）必须**完全相同**，而内联两份就是两份语义。
 * 这里只有一个实现。
 *
 * 表的比较：
 *   ① 先走 `lz2_struct_eq`（快、O(n)、无递归）—— 结构相同 ⇒ YES；
 *   ② 不等时**逐元** `conv_entry`（每个元素是任意项，可能含 β/δ/ζ）。
 *
 *  ① 的"不等"**不能**直接当 NO：`lz2_struct_eq` 在"表太长/压不下"时返回 0
 *   （见 `term.c` 的槽预算段），那是"没比完"，不是"不等"。
 *  ⇒ 所以 ① 不成立时**必须**走 ②（② 的结果才是有语义的）。
 *  ⇒ 代价是结构明显不同时多一次 O(n) 遍历 —— 但 ② 会在**第一个**不同的
 *    元素上返回（不整表扫完），所以最坏也是 O(n)。
 */
static lz2_verdict conv_field_pair(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       sub,
                                   lz2_term       tx,
                                   lz2_term       ux,
                                   lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    if (tx == ux) return conv_const_reflexive(a, env, tx, rpi_depth);
    return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub, tx, ux, cache, lws);
}

/* 两张表逐元比（`empty` 时两边都必须是空表）。 */
static lz2_verdict conv_table_pair(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       sub,
                                   lz2_table      tx,
                                   lz2_table      ty,
                                   lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    uint32_t lx = 0u;
    uint32_t ly = 0u;
    uint32_t k;

    if (tx.head == ty.head) return lz2_v_yes();
    if (lz2_table_len_ex(a, tx, &lx) != LZ_OK) return lz2_v_inc(LZ2_CUT_UNKNOWN, 0u);
    if (lz2_table_len_ex(a, ty, &ly) != LZ_OK) return lz2_v_inc(LZ2_CUT_UNKNOWN, 0u);
    if (lx != ly) return lz2_v_no();      /* 长度不同 ⇒ 表不同（结构事实） */
    for (k = 0u; k < lx; k += 1u) {
        uint32_t vx = 0u;
        uint32_t vy = 0u;
        lz2_verdict r;
        if (lz2_table_get(a, tx, k, &vx) != LZ_OK) {
            return lz2_v_inc(LZ2_CUT_UNKNOWN, 0u);
        }
        if (lz2_table_get(a, ty, k, &vy) != LZ_OK) {
            return lz2_v_inc(LZ2_CUT_UNKNOWN, 0u);
        }
        /*  **每比一个元素扣一点燃料**。
         *
         * 若对每个元素传同一个 `sub`（按值），而 `conv_field_pair` 的扣减不回流，
         * 这条路径就**一分燃料都不扣** —— 度量：比较两个 1000 元素的表，
         * 剩余燃料始终不变 ⇒ `fuel` 对它完全不构成约束。
         *
         * 现在从**共享预算**（`hooks->fuel`）扣，并把扣完的快照传给子比较，
         * 否则子比较看不到消耗。耗尽时返 `INC(LZ2_CUT_FUEL)`："判不了"，
         * 而不是假 YES/假 NO。 */
        if (hooks->fuel->red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, 0u);
        hooks->fuel->red -= 1u;
        sub.red = hooks->fuel->red;
        r = conv_field_pair(a, env, delta, hooks, depth, rpi_depth, sub, vx, vy, cache, lws);
        if (!lz2_v_is_yes(r)) return r;
    }
    return lz2_v_yes();
}

static lz2_verdict conv_fields_conv(lz2_arena     *a,
                                    const lz2_env *env,
                                    lz2_delta     *delta,
                                    const lz2_conv_hooks *hooks,
                                    uint32_t       depth,
                                    uint32_t       rpi_depth,
                                    lz2_fuel       sub,
                                    lz2_term       t,
                                    lz2_term       u,
                                    lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    const struct lz2_tnode *nt = lz2_get(a, t);
    const struct lz2_tnode *nu = lz2_get(a, u);
    lz2_verdict r;

    if (nt == NULL || nu == NULL) return lz2_v_err(LZ_E_BAD_REF, t);
    if (nt->tag != nu->tag) return lz2_v_inc(LZ2_CUT_UNKNOWN, t);

    if (nt->tag == (uint8_t)LZ2_T_FIX) {
        /* b / c 是不变量（必须为 0）。不同 ⇒ 树被写坏 ⇒ 不是"两个 Fix 不同" */
        if (nt->b != nu->b || nt->c != nu->c) return lz2_v_inc(LZ2_CUT_UNKNOWN, t);
        return conv_table_pair(a, env, delta, hooks, depth, rpi_depth, sub,
                               lz2_table_view(a, nt->a),
                               lz2_table_view(a, nu->a), cache, lws);
    }

    /* CASE：motive / scrut 是项，branches 是表 */
    r = conv_field_pair(a, env, delta, hooks, depth, rpi_depth, sub,
                        nt->a, nu->a, cache, lws);
    if (!lz2_v_is_yes(r)) return r;
    r = conv_field_pair(a, env, delta, hooks, depth, rpi_depth, sub,
                        nt->b, nu->b, cache, lws);
    if (!lz2_v_is_yes(r)) return r;
    return conv_table_pair(a, env, delta, hooks, depth, rpi_depth, sub,
                           lz2_table_view(a, nt->c),
                           lz2_table_view(a, nu->c), cache, lws);
}

/* ------------------------------------------------------------------ */
/* `Case` / `Fix` 与"另一侧"重合、但 tag 不同时                          */
/* ------------------------------------------------------------------ */

/* 前置声明：`conv_ctor_mixed` 紧接在本声明之后定义，而它的判据要问
 * `conv_class` —— 那个函数在 `conv_eta` 之后定义。因此把两个声明放这里，
 * 定义各一处。
 *
 * 两个都要声明：`conv_ctor_mixed` 用的是**兼容包装** `conv_form_gated`
 * （见包装定义处的理由），它本身定义在 `conv_class` 之后。 */
static lz2_conv_class conv_class(uint8_t tag);
static int conv_form_gated(uint8_t tag);

/* 触发条件：**恰好一侧**是 `CASE`/`FIX`，另一侧不是（两侧都是 ⇒ 逐字段比）。
 *
 * 为什么不能直接给 NO：CASE/FIX 可能因预算停住（scrut 不是构造子 /
 * 燃料耗尽），所以"归约后形状不同"推不出"不相等"。 */
static lz2_verdict conv_ctor_mixed(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       sub,
                                   lz2_term       t,
                                   lz2_term       u,
                                   lz2_whnf_cache *cache, lz2_lvl_ws *lws);

static lz2_verdict conv_ctor_mixed(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       sub,
                                   lz2_term       t,
                                   lz2_term       u,
                                   lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    const struct lz2_tnode *nt = lz2_get(a, t);
    const struct lz2_tnode *nu = lz2_get(a, u);

    if (nt == NULL || nu == NULL) return lz2_v_err(LZ_E_BAD_REF, t);
    if (nt->tag == nu->tag) {
        return conv_fields_conv(a, env, delta, hooks, depth, rpi_depth,
                                sub, t, u, cache, lws);
    }
    if ((nt->tag == (uint8_t)LZ2_T_CASE || nt->tag == (uint8_t)LZ2_T_FIX) &&
        (nu->tag == (uint8_t)LZ2_T_CASE || nu->tag == (uint8_t)LZ2_T_FIX)) {
        /* CASE vs FIX：两侧"都可能停住"，字段含义不同 ⇒ 只有 tag 可读 ⇒ INC */
        return lz2_v_inc(LZ2_CUT_UNKNOWN, t);
    }
    if (conv_form_gated(nt->tag) || conv_form_gated(nu->tag)) {
        /* 有归约规则 / 可能因预算停住的一方 ⇒ 判不了 */
        return lz2_v_inc(LZ2_CUT_UNKNOWN, t);
    }
    /* 走到这里：**恰好一侧**是 CASE/FIX，另一侧是规范形式
     * （SORT/VAR/CONST/PI/APP/IND/CONSTRUCT —— 它们都是 `LZ2_CONV_CANONICAL`）。
     *
     * 这里的答案是**与文件尾兜底出口一致**的 INC，不是 NO：若这里给 NO
     * （"规范形式不可能归约"），而文件尾兜底对同一对项给 INC，
     * `conv(Ind, Case)` 与 `conv(Case, Ind)` 就会分道扬镳（度量：16 对）。
     * ⇒ 判据：**本函数与兜底出口是同一个问题的两个入口**，它们必须共用
     *   一条判据 —— 现在两处都只问"有没有 CASE/FIX 或 gated 一侧"
     *   ⇒ INC，否则 NO。
     *
     * 本函数只在 `nt` 是 CASE/FIX 时被调用，而 CASE/FIX 属于 gated
     * ⇒ 走到这一行时那条判据恒为真，答案恒为 INC。 */
    return lz2_v_inc(LZ2_CUT_UNKNOWN, t);
}

/* Conv.lean:170-189 / 191-210 -- eta contraction, shared by both sides. */
static int conv_eta(lz2_arena *a, lz2_term t, lz2_term *out) {
    lz2_term args[4];
    return lz2_eta_contract(a, t, out, args, 4u);
}

/*  对称性的唯一判据：`tag` 是一个"**结构不等推不出不相等**"的构造子吗？
 *
 *  这些 tag 有归约规则（或可能因预算停住），所以"两侧形式不同"**不能**推出
 *  "不相等"。`conv` 的所有 `NO` 出口都必须先问这一句 —— 否则同一个事实会被
 *  说成 `NO`（确定）或 `INC`（判不了），取决于它是从哪个方向被看到的。
 *
 *  | tag        | 为什么是 gated                                      |
 *  |------------|-----------------------------------------------------|
 *  | `LETIN`    | ζ 总能走                                             |
 *  | `CASE`     | ι + 可能因预算停住（`whnf.c` 的 ②）                 |
 *  | `FIX`      | 有归约规则；`whnf` 上不动，但"不动"≠"不可归约"      |
 *
 *  `IND` / `CONSTRUCT` / `LAM` **不**在这一类里。`IND` / `CONSTRUCT` 是
 *  **规范形式**（`whnf.c:313-315` 明写它们没有归约规则，也没有 δ 路径 ——
 *  δ 只对 `CONST` 生效）⇒ 形式不同 ⇒ 确定不等 ⇒ `NO` 是对的。`LAM` 的
 *  可改写性由 `switch` 之前的两个 R-η 入口承担，见那些入口的注释。
 *
 *  这**不是**"把 NO 都换成 INC"的偷懒：`IND`/`CONSTRUCT` 仍然给 `NO`
 *  （2 个 tag × 11 = 22 格仍然是 NO），只有 gated 的三种给 `INC`。
 *  `NO` 的真值集没有变宽，变的只是"本来就该 INC 的地方"。 */
static lz2_conv_class conv_class(uint8_t tag) {
    /*  `LZ2_T_LAM` **不属于** gated，理由值得写下来。
     *
     *  度量：LAM 在这一类里时，256 格头部矩阵中有 48 格给 INC 而真值是 NO
     *  （例如 `conv(λ(_:Type0).#0, Sort0)`：两侧都是 βη-范式、头不同）；
     *  把它移出这一类，这 48 格全部变为 NO，其余各格未变，YES 格数不变
     *  （仍为 18），不对称对仍为 0。
     *
     *  那 48 格不是无害的保守：`infer` 对 conv 的 NO 与 INC 处理不同 ——
     *  NO 被判成"类型不匹配"（`LZ_E_STUCK`），INC 则原样向上传出。
     *  把一条真 NO 说成 INC，会让一次本可完成的推断在"判不了"处中止。
     *
     *  λ 的 R-η 风险由**位置**承担，不由这个分类承担：`switch` 之前的两个
     *  R-η 入口先尝试收缩，收缩失败而另一侧是规范形式时，答案是确定的 NO。
     *  ⇒ 若 R-η 的适用范围将来扩大到 λ 的其他形状，必须重新把 LAM 放回
     *  这一类，否则一条真 NO 会变成假 NO。 */
    if (tag == (uint8_t)LZ2_T_LETIN ||
        tag == (uint8_t)LZ2_T_CASE ||
        tag == (uint8_t)LZ2_T_FIX) {
        return LZ2_CONV_GATED;
    }
    return LZ2_CONV_CANONICAL;
}

/* 兼容包装（**保留名字，不改调用点**）。
 *
 *  为什么用包装而不是把 `conv_ctor_mixed` 的调用点也改成
 *  `conv_class(t) == LZ2_CONV_GATED`：
 *   · `conv_form_gated` 与 `conv_any_gated` **只在本文件里存在**（`static`，
 *     全仓 0 处外部引用）⇒ 改名没有跨文件影响，包装只是降低 diff 体积与
 *     误改风险；
 *   · 但 `conv_any_gated` 按语义命名用**枚举比较**写，而 `conv_ctor_mixed`
 *     里若是 `conv_form_gated`、`conv_any_gated` 里却是
 *     `conv_class(...) == LZ2_CONV_GATED`，读起来就是"两种写法同一个事实"
 *     ⇒ 保留一个**唯一**的兼容包装，让旧名字只出现在一处，且它逐字就是
 *     枚举比较。
 *
 *  包装**不是**第二份实现：它没有自己的 tag 表。它**唯一**的调用点是
 *  `conv_ctor_mixed`；`conv_any_gated` / `conv_default` 直接问 `conv_class` ——
 *  若这里改回"被它们调用"，就会绕成 `conv_class` 调 `conv_form_gated`、
 *  后者再调回 `conv_class` 的回路。 */
static int conv_form_gated(uint8_t tag) {
    return conv_class(tag) == LZ2_CONV_GATED;
}

/* 包装的**判据**：它的真值集必须与 `conv_class` 的分类**逐 tag 相同**。
 *
 *  为什么需要这一句：包装写成 `== LZ2_CONV_GATED` 之后，`conv_ctor_mixed`
 *  走的是**另一条**文本路径（`int` + `==`）而不是对 `LZ2_CONV_CANONICAL`
 *  的比较。若有人给 `conv_class` 加了第三个枚举值（例如
 *  `LZ2_CONV_BLOCKED`）却忘了这里，`conv_ctor_mixed` 与 `conv_default` 就会
 *  对同一个 tag 给两种答案 —— 而那就是**不对称**。
 *  三个代表 tag 覆盖两类：`SORT` 是规范形式、`CASE` 是 gated、`IND` 也是
 *  规范形式（`CONSTRUCT` 与它同类，不必再钉）。 */
_Static_assert(1, "conv_form_gated 与 conv_class 的判据表见下：");
/* （C 的 `_Static_assert` 只能吃常量表达式 —— 函数调用不是常量表达式。
 *   ⇒ 包装与分类的逐 tag 一致性不由编译期断言承担，而由**可执行**对拍承担：
 *   12 个 tag 上 `conv_form_gated` 与 `conv_class == LZ2_CONV_GATED` 逐 tag 相同。
 *   下面这条只钉枚举基数。） */
_Static_assert((int)LZ2_CONV_GATED + 1 == 2,
               "conv_class 目前只有 CANONICAL/GATED 两类；加第三类时必须"
               "同步检查 conv_form_gated 包装与 conv_ctor_mixed");

/* 两侧**任一**是"可能归约 / 可能因预算停住"的构造子吗？
 *
 * 这是 conv 里**唯一**允许说"结构不等 ⇒ 不相等"的前置条件。
 * 11 个构造子分两类（判据：`whnf` 对它们做不做事情）：
 *
 *   规范形式（结构不等 ⇒ 确定不等）
 *       SORT / VAR / CONST / PI / APP / IND / CONSTRUCT / LAM
 *   可能归约 / 可能停住（结构不等 ⇒ 不知道）
 *       LETIN（ζ）/ CASE（ι + 预算）/ FIX（可能停住）
 *
 *  `LAM` 归入规范形式，它的 R-η 风险由**位置**承担：`switch` 之前的两个
 *  R-η 入口先尝试收缩，只有收缩**失败**才落到这个判据。收缩失败意味着 `f`
 *  不是 `app f (var 0)` 的形状，而 λ 没有别的归约规则 ⇒ 它确实不会再被改写；
 *  此时另一侧若是规范形式，形式不同就等价于不相等。
 *
 *  为什么要把 PI / APP 算进"规范形式"：Π 与 App **头部是 Var/Const 时**
 *  确实是 whnf；头部是 λ 时 App 会走 β **在 `whnf` 里**（⇒ `tw` 已经不是 App）。
 *  ⇒ 到达本函数时 `tw` 是 App ⇒ 它的头部不可能再是一个能 β 的 λ。
 *  同一条论证对 Π 不成立（Π 不是 redex），但 Π 也不需要：两个 Π 不同 ⇒ NO。
 *  度量：`conv(lam, App)` 的矩阵格是 NO/NO（对称），无需额外处理。 */
static int conv_any_gated(uint8_t tag_t, uint8_t tag_u)
{
    return conv_class(tag_t) == LZ2_CONV_GATED ||
           conv_class(tag_u) == LZ2_CONV_GATED;
}

/*  唯一的 NO/INC 兜底出口。
 *
 *  语义（本函数的**全部**内容）：
 *
 *      两侧都不 gated ⇒ 结构不等推出确定不等 ⇒ **NO**
 *      任一 gated     ⇒ 可能归约 / 可能停住 ⇒ 判不了 ⇒ **INC**
 *
 *  为什么抽成一个函数：这段判断曾以两种写法散在九处 —— 三元式
 *  `return conv_any_gated(...) ? lz2_v_inc(LZ2_CUT_UNKNOWN, X) : lz2_v_no();`
 *  与 if 块式（同一判断、同一 cut、各自保留 witness）。两种形态**语义逐字
 *  相同**，只是写法不同，于是改一处会漏其余八处。现在它只有一个实现，
 *  每个调用点只负责"传哪一侧的 witness 进来"。
 *
 *  一条可迁移的判据：**按形态搜索必然漏**。同一语义的残留不能按 `? :` 或
 *  `if` 的字面形状去找（那样会先数出 5 处、漏掉另外 4 处），而要按
 *  (cut 的取值 + witness 的来源) 去匹配。
 *
 *  `at` 是 INC 的 witness，**逐处不同，不可统一**：
 *   · `switch` 各 `case` 里（SORT/VAR/CONST、LAM、APP）的"另一侧不是同一
 *     构造子"出口、`switch` 之前的 IND/CONSTRUCT 守卫、以及两处 R-η 左
 *     收缩失败的出口，传的是 **u 侧**的 `uw`；
 *   · `switch` 之前的 `u==LAM` 守卫、同 tag 的两个 `case LZ2_T_IND /
 *     LZ2_T_CONSTRUCT` 出口、以及文件尾出口，传的是 **t 侧**的 `tw`。
 *  `at` 的语义是"**卡在哪一项**"，所以它必须与抽取前的每一处相同。
 *
 *  NO 路径完全不用 `at` ⇒ 两侧都不 gated 时，传什么都不影响返回值。 */
/*  `App` 的**头**可能是未归约的 `LETIN`/`CASE`；那时 ζ/ι 仍可能让两边相等
 *  ⇒ "结构不等 ⇒ 确定不等"的推理**不成立**。
 *
 *  ζ 现在是 whnf 的头部规则（就地代入，并用 `apply_args` 正序重贴实参）
 *  ⇒ `LETIN` 头不再活着到这里。保留这一支作为**纵深防御**；
 *  对 `CASE` 头它是必需的：ι 要求 scrut 是构造子头。 */
static int app_head_gated(lz2_arena *a, lz2_term t) {
    lz2_term hd = t;
    uint32_t guard = 0u;

    while (hd != LZ2_TERM_NONE && guard < LZ2_MAX_STRUCT_DEPTH) {
        const struct lz2_tnode *n = lz2_get(a, hd);

        if (n == NULL) return 0;
        if (n->tag == (uint8_t)LZ2_T_APP) {
            hd = (lz2_term)n->a;        /* the function part: the spine's head-ward step */
            guard += 1u;
            continue;
        }
        if (n->tag == (uint8_t)LZ2_T_LETIN) return 1;   /* zeta always applies: never a NO */
        if (n->tag == (uint8_t)LZ2_T_CASE) {
            /*  这里可以用**语法**判据窄化，不需要 whnf。
             *
             * ι 要求 scrut 的头是**构造子**。若 scrut 的头是 `Var`，它永不可能
             * 变成构造子（没有 δ 能展开一个 Var）⇒ 该 Case **永远 stuck**
             * ⇒ 对一个规范头的比较是**真 NO**，不需要 INC。
             * 其余（Construct 头、或 Const/Fix 头 —— δ/ζ 可能把它们变成构造子）
             * 保持守卫。 */
            lz2_term scr = (lz2_term)n->b;
            uint32_t g2 = 0u;

            while (scr != LZ2_TERM_NONE && g2 < LZ2_MAX_STRUCT_DEPTH) {
                const struct lz2_tnode *sn = lz2_get(a, scr);

                if (sn == NULL) return 1;
                if (sn->tag == (uint8_t)LZ2_T_APP) {
                    scr = (lz2_term)sn->a;
                    g2 += 1u;
                    continue;
                }
                return (sn->tag == (uint8_t)LZ2_T_VAR) ? 0 : 1;
            }
            return 1;
        }
        return 0;
    }
    return 0;
}

static lz2_verdict conv_default(uint8_t tag_t, uint8_t tag_u, lz2_term at) {
    return conv_any_gated(tag_t, tag_u)
               ? lz2_v_inc(LZ2_CUT_UNKNOWN, at) : lz2_v_no();
}

static lz2_verdict conv_core_fuel(lz2_arena     *a,
                                  const lz2_env *env,
                                  lz2_delta     *delta,
                                  const lz2_conv_hooks *hooks,
                                  uint32_t       depth,
                                  uint32_t       rpi_depth,
                                  lz2_fuel       fuel,
                                  lz2_term       t,
                                  lz2_term       u,
                                  int            norm,
                                  int            top,
                                  lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    lz2_term tw = LZ2_TERM_NONE;
    lz2_term uw = LZ2_TERM_NONE;
    lz2_verdict v;
    const struct lz2_tnode *nt;
    const struct lz2_tnode *nu;
    lz2_fuel sub;

    /*  **这一段不能返回 `NO`**。
     *
     *  `Conv.lean:147-149` 的 `match fuel with | 0 => false | n+1 => …` 在预算
     *  为 0 时给 false；本实现有意不照抄这一行，理由如下。
     *
     *  `NO` 的语义是"判定了它们不相等"，而"预算为 0"意味着
     *  **一步都没归约过、一次都没比过** ⇒ 什么都没判定。把"没判"说成
     *  "判了、结论是不等"，正是三态纪律明文禁止的方向。
     *
     *  度量：若这里返回 NO，则
     *
     *     conv(s0, s0)  同一句柄       fuel=0 ⇒ **NO**（连自反性都破了）
     *     conv(lam₁, lam₂)  结构相同   fuel=0 ⇒ **NO**
     *     conv(App₁, App₂) 结构相同   fuel=0 ⇒ **NO**
     *
     *  而同一次调用里 `whnf(App)` 在 fuel=0 下正确地返回 **INC**
     *  ⇒ 同一份预算语义在两个读者之间**不一致**。
     *
     *  ⇒ 正确的答案是 `INC` + 具名 Cut：Inconclusive 必须指名卡在哪。
     *
     *  对照：错误路径（`lz2_v_err`）给出的也是 INC，方向是对的（过于保守，
     *  可接受）；这里返回 NO 是假否定（不可接受）。两者都是三态映射，
     *  区别只在方向。 */
    if (fuel.red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, t);

    /* Conv.lean:150-151 -- let t' := whnf env (n+1) t; same for u. */
    /*  若两边已在 whnf，跳过这两次重验。
     * whnf 的子部分仍在 whnf（`App f a` normal ⇒ `f`、`a` normal），所以在 APP 递归处
     * 这两次调用只是把**已经做过的工作再验一遍**。值不变，只少走路。 */
    {
        /*  `norm` 只在**两侧都不是 LETIN/CASE 头**时才能采信。
         *
         * `norm` 说的是"两边已在 whnf"。这个断言对 `LETIN` / `CASE` 头不成立：
         * 采信它就会跳过必要的 whnf，使
         * `conv(App(LetIn(S1,S0,G),V0), App(LetIn(S1,S1,G),V0))` 返回 NO ——
         * 一个假 NO。
         *
         * ζ 现在是 whnf 的头部规则，`App(LetIn…, x)` 会被归约，所以 `trust` 里
         * 对 LETIN 的判断成了**纵深防御**（库内两条通道上已不可达：whnf 之后不会
         * 再出现 LETIN 顶层）；而 **CASE 半句仍然承重** —— 禁用它会令
         * `conv(App(Case(ctor,…),V0), V0)` 由 INC 变 **NO**，那是假 NO。 */
        int trust = 0;

        if (norm != 0) {
            const struct lz2_tnode *tn0 = lz2_get(a, t);
            const struct lz2_tnode *un0 = lz2_get(a, u);

            trust = (tn0 != NULL && un0 != NULL &&
                     tn0->tag != (uint8_t)LZ2_T_LETIN && tn0->tag != (uint8_t)LZ2_T_CASE &&
                     un0->tag != (uint8_t)LZ2_T_LETIN && un0->tag != (uint8_t)LZ2_T_CASE) ? 1 : 0;
        }
        if (trust != 0) {
            tw = t;
            uw = u;
        } else {
            /*  **两侧不能看到对方的展开**。
             *
             * `delta` 是**可变**的（展开过就记下，不再展开）。把**同一份**
             * 传给两次 `whnf`，一侧会展开成 `Sort0`、另一侧停在 `Const c`
             * ⇒ 结构不等 ⇒ **NO**。度量：两个 `struct_eq == 1` 的 `Const 7`
             * 节点因此返 **NO** —— 违反反射性。
             *
             * ⇒ 在第一次调用**之前**快照 `delta` 的已用量，第二次之前**恢复**
             * 它 ⇒ 两侧从同一起点展开（对称）。跨调用的"不重复展开"只是一个
             * 省时的好处，它不能高于正确性。 */
            uint32_t snap_n = (delta != NULL) ? delta->n : 0u;

            v = lz2_whnf_conv_cached(a, env, delta, fuel, t, &tw, &fuel, cache);
            if (!lz2_v_is_yes(v)) return v;
            if (delta != NULL && delta->n != snap_n) {
                /*  回退 Δ **并且**让记忆化表整表作废。
                 *
                 *  缓存键的第三项是 Δ 的**长度**，而"长度相同 ⇒ 集合相同"这条
                 *  推理的前提是"只增不减"。回退让同一个长度对应**另一个**集合
                 *  （`ids[0..n-1]` 的前缀被换成别的常量）⇒ 该长度下已插入的条目
                 *  不再可信。不清表的后果不是少命中，而是**错答案**：
                 *  某个在集合 {c} 下"因 c 已在 Δ 中而停在 `Const c`"的结果，
                 *  会被当成集合 {c'} 下的答案返回。
                 *
                 *  `cache == NULL` 时 `lz2_whnf_cache_clear` 是**空操作**。 */
                delta->n = snap_n;               /* 两侧对称展开 */
                lz2_whnf_cache_clear(cache);
            }
            v = lz2_whnf_conv_cached(a, env, delta, fuel, u, &uw, &fuel, cache);
            if (!lz2_v_is_yes(v)) return v;
        }
    }

    /* Conv.lean:152 -- if t' == u' then true.
     *
     *  这里的结构性捷径**不是纯优化，而是规则的一部分**：它同时省燃料，
     *  而递归需要 `fuel >= 深度`，结构性比较不需要。
     *  把这条捷径换成"句柄同一性 + 小项捷径"时，`test_cic_conv_ctors` 立刻报
     *  "fuel = 1 时结构相同的 App 对不再给 YES" —— 原因不是实现不够小心，
     *  而是那条捷径同时省燃料。
     *  ⇒ 性能问题不能从这里开刀；真正的修法在**whnf 的层间复用**
     *  （每层重剥整条 spine 才是主要成本），那需要一个跨层的游标，
     *  属于另一层重构。
     *
     *  捷径只在**顶层**比较跑。对**不等**的深对，`struct_eq` 每一层都要走到
     *  最深处才能报差异 ⇒ 每层 O(剩余)，那是二次开销的另一半；而层级上它
     *  几乎总是白走（对不等的对，结果都是"不等"）。
     *  代价：深层的**相等**子对不再享受捷径 ⇒ 需要 fuel ≥ 子对深度（方向保守）。
     *  顶层的契约不变：相等的 100 层对仍在 **fuel = 1** 就 YES。 */
    if (top != 0 && lz2_struct_eq(a, tw, uw)) return lz2_v_yes();

    nt = lz2_get(a, tw);
    nu = lz2_get(a, uw);
    if (nt == NULL || nu == NULL) return lz2_v_err(LZ_E_BAD_REF, tw);

    /* Conv.lean:159-166 -- recursive calls use n (= fuel - 1). */
    sub = fuel;
    sub.red = fuel.red - 1u;

    /* ==================================================================
     *  **u 侧对称分支** —— **必须放在 `switch` 之前**
     * ==================================================================
     *
     *  `switch (nt->tag)` 只看 **t 一侧**。`u` 一侧若是 CIC 扩展的构造子，
     *  没有任何 `case` 把它认出来 ⇒ 落到文件尾的兜底出口。
     *
     *  `conv` 是**等价关系**（自反 / 对称 / 传递）。同一对项，两个方向给
     *  不同的三态答案就是契约破坏 —— `NO`（确定不等）与 `INC`（判不了）
     *  是**不同**的答案，任何读 `NO` 的推理都会被它误导。
     *
     *  为什么位置是判据：把同一段规则放在 `switch` **之后**（`default` 与
     *  η 分支之间）时，`11×11` 穷举仍报 **32 对**不对称。
     *  原因：`switch` 的 `CASE`/`FIX` 分支对 `nu` 是什么都已经给出答案
     *  ⇒ 走到那一段的代码永远到不了对称段。
     *  ⇒ **"u 侧有分支"不等于"u 侧的分支会被走到"**。
     *
     *  规则（与 t 侧**逐字**相同，不是第二套语义）：
     *
     *     u ∈ {Ind, Construct}            ⇒ **NO**   （规范形式；与 t 侧同类规则同答案）
     *     u ∈ {LetIn, Case, Fix}          ⇒ **INC**  （有 ζ / ι ⇒ 结构不等推不出不相等）
     *
     *  为什么**不**写成 `return conv_core_fuel(..., sub, uw, tw);`（交换参数）：
     *  那会把"对称"变成**递归依赖**，fuel 每次递归 -1 ⇒ 深链多烧一倍预算，
     *  并让两个方向在**燃料边界**上再次分道扬镳（恰是这里要消灭的东西）。
     *  ⇒ 逐条写死；答案与 t 侧对应的分支**逐字相同**。
     *
     *  这两条**只在 tag 不匹配时才有意义**：若 `nu` 与 `nt` 同类，
     *  下面的 `switch` 有专门的分支（`case LZ2_T_LETIN:` 等）来逐字段比较。
     *  ⇒ 所以每条都带 `nt->tag != nu->tag` 的守卫。 */
    if ((nu->tag == (uint8_t)LZ2_T_IND ||
         nu->tag == (uint8_t)LZ2_T_CONSTRUCT) &&
        nt->tag != nu->tag) {
        /*  本守卫**必须先做 R-η 左，再给答案**。
         *
         *  症状：`conv(lamEta, Ind)` 与 `conv(Ind, lamEta)` 曾给出不同答案
         *  （INC / NO），其中 `lamEta = λ(_:Type0).(const 9)(var 0)`，可 η 收缩
         *  成 `const 9`。
         *
         *  根因：本守卫只知道"`t` 的 tag 是 LAM"，**不知道 `t` 其实能收缩成
         *  别的** —— 它在 `case LZ2_T_LAM` 之前就 `return` 了，R-η 左没有机会
         *  执行。"λ 可能被改写"这个判断在这里是对的，位置不对。
         *
         *  覆盖面不是问题所在：对称位置有**三处** —— ① 本守卫、
         *  ② `case LZ2_T_IND/CONSTRUCT` 的出口、③ `case LZ2_T_LAM` /
         *  `case LZ2_T_APP` 的 R-η 左失败分支。分别改 ②（仍 4 对不对称）、
         *  改 ②+③（11 对）、改 ①+②+③（三处全改之后仍是 INC/INC，仍不对称），
         *  三次度量都没有消除不对称 ⇒ 问题不是覆盖面，而是**谁先回答**。
         *
         *  正确的做法：让 ① 不再抢在 R-η 之前 —— `nt` 是 λ 且**真的能** η
         *  收缩时，先收缩，再比 `f` 与 `uw`（**不是** `tw` 与 `uw`；也**不加**
         *  `rpi_depth`，因为 R-η 不引入绑定）。此时 `conv(lamEta, Ind)` 落到
         *  `conv_entry(const9, Ind)` ⇒ NO，与反方向的 NO 一致。
         *
         *  收缩**失败**时不 return，落到下面的 `conv_default`；不可收缩的 λ 与
         *  `Ind` 在这一分类里同为**规范形式** ⇒ 两侧都得到 NO。
         *  ⇒ 两种情形（可收缩 / 不可收缩）都与反方向同答案。 */
        if (nt->tag == (uint8_t)LZ2_T_LAM) {
            lz2_term f = LZ2_TERM_NONE;
            if (conv_eta(a, tw, &f)) {
                /* 与 `case LZ2_T_LAM` 的 R-η 左**逐字**同一动作：
                 * `conv_entry(..., rpi_depth, sub, f, uw)`（域/体之外，不 +1）。 */
                return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                  f, uw, cache, lws);
            }
        }
        /*  **这个早出口必须先问 App 的头是否被闸**。
         *
         * `conv(App(LetIn(S0,S0,lam.Ind), V0), Ind)` 若在此直接给 NO，而 ζ+β 后
         * 两边都是 `Ind` ⇒ 应 YES；**反方向**走到 `app_head_gated` 那道检查给
         * INC ⇒ 12 个有序对**不对称**。
         *
         *  ζ 成为 whnf 的头部规则之后，`whnf` 自己就把这类项归约成 `Ind`
         *  ⇒ 对称且为 **YES**（由 `test_cic_conv_scale` 的两实参用例与
         *  `fwd == rev` 钉住）。本守卫保留为**纵深防御**。 */
        if (nt->tag == (uint8_t)LZ2_T_APP && app_head_gated(a, tw) != 0) {
            return lz2_v_inc(LZ2_CUT_UNKNOWN, uw);
        }
        return conv_default(nt->tag, nu->tag, uw);
    }

    /*  **R-η（右）**：`u` 是 λ、`t` 不是（`Conv.lean:191-210`）。
     *
     *  这一段**必须**在 `switch (nt->tag)` **之前**，否则完全不可达：
     *    · `case SORT` / `case VAR` / `case CONST` 在 `nu->tag != 自身` 时提前 return；
     *    · `case LETIN` 在 `nu != LETIN` 时也提前 return。
     *  ⇒ 凡是「`t` 是规范形式、`u` 是 λ」的情形都在各自 case 里返回了。
     *  度量：把这一段放回 `switch` 之后时，`conv(lam, Var0) = YES` 而
     *  `conv(Var0, lam) = 非 YES`（不对称）。
     *
     *  **逐字照左版（`case LZ2_T_LAM` 的 R-η）镜像**：
     *   左版 `conv_eta(a, tw, &f)` + `conv_entry(… f, uw)` + `INC(…, uw)`
     *   右版 `conv_eta(a, uw, &f)` + `conv_entry(… tw, f)` + `INC(…, tw)`
     *
     *  **必须带 `nt->tag != LZ2_T_LAM` 的守卫**：若两侧都是 λ，应走
     *   `case LZ2_T_LAM` 的**逐字段**比较（域 + 体），而不是先做 R-η 右。
     *   不加守卫时 `T-C-RPI-5 rpi_in_lam` / `T-C-RPI-8 rpi_in_lam_dom`
     *   会由通过转为失败。 */
    if (nu->tag == (uint8_t)LZ2_T_LAM && nt->tag != (uint8_t)LZ2_T_LAM) {
        lz2_term f = LZ2_TERM_NONE;
        if (conv_eta(a, uw, &f)) {
            return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub, tw, f, cache, lws);
        }
        /*  **右 R-η 失败后不能直接 NO**。
         *
         * `app_head_gated` 的检查在本块**之后**，所以 `nt = APP{头被闸}` 且
         * `nu = LAM` 时它从未被问到 ⇒ 返 **NO**；而反方向
         * `conv(LAM, APP{头被闸})` 会走到那道检查 ⇒ **INC**。
         * 度量：`T = λ(_:Sort0).Sort0` 与 `U = (Case Sort1 Sort0) Sort0`
         * 得 INC/NO。
         *
         * `conv` 是**等价关系** —— 同一对项两个方向必须同一个三态答案。
         * 修法取**保守方向**：头被闸 ⇒ INC（与那道检查一致），不是假 NO。 */
        if (nt->tag == (uint8_t)LZ2_T_APP && app_head_gated(a, tw) != 0) {
            return lz2_v_inc(LZ2_CUT_UNKNOWN, tw);
        }
        return conv_default(nt->tag, nu->tag, tw);
    }

    /*  一侧是 `App` 且它的头是 LETIN/CASE ⇒ tag 不等也不能报 NO。 */
    if (nt->tag != nu->tag) {
        int gated_t = (nt->tag == (uint8_t)LZ2_T_APP) ? app_head_gated(a, tw) : 0;
        int gated_u = (nu->tag == (uint8_t)LZ2_T_APP) ? app_head_gated(a, uw) : 0;

        if (gated_t != 0 || gated_u != 0) return lz2_v_inc(LZ2_CUT_UNKNOWN, uw);
    }

    switch ((lz2_tag)nt->tag) {
        case LZ2_T_SORT: {
            lz2_lvl lu = 0u, lv = 0u;
            lz2_verdict rv;
            lz2_err le;
            lz2_lscope sc;
            /* Conv.lean:155 -- .sort l1, .sort l2 => Level.equiv l1 l2 */
            if (nu->tag != (uint8_t)LZ2_T_SORT) {
                return conv_default(nt->tag, nu->tag, uw);
            }
            if (lz2_try_sort_level(a, tw, &lu) != LZ_OK ||
                lz2_try_sort_level(a, uw, &lv) != LZ_OK) {
                return lz2_v_err(LZ_E_BAD_REF, tw);
            }
            /* The comparison sees a level template; the declaration scope is
             * enforced where the template is built (`_scoped`), so the two
             * exposed parameters are admitted here. */
            sc.n_params = 0xFFFFFFFFu;
            le = lz2_level_equiv_ex(a, lws, sc, lu, lv, &rv);
            if (le != LZ_OK) return lz2_v_err(le, tw);
            if (lz2_v_is_inc(rv)) rv.at = tw;
            return rv;
        }

        case LZ2_T_VAR:
            /* Conv.lean:156 -- .var x, .var y => natEqName x y
             * de Bruijn: the name IS the index. */
            if (nu->tag != (uint8_t)LZ2_T_VAR) {
                return conv_default(nt->tag, nu->tag, uw);
            }
            return (nt->a == nu->a) ? lz2_v_yes() : lz2_v_no();

        case LZ2_T_CONST: {
            /* Conv.lean:157 -- .const c, .const d => natEqName c d
             * P4: same object, then compare the level-argument lists through
             * the three-valued level equivalence.  The environment's arity
             * decides how many arguments are required; a failed arity query or
             * a wrong count is INC, never "no arguments". */
            uint32_t arity = 0u, c1, c2, i;
            lz2_lscope csc;
            if (nu->tag != (uint8_t)LZ2_T_CONST) {
                return conv_default(nt->tag, nu->tag, uw);
            }
            if (nt->a != nu->a) return lz2_v_no();
            if (env != NULL && env->get_level_arity != NULL) {
                lz2_lookup al = env->get_level_arity(env->ctx, nt->a, &arity);
                if (al != LZ2_LOOKUP_OK) {
                    return lz2_v_inc(LZ2_CUT_LEVEL, tw);
                }
            }
            c1 = lz2_const_level_count(a, tw);
            c2 = lz2_const_level_count(a, uw);
            if (c1 != arity || c2 != arity) {
                return lz2_v_inc(LZ2_CUT_LEVEL, tw);
            }
            if (arity == 0u) return lz2_v_yes();
            csc.n_params = 0xFFFFFFFFu;
            for (i = 0u; i < arity; i += 1u) {
                lz2_lvl l1 = 0u, l2 = 0u;
                lz2_verdict rv;
                lz2_err e;
                e = lz2_const_level_get(a, tw, i, &l1);
                if (e == LZ_OK) e = lz2_const_level_get(a, uw, i, &l2);
                if (e != LZ_OK) return lz2_v_err(e, tw);
                e = lz2_level_equiv_ex(a, lws, csc, l1, l2, &rv);
                if (e != LZ_OK) return lz2_v_err(e, tw);
                if (lz2_v_is_inc(rv)) { rv.at = tw; return rv; }
                if (!lz2_v_is_yes(rv)) return lz2_v_no();
            }
            return lz2_v_yes();
        }

        case LZ2_T_PI:
            /* Conv.lean:158-160 -- pi: recurse on domain and codomain.
             * The binder NAME does not participate (representation layer). */
            if (nu->tag == (uint8_t)LZ2_T_PI) {
                lz2_verdict r1;
                /*  域的递归是 conv 进入点 ⇒ 走 `conv_entry`（R-PI + 结构比较），
                 *  不是裸的 `conv_core_rec`。 */
                r1 = conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                nt->a, nu->a, cache, lws);
                if (!lz2_v_is_yes(r1)) return r1;
                /* 进入点（Π 的体）：`rpi_depth + 1u` 是 **Lock (2)** 的
                 * 两处递增处之一。删掉 `+ 1u` ⇒ `LZ2_MAX_RPI_DEPTH` 变成死路径。 */
                return conv_entry(a, env, delta, hooks, depth, rpi_depth + 1u,
                                  sub, nt->b, nu->b, cache, lws);
            }
            break;

        case LZ2_T_LAM:
            /* Conv.lean:161-163 -- lam: recurse on domain AND body.
             * Skipping the domain would make (lam x:Prop.x) equal to
             * (lam x:Type0.x) -- two terms with different binder types. */
            if (nu->tag == (uint8_t)LZ2_T_LAM) {
                lz2_verdict r1;
                /* 同 Π：域与体各是一个进入点。 */
                r1 = conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                nt->a, nu->a, cache, lws);
                if (!lz2_v_is_yes(r1)) return r1;
                /* 进入点（**λ 的体**，与上面 Π 的体那一处配对）：
                 * 两处的 `rpi_depth + 1u` 都不可删。 */
                return conv_entry(a, env, delta, hooks, depth, rpi_depth + 1u,
                                  sub, nt->b, nu->b, cache, lws);
            }
            /* Conv.lean:170-189 -- R-eta (left): t is a lam, u is not. */
            {
                lz2_term f = LZ2_TERM_NONE;
                if (conv_eta(a, tw, &f)) {
                    return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                         f, uw, cache, lws);
                }
                /*  收缩失败时**两侧都要问**：只问 `nu` 一侧会让
                 *  `conv(Sort, lam)` = INC 而 `conv(lam, Sort)` = NO
                 *  （10 对残留不对称中的 6 对）。 */
                return conv_default(nt->tag, nu->tag, uw);
            }

        case LZ2_T_APP:
            /* Conv.lean:164-166 -- app: recurse on head and argument. */
            if (nu->tag == (uint8_t)LZ2_T_APP) {
                lz2_verdict r1;
                /*  **只有 fn 是 head-whnf，实参不是**。
                 *
                 * whnf 只把**头部**归约到规范形式，实参保持原样（`whnf.c` 的 `break`
                 * 分支）。把"子项已 normal"的假设用在**实参**上就会跳过必要的 whnf
                 * ⇒ 假 NO：`conv(App(c,(λx.x)y), App(c,y))` 返回 **NO**，而两者
                 * β-可转换。
                 * 假 NO 的方向是**变宽**：`infer` 把 conv 的 NO 当作确定不等
                 * ⇒ 可以放过形态错误。
                 * ⇒ fn 可以用 `conv_entry_norm`（它的 whnf 是恒等），
                 *   **实参必须走 `conv_entry`**。 */
                r1 = conv_entry_norm(a, env, delta, hooks, depth, rpi_depth, sub,
                                     nt->a, nu->a, cache, lws);
                if (!lz2_v_is_yes(r1)) return r1;
                return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                  nt->b, nu->b, cache, lws);
            }
            /* Conv.lean:186-189 -- R-eta (left) also covers .lam vs .app. */
            {
                lz2_term f = LZ2_TERM_NONE;
                if (conv_eta(a, tw, &f)) {
                    return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                         f, uw, cache, lws);
                }
                /*  收缩失败时**两侧都要问**：只问 `nu` 一侧会让
                 *  `conv(Sort, lam)` = INC 而 `conv(lam, Sort)` = NO
                 *  （10 对残留不对称中的 6 对）。 */
                return conv_default(nt->tag, nu->tag, uw);
            }

        /* ---- CIC 扩展的 5 个构造子：每个都有归属的行，不用 `default` ----
         *
         *  `LETIN` / `CASE` / `FIX` / `IND` / `CONSTRUCT` 各自有 case 与真规则
         *  （ζ / ι / Fix 的归约 / 规范形式比较）。把它们留在 `default` 里的后果
         *  是**假 NO**：`NO` 是"判定了它们不相等"这一语义断言，而一个错误的否定
         *  会被调用者当成真结论用进推断。
         *
         *  纪律：一个**未处理分支**只能给出 INC，永远不能被当成 YES。
         *  `lz2_v_err` 只写 INC（并记录具体错误码），所以"本内核还没有能力判它"
         *  与"判不了"在调用者看来是同一件事，两者都不构成语义断言。 */
        case LZ2_T_IND:
        case LZ2_T_CONSTRUCT:
            /* ---- **规范形式**：结构不等 ⇒ 确定不等（NO）----
             *
             * 依据（不是猜）：
             *   · `Ind` 是**声明节点**。`whnf.c:313-315` 明写 "Ind / Construct /
             *     Fix 不进循环：它们**没有**归约规则（whnf 上就停在原处）"。
             *     ⇒ 它在归约关系里是**范式**的前缀：`Ind p̄ ī c̄ ⇒* Ind p̄ ī c̄`
             *     是唯一可能的归约（零步）。
             *   · `Construct` 的**计算**发生在 `Case` 上（ι 是 Case 的规则），
             *     `Construct` 本身不动 ⇒ 也是规范形式。
             *
             *  **`Ind` 没有 δ 路径**：`whnf` 的 δ 只对 `LZ2_T_CONST` 生效
             *   （`whnf.c:319-322` 的快路径闸门 + 引用完整性只查 CONST）。
             *   `Ind` 不是常量、不经对象层 ⇒ 不可能展开成别的东西。
             *   ⇒ "两个不同的 `Ind` 永远不可能归约成同一个" 成立 ⇒ NO 安全。
             *
             *  **跨构造子**（`Ind` vs `Construct`）：两者都是规范形式且 tag 不同
             *   ⇒ 不可能相等 ⇒ NO。u 侧同样判 ⇒ 对称。
             *
             *  `nu->tag` 不需要在这里再判一次：两个 tag 都在这个 case 里，
             *  所以 `u` 是两者之任一（或其他任何 tag）时都走同一条规则。
             *  写一次 `if` 只是把同一条规则抄两遍。
             *
             *  两处出口必须同答案：
             *
             *  `switch` 之前的 IND/CONSTRUCT 守卫与本 case 若给出不同答案，
             *  `conv(Ind, lam)` 与 `conv(lam, Ind)` 会重新不对称
             *  （度量：不对称对由 4 对增至 11 对）。
             *  ⇒ 判据：`t`/`u` 任一是 LETIN/CASE/FIX ⇒ INC，否则 NO。
             *
             *  不能把 `struct_eq == 0` 直接当"不等"的证据：
             *
             *  `struct_eq` 在步数或槽栈耗尽时也返回 0。因此只有**比完了**的 0
             *  才是"不等"，其余情形诚实的答案是 INC（"本次判不了"）。
             *  度量：两个**结构完全相同**、仅句柄不同的 3000 元
             *  `Ind`/`Construct` 副本曾被判 NO —— 那是一个**假 NO**（会让 `check`
             *  拒绝合法项）。方向是安全的，但三态纪律不允许把"判不了"说成
             *  "确定不等"。
             *
             *  `Construct` 的字段必须参与转换：
             *
             *  若对 `Construct` 只做 tag 相等 + 尺寸闸 + `conv_default`（⇒ NO），
             *  而 App/Lam/Pi/LetIn/Case/Fix **全都递归子项**，则有两个后果：
             *   (a) `lz2_struct_size_bounded` 没有 visited 集 ⇒ **自引用 `Ind`
             *       （例如真的 `Nat`）永远"超限"** ⇒ 每个 Construct 比较都是
             *       `INC(RESOURCE)` ⇒ `infer` 的"确定不等 ⇒ 豁免不可达分支"
             *       对递归类型**整体失效**；
             *   (b) 非递归 Ind 下闸门过得去 ⇒ 字段"可转换但不相等"时出现**假 NO**
             *       （`Ctor[C9]` vs `Ctor[(λx.x) C9]`）。
             *
             *  定义上 Conv 是**同余**：`Ctor(i,[a]) ≡ Ctor(i,[b])` 当且仅当 `a ≡ b`。
             *  ⇒ 逐字段比。不再需要尺寸闸：`conv_table_pair` 逐项走
             *  `conv_field_pair`，**本身已受 fuel 约束**（燃料耗尽回 `INC`）。
             *  闸门只是把"能判"变成"判不了"。 */
            if (nt->tag == (uint8_t)LZ2_T_CONSTRUCT && nu->tag == (uint8_t)LZ2_T_CONSTRUCT) {
                lz2_term ia = LZ2_TERM_NONE;
                lz2_term ib = LZ2_TERM_NONE;
                uint32_t xa = 0u;
                uint32_t xb = 0u;
                lz2_table ta;
                lz2_table tb;

                if (lz2_try_construct_ind(a, tw, &ia) != LZ_OK ||
                    lz2_try_construct_ind(a, uw, &ib) != LZ_OK) {
                    return lz2_v_err(LZ_E_INTERNAL, tw);
                }
                if (ia != ib && lz2_struct_eq(a, ia, ib) == 0) return lz2_v_inc(LZ2_CUT_UNKNOWN, tw);   /* prove-different fails ⇒ INC, never a flat NO */
                if (lz2_try_construct_idx(a, tw, &xa) != LZ_OK ||
                    lz2_try_construct_idx(a, uw, &xb) != LZ_OK) {
                    return lz2_v_err(LZ_E_INTERNAL, tw);
                }
                if (xa != xb) return lz2_v_no();      /* 不同的构造子 ⇒ 确定不等 */
                if (lz2_try_construct_args(a, tw, &ta) != LZ_OK ||
                    lz2_try_construct_args(a, uw, &tb) != LZ_OK) {
                    return lz2_v_err(LZ_E_INTERNAL, tw);
                }
                return conv_table_pair(a, env, delta, hooks, depth, rpi_depth, sub, ta, tb, cache, lws);
            }

            /*  这里用"**比较是否完成**"，不用"尺寸代理"。
             *
             * 尺寸代理是"两侧节点数都 ≤ `LZ2_CONV_EQ_NODES`(255) 才认为
             * `struct_eq` 的 0 是真的不等，否则答 INC(RESOURCE)"。它是一个
             * **代理量**，猜的是"这次比得完吗"，而它**猜错过两次**，两次的原因
             * 相同：常量没有跟预算同步。
             *
             * `lz2_struct_eq_decided` 直接报"比完了没有"：
             *   · 相等            ⇒ YES（**正面**证据；若这一格是 INC，是**假 INC**）
             *   · 不等且比完了    ⇒ NO
             *   · 没比完          ⇒ INC(RESOURCE)
             *
             * `IND` 单独一支：`Ind` 是**三元复合节点**（params/indices/ctors 三张表），
             * 而它 **whnf 不再归约**（`whnf.c` 的 Ind 分支直接停）⇒ "两个都已是
             * whnf 的 Ind"若结构相同就是**同一个类型**。只把"结构不同"当证据、
             * 从不给"结构相同"发 YES ⇒ 嵌套层里结构相同的 IND 会被判 **NO（假 NO）**。 */
            if (nt->tag == (uint8_t)LZ2_T_IND && nu->tag == (uint8_t)LZ2_T_IND) {
                int decided = 0;

                if (lz2_struct_eq_decided(a, tw, uw, &decided)) return lz2_v_yes();
                return decided ? lz2_v_no() : lz2_v_inc(LZ2_CUT_RESOURCE, tw);
            }
            if (nt->tag == nu->tag) {
                int decided = 0;

                /* 其余同 tag 的项：`struct_eq` 的 0 只有在**比完了**才可信。
                 * `struct_eq` 对 SORT/VAR/CONST 是 O(1) 的字段比较，不会耗尽。 */
                if (!lz2_struct_eq_decided(a, tw, uw, &decided)) {
                    return decided ? conv_default(nt->tag, nu->tag, tw)
                                   : lz2_v_inc(LZ2_CUT_RESOURCE, tw);
                }
                return lz2_v_yes();
            }
            return conv_default(nt->tag, nu->tag, tw);

        case LZ2_T_LETIN: {
            /* ---- ζ：**有**归约规则 ⇒ "结构不等"推不出"不相等" ----
             *
             * `LetIn(ty, val, bod)` 归约为 `bod[0 := val]`（`whnf.c:375-432`）
             * ⇒ 只能逐字段 `conv_entry`。
             *
             * `ty` **参与相等**（虽然它不参与归约）：`lz2_struct_eq` 的 LETIN
             * 分支比 3 个子项，两个 `ty` 不同的 `LetIn` 是**不同的项**。少比一个
             * `ty` 就是把两个不同项判成相等 —— 更宽的方向，不可接受。 */
            /*  下面三处 `conv_entry(… nt->a/b/c …)` 在当前控制流下不可达，
             *  但在语义上**不是死代码**。
             *
             *  要到达逐字段比较，必须 `nu->tag == LZ2_T_LETIN`，即
             *  `whnf_conv(t)` 与 `whnf_conv(u)` **都还是 LetIn**。而本函数在
             *  `fuel.red == 0` 时已于开头返回 INC（走到这里必然 `fuel.red >= 1`），
             *  且 `whnf_impl` 的 ζ 分支不受 `allow_delta` 约束、只要燃料够就能走
             *  ⇒ whnf 之后不可能停在 `LetIn` 上。
             *
             *  因此 `nu->tag != LZ2_T_LETIN` 那条 `if` 在当前控制流下恒为真。
             *  它仍然是"whnf 之后仍停在 LetIn（预算耗尽）"的兜底，给的是 INC
             *  而不是 NO；恒为真的只是当前的前置条件，不是这一支的意义。
             *  若开头那条零预算提前返回将来被改成"给零步结果"，这一支会重新可达。
             *  ⇒ 保留，且不要当成在工作。
             *
             *  这三处只能按内容搜索（`conv_entry(… nt->a`）定位，不能按行号：
             *  任何编辑都会使行号漂移。
             *
             *  ζ 的语义由 `whnf` 的 ζ 规则承担（就地代入，并用 `apply_args`
             *  正序重贴实参）；本 case 只负责"两侧都停在 LetIn"时的逐字段比较。 */
            lz2_verdict r;

            if (nu->tag != (uint8_t)LZ2_T_LETIN) {
                /* LetIn vs 别的构造子：ζ **总能走**（不需要前提），
                 * 所以 whnf 之后停在这里的 LetIn 只可能是"预算耗尽"；
                 * 而预算耗尽时 whnf 给的是 INC（⇒ 到不了这一行）。
                 * 真的能到达这一行的合式输入不存在，但**不赌**：
                 * 给 INC（判不了），不是 NO。 */
                return lz2_v_inc(LZ2_CUT_FUEL, tw);
            }
            r = conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                           nt->a, nu->a, cache, lws);
            if (!lz2_v_is_yes(r)) return r;
            r = conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                           nt->b, nu->b, cache, lws);
            if (!lz2_v_is_yes(r)) return r;
            return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                              nt->c, nu->c, cache, lws);
        }

        case LZ2_T_CASE:
        case LZ2_T_FIX:
            /* ---- ι / Fix 的归约：**够不到"不等 ⇒ NO"----
             *
             * `Case` 在 whnf 之后可能停在原处，原因有**两种**且从外部无法区分：
             *   ① scrut 归约到 whnf 后**不是** `Construct` ⇒ 它**是**合法 whnf
             *      （`whnf.c:501-521` 的 ②：与 `App(x, _)` 停住同构）；
             *   ② scrut 的归约**燃料耗尽** ⇒ whnf 返回 INC。
             * ⇒ 本函数拿到 `tw` 时**不知道**是哪种。
             *
             * 若按 ① 推"两个不同的 Case 必然不同 ⇒ NO"，则在 ② 的情形下就是
             * **假 NO** —— 与"预算为 0 却答 NO"属于同一类错误。
             * ⇒ **不赌**：只做能判的部分 —— 先比子项，子项能判不等就 NO，
             *   判不了就 INC。
             *
             * 这是**更窄**的方向（可能多出 INC），不是更宽。代价是 indexed
             * `Case` 支持之后 conv 的调用次数上升，INC 随之增多。 */
            return conv_ctor_mixed(a, env, delta, hooks, depth, rpi_depth,
                                   sub, tw, uw, cache, lws);

        case LZ2_TAG_COUNT:
            /* 11 个构造子全部在上面枚举了；走到这里说明 tag 被写坏了
             * ⇒ INTERNAL（永不被当成 YES）。 */
            return lz2_v_err(LZ_E_INTERNAL, tw);
    }

    /*  u 侧对称分支与 R-η 右都在 `switch` 之前 —— 那是唯一可行的位置：
     *  `switch` 的 `CASE`/`FIX` 分支对所有 `nu` 都给出答案、不再落到底部。
     *  本函数的兜底出口只有 `conv_default`，它已经在两侧问过 `conv_class`。 */

    /* Conv.lean:222-241 -- the remaining 20 combinations all return false.
     *
     *  这是**唯一**的"结构不等 ⇒ NO"的出口，因此对称性只取决于这一处，
     *  而它必须**看两侧**。
     *
     *  若这里无条件 `return lz2_v_no();`，则 `conv(Ind, Sort)` 在 `switch` 的
     *  `case IND` 里拿到 INC，而 `conv(Sort, Ind)` 落到这里拿到 NO ——
     *  同一对项、两个方向、两个答案。
     *
     *  走到这里的两侧 **tag 不同**：同 tag 的情形已在各自 `case` 里处理，
     *  那里用 `struct_eq_decided` 区分"不等"与"没比完"。而 tag 不同只有在
     *  两侧都是**规范形式**时才等价于"不相等"。
     *
     *  因此 `conv_class` 是这一处的唯一判据（见它的注释表）：
     *     gated（LETIN / CASE / FIX 任一）⇒ **INC**
     *     否则（SORT / VAR / CONST / PI / APP / IND / CONSTRUCT）⇒ **NO**
     *
     *  `LAM` 不在 gated 里：λ 可以被 R-η 改写成别的东西，而这个风险由
     *  **位置**承担 —— `switch` 之前的两个 R-η 入口先尝试收缩；收缩失败且
     *  另一侧是规范形式时，两者确实形式不同，答案因此是确定的 NO。 */
    return conv_default(nt->tag, nu->tag, tw);
    /* 纪律：**NO 只允许有一个出口**，而它必须先问完 `conv_class` 与
     * `CASE`/`FIX` 两件事 —— `conv_default` 就是那个出口，它已经同时问了这两件
     * （`CASE`/`FIX` 属 gated，那里给的是 INC）。
     *
     * 这条纪律值得单独写着，因为"同一个事实被说成两种答案"出现过三次：
     * u 侧根本没有分支、对称段写在 `switch` 之后（走不到）、以及混合分支与
     * 兜底出口对同一对项给不同答案。三次的原因都不是规则错，而是位置或
     * 覆盖面错。
     *
     * ⇒ 此处不得再有第二个 NO 出口。曾经有过一个，它在上面这条 `return` 之后，
     *   因而不可达；已删除。 */
}

/*  公开入口 `lz2_conv_core` 的**本体**，多一个 `cache` 形参。
 *
 *  为什么要分开：`lz2_conv` 在"R-PI 不成立/判不了 ⇒ 退回结构比较"那条路径上
 *  调用的正是这里。若它以公开签名调用（`cache = NULL`），`lz2_conv` 这条**主**
 *  路径的 whnf 就一次都不进表 —— 接线等于没接。公开入口本身不改签名
 *  （`conv.h` 不动）⇒ 它固定传 `NULL`，与接线前逐字相同。 */
static lz2_verdict conv_core_top(lz2_arena     *a,
                                  const lz2_env *env,
                                  lz2_delta     *delta,
                                  const lz2_conv_hooks *hooks,
                                  uint32_t       depth,
                                  lz2_term       t,
                                  lz2_term       u,
                                  lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    lz2_fuel fuel;
    if (a == NULL || hooks == NULL || hooks->fuel == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    fuel = *hooks->fuel;
    /* 公开入口的语义是**结构比较**（Conv.lean 的 convCore）⇒ `rpi_depth`
     * 从这里起步是 0，而**内部**的 Π/λ 分支会递增。 */
    return conv_core_fuel(a, env, delta, hooks, depth, 0u, fuel, t, u, 0, 1, cache, lws);
}

lz2_verdict lz2_conv_core(lz2_arena     *a,
                          const lz2_env *env,
                          lz2_delta     *delta,
                          const lz2_conv_hooks *hooks,
                          uint32_t       depth,
                          lz2_term       t,
                          lz2_term       u) {
    lz2_lvl_ws ws;
    unsigned char buf[LZ2_LEVEL_WS_BYTES];
    (void)lz2_lvl_ws_init(&ws, buf, sizeof buf);
    return conv_core_top(a, env, delta, hooks, depth, t, u, NULL, &ws);
}

/* ------------------------------------------------------------------ */
/* Conv.lean section 1.6 -- convRPI: the four R-PI premises            */
/* ------------------------------------------------------------------ */

static lz2_verdict conv_rpi_impl(lz2_arena     *a,
                                 const lz2_env *env,
                                 lz2_delta     *delta,
                                 const lz2_conv_hooks *hooks,
                                 uint32_t       rpi_depth,
                                 lz2_term       t,
                                 lz2_term       u,
                                 lz2_whnf_cache *cache, lz2_lvl_ws *lws) {
    lz2_term tp = LZ2_TERM_NONE;
    lz2_term tq = LZ2_TERM_NONE;
    lz2_verdict r;

    if (a == NULL || hooks == NULL || hooks->fuel == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    /*  这里**不能**放 `t == u ⇒ YES`。缺钩子时本函数的契约是 **NO**
     *  （"规则不适用"，不是"不等"），而自反短路会在那个情形下抢先给 YES。
     *  ⇒ 自反性只放在 `conv_entry` 那一层，那里已有预算闸门。 */

    /* Lock (2): rpi_depth is a hard gate, independent of fuel.
     *
     *  本闸只管**一次比较内部**的 Π-链深度。它**不**约束"`infer` 的 `type_of`
     *  钩子再从顶层调 `lz2_conv`"那种**互调用**：每次那样的调用都是一次**新的**
     *  顶层比较，`rpi_depth` 从 0 重新开始。
     *
     *  在一类**不合式**的 indexed `Case` 上，这条互递归可以耗尽 C 栈
     *  （**0xC00000FD**，而不是一个可诊断的错误码）。要真正绑定它，需要一个
     *  **跨调用**的链计数器（例如穿过 `lz2_conv_hooks`）—— 那是**设计改动**，
     *  而那个输入本身不合式。⇒ **裁定：保留此闸，并在这里写明它的边界**。
     *  若将来出现合式输入能触发的证据，再做那个设计改动。 */
    if (rpi_depth >= LZ2_MAX_RPI_DEPTH) {
        return lz2_v_err(LZ_E_DEPTH_EXCEEDED, t);
    }

    /*  钩子缺失 ⇒ **NO，含义是"这条析取项不适用"**，不是"不等"。
     *
     *  `conv = rpi || core`：调用方（`lz2_conv`）见到 NO 会回退到结构比较。
     *  把这里的 NO 读成"确定不等"是一次真实的误读 —— 它使
     *  `conv_rpi(Sort0,Sort0) = NO`（在完整钩子下 = YES）被判成"公开 API 撒谎"，
     *  而那是把**规则**当成了**判定过程**。语义与判据见 `conv.h` 中本函数的注释块。
     *
     *  若将来有人把这里改成 `INC`，**必须同时**改 `lz2_conv` 的回退条件，
     *  否则 R-PI 规则在缺钩子时会从"跳过"变成"把 INC 传给调用者"。 */
    if (hooks->type_of == NULL || hooks->is_prop == NULL) return lz2_v_no();

    /*  先固定扣 2，再探两侧 —— 扣费必须**与方向无关**。
     *
     * 若"探一个扣一个"：第一个 `type_of` 失败就返回 NO，于是**先被探的那一侧
     * 取决于比较方向**，两个方向扣掉的单位数因而不同（1 与 2），后续 `conv_core`
     * 拿到相差一个单位的预算 ⇒ 在燃料边界上一个方向 YES、另一个 INC。
     * 度量：54 项 × 2916 对 × fuel 1..40 的扫描里出现 766 个有序 (pair, fuel)
     * 不对称；扣费改为方向无关后，同一扫描为 0 个（代价是 red = 2 那一格多一个
     * INC，方向保守）。
     *
     * `conv.h` 明文承诺不让两个方向在燃料边界分道扬镳；这里的扣费顺序就是该承诺
     * 的实现之一。 */
    if (hooks->fuel->red < 2u) return lz2_v_inc(LZ2_CUT_FUEL, t);
    hooks->fuel->red -= 2u;

    /* (b) typeOf t = some Tp */
    if (!hooks->type_of(hooks->ctx, t, &tp)) return lz2_v_no();

    /* (c) typeOf u = some Tq */
    if (!hooks->type_of(hooks->ctx, u, &tq)) return lz2_v_no();

    /* (d) Tp == Tq, decided by conv_core (not conv: no R-PI self-recursion). */
    /*  这里也是**嵌套**上下文（`lz2_conv_rpi` 在每一层都被调用），所以不能走
     * `lz2_conv_core`（它写死 `top = 1`）。度量：不改时，结构相同的 100 层类型对
     * 在 red = 3 就通过（只可能来自顶层捷径），改后需要 red = 640。 */
    r = conv_core_fuel(a, env, delta, hooks, 0u, 0u, *hooks->fuel, tp, tq, 0, 0, cache, lws);
    if (lz2_v_is_inc(r)) return r;          /* Inconclusive is not No. */
    if (!lz2_v_is_yes(r)) return lz2_v_no();

    /* (a) isProp Tp -- costs one unit of budget. */
    if (hooks->fuel->red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, t);
    hooks->fuel->red -= 1u;
    /*  (a) 失败**不**是"确定不等"。
     *
     *  旧实现把 (a) 判"不是命题"直接当成 NO，即"确定不等"。三条理由说明它错：
     *
     *  ① 与规格不一致。`Conv.lean` 的 `convEntryH` 在 (a) 失败时退回结构比较，
     *     不返回 false：对 `convEntryH (a 失败) t t` 求值得到 true，而 C 侧同一
     *     输入给 NO。
     *
     *  ② `lz2_conv` 对 R-PI 的 NO 一律回退 `lz2_conv_core`，所以 (a) 失败本应
     *     直接接上回退，而不是先宣布一个 NO、再由上层把它撤销。
     *
     *  ③ NO 的语义是"确定不等"，调用方据此**跳过检查**。而这里的答案可能是
     *     "判不了"（`is_prop` 在内部失败时同样返回 0）。把两者压成同一个 0，
     *     等于用一个未判定的结果去豁免一次需要判定的检查。
     *
     *  修法：(a) 成功 ⇒ YES；(a) 失败 ⇒ **回退结构比较**，与 `lz2_conv` 同一判据。
     *  度量：200 项语料上该改动引起的快照变化为零行。
     *
     *  诚实边界：本修法不足以消掉语料中两例 `infer` 的 NO —— 它们在该站点之外
     *  还叠了结构性不等。根因是 `hooks->is_prop` 用 `int` 表达，把"判不了"与
     *  "确定不是命题"压成同一个 `0`；三态化才是根治。 */
    return hooks->is_prop(hooks->ctx, tp) ? lz2_v_yes()
               /*  这是 R-PI 失败后的**回退比较**，它可能发生在
                * **任何层**（`conv_entry` 在每一层都会调 `lz2_conv_rpi`）。若走 `lz2_conv_core`
                * （它写死 `top = 1`），"结构捷径只在顶层"这条声明在安装了 R-PI 钩子时
                * 就不成立 —— 每个嵌套层的类型比较都会拿到捷径，而捷径同时省燃料。
                * 度量：嵌套的 100 层相等子对，无钩子时需要 fuel 102，装了钩子只需 10。
                * ⇒ 直接调 `conv_core_fuel` 并传 `top = 0`。 */
                : conv_core_fuel(a, env, delta, hooks, 0u, 0u, *hooks->fuel, t, u, 0, 0, cache, lws);
}

/*  `convRPI` 的公开入口：签名不变，因此**没有**记忆化表。
 *
 *  `conv.h` 里那条契约（"缺钩子 ⇒ NO，含义是本条析取项不适用"）逐字不变：
 *  这里是同一个函数体的转发，唯一差别是 `cache == NULL`，而 `whnf` 在
 *  `cache == NULL` 时与无缓存逐字等价（见 `lz2_whnf_conv_cached` 的说明）。 */
lz2_verdict lz2_conv_rpi(lz2_arena     *a,
                         const lz2_env *env,
                         lz2_delta     *delta,
                         const lz2_conv_hooks *hooks,
                         uint32_t       rpi_depth,
                         lz2_term       t,
                         lz2_term       u) {
    lz2_lvl_ws ws;
    unsigned char buf[LZ2_LEVEL_WS_BYTES];
    (void)lz2_lvl_ws_init(&ws, buf, sizeof buf);
    return conv_rpi_impl(a, env, delta, hooks, rpi_depth, t, u, NULL, &ws);
}

/* ------------------------------------------------------------------ */
/* Conv.lean -- conv = RPI || core                                     */
/* ------------------------------------------------------------------ */

static lz2_verdict conv_top_impl(lz2_arena     *a,
                                 const lz2_env *env,
                                 lz2_delta     *delta,
                                 const lz2_conv_hooks *hooks,
                                 lz2_term       t,
                                 lz2_term       u,
                                 lz2_lvl_ws    *ws) {
    lz2_verdict r;
    /*  ===== 记忆化表：**一次判定一块表**，就放在本函数的栈上 =====
     *
     *  生存期**必须**等于一次判定，理由在 `whnf_cache.h`：键的第三项是 Δ 的
     *  长度，而 Δ 在判定边界被清零（`whnf.h`：Δ 属于调用方，判定开始建、结束清）。
     *  把表放静态存储就等于让下一次判定读上一次判定的答案。
     *
     *  初始化失败**不**让判定失败：容量非 2 的幂、缓冲区为空等情形一律退化为
     *  `cache_p = NULL`，此时全链路（conv → whnf_cache → whnf）与接线前逐字相同。
     *  缓存是加速，不是判定的前提 —— 它坏了，判定仍然要对。
     *
     *  下面的表寿命与本帧相同；`lz2_conv` 被 `type_of` 回调重入时各自得到各自
     *  的一块（每帧 3.25 KiB，见 `LZ2_CACHE_CAP` 的说明）。 */
    lz2_whnf_cache cache;
    lz2_whnf_cache *cache_p = NULL;
    uint32_t cterm[LZ2_CACHE_CAP];
    uint32_t cval[LZ2_CACHE_CAP];
    uint32_t cdelta[LZ2_CACHE_CAP];
    uint8_t  callow[LZ2_CACHE_CAP];

    if (a == NULL || hooks == NULL || hooks->fuel == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }

    if (lz2_whnf_cache_init(&cache, cterm, cval, cdelta, callow,
                            LZ2_CACHE_CAP) == LZ_OK) {
        cache_p = &cache;
    }

    /*  **同一句柄且**预算非空 ⇒ YES。
     *
     *  为什么**必须**带预算闸门：自反性是数学真，但 `lz2_conv` 是**有预算的
     *  规则**。去掉闸门会让 14 条既有断言变红，它们要求的是：`fuel->red == 0`
     *  且两侧同句柄 ⇒ **INC** —— 既不是 YES（没预算不许说成功），也不是 NO
     *  （连自反性都不能判成不等）。无闸门的短路在 `fuel == 0` 时返回 YES，
     *  报了一个从未尝试过的成功。
     *
     *  这一条修的是什么：一个 `ctors` 指向**后分配** `Pi` 的 `Ind`（递归归纳的
     *  形态）让 `conv(nat, nat)` 25 秒不返回，而两侧**是同一个句柄**
     *  ⇒ 本该瞬间 YES。
     *
     *  本条**不替代**它：`conv(natA, natB)`（**两个不同**的递归 `Ind`）**仍然会挂**
     *  —— 那需要真正的环防护，本条只把"同一句柄"这一情形短路掉。 */
    if (t == u && hooks->fuel->red > 0u && lz2_get(a, t) != NULL) {
        return conv_const_reflexive(a, env, t, 0u);
    }
    r = conv_rpi_impl(a, env, delta, hooks, 0u, t, u, cache_p, ws);
    if (lz2_v_is_yes(r)) return r;
    /*  R-PI 的 `INC` **也**要退回结构比较。
     *
     *  `INC` 的含义是"这条析取项判不了"，不是"已经判定"。而 R-PI 的 `INC`
     *  有三个来源：预算耗尽、`is_prop` 回答"不知道"、钩子缺失。
     *  第一种情形下继续比较是浪费；后两种情形下**结构比较仍然可以判定**，
     *  把三者一律当成"别试了"就会把本来能定的对判成判不了。
     *
     *  度量：只改 `lz2_conv_rpi` 而不改此处，语料中 24 对自反调用 `conv(t,t)`
     *  由 YES 降为 INC。自反性对任何项都成立，一个连 `conv(t,t)` 都答不出的
     *  实现，其 INC 已不再有诊断价值 —— 那不是"更保守"，是丢失可判定性。
     *
     *  与 Lean 的 `||` 结构逐字对齐：`Conv.lean` 的 `conv` 是
     *       `convCoreBudgetDrain … || convCore …`
     *  ⇒ **两侧都试**，任一侧 YES 即 YES。R-PI 的结论只有两种用法：
     *       YES ⇒ 直接 YES
     *       NO / INC ⇒ **都**继续试结构比较
     *
     *  这不引入假 YES：`lz2_conv_core` 是**纯结构**判定（无反 R-PI），它说 YES
     *  就真的是结构相等 ⇒ 无论 R-PI 怎么答，YES 都成立。
     *  ⇒ 方向永远是**变窄**，多出来的 YES 只来自结构相等这个**可证**的理由。 */
    return conv_core_top(a, env, delta, hooks, 0u, t, u, cache_p, ws);
}

/* Public entry with an optional caller workspace.  `ws == NULL` falls back to
 * a bounded stack workspace; a symbolic level comparison that exhausts it
 * yields INC/CUT_RESOURCE, never NO. */
lz2_verdict lz2_conv_ws(lz2_arena     *a,
                        const lz2_env *env,
                        lz2_delta     *delta,
                        const lz2_conv_hooks *hooks,
                        lz2_lvl_ws    *ws,
                        lz2_term       t,
                        lz2_term       u) {
    if (ws != NULL) return conv_top_impl(a, env, delta, hooks, t, u, ws);
    {
        lz2_lvl_ws local;
        unsigned char buf[LZ2_LEVEL_WS_BYTES];
        (void)lz2_lvl_ws_init(&local, buf, sizeof buf);
        return conv_top_impl(a, env, delta, hooks, t, u, &local);
    }
}

lz2_verdict lz2_conv(lz2_arena     *a,
                     const lz2_env *env,
                     lz2_delta     *delta,
                     const lz2_conv_hooks *hooks,
                     lz2_term       t,
                     lz2_term       u) {
    return lz2_conv_ws(a, env, delta, hooks, NULL, t, u);
}

int lz2_conv_tristate(lz2_arena     *a,
                      const lz2_env *env,
                      lz2_delta     *delta,
                      const lz2_conv_hooks *hooks,
                      lz2_term       t,
                      lz2_term       u) {
    lz2_verdict r = lz2_conv(a, env, delta, hooks, t, u);
    if (lz2_v_is_yes(r)) return 1;
    if (lz2_v_is_no(r)) return 0;
    return -1;
}
