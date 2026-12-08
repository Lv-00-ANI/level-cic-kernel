/* LevelZero kernel v2 - decidable equality (conv).
 *
 * Per-constructor translation of design/kernel/lean-spec/Conv.lean.
 * Every branch below names the Conv.lean line it mirrors (P-47.1).
 *
 * P0-2 (SF-01). The old rule was
 *     if isProp t && isProp u then true else convCore ...
 * which asks "is each of the two terms a Prop" instead of K-4.8's
 * "do the two terms share ONE Prop-typed T". Corrected predicate is
 * lz2_conv_rpi:
 *     (b) typeOf t = some Tp
 *     (c) typeOf u = some Tq
 *     (d) Tp == Tq   (by conv_core, NOT conv -- see below)
 *     (a) isProp Tp
 *
 * Why (d) uses conv_core: Tp == Tq is equality between TYPES, which is not
 * a proof-irrelevance question; and recursively calling conv here would make
 * R-PI self-recursive, complicating termination.
 *
 * Well-foundedness of the infer/conv cycle rests on three independent locks:
 *   (1) fuel strictly decreases on every recursive step (up to 3 per R-PI round);
 *   (2) rpi_depth strictly increases, capped at LZ2_MAX_RPI_DEPTH
 *       -> LZ_E_DEPTH_EXCEEDED. Independent of fuel (P-51.4: they measure
 *       different things -- budget vs nesting depth).
 *   (3) structural depth capped at LZ2_MAX_STRUCT_DEPTH -> LZ2_CUT_DEPTH.
 *
 * Honest boundary: R-PI does not fire on open terms (a Var whose type is not
 * in the captured context). conv then degrades to a structural comparison and
 * answers NO. That is the conservative direction and can never say YES by
 * accident (K-4.2: Inconclusive must not be read as equality).
 */
#include "conv.h"

#include "posjudge.h"   /* lz2_eta_contract -- eta contraction, Conv.lean:170-210 */

/* ------------------------------------------------------------------ */
/* 构造子分类：**"这个 tag 归约能停住吗"**（2026-11 正名）              */
/* ------------------------------------------------------------------ */
/* 修前这是一个 `static int conv_form_gated(uint8_t)` 的布尔函数 —— 而它回答的
 * 问题**不是**"是不是 gated"，而是"这个 tag 属于哪一类"。名字里只有布尔，
 * 于是同一句话在文件里被写了两种形状：
 *
 *     conv_form_gated(t) || conv_form_gated(u)          ← 旧
 *     conv_class(t) == LZ2_CONV_GATED || conv_class(u) == ...   ← 新
 *
 * ⇒ 正名为一个**返回枚举**的分类函数，名字就是它的语义。
 *
 * ⚠ **对外可见性不变**：仍然只有本文件用（`static`），`conv.h` 不动
 *   （本轮是纯抽取，不扩大接口面）。
 *
 * ⚠ **值必须钉住**：`LZ2_CONV_GATED == 1`/`LZ2_CONV_CANONICAL == 0` 被下面的
 *   `_Static_assert` 钉死，因为兼容包装 `conv_form_gated` 用
 *   `conv_class(tag) == LZ2_CONV_GATED` 表达"gated" ⇒ 若哪天有人把枚举
 *   改成两个非零值，那个包装就是错的。 */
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
                                  int            top);

/* 结构递归：`depth`（结构深度）与 `rpi_depth`（R-PI 嵌套）**都**透传。
 *
 * ⚠ **XA2-02**：修前本函数没有 `rpi_depth` 参数 ⇒ 全仓的 R-PI 调用点只能传
 *   `0u` ⇒ `LZ2_MAX_RPI_DEPTH = 32` 是死路径（`conv.c:22-23` 的 "Lock (2)"
 *   自述是假的）。现在它成为一个**真正递减的量**。 */
static lz2_verdict conv_core_rec(lz2_arena     *a,
                                 const lz2_env *env,
                                 lz2_delta     *delta,
                                 const lz2_conv_hooks *hooks,
                                 uint32_t       depth,
                                 uint32_t       rpi_depth,
                                 lz2_fuel       fuel,
                                 lz2_term       t,
                                 lz2_term       u,
                                 int            norm) {
    /* Lock (3): structural depth gate. */
    if (depth >= LZ2_MAX_STRUCT_DEPTH) return lz2_v_inc(LZ2_CUT_DEPTH, t);
    return conv_core_fuel(a, env, delta, hooks, depth + 1u, rpi_depth, fuel,
                          t, u, norm, 0);
}

/* **XA2-02 / K-4.9**：一个 conv "进入点" = R-PI 然后结构比较。
 *
 * K-4.9：「R-PI 在**每个 conv 进入点**检查，不是只在顶层检查。」
 * `conv_core` 的 Π / λ 分支的两次递归**就是**进入点 ⇒ 必须走这个函数，
 * 而不是直接 `conv_core_rec`。
 *
 * 为什么不会变宽：
 *   · R-PI 的宽度由 K-4.8 的**四项前提**决定（typeOf t / typeOf u / Tp==Tq /
 *     isProp Tp），前提不全成立时它返回 NO，接着结构比较兜底
 *   · 所以"加 R-PI"只可能把 NO 变 YES，**且**只在那四项都成立时
 * ⇒ `test_regress_round2` 的 (2c)（两个不同命题的居民 ⇒ 仍 NO）与
 *   (2d)（`Π(z:Prop).Prop` vs `Π(z:Prop).Type0` ⇒ 仍 NO）钉住这个方向。 */
static lz2_verdict conv_entry(lz2_arena     *a,
                              const lz2_env *env,
                              lz2_delta     *delta,
                              const lz2_conv_hooks *hooks,
                              uint32_t       depth,
                              uint32_t       rpi_depth,
                              lz2_fuel       fuel,
                              lz2_term       t,
                              lz2_term       u) {
    /* ★ **R396（审核 #391 的 D-3）**：**CONV-REFL-INNER**。公开入口有
     * "`t == u` 且预算非空 ⇒ YES"（CONV-REFL），**内层入口没有** —— 而 `infer` 的回调
     * 路径可以从内层进来 ⇒ "自己与自己比"还往下走，在 conv ↔ infer 互递归里反复重入
     * ⇒ 实测在一类不合式的 indexed `Case` 上 **0xC00000FD**。 */
    if (t == u && hooks->fuel->red > 0u && lz2_get(a, t) != NULL) return lz2_v_yes();   /* R590: a handle must be readable to be reflexive */

    {
        lz2_verdict r = lz2_conv_rpi(a, env, delta, hooks, rpi_depth, t, u);
        if (lz2_v_is_inc(r)) return r;      /* Inconclusive 不是 No（K-4.2） */
        if (lz2_v_is_yes(r)) return r;
    }
    return conv_core_rec(a, env, delta, hooks, depth, rpi_depth, fuel, t, u, 0);
}


/* ★ **R314（P1 阶段 A）**：与 `conv_entry` 同守卫，但告诉 `conv_core_fuel`
 * "两边已在 whnf"。**只用在两个子项确实已 normal 的地方**（目前只有 APP 分支）。 */
static lz2_verdict conv_entry_norm(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       fuel,
                                   lz2_term       t,
                                   lz2_term       u) {
    lz2_verdict r = lz2_conv_rpi(a, env, delta, hooks, rpi_depth, t, u);
    if (lz2_v_is_inc(r)) return r;
    if (lz2_v_is_yes(r)) return r;
    return conv_core_rec(a, env, delta, hooks, depth, rpi_depth, fuel, t, u, 1);
}

/* ------------------------------------------------------------------ */
/* CIC-B11：`Case` / `Fix` 的逐字段比较                                  */
/* ------------------------------------------------------------------ */
/*
 * `Case(motive, scrut, branches)`  →  a / b 是项，c 是表
 * `Fix(refs)`                      →  a 是 5 元表，b/c 必须是 0
 *
 * 为什么**不**在 `conv_core_fuel` 里内联（而要一个帮助函数）：
 *   两处调用（t 侧与"u 侧"的对称分支）必须**完全相同**，
 *   而内联两份就是两份语义（P-47.1）。这里只有一个实现。
 *
 * 表的比较：
 *   ① 先走 `lz2_struct_eq`（快、O(n)、无递归）—— 结构相同 ⇒ YES
 *   ② 不等时**逐元** `conv_entry`（每个元素是任意项，可能含 β/δ/ζ）。
 *
 * ⚠ ① 的"不等"**不能**直接当 NO：`lz2_struct_eq` 在"表太长/压不下"时
 *   返回 0（见 `term.c` 的 ⚠ 槽预算 段），那是"没比完"，不是"不等"。
 *   ⇒ 所以 ① 不成立时**必须**走 ②（② 的结果才是有语义的）。
 *   ⇒ 代价是：结构明显不同时多一次 O(n) 遍历 —— 但 `②` 会在**第一个
 *     不同的元素**上返回（不整表扫完），所以最坏也是 O(n)。
 */
static lz2_verdict conv_field_pair(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       sub,
                                   lz2_term       tx,
                                   lz2_term       ux) {
    if (tx == ux) return lz2_v_yes();
    return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub, tx, ux);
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
                                   lz2_table      ty) {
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
        /* ★★ **R721（判定层的工作量计费）**：**每比一个元素扣一点燃料**。
         *
         * 旧写对每个元素传同一个 `sub`（按值），而 `conv_field_pair` 的扣减不回流 ⇒
         * `[实测，R720]` 比较两个 1000 元素的表，`fuel_left` **始终不变**：这条路径
         * **一分燃料都不扣** ⇒ `fuel` 对它完全不构成约束。
         *
         * 现在从**共享预算**（`hooks->fuel`）扣，并把扣完的快照传给子比较 —— 否则子比较
         * 看不到消耗。耗尽时返 `INC(LZ2_CUT_FUEL)`："判不了"，而不是假 YES/假 NO。 */
        if (hooks->fuel->red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, 0u);
        hooks->fuel->red -= 1u;
        sub.red = hooks->fuel->red;
        r = conv_field_pair(a, env, delta, hooks, depth, rpi_depth, sub, vx, vy);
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
                                    lz2_term       u) {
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
                               lz2_table_view(a, nu->a));
    }

    /* CASE：motive / scrut 是项，branches 是表 */
    r = conv_field_pair(a, env, delta, hooks, depth, rpi_depth, sub,
                        nt->a, nu->a);
    if (!lz2_v_is_yes(r)) return r;
    r = conv_field_pair(a, env, delta, hooks, depth, rpi_depth, sub,
                        nt->b, nu->b);
    if (!lz2_v_is_yes(r)) return r;
    return conv_table_pair(a, env, delta, hooks, depth, rpi_depth, sub,
                           lz2_table_view(a, nt->c),
                           lz2_table_view(a, nu->c));
}

/* ------------------------------------------------------------------ */
/* CIC-B11：`Case` / `Fix` 与"另一侧"重合，但 tag 不同时                */
/* ------------------------------------------------------------------ */

/* 前置声明：`conv_ctor_mixed` 在文件上方（`conv_fields_conv` 之后）定义，
 * 而它的判据要问 `conv_class` —— 那个函数在 `conv_eta` 之后。
 * ⇒ 声明放这里，定义各一处（不是两份实现）。
 *
 * ⚠ 两个都要声明：`conv_ctor_mixed` 用的是**兼容包装** `conv_form_gated`
 *   （见包装定义处的理由），它本身定义在 `conv_class` 之后。 */
static lz2_conv_class conv_class(uint8_t tag);
static int conv_form_gated(uint8_t tag);

/* 触发条件：**恰好一侧**是 `CASE`/`FIX`，另一侧不是（两侧都是 ⇒ 逐字段比）。
 *
 * 为什么不能直接给 NO：
 */
static lz2_verdict conv_ctor_mixed(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       sub,
                                   lz2_term       t,
                                   lz2_term       u);

static lz2_verdict conv_ctor_mixed(lz2_arena     *a,
                                   const lz2_env *env,
                                   lz2_delta     *delta,
                                   const lz2_conv_hooks *hooks,
                                   uint32_t       depth,
                                   uint32_t       rpi_depth,
                                   lz2_fuel       sub,
                                   lz2_term       t,
                                   lz2_term       u) {
    const struct lz2_tnode *nt = lz2_get(a, t);
    const struct lz2_tnode *nu = lz2_get(a, u);

    if (nt == NULL || nu == NULL) return lz2_v_err(LZ_E_BAD_REF, t);
    if (nt->tag == nu->tag) {
        return conv_fields_conv(a, env, delta, hooks, depth, rpi_depth,
                                sub, t, u);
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
     * `[实测]` 修正：这是**与文件尾兜底出口一致**的 INC，不是 NO。
     *   第一版这里给 NO（"规范形式不可能归约"），而文件尾兜底对同一对项给 INC
     *   ⇒ `conv(Ind, Case)` 与 `conv(Case, Ind)` 又分道扬镳（16 对）。
     *   ⇒ 判据：**这条函数与兜底出口是同一个问题的两个入口**，
     *     它们必须共用一条判据 —— 现在两处都只问
     *     "有没有 CASE/FIX 或 gated 一侧" ⇒ INC，否则 NO。 */
    return lz2_v_inc(LZ2_CUT_UNKNOWN, t);
}

/* Conv.lean:170-189 / 191-210 -- eta contraction, shared by both sides. */
static int conv_eta(lz2_arena *a, lz2_term t, lz2_term *out) {
    lz2_term args[4];
    return lz2_eta_contract(a, t, out, args, 4u);
}

/* **CIC-B11 对称性的唯一判据**：`tag` 是一个"**结构不等推不出不相等**"的构造子吗？
 *
 * 这些 tag 有归约规则（或可能因预算停住），所以"两侧形式不同"**不能**推出
 * "不相等"。`conv` 的所有 `NO` 出口都必须先问这一句 —— 否则同一个事实会被
 * 说成 `NO`（确定）或 `INC`（判不了），取决于它是从哪个方向被看到的。
 *
 * | tag        | 为什么是 gated                                   |
 * |------------|--------------------------------------------------|
 * | `LETIN`    | ζ 总能走                                          |
 * | `CASE`     | ι + 可能因预算停住（`whnf.c` 的 ②）              |
 * | `FIX`      | 归约规则；`whnf` 上不动，但"不动"≠"不可归约"      |
 * | `LAM`      | R-eta **可能**把它变成别的东西（`[实测]` 修前    |
 * |            | `conv(Ind, lam) = INC` 而 `conv(lam, Ind) = NO`） |
 *
 * `IND` / `CONSTRUCT` **不**在这一类里：它们是**规范形式**（`whnf.c:313-315`
 * 明写它们没有归约规则，也没有 δ 路径 —— δ 只对 `CONST` 生效）⇒ 形式不同
 * ⇒ 确定不等 ⇒ `NO` 是对的。
 *
 * ⚠ 这**不是**"把 NO 都换成 INC"的偷懒：`IND`/`CONSTRUCT` 仍然给 `NO`
 *   （那 2 个 tag × 11 = 22 格仍然是 NO），只有 gated 的四种给 `INC`。
 *   ⇒ 修前后**只有**"本来就该 INC 的地方"变了，`NO` 的真值集没有变宽。 */
static lz2_conv_class conv_class(uint8_t tag) {
    /* ★ **R392（审核 #391 的 D-1）**：`LZ2_T_LAM` 不再属于 gated。
     *
     * 本文件早就记着：2026-11-09 把 LAM 删掉时"121 格仍 0 对不对称、41/41 绿 ⇒ 今天它是冗余的"。
     * 但**冗余不等于无害**。可以审核用 256 格头部矩阵量化它：**
     * 48 格"可证不等却说 INC"全部来自 LAM 排在这组里**：
     * `conv(λ(_:Type0).#0, Sort0)` 给 **INC/CUT_UNKNOWN**，而两侧都是 βη-范式、头不同 ⇒ 真值是 **NO**。
     * → `infer.c:2704` 把 conv 的非 YES 映成 `LZ_E_STUCK`：INC 与 NO 在那个试点**结局不同** ——
     * 假 INC 会把一度可用的分支整个退回。
     *
     * 审核的 M1 实验（仅删这一行）：256 格里**恰好 48 格 INC→NO，其余一格未变**，
     * YES 18→18，不对称对 0→0 ⇒ 改动本身被度量过，不是推测。 */
    if (tag == (uint8_t)LZ2_T_LETIN ||
        tag == (uint8_t)LZ2_T_CASE ||
        tag == (uint8_t)LZ2_T_FIX) {
        return LZ2_CONV_GATED;
    }
    return LZ2_CONV_CANONICAL;
}

/* 兼容包装（**保留名字，不改调用点**）
 *
 * 为什么选包装而不是把 `conv_ctor_mixed` 的调用点也改成
 * `conv_class(t) == LZ2_CONV_GATED`：
 *   · `conv_form_gated` 与 `conv_any_gated` **只在本文件里存在**
 *     （`static`，`grep` 全仓：`src/` 0 处外部引用，`tools/check_*.py` 0 处文本引用）
 *     ⇒ 改名没有跨文件影响，包装只是**降低本轮 diff 体积与误改风险**；
 *   · 但 `conv_any_gated` 被要求用**枚举比较**写（那是它的语义命名），
 *     而 `conv_ctor_mixed` 里的同一条判据若是 `conv_form_gated`、
 *     `conv_any_gated` 里却是 `conv_class(...) == LZ2_CONV_GATED`，
 *     读起来就是"两种写法同一个事实" ⇒ 保留一个**唯一**的兼容包装，
 *     让"旧名字"只出现在一处，且它逐字就是枚举比较。
 *
 * ⚠ 包装**不是**第二份实现：它没有自己的 tag 表。
 * ⚠ 它**唯一**的调用点是 `conv_ctor_mixed`。`conv_any_gated` / `conv_default`
 *   直接问 `conv_class` —— 若这里改回"被它们调用"，会变成
 *   `conv_class → conv_form_gated → conv_class` 的绕路（纯噪声）。 */
static int conv_form_gated(uint8_t tag) {
    return conv_class(tag) == LZ2_CONV_GATED;
}

/* 包装的**判据**：它的真值集必须与 `conv_class` 的分类**逐 tag 相同**。
 *
 * 为什么需要这一句：包装写成 `== LZ2_CONV_GATED` 之后，`conv_ctor_mixed`
 *   走的是**另一条**文本路径（`int` + `==`）而不是 `LZ2_CONV_CANONICAL` 的比较。
 *   若哪天有人给 `conv_class` 加了第三个枚举值（例如 `LZ2_CONV_BLOCKED`）却
 *   忘了这里，`conv_ctor_mixed` 与 `conv_default` 就会对同一个 tag 给两种答案 ——
 *   而那是**不对称**（本轮最怕的缺陷形态）。
 *   三个代表 tag 覆盖两类：`SORT` 是规范形式，`CASE` 是 gated，
 *   `IND` 也是规范形式（`CONSTRUCT` 与它同类，不必再钉）。 */
_Static_assert(1, "conv_form_gated 与 conv_class 的判据表见下：");
/* （C 的 `_Static_assert` 只能吃常量表达式 —— 函数调用不是。
 *   ⇒ 这条判据不由编译期断言承担，而由**可执行**探针对拍：
 *   见汇报里"包装 / 分类"的逐 tag 对拍（12 个 tag 的 `conv_form_gated`
 *   与 `conv_class == LZ2_CONV_GATED` 逐 tag 相同）。下面这条只钉枚举基数。） */
_Static_assert((int)LZ2_CONV_GATED + 1 == 2,
               "conv_class 目前只有 CANONICAL/GATED 两类；加第三类时必须"
               "同步检查 conv_form_gated 包装与 conv_ctor_mixed");

/* ★ **CIC-B11："为什么 `LAM` 在这一组里"——诚实说明，别当成断言**
 *
 *   `[实测]` 2026-11-09：把 `LZ2_T_LAM` 从 `conv_class` 的 `LZ2_CONV_GATED` 组里**删掉**，
 *   121 格对称矩阵仍然 0 对不对称，`test_cic_conv_ctors.c` 仍然 41/41 绿。
 *   ⇒ **今天它是冗余的**：走到 `switch` 的 R-eta 分支时，`nt == LAM`
 *     或 `nu == LAM` 的那一侧已经在 `case LZ2_T_LAM` 里被单独处理；
 *     而 `conv(Ind, lam)` / `conv(lam, Ind)` 两条都落 `NO`（实测，见
 *     `work/cic_b11_lamind.c`），恰好同答案。
 *
 *   ⇒ 那**为什么留着**：它表达的是"λ **可能**被 R-eta 改写成别的东西"
 *     这条**语义**事实（不是"今天的结果需要它"）。
 *     若哪天真让 R-eta 在全仓生效（今天 `conv_eta` 只对
 *     `lam (app f (var 0))` 的形状成功），落掉 `LAM` 会让一条
 *     `NO` 变成假 NO。
 *   ⇒ 它**不是**一个被测试钉住的判据 —— 本注释就是防止下一个人
 *     误以为"删除它会红"。
 *
 *   ⚠ 会不会因此把 `NO` 判得太窄（多出 INC）？可能。方向是**更窄**，
 *     与 P-59 一致；它不会造出假 YES。 */

/* 两侧**任一**是"可能归约 / 可能因预算停住"的构造子吗？
 *
 * 这是 conv 里**唯一**允许说"结构不等 ⇒ 不相等"的前置条件。
 * 11 个构造子分两类（判据：`whnf` 对它们做不做事情）：
 *
 *   规范形式（结构不等 ⇒ 确定不等）
 *       SORT / VAR / CONST / PI / APP / IND / CONSTRUCT
 *   可能归约 / 可能停住（结构不等 ⇒ 不知道）
 *       LETIN（ζ）/ CASE（ι + 预算）/ FIX（可能停住）/ LAM（R-eta）
 *
 * ⚠ 为什么要把 PI / APP 算进"规范形式"：Π 与 App **头部是 Var/Const 时**
 *   确实是 whnf；头部是 λ 时 App 会走 β **在 `whnf` 里**（⇒ `tw` 已经不是 App）。
 *   ⇒ 到达本函数时 `tw` 是 App ⇒ 它的头部不可能再是一个能 β 的 λ。
 *   同一条论证对 Π 不成立（Π 不是 redex），但 Π 也不需要：两个 Π 不同 ⇒ NO。
 *   → `[实测]` `conv(lam, App)` 的矩阵格是 NO/NO（对称），无需额外处理。
 *
 * ⚠ `LAM` 为什么算"可能停住"：`conv(Ind, lam)` 走左 R-eta 会**收缩成功**
 *   进 `conv_entry(f, uw)`（⇒ INC），而 `conv(lam, Ind)` 的右 R-eta 收缩
 *   **失败**（`f` 不是 `var 0` 形状）⇒ 落 NO。修前这一对就是 INC/NO。 */
static int conv_any_gated(uint8_t tag_t, uint8_t tag_u)
{
    return conv_class(tag_t) == LZ2_CONV_GATED ||
           conv_class(tag_u) == LZ2_CONV_GATED;
}

/* ★ 2026-11 抽取（**纯抽取，零语义变化**）：唯一的 NO/INC 兜底出口。
 *
 * ## 语义（本函数的**全部**内容）
 *
 *     两侧都不 gated ⇒ 结构不等推出确定不等 ⇒ **NO**
 *     任一 gated     ⇒ 可能归约 / 可能停住 ⇒ 判不了 ⇒ **INC**
 *
 * ## 为什么抽
 *
 * 这个判断修前以**字面三元 idom** 的形式散在 5 处（`return conv_any_gated(…)
 * ? lz2_v_inc(LZ2_CUT_UNKNOWN, X) : lz2_v_no();`）⇒ 改一处漏四处。
 * 现在它只有一个实现，每个调用点都只是"传哪一侧的 witness 进来"。
 *
 * ⚠ **"5 处"这个界定曾经少算了 4 处**（2026-11 实测，第二轮）：同一语义还有
 *   **if 块形态** ——
 *       `if (conv_any_gated(nt->tag, nu->tag)) { return lz2_v_inc(LZ2_CUT_UNKNOWN, X); }
 *        return lz2_v_no();`
 *   ⇒ 实际是 **9 处**（5 三元 + 4 if 块）。**形态不同，语义逐字相同**
 *     （`cut` 同为 `LZ2_CUT_UNKNOWN`，witness 各自保留），只是 `? :` 与
 *     `if/return/return` 两种写法。⇒ 现在 9 处全部收敛到这里，
 *     **两种形态的残留都是 0**（判据见下方 `conv_default` 的调用点清单）。
 *   ⇒ 教训：按"形态"搜索会漏 —— **判据必须按"语义"（cut + witness）**。
 *
 * ## `at` 是 INC 的 witness（**逐处不同，不可统一**）
 *
 * 9 个调用点原先各自传 `uw` 或 `tw` —— 它们**不是**随手写的：
 *   · `switch` 各 `case` 里（SORT/VAR/CONST、LAM、APP、IND/CONSTRUCT）的
 *     "另一侧不是同一构造子"出口，与 switch 之前的 `u==LAM` 守卫，传的是
 *     **`nu` 那一侧的 `uw`**；
 *   · `case LZ2_T_IND / LZ2_T_CONSTRUCT` 的出口、以及 `u==LAM` 的 R-η 右守卫
 *     收缩失败的出口，传的是 **`tw`**。
 * `at` 的语义是"**卡在哪一项**"，所以它必须**与修前逐处相同** ——
 * 本函数的调用者保留原样，抽取不改变任何一处的值。
 *
 * ⚠ `at` 是 INC 的 witness，**NO 路径完全不用它** ⇒ 两侧都不 gated 时
 *   `at` 传什么都不影响返回值。 */
/* ★ **R318（审核 #28 遗留的既有缺陷）**：`App` 的**头**可能是未归约的
 * `LETIN`/`CASE`；那时 ζ/ι 仍可能让两边相等 ⇒ "结构不等 ⇒ 确定不等"的推理**不成立**。
 *
 * ⚠ **R322 之后本段的前提已变**：ζ 现在是 whnf 的头部规则（就地代入，并用
 * `apply_args` 正序重贴实参）⇒ `LETIN` 头不再活着到这里。保留本守卫作为
 * **纵深防御**；对 `CASE` 头它仍是必需的（ι 要求 scrut 是构造子头）。 */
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
            /* ★ **R325**：这里可以用**语法**判据窄化，不需要 whnf。
             *
             * ι 要求 scrut 的头是**构造子**。若 scrut 的头是 `Var` 则永不可能变成构造子
             * （没有 δ 能展开一个 Var）⇒ 该 Case **永远 stuck** ⇒ 对一个规范头的比较是
             * **真 NO**，不需要 INC。其余（Construct 头、或 Const/Fix 头 —— δ/ζ 可能把它们
             * 变成构造子）保持守卫。
             *
             * 审核 #29 估计可拿回约 20 格；本判据拿回其中可证的那部分。 */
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
                                  int            top) {
    lz2_term tw = LZ2_TERM_NONE;
    lz2_term uw = LZ2_TERM_NONE;
    lz2_verdict v;
    const struct lz2_tnode *nt;
    const struct lz2_tnode *nu;
    lz2_fuel sub;

    /* Conv.lean:147-149 -- match fuel with | 0 => false | n+1 => ...
     *
     * ★ **CIC-B11：这里原来是 `return lz2_v_no();` —— 那是一处**假 NO**。
     *
     *   `NO` 的语义是"判定了它们不相等"，而"预算为 0"意味着
     *   **一步都没归约过、一次都没比过** ⇒ 什么都没判定。
     *   把"没判"说成"判了、结论是不等"就是 K-4.2 / K-4.5 明文禁止的方向。
     *
     * `[实测]`（`work/cic_b11_probeD.c`，修前）：
     *
     *     conv(s0, s0)  同一句柄       fuel=0 ⇒ **NO**   ← 连自反性都破了
     *     conv(lam₁, lam₂)  结构相同   fuel=0 ⇒ **NO**
     *     conv(App₁, App₂) 结构相同   fuel=0 ⇒ **NO**
     *
     *   而同一次调用里 `whnf(App)` 在 fuel=0 下正确地返回 **INC**
     *   ⇒ 同一份预算语义在两个读者之间**不一致**。
     *
     * ⇒ 正确的答案是 `INC` + 具名 Cut（K-4.3：Inconclusive 必须指名卡在哪）。
     *
     * ⚠ 这条与 CIC-B11 的 5 个构造子**同族**：修前那 5 个分支返回
     *   `LZ_E_INTERNAL` ⇒ 被 `lz2_v_err` 映射成 INC（**方向是对的**），
     *   而这里返回的是 NO（**方向是错的**）。两者都是"三态映射"，一个是
     *   过于保守（可接受），一个是假否定（不可接受）。 */
    if (fuel.red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, t);

    /* Conv.lean:150-151 -- let t' := whnf env (n+1) t; same for u. */
    /* ★ **R314（P1 阶段 A）**：若两边已在 whnf，跳过这两次重验。
     * whnf 的子部分仍在 whnf（`App f a` normal ⇒ `f`、`a` normal），所以在 APP 递归处
     * 这两次调用只是把**已经做过的工作再验一遍**。值不变，只少走路。 */
    {
        /* ★ **R317（审核 #28）**：`norm` 只在**两侧都不是 LETIN/CASE 头**时才能采信。
         *
         * 当年的依据（现在是**历史**）：`whnf` 剥完应用串后只处理 LAM/CONST 头，
         * `LETIN`/`CASE` 头直接 `break` ⇒ `whnf(App(LetIn…, x))` 原样返回 ⇒ "fn 已 normal"
         * 在这两种头上为假 ⇒ `conv(App(LetIn(S1,S0,G),V0), App(LetIn(S1,S1,G),V0))` 返回 NO。
         *
         * ⚠ **R322 之后 LETIN 那半句已不成立**：ζ 是 whnf 的头部规则，`App(LetIn…, x)` 会被
         * **归约**。所以 `trust` 里对 LETIN 的 tag 判断成了**纵深防御**（库内两条通道上已不可达：
         * whnf 之后不会再出现 LETIN 顶层）；而 **CASE 半句仍然承重**（实测：禁用它，`
         * conv(App(Case(ctor,…),V0), V0)` 由 INC 变 **NO**，是假 NO）。 */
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
            /* ★ **R364（审核 #47 的 D-1）**：**两侧不能看到对方的展开**。
             *
             * `Delta` 是可变的（R-δ-ONCE：展开过就记下，不再展开）。旧版把**同一份**
             * 传给两次 `whnf` ⇒ 一侧展开成 `Sort0`、另一侧停在 `Const c` ⇒ 结构不等 ⇒ **NO**。
             * 实测：两个 `struct_eq == 1` 的 `Const 7` 节点 ⇒ `conv` 返 **NO** —— 违反反射性。
             *
             * ⇒ 在第一次调用**之前**快照 Δ 的已用量，第二次之前**恢复**它 ⇒ 两侧从同一起点展开（对称）。
             * 跨调用的"不重复展开"只是一个省时的好处，它不能高于正确性。 */
            uint32_t snap_n = (delta != NULL) ? delta->n : 0u;

            v = lz2_whnf_conv(a, env, delta, fuel, t, &tw, &fuel);
            if (!lz2_v_is_yes(v)) return v;
            if (delta != NULL) delta->n = snap_n;   /* R364：两侧对称展开 */
            v = lz2_whnf_conv(a, env, delta, fuel, u, &uw, &fuel);
            if (!lz2_v_is_yes(v)) return v;
        }
    }

    /* Conv.lean:152 -- if t' == u' then true.
     *
     * ★ **R286 回退记录**：我曾把这里的结构性捷径换成
     * "句柄同一性 + 小项捷径"，想消掉 P1 的 Θ(n²)。
     *
     * `test_cic_conv_ctors` 立刻报了 **fuel = 1 时结构相同的 App 对不再给 YES**。
     * 原因不是实现小心不够，而是这条捷径同时**省燃料**：递归需要
     * `fuel >= 深度`，而结构性比较不需要 ⇒ 它不是纯优化，而是**规则的一部分**。
     *
     * ⇒ P1 不能由这条捷径开刀。真正的修法在**whnf 的层间复用**（每层重剥
     * 整条 spine 才是主要成本），那需要一个跨层的游标，属于另一层重构。 */
    /* ★ **R315（P1 阶段 B）**：捷径只在**顶层**比较跑。
     *
     * 对**不等**的深对，`struct_eq` 每一层都要走到最深处的差异 ⇒ 每层 O(剩余)，
     * 那是二次的另一半。层级上它几乎总是白走（对不等的对，结果都是"不等"）。
     * 代价：深层的**相等**子对不再享受捷径 ⇒ 需要 fuel ≥ 子对深度（方向保守）。
     * 顶层的契约不变：相等的 100 层对仍在 **fuel = 1** 就 YES。 */
    if (top != 0 && lz2_struct_eq(a, tw, uw)) return lz2_v_yes();

    nt = lz2_get(a, tw);
    nu = lz2_get(a, uw);
    if (nt == NULL || nu == NULL) return lz2_v_err(LZ_E_BAD_REF, tw);

    /* Conv.lean:159-166 -- recursive calls use n (= fuel - 1). */
    sub = fuel;
    sub.red = fuel.red - 1u;

    /* ==================================================================
     * ★ **u 侧对称分支**（CIC-B11）—— **必须放在 `switch` 之前**
     * ==================================================================
     *
     * 修前：`switch (nt->tag)` 只看 **t 一侧**。`u` 一侧若是 5 个新构造子，
     * **没有任何分支**把它认出来 ⇒ 落到文件尾的 `return lz2_v_no();`。
     *
     * `[实测]`（`work/cic_b11_probeC.c`，修前）：
     *
     *     conv(Ind, Sort1)         = INC
     *     conv(Sort1, Ind)         = NO     ← 不对称
     *     conv(Construct, Sort1)   = INC
     *     conv(Sort1, Construct)   = NO     ← 不对称
     *     conv(Case, Sort0)        = INC
     *     conv(Sort0, Case)        = NO     ← 不对称
     *     conv(Fix, Sort1)         = INC
     *     conv(Sort1, Fix)         = NO     ← 不对称
     *
     * `conv` 是**等价关系**（自反 / 对称 / 传递）。同一对项，两个方向给
     * 不同的三态答案就是契约破坏 —— 而 `NO`（确定不等）与 `INC`（判不了）
     * 是**不同**的答案，任何读 `NO` 的推理都会被它误导。
     *
     * ## 为什么在 `switch` **之前**
     *
     * `[实测]` 第一版把它放在 `switch` **之后**（`default` 与 η 分支之间），
     *   `11×11` 穷举仍报 **32 对**不对称（`work/cic_b11_sym.c`）。
     *   原因：`switch` 的 `CASE/FIX` 分支对 `nu` 是什么都已经给出答案
     *   ⇒ 走到那一段的代码永远到不了对称段。
     * ⇒ **"u 侧有分支"不等于"u 侧的分支会被走到"**：位置才是判据。
     *
     * ## 规则（与 t 侧**逐字**相同，不是第二套语义）
     *
     *     u ∈ {Ind, Construct}            ⇒ **NO**   （规范形式；与 t 侧同类规则同答案）
     *     u ∈ {LetIn, Case, Fix}          ⇒ **INC**  （有 ζ / ι ⇒ 结构不等推不出不相等）
     *
     * ⚠ 为什么**不**写成 `return conv_core_fuel(..., sub, uw, tw);`（交换参数）：
     *   那会把"对称"变成**递归依赖**，fuel 每轮 -1 ⇒ 深链多烧一倍预算，
     *   并让两个方向在**燃料边界**上再次分道扬镳（恰是这里要消灭的东西）。
     *   ⇒ 逐条写死；答案与 t 侧对应的分支**逐字相同**。
     *
     * ⚠ 这两条**只在 tag 不匹配时才有意义**：若 `nu` 与 `nt` 同类，
     *   下面的 `switch` 有专门的分支（`case LZ2_T_LETIN:` 等）来逐字段比较。
     *   ⇒ 所以每条都带 `nt->tag != nu->tag` 的守卫。 */
    if ((nu->tag == (uint8_t)LZ2_T_IND ||
         nu->tag == (uint8_t)LZ2_T_CONSTRUCT) &&
        nt->tag != nu->tag) {
        /* ## ⚠ **2026-11 修（F-14-剩余）：本守卫**抢跑**了 R-η 左**
         *
         * ### 修前的状态（不对称，`[实测]`）
         *
         *     conv(lamEta, Ind) = **INC**      conv(Ind, lamEta) = **NO**
         *     lamEta = λ(_:Type0).(const 9)(var 0)   ← η 可收缩成 const 9
         *
         * ### 根因（分层 trace 实证，不是推测）
         *
         * `[实测]` 带调用行号的 trace：
         *
         *     ########## conv(lamEta, Ind) ##########
         *       [enter] d=0 t=4 u=6                       ← t=LAM, u=IND
         *           [gated] (4,6) = 1  <<called from 本守卫>>
         *     RESULT = INC
         *
         *     ########## conv(Ind, lamEta) ##########
         *       [enter] d=0 t=6 u=4
         *       [enter] d=1 t=6 u=2                       ← R-η 右收缩成功
         *           [gated] (6,2) = 0
         *     RESULT = NO
         *
         * **⇒ `conv(lamEta, Ind)` 的 trace 里根本没有 `case LZ2_T_LAM`** ——
         *   它在本守卫就 `return` 了，**R-η 左没机会执行**。
         *
         * 而 `conv_any_gated(LAM, IND)` 只因 `conv_class(LAM) == LZ2_CONV_GATED` 就为真
         * ⇒ ⇒ **"λ 可能停住"这个判断在这里是对的，但位置不对**：
         *     本守卫只知道"t 的 tag 是 LAM"，**不知道 t 其实能收缩成别的**。
         *
         * ### 为什么以前"照抄 `case LAM` 的镜像"会失败
         *
         * 对称位置其实有**三处**（不是两处）：
         *   ① 本守卫（`nu ∈ {IND, CONSTRUCT}`）—— **抢跑者**
         *   ② `case LZ2_T_IND/CONSTRUCT` 的出口（`nt ∈ {IND, CONSTRUCT}`）
         *   ③ `case LZ2_T_LAM` / `case LZ2_T_APP` 的 R-η 左失败分支
         *
         * `[实测]`：
         *   · 改 ②            ⇒ 不对称 4 对
         *   · 改 ② + ③        ⇒ 不对称 11 对（**放大**）
         *   · 改 ① + ② + ③    ⇒ **INC / INC**（**仍不对称**）
         *  ⇒ ⇒ **"把所有位置都加 gated"也是错的 —— 因为方向错了。**
         *
         * ### 修法：让 ① **不再抢在 R-η 之前**（与 `case LZ2_T_LAM` 逐字同一步）
         *
         *   `nt` 是 λ 且**真的能** η 收缩 ⇒ 先收缩，再比 `f` vs `uw`
         *   （**不是** `tw` vs `uw`；也**不加** `rpi_depth` —— R-η 不引入绑定）。
         *   ⇒ `conv(lamEta, Ind)` ⇒ `conv_entry(const9, Ind)` ⇒ **NO**
         *   ⇒ 与反方向的 **NO** 一致 ⇒ **对称**
         *
         * ⚠ 收缩**失败**时不 return，落到下面的 `conv_any_gated`（与修前一致）；
         *   那时 `conv_any_gated(LAM, IND) = true ⇒ INC`，
         *   而反方向对"不可收缩的 λ vs Ind"也是 **INC**（`[实测]` F1 家族 0 不对称）。
         *   ⇒ ⇒ **两种情形（可收缩 / 不可收缩）现在都与反向同答案。** */
        if (nt->tag == (uint8_t)LZ2_T_LAM) {
            lz2_term f = LZ2_TERM_NONE;
            if (conv_eta(a, tw, &f)) {
                /* 与 `case LZ2_T_LAM` 的 R-η 左**逐字**同一动作：
                 * `conv_entry(..., rpi_depth, sub, f, uw)`（域/体之外，不 +1）。 */
                return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                  f, uw);
            }
        }
        /* ★ **R319（审核 #29 的缺陷 A）**：**这个早出口抢跑了 R318 的守卫**。
         *
         * 审核实测（R319 当时）：`conv(App(LetIn(S0,S0,lam.Ind), V0), Ind)` 返回 **NO**，而 ζ+β 后
         * 两边都是 `Ind` ⇒ 应 YES；**反方向**走到 R318 守卫给 INC ⇒ 12 个有序对**不对称**。
         *
         * ★ **R322 之后**：`whnf` 自己就把这类项归约成 `Ind` ⇒ 对称且为 **YES**（已由
         * `test_cic_conv_scale` 中的两实参用例与 `fwd == rev` 钉住）。本守卫保留为**纵深防御**。 */
        if (nt->tag == (uint8_t)LZ2_T_APP && app_head_gated(a, tw) != 0) {
            return lz2_v_inc(LZ2_CUT_UNKNOWN, uw);
        }
        return conv_default(nt->tag, nu->tag, uw);
    }

    /* ★ **R-η（右）**：`u` 是 λ、`t` 不是（`Conv.lean:191-210`）。
     *
     * ## ⚠ F-14（2026-11，第七轮审核）：这一段修前**完全不可达**
     *
     * 旧位置在 `switch (nt->tag)` **之后**（原 L701-714），而
     *   · `case SORT` / `case VAR` / `case CONST` 在 `nu->tag != 自身` 时**提前 return**
     *   · `case LETIN` 在 `nu != LETIN` 时也提前 `return`
     * ⇒ 凡是「`t` 是规范形式、`u` 是 λ」的情形都在各自 case 里返回了
     * ⇒ ⇒ **走不到旧的那一段**（而 L695-699 的注释「已上移到 switch 之前」是**过期的**）。
     *
     * `[实测]` 修前：`conv(lam, Var0) = YES` 而 `conv(Var0, lam) = 非 YES`（不对称）。
     *
     * ## 修法：移到 `switch` 之前（与上面 IND/CONSTRUCT 守卫同层）
     *
     * ⚠ **逐字照左版（`case LZ2_T_LAM` 的 R-η）镜像**：
     *   左版 `conv_eta(a, tw, &f)` + `conv_entry(… f, uw)` + `INC(…, uw)`
     *   右版 `conv_eta(a, uw, &f)` + `conv_entry(… tw, f)` + `INC(…, tw)`
     *
     * ⚠ **必须带 `nt->tag != LZ2_T_LAM` 的守卫**：若两侧都是 λ，应走
     *   `case LZ2_T_LAM` 的**逐字段**比较（域 + 体），而不是先做 R-η 右。
     *   不加守卫时 `T-C-RPI-5 rpi_in_lam` / `T-C-RPI-8 rpi_in_lam_dom` 会从 ok 变 FAIL。 */
    if (nu->tag == (uint8_t)LZ2_T_LAM && nt->tag != (uint8_t)LZ2_T_LAM) {
        lz2_term f = LZ2_TERM_NONE;
        if (conv_eta(a, uw, &f)) {
            return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub, tw, f);
        }
        /* ★ **R439（审核 #438 的对称性候选）**：**右 R-η 失败后不能直接 NO**。
         *
         * 下面 R318 的 `app_head_gated` 检查在本块**之后**，所以 `nt = APP{头被闸}``nu = LAM`
         * 从未到达它 ⇒ 返 **NO**；而反方向 `conv(LAM, APP{头被闸})` 走 R318 ⇒ **INC**。
         * 审核实测：`T=λ(_:Sort0).Sort0` 与 `U=(Case Sort1 Sort0 []) Sort0` 得 INC/NO。
         *
         * `conv` 是**等价关系** —— 同一对项两个方向必须同一个三态答案。
         * 修法取**保守方向**：头被闸 ⇒ INC（与 R318 一致），不是假 NO。 */
        if (nt->tag == (uint8_t)LZ2_T_APP && app_head_gated(a, tw) != 0) {
            return lz2_v_inc(LZ2_CUT_UNKNOWN, tw);
        }
        return conv_default(nt->tag, nu->tag, tw);
    }

    /* ★ **R318**：一侧是 `App` 且它的头是 LETIN/CASE ⇒ tag 不等也不能报 NO。 */
    if (nt->tag != nu->tag) {
        int gated_t = (nt->tag == (uint8_t)LZ2_T_APP) ? app_head_gated(a, tw) : 0;
        int gated_u = (nu->tag == (uint8_t)LZ2_T_APP) ? app_head_gated(a, uw) : 0;

        if (gated_t != 0 || gated_u != 0) return lz2_v_inc(LZ2_CUT_UNKNOWN, uw);
    }

    switch ((lz2_tag)nt->tag) {
        case LZ2_T_SORT:
            /* Conv.lean:155 -- .sort l1, .sort l2 => Level.equiv l1 l2
             * ⚠ CIC-B11：tag 不符时**不能**无条件 NO —— 若 `u` 是
             *   CASE/FIX/LETIN/LAM，它可能归约成 Sort ⇒ 走 `conv_any_gated`。 */
            if (nu->tag != (uint8_t)LZ2_T_SORT) {
                return conv_default(nt->tag, nu->tag, uw);
            }
            return lz2_level_equiv((lz2_lvl)nt->a, (lz2_lvl)nu->a)
                       ? lz2_v_yes() : lz2_v_no();

        case LZ2_T_VAR:
            /* Conv.lean:156 -- .var x, .var y => natEqName x y
             * de Bruijn: the name IS the index. */
            if (nu->tag != (uint8_t)LZ2_T_VAR) {
                return conv_default(nt->tag, nu->tag, uw);
            }
            return (nt->a == nu->a) ? lz2_v_yes() : lz2_v_no();

        case LZ2_T_CONST:
            /* Conv.lean:157 -- .const c, .const d => natEqName c d */
            if (nu->tag != (uint8_t)LZ2_T_CONST) {
                return conv_default(nt->tag, nu->tag, uw);
            }
            return (nt->a == nu->a) ? lz2_v_yes() : lz2_v_no();

        case LZ2_T_PI:
            /* Conv.lean:158-160 -- pi: recurse on domain and codomain.
             * The binder NAME does not participate (representation layer). */
            if (nu->tag == (uint8_t)LZ2_T_PI) {
                lz2_verdict r1;
                /* **XA2-02 / K-4.9**：域的递归是 conv 进入点 ⇒ 走 conv_entry
                 * （R-PI + 结构比较），不是裸的 conv_core_rec。 */
                r1 = conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                nt->a, nu->a);
                if (!lz2_v_is_yes(r1)) return r1;
                /* K-4.9 进入点（Π 的体）：`rpi_depth + 1u` 是 **Lock (2)** 的
                 * 唯一递增处之一。删掉 `+ 1u` ⇒ `LZ2_MAX_RPI_DEPTH` 又变成死路径。 */
                return conv_entry(a, env, delta, hooks, depth, rpi_depth + 1u,
                                  sub, nt->b, nu->b);
            }
            break;

        case LZ2_T_LAM:
            /* Conv.lean:161-163 -- lam: recurse on domain AND body.
             * Skipping the domain would make (lam x:Prop.x) equal to
             * (lam x:Type0.x) -- the S-04 family of mistakes. */
            if (nu->tag == (uint8_t)LZ2_T_LAM) {
                lz2_verdict r1;
                /* 同 Π：域与体各是一个进入点（K-4.9）。 */
                r1 = conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                nt->a, nu->a);
                if (!lz2_v_is_yes(r1)) return r1;
                /* K-4.9 进入点（**λ 的体**，与上面 Π 的体那一处配对）：
                 * 两处的 `rpi_depth + 1u` 都不可删。 */
                return conv_entry(a, env, delta, hooks, depth, rpi_depth + 1u,
                                  sub, nt->b, nu->b);
            }
            /* Conv.lean:170-189 -- R-eta (left): t is a lam, u is not. */
            {
                lz2_term f = LZ2_TERM_NONE;
                if (conv_eta(a, tw, &f)) {
                    return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                         f, uw);
                }
                /* ★ CIC-B11：收缩失败时**两侧都要问**。
                 * `[实测]` 只问 `nu` 时 `conv(Sort, lam)` = INC / `conv(lam, Sort)` = NO
                 * （10 对剩余不对称的前 6 对）。 */
                return conv_default(nt->tag, nu->tag, uw);
            }

        case LZ2_T_APP:
            /* Conv.lean:164-166 -- app: recurse on head and argument. */
            if (nu->tag == (uint8_t)LZ2_T_APP) {
                lz2_verdict r1;
                /* ★ **R316（审核 #27 的 D1）**：**只有 fn 是 head-whnf，实参不是**。
                 *
                 * whnf 只把**头部**归约到规范形式，实参保持原样（`whnf.c` 的 `break`
                 * 分支）。上一版把"子项已 normal"的假设用在**实参**上 ⇒ 跳过必要的 whnf
                 * ⇒ 假 NO：实测 `conv(App(c,(λx.x)y), App(c,y))` 返回 **NO**，而两者 β-可转换。
                 * 假 NO 的方向是**变宽**：`infer` 把 conv 的 NO 当作确定不等 ⇒ 可以放过形态错误。
                 * ⇒ fn 可用 `conv_entry_norm`（它的 whnf 是恒等），**实参必须走 `conv_entry`**。 */
                r1 = conv_entry_norm(a, env, delta, hooks, depth, rpi_depth, sub,
                                     nt->a, nu->a);
                if (!lz2_v_is_yes(r1)) return r1;
                return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                  nt->b, nu->b);
            }
            /* Conv.lean:186-189 -- R-eta (left) also covers .lam vs .app. */
            {
                lz2_term f = LZ2_TERM_NONE;
                if (conv_eta(a, tw, &f)) {
                    return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                                         f, uw);
                }
                /* ★ CIC-B11：收缩失败时**两侧都要问**。
                 * `[实测]` 只问 `nu` 时 `conv(Sort, lam)` = INC / `conv(lam, Sort)` = NO
                 * （10 对剩余不对称的前 6 对）。 */
                return conv_default(nt->tag, nu->tag, uw);
            }

        /* ---- CIC 扩展的 5 个构造子：**暂不支持**（阶段 A 第一步）----
         *
         * ⚠ **不是 `default`**（CIC-STANDARD-CHOICE §4 ②）：
         *   每个构造子必须有**归属的行**，阶段 E 把它们换成真规则。
         *
         * ## 为什么返回 `LZ_E_INTERNAL` 而不是 `NO`
         *
         *   `NO` = **判定了它们不相等**，那是一个**语义断言** ——
         *   而泛化就是先导致错误的否定，从而证明假结论：
         *   若此时返回 NO，调用者会以为"这两个 Ind 确实不同"，
         *   并把那个判断用进推断里 ⇒ **假 NO** 会被当成真结论传播。
         *
         *   `INTERNAL` = "本内核还没有能力判它" ⇒ 上层拿到的是一路 无法判定，
         *   而 `lz2_v_err` 会把它映射成 `INC`（Cut = UNKNOWN）
         *   ⇒ 符合"宁报错不给错"（U-18 / K-4.2）。
         *
         * ⚠ 一个**未处理分支**的INC，永远不该被当成 YES；
         *   这条由 `lz2_v_err` 的 `case LZ_OK: v.kind = LZ2_V_INC` 保证。 */
        case LZ2_T_IND:
        case LZ2_T_CONSTRUCT:
            /* ---- **规范形式**：结构不等 ⇒ 确定不等（NO）----
             *
             * 依据（不是猜）：
             *   · `Ind` 是**声明节点**。`whnf.c:313-315` 明写 "Ind / Construct /
             *     Fix 不进循环：它们**没有**归约规则（whnf 上就是停地原处）"。
             *     ⇒ 它在归约关系里是**范式**的前缀：`Ind p̄ ī c̄ ⇒* Ind p̄ ī c̄`
             *     是唯一可能的归约（零步）。
             *   · `Construct` 的**计算**发生在 `Case` 上（ι 是 Case 的规则），
             *     `Construct` 本身不动 ⇒ 也是规范形式。
             *
             * ⚠ **`Ind` 没有 δ 路径**：`whnf` 的 δ 只对 `LZ2_T_CONST` 生效
             *   （`whnf.c:319-322` 的快路径闸门 + `① 引用完整性`只查 CONST）。
             *   `Ind` 不是常量、不经对象层 ⇒ 不可能展开成别的东西。
             *   ⇒ "两个不同的 `Ind` 永远不可能归约成同一个" 成立 ⇒ NO 安全。
             *
             * ⚠ **跨构造子**（`Ind` vs `Construct`）：两者都是规范形式且 tag 不同
             *   ⇒ 不可能相等 ⇒ NO。这也是**对称**的（u 侧同样判）。
             *
             * ⚠ 这里**之前**是 `return lz2_v_err(LZ_E_INTERNAL, tw);`（⇒ INC）。
             *   那个选择在当时是对的（没有 struct_eq 支撑，`conv.c:129` 对它们恒假），
             *   但 CIC-B11 补上 `lz2_struct_eq` 之后，形式相同的一对已经在
             *   `conv.c:129` 拿到 YES ⇒ 走到这里的**必然**是形式不同的 ⇒ NO。
             *
             * ⚠ `nu->tag` 不需要在这里再判一次：`LZ2_T_IND` 与 `LZ2_T_CONSTRUCT`
             *   **两个都**在这个 case 里，所以 `u` 是两者之任一（或其他任何
             *   tag）时答案都是 NO。写一次 `if` 只是把"同一条规则"抄两遍。 */
            /* ## ⚠ **2026-11 修（F-14）：与上面 `switch` 之前的 IND/CONSTRUCT 守卫同改**
             *
             * 那一处现在问 `conv_any_gated`；若这里仍恒 NO
             * ⇒ `conv(Ind, lam)` 与 `conv(lam, Ind)` **仍不对称**（实测：不对称 4 → **11** 对）。
             * ⇒ ⇒ 两处必须**同答案**：`t`/`u` 任一是 LETIN/CASE/FIX/LAM ⇒ INC，否则 NO。 */
            /* ★★ **R215（审核 #12 D2.1）**：上面那段推理的前提是
             *   "`struct_eq` 已在 `conv.c:506` 把形式相同的对判成 YES
             *    ⇒ 走到这里的**必然**是形式不同的"。
             *   那个前提**不成立**：`struct_eq` 在步数/槽栈耗尽时也返 0。
             *
             *   ⇒ 只有两侧都**可证小**（≤ LZ2_CONV_EQ_NODES）时，那个 0 才可信
             *     ⇒ NO；否则诚实的答案是 **INC**（"本次判不了"）。
             *
             *   `[实测，审核 #12]` 两个**结构完全相同**的 3000 元
             *   `Ind`/`Construct` 副本（仅句柄不同）曾被判 NO —— 那是一个
             *   **假 NO**（会让 `check` 拒绝合法项）。方向是安全的，但三态纪律
             *   不允许把"判不了"说成"确定不等"。 */
            /* ★★ **R575（审核 #572 的 D-2）**：**`Construct` 的字段必须参与转换**。
             *
             * 旧写对 `Construct` 只做 tag 相等 + 尺寸闸 + `conv_default`（⇒ NO），而 App/Lam/Pi/
             * LetIn/Case/Fix **全都递归子项**。两个后果（审核均实测）：
             *   (a) `lz2_struct_size_bounded` 没有 visited 集 ⇒ **自引用 `Ind`（真的 `Nat`）永远"超限"**
             *       ⇒ 每个 Construct 比较都是 `INC(RESOURCE)` ⇒ `infer` 的"确定不等 ⇒ 豁免不可达分支"
             *       对递归类型**整体失效**；
             *   (b) 非递归 Ind 下闸门过得去 ⇒ 字段"可转换但不相等"时出现**假 NO**（`Ctor[C9]` vs `Ctor[(λx.x) C9]`）。
             *
             * 定义上 Conv 是**同余**：`Ctor(i,[a]) ≡ Ctor(i,[b])` 当且仅当 `a ≡ b`。
             * ⇒ 逐字段比。不再需要尺寸闸：`conv_table_pair` 逐项走 `conv_field_pair`，
             * **本身已受 fuel 约束**（燃料耗尽回 `INC`）。闸门只是把"能判" 变成"判不了"。 */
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
                return conv_table_pair(a, env, delta, hooks, depth, rpi_depth, sub, ta, tb);
            }

            /* ★★ **R751（审核 R743 的 #1）**：把「尺寸代理」换成「**比较是否完成**」。
             *
             * 旧写：两侧节点数都 ≤ `LZ2_CONV_EQ_NODES`(255) 才认为 `struct_eq` 的 0 是"真的不等"，
             * 否则答 INC(RESOURCE)。那是一个**代理量**——它猜"这次比得完吗"，而它**猜错过两次**
             * （`conv.h` R720、`whnf.h` R747 各一次，都是常量没跟预算同步）。
             *
             * 现在：`lz2_struct_eq_decided` 直接报"比完了没有"。
             *   · 相等            ⇒ YES（**正面**证据；旧写这一格是 INC，是**假 INC**）
             *   · 不等且比完了    ⇒ NO
             *   · 没比完          ⇒ INC(RESOURCE)
             *
             * ⚠ 为什么 `IND` 要单独一支：`Ind` 是**三元复合节点**（params/indices/ctors 三张表），
             *   而它 **whnf 不再归约**（`whnf.c` 的 Ind 分支直接停）⇒ "两个都已是 whnf 的 Ind"
             *   若结构相同就是**同一个类型**。旧写只把"结构不同"当证据，从不给"结构相同"发 YES
             *   ⇒ 嵌套层里结构相同的 IND 曾被判 **NO（假 NO）**。 */
            if (nt->tag == (uint8_t)LZ2_T_IND && nu->tag == (uint8_t)LZ2_T_IND) {
                int decided = 0;

                if (lz2_struct_eq_decided(a, tw, uw, &decided)) return lz2_v_yes();
                return decided ? lz2_v_no() : lz2_v_inc(LZ2_CUT_RESOURCE, tw);
            }
            if (nt->tag == nu->tag) {
                int decided = 0;

                /* 其余同 tag 的项：`struct_eq` 的 0 只有在**比完了**才可信。
                 * ⚠ `struct_eq` 内部对 SORT/VAR/CONST 是 O(1) 的字段比较，不会到不了这里。 */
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
             * `LetIn(ty, val, bod)` → `bod[0 := val]`（`whnf.c:375-432`）。
             * ⇒ 只能逐字段 `conv_entry`。
             *
             * ⚠ `ty` **参与相等**（虽然它不参与归约）：
             *   `lz2_struct_eq` 的 LETIN 分支比 3 个子项；两个 `ty` 不同的
             *   `LetIn` 是**不同的项**。少比一个 `ty` 就是把两个不同项判成相等
             *   → 更宽的方向（不可接受）。 */
            /* ==================================================================
             * ⚠ **本 case 的逐字段段（下面三处 `conv_entry(… nt->a/b/c …)`）经 `fuel` 闸不可达**
             *   （2026-11 第十轮审核实测 —— 与 Lean 侧 `Conv.lean` 的同名分支一致）
             * ==================================================================
             *
             * 要到达 `conv_entry(tw, uw)` 的逐字段比较，必须 `nu->tag == LZ2_T_LETIN`，
             * 即 `whnf_conv(t)` 与 `whnf_conv(u)` **都还是 `LetIn`**。但：
             *
             *   · 本函数在 `fuel.red == 0` 时于**函数开头那条 `fuel` 闸**
             *     （搜 `if (fuel.red == 0u) return lz2_v_inc`）**提前 `return INC`**
             *     ⇒ 走到这里必然 `fuel.red >= 1`；
             *   · `whnf_impl` 的 ζ 分支（`whnf.c:375`）**不受 `allow_delta` 约束**
             *     且 ζ 只要 `fuel` 够就能走 ⇒ `whnf` 之后不可能停在 `LetIn` 上。
             *
             * `[实测]`（第十轮审核，探针随后删除）：
             *     whnf fuel=0  => verdict yes=0 inc=1  out=<none>
             *     whnf fuel=1  => verdict yes=1 inc=0  out=sort(0)
             *     whnf fuel=5  => verdict yes=1 inc=0  out=sort(0)
             *   ⇒ fuel=0 时 `whnf` 根本不给结果（INC），且本函数在此之前已返回
             *   ⇒ ⇒ **下面 `nu->tag != LZ2_T_LETIN` 那条 `if` 恒为真**
             *     （因为两个都不可能是 LETIN）
             *
             * ⚠ 但是 **那条 `if` 本身不是死代码**：它正是"whnf 之后还停在 LetIn"
             *   （= 预算耗尽）的兜底，给 INC 而不是 NO。**死的是它后面的逐字段段**。
             *   保留它是因为：(a) C 是权威实现，"结构上存在"这件事本身有信息量；
             *   (b) 若将来 `fuel.red == 0` 的提前返回被去掉（例如改成"给零步结果"），
             *       这一支会**重新可达** ⇒ 删了就丢了这个可能。
             *   ⇒ 故**保留 + 此处登记**，勿当成"在工作"。
             *
             * ⚠ **行号会漂移**（本条注释自身就曾把这三处写成 `L720/723/726`，
             *   加注释后已漂到 `L755/758/761`）⇒ **按内容搜 `conv_entry(… nt->a`**。
             *
             * 判据：该分支原先由 Lean 的 `convCoreH_letIn_unfold` 对应，
             *   该定理已随此发现删除；ζ 的语义由 `whnf_letIn_zeta_uses_substVar`
             *   （`rfl`，变异 M-A/M-B/M-C **三变全红**）承担。 */
            lz2_verdict r;

            if (nu->tag != (uint8_t)LZ2_T_LETIN) {
                /* LetIn vs 别的构造子：ζ **总能走**（不需要前提），
                 * 所以 whnf 之后停在这里的 LetIn 只可能是"预算耗尽"。
                 * 而预算耗尽时 whnf 给的是 INC（⇒ 我们到不了这里）。
                 * ⇒ 真的能到达这一行的情形不存在于"well-behaved"输入；
                 *   但**不赌**：给 INC（判不了），不是 NO。 */
                return lz2_v_inc(LZ2_CUT_FUEL, tw);
            }
            r = conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                           nt->a, nu->a);
            if (!lz2_v_is_yes(r)) return r;
            r = conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                           nt->b, nu->b);
            if (!lz2_v_is_yes(r)) return r;
            return conv_entry(a, env, delta, hooks, depth, rpi_depth, sub,
                              nt->c, nu->c);
        }

        case LZ2_T_CASE:
        case LZ2_T_FIX:
            /* ---- ι / Fix 的归约：**够不到"不等 ⇒ NO"----
             *
             * `Case` 在 whnf 之后可能停在原处，原因有**两种**且无法区分：
             *   ① scrut 归约到 whnf 后**不是** `Construct` ⇒ 它**是**合法 whnf
             *     （`whnf.c:501-521` 的 ②：与 `App(x, _)` 停止同构）
             *   ② scrut 的归约**燃料耗尽** ⇒ whnf 返回 INC
             * ⇒ 本函数拿到 `tw` 时**不知道**是哪种。
             *
             * 若按 ① 推"两个不同的 Case 必然不同 ⇒ NO"，
             * 则在 ② 的情形下就是**假 NO**（那是本轮刚在 `fuel.red == 0`
             * 上修掉的那一类错）。
             * ⇒ **不赌**：只做"能判的部分"，结构不同在文件尾落 NO——
             *   但先去比子项：子项能判不等就 NO，判不了就 INC。
             *
             * ⚠ 这是**更窄**的方向（可能多出 INC），不是更宽。H-B1-1 已登记
             *   "indexed 之后 conv 调用次数上升 ⇒ 更多 INC"这一代价。 */
            return conv_ctor_mixed(a, env, delta, hooks, depth, rpi_depth,
                                   sub, tw, uw);

        case LZ2_TAG_COUNT:
            /* 11 个构造子全部在上面枚举了；走到这里说明 tag 被写坏了
             * ⇒ INTERNAL（永不被当成 YES）。 */
            return lz2_v_err(LZ_E_INTERNAL, tw);
    }

    /* ==================================================================
     * **u 侧对称分支**（CIC-B11：修前的核心缺陷）
     * ==================================================================
     *
     * 修前：上面的 `switch` 只看 `nt->tag`（t 一侧）。`u` 一侧若是 5 个新构造子，
     * **没有任何分支**把它认出来 ⇒ 落到文件尾的 `return lz2_v_no();`。
     *
     * `[实测]`（`work/cic_b11_probeC.c`，修前 12 行对拍表）：
     *
     *     conv(Ind, Sort1)         = INC
     *     conv(Sort1, Ind)         = NO     ← 不对称
     *     conv(Construct, Sort1)   = INC
     *     conv(Sort1, Construct)   = NO     ← 不对称
     *     conv(Case, Sort0)        = INC
     *     conv(Sort0, Case)        = NO     ← 不对称
     *     conv(Fix, Sort1)         = INC
     *     conv(Sort1, Fix)         = NO     ← 不对称
     *
     * `conv` 是**等价关系**（自反/对称/传递）。两个方向给不同的三态答案
     * 就是契约破坏：调用者拿 `t = Sort1, u = Ind` 会拿到"确定不等"，
     * 拿 `t = Ind, u = Sort1` 会拿到"判不了" —— 而这是**同一对项**。
     *
     * ## 对称的修法（不是"把 u 侧也一律 NO"—— 那是假 NO）
     *
     *   u 侧的 5 个构造子**各自**在 t 侧的规则里已经有归属：
     *     · `Ind` / `Construct` vs 非同类：**NO**（两者都是规范形式）
     *     · `LetIn` / `Case` / `Fix` vs 别的东西：**INC**（有归约规则，判不了）
     *   ⇒ 现在把这三条**在 u 侧再写一遍**（同一个答案，不是第二套语义）。
     *
     * ⚠ 为什么不写成 `return conv_core_fuel(a, env, delta, hooks, depth,
     *   rpi_depth, sub, uw, tw);`（递归交换参数）：那会把"对称"变成
     *   **递归依赖**，而 fuel 每轮 -1 ⇒ 深链上多烧一倍预算，
     *   并让 `conv(t,u)` 与 `conv(u,t)` 在**燃料边界**上再次分道扬镳
     *   （恰是这里要消灭的东西）。⇒ 逐条写死，答案与 t 侧**逐字相同**。
     *
     * ★ **`[实测]` 2026-11-09：这两段的第一版仍然不对称**（121 对里 32 对）。
     *
     *   原因是**顺序**：`switch` 的 `CASE/FIX` 分支先跑了，而它对 `nu` 是
     *   LETIN/CASE/FIX/别的都只给同一个答案 ⇒ 那段代码一进来就已经定案，
     *   根本走不到这里。⇒ 现在把整段**提到 `switch` 之前**（见下）。
     *   这一段的注释保留为证据：**"u 侧有分支"不等于"u 侧的分支会被走到"**。 */
    /* （对称分支已上移到 `switch` 之前；此处不留第二份。） */

    /* （R-eta 右已上移到 `switch` 之前 —— 见那里的 F-14 说明；
     *   原位那段是**不可达的死代码**，2026-11 已删。） */

    /* Conv.lean:222-241 -- the remaining 20 combinations all return false.
     *
     * ★ **CIC-B11**：这是**唯一**的"结构不等 ⇒ NO"的出口，因此对称性
     * **只**取决于这一行 —— 而它必须**看两侧**。
     *
     * 修前这里无条件 `return lz2_v_no();`，于是：
     *
     *     conv(Ind, Sort)   ⇒ switch 的 `case IND` 命中 ⇒ INC   （t 侧）
     *     conv(Sort, Ind)   ⇒ switch 无分支 ⇒ 落到这里 ⇒ NO      （u 侧）
     *
     * 而 `lz2_struct_eq(tw, uw)` 已经判过"两者形式相同"（否则早返回 YES）
     * ⇒ 走到这里的两侧**形式不同**。形式不同只有在"两侧都是规范形式"时
     * 才等价于"不相等"。
     *
     * ⇒ `conv_class` 是这一句的唯一判据（见它的注释表）：
     *     gated（LETIN/CASE/FIX/LAM 任一）⇒ **INC**
     *     否则（SORT/VAR/CONST/PI/APP/IND/CONSTRUCT）⇒ **NO**
     *
     * ⚠ 为什么 LAM 也算 gated：`conv(Ind, lam)` 在左 R-eta 里收缩成功 ⇒
     *   `conv_entry(f, uw)` ⇒ 递归比较 ⇒ INC；而 `conv(lam, Ind)` 的右
     *   R-eta 收缩**失败**（`f` 不是 `var 0` 的形状）⇒ 落 NO。
     *   `[实测]` 修前这一对就是 `INC vs NO` 的不对称之一。
     *   ⇒ 修后两侧都在收缩失败时问同一句。 */
    return conv_default(nt->tag, nu->tag, tw);
    /* `CASE`/`FIX` **恰好在一侧**时：这一侧"可能停住"（scrut 不是构造子 /
     * 预算耗尽），所以"归约后形状不同"推不出"不相等" ⇒ INC。
     *
     * `[实测]` 没有这一句时 `conv(Ind, Case)` / `conv(Sort, Case)` 落 NO，
     *   而反方向走 `conv_ctor_mixed` 给 INC ⇒ 对称性仍然破。
     *
     * ## 本轮"同一个事实被说成两种答案"出现了**三处**（必须记下来）
     *   ① `u` 侧根本没有分支（修前）
     *   ② 对称段写在 `switch` **之后**（走不到）
     *   ③ `CASE/FIX` 的混合分支（`conv_ctor_mixed`）与这个兜底出口
     *      **对同一对项给不同答案**（这里是 NO，那里是 INC）
     * ⇒ 判据：**`NO` 只允许有一个出口**，而它必须先问完
     *   `conv_class` 与 `CASE/FIX` 两件事。这条纪律写在这里，因为
     *   前两处都是"加了一条正确的规则"却因为**位置/覆盖面**而无效。 */
    if (nt->tag == (uint8_t)LZ2_T_CASE || nt->tag == (uint8_t)LZ2_T_FIX ||
        nu->tag == (uint8_t)LZ2_T_CASE || nu->tag == (uint8_t)LZ2_T_FIX) {
        return lz2_v_inc(LZ2_CUT_UNKNOWN, tw);
    }
    return lz2_v_no();
}

lz2_verdict lz2_conv_core(lz2_arena     *a,
                          const lz2_env *env,
                          lz2_delta     *delta,
                          const lz2_conv_hooks *hooks,
                          uint32_t       depth,
                          lz2_term       t,
                          lz2_term       u) {
    lz2_fuel fuel;
    if (a == NULL || hooks == NULL || hooks->fuel == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    fuel = *hooks->fuel;
    /* 公开入口的语义是「**结构比较**」（Conv.lean 的 convCore）⇒ `rpi_depth`
     * 从这里起步是 0，但**内部**的 Π/λ 分支会 +1（K-4.9）。 */
    return conv_core_fuel(a, env, delta, hooks, depth, 0u, fuel, t, u, 0, 1);
}

/* ------------------------------------------------------------------ */
/* Conv.lean section 1.6 -- convRPI: the four K-4.8 premises           */
/* ------------------------------------------------------------------ */

lz2_verdict lz2_conv_rpi(lz2_arena     *a,
                         const lz2_env *env,
                         lz2_delta     *delta,
                         const lz2_conv_hooks *hooks,
                         uint32_t       rpi_depth,
                         lz2_term       t,
                         lz2_term       u) {
    lz2_term tp = LZ2_TERM_NONE;
    lz2_term tq = LZ2_TERM_NONE;
    lz2_verdict r;

    if (a == NULL || hooks == NULL || hooks->fuel == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }
    /* ★ R396（D-3）：这里**不能**放 `t == u ⇒ YES`。`test_kernel_flow` 实测：
     * **缺 hook** 时本函数的契约是 **NO**（"规则不适用"，不是"不等"），
     * 而自反射会在那个情形下抢先给 YES。⇒ 它只能在 `conv_entry`（已加）那一层。
     * 堆栈安全的剩下一半（`rpi_depth` 累加）在下一轮。 */

    /* Lock (2): rpi_depth is a hard gate, independent of fuel.
     *
     * ★ **R397（审核 #391 的 D-3，裁定）**：本闸只管**一次比较内部**的 Π-链深度。
     * 它**不**约束“`infer` 的 `type_of` hook 再从顶层调 `lz2_conv`”那种**互调用**：
     * 每次那样的调用都是一次**新的**顶层比较，`rpi_depth` 从 0 重新开始。
     *
     * 审核实测：在一类**不合式**的 indexed `Case` 上，这条互递归可以耗尽 C 栈
     * （**0xC00000FD**，而不是一个可诊断的错误码）。要真正绑定它，需要一个**跨调用**的链计数器
     * （比如穿过 `lz2_conv_hooks`）—— 那是**设计改动**，而审核也说那个输入本身不合式。
     * ⇒ **裁定：保留此闸，并在这里写明它的边界**。若将来出现合式输入能触发的证据，
     * 再做那个设计改动。 */
    if (rpi_depth >= LZ2_MAX_RPI_DEPTH) {
        return lz2_v_err(LZ_E_DEPTH_EXCEEDED, t);
    }

    /* ★ **CV-RPI-SEM-01**：hook 缺失 ⇒ **NO = "这条析取项不适用"**，不是"不等"。
     *
     *   `conv = rpi || core` ⇒ 调用方（`lz2_conv`）会回退到结构比较。
     *   `[实测]` 一次对抗性审核把这里判成"公开 API 撒谎"（因为 `conv_rpi(Sort0,Sort0)`
     *   返 NO 而 `conv_rpi` 在完整 hooks 下返 YES）—— 那是把**规则**当成了**判定过程**。
     *   语义与判据见 `conv.h` 里本函数的注释块（`[CV-RPI-SEM]`）。
     *
     *   ⚠ 若将来有人把这里改成 `INC`，**必须同时**改 `lz2_conv` 的回退条件，
     *     否则 R-PI 规则在缺 hook 时会从"跳过"变成"把 INC 传给调用者"。 */
    if (hooks->type_of == NULL || hooks->is_prop == NULL) return lz2_v_no();

    /* ★★ **R573（审核 #572 的 D1）**：**先固定扣 2，再探两侧** —— 扣费必须**与方向无关**。
     *
     * 旧写是"探一个扣一个"：第一个 `type_of` 失败就 `return NO`，于是**哪一侧先被探
     * 取决于比较方向** ⇒ 两个方向扣的单位数不同（1 vs 2）⇒ 后续 `conv_core` 拿到
     * **差一个单位的预算** ⇒ 在燃料边界上一个方向 YES、另一个 INC。
     * 审核实测：54 项 × 2916 对 × fuel 1..40 ⇒ **766 个有序 (pair,fuel) 命中**；本修法的镜子实验
     * ⇒ **0 命中**（代价：red=2 那一格多一个 INC，方向保守）。
     *
     * `conv.h` 就是明文承诺"不让两个方向在燃料边界分道扬镳"的；旧写违反了它。 */
    if (hooks->fuel->red < 2u) return lz2_v_inc(LZ2_CUT_FUEL, t);
    hooks->fuel->red -= 2u;

    /* (b) typeOf t = some Tp */
    if (!hooks->type_of(hooks->ctx, t, &tp)) return lz2_v_no();

    /* (c) typeOf u = some Tq */
    if (!hooks->type_of(hooks->ctx, u, &tq)) return lz2_v_no();

    /* (d) Tp == Tq, decided by conv_core (not conv: no R-PI self-recursion). */
    /* ★ **R317（审核 #28 的 D3）**：这里也是**嵌套**上下文（`lz2_conv_rpi` 被每一层调），
     * 所以不能走 `lz2_conv_core`（它写死 `top = 1`）。审核实测：不改时，结构相同的
     * 100 层类型对在 red = 3 就 YES（只可能来自捷径）；改后需 red = 640。 */
    r = conv_core_fuel(a, env, delta, hooks, 0u, 0u, *hooks->fuel, tp, tq, 0, 0);
    if (lz2_v_is_inc(r)) return r;          /* Inconclusive is not No (K-4.2). */
    if (!lz2_v_is_yes(r)) return lz2_v_no();

    /* (a) isProp Tp -- costs one unit of budget. */
    if (hooks->fuel->red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, t);
    hooks->fuel->red -= 1u;
    /* ★ **RPIA-01（2026-11）**：(a) 失败**不**是"确定不等"。
     *
     * ## 缺陷（实测，200 项随机语料）
     *
     *   修前这里 `return ... ? lz2_v_yes() : lz2_v_no();` —— (a) 判"不是命题"
     *   ⇒ **直接 NO**（"确定不等"）。
     *   `[实测]` 全语料 `lz2_v_no()` 共 1487 次，**8 个站点全在 conv.c**，
     *   而 `infer.c` 的 `inf_case_matches`（D5）**一次都没执行过**
     *   ⇒ 上一轮把 `infer` 的 NO 归因给 D5 是**错的**。
     *   真实栈：`conv.c:1047` → `conv.c:1067` → `infer.c:1578 (inf_ty_eq)`
     *   → `infer.c:1638 (inf_ind_step)` → `inf_ind` → `lz2_infer`。
     *
     * ## 为什么错（三条，逐条实测）
     *
     *   ① **与 Lean 不一致**：`Conv.lean:1130-1145` 的 `convEntryH`
     *      ```lean
     *      if convCoreH ... Tp Tq then
     *        match hooks.whnfOf k Tp with
     *        | some (.sort .zero) => true
     *        | _ => convCoreH hooks env isProp rpiDepth k t u   -- 回退
     *      ```
     *      ⇒ Lean 在 (a) 失败时**退回结构比较**，不返回 false。
     *      `#eval` 实测：`convEntryH (a失败) t t = true`，而 C 同输入给 **NO**。
     *
     *   ② **C 内部已有正解**：`lz2_conv`（本文件 `lz2_conv` 的
     *      `if (lz2_v_is_no(r))` 之后那一步）对 R-PI 的 NO 就是
     *      "回退 `lz2_conv_core`" ⇒ `lz2_conv_rpi` 是**唯一没对齐的层**。
     *      `[实测]` `lz2_conv_rpi(Sort2,Sort2)` = NO，而 `lz2_conv(Sort2,Sort2)` = YES。
     *
     *   ③ **NO 的语义是"确定不等"**，调用方据此**跳过检查**
     *      （`inf_case_branch` 对 NO 豁免分支体检查）。而这里有可能是
     *      "判不了"（`inf_conv_is_prop` 在 `LZ_E_*` 时也 `return 0`）。
     *
     * ## 修法
     *
     *   (a) 成功 ⇒ YES；失败 ⇒ **回退结构比较**（与 `lz2_conv` 同一判据）。
     *   `[实测]` 200 项语料上该改动 **snapshot_c.tsv 零行变化**。
     *
     * ⚠ **诚实边界**：本修法**不足以**消掉 rt-42-0062 / rt-42-0173 的
     *   `infer` NO（它们在该站点之外还叠了结构性不等）。根因是
     *   `hooks->is_prop` 用 `int` 表达，把"判不了"与"确定不是命题"
     *   压成同一个 `0` ⇒ 见 RPIA-02（三态化）。 */
    return hooks->is_prop(hooks->ctx, tp) ? lz2_v_yes()
               /* ★ **R316（审核 #27 的 D2）**：这是 R-PI 失败后的**回退比较**，它可能发生在
                * **任何层**（`conv_entry` 在每一层都会调 `lz2_conv_rpi`）。旧版走 `lz2_conv_core`
                * 会拿到 `top = 1` ⇒ "捷径只在顶层"的声明在安装了 R-PI hooks 时**不成立**
                * （审核实测：嵌套的 100 层相等子对在无 hooks 时需 fuel 102，装 hooks 后只需 10）。
                * ⇒ 直接调 `conv_core_fuel` 并传 `top = 0`。 */
                : conv_core_fuel(a, env, delta, hooks, 0u, 0u, *hooks->fuel, t, u, 0, 0);
}

/* ------------------------------------------------------------------ */
/* Conv.lean -- conv = RPI || core                                     */
/* ------------------------------------------------------------------ */

lz2_verdict lz2_conv(lz2_arena     *a,
                     const lz2_env *env,
                     lz2_delta     *delta,
                     const lz2_conv_hooks *hooks,
                     lz2_term       t,
                     lz2_term       u) {
    lz2_verdict r;

    if (a == NULL || hooks == NULL || hooks->fuel == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, t);
    }

    /* ★★ **CONV-REFL（2026-11, Round 108）**：**同一句柄且**预算非空 ⇒ YES。
     *
     * ## 为什么**必须**带预算闸门（这是我 R107 的错误）
     *
     *   R107 我写的是 `if (t == u) return lz2_v_yes();` —— 论证"自反性恒真"。
     *   而 `[实测]` **14 条既有断言当场变红**，失败文案是：
     *
     *       FAIL B-2 Sort  fuel=0 同一句柄 ⇒ INC（修前是 NO）
     *       FAIL B-1      fuel=0 且 t==u ⇒ INC（不是 NO：连自反性都不能给 NO）
     *
     *   ⇒ 它们测的是**预算耗尽**：`fuel->red == 0` 时 `conv` 必须报"判不了"。
     *     而我那条短路**在 `fuel == 0` 时也返回 YES** ⇒ **报了一个从未尝试过的成功**。
     *
     *   ⇒ "自反性恒真"是**数学真**，但 `lz2_conv` 是**有预算的规则**：
     *     没预算 ⇒ 不许说 YES。这是我 108 轮里第 5 次「看起来显然安全」被推翻。
     *
     * ## 这一条修的是什么
     *
     *   `[实测]` `work/probe_forward.c`：一个 `ctors` 指向**后分配** `Pi` 的 `Ind`
     *   （递归归纳的形态）让 `conv(nat, nat)` **25 秒不返回**。
     *   两侧**是同一个句柄** ⇒ 本该瞬间 YES。
     *
     *   \u26a0 \u4f46 `conv(natA, natB)`\uff08**\u4e0d\u540c**\u7684\u9012\u5f52 `Ind`\uff09**\u4ecd\u7136\u4f1a\u6302** \u2014\u2014
     *     \u90a3\u9700\u8981\u771f\u6b63\u7684\u73af\u9632\u62a4\uff08`KERNEL.md` \u56db\u6b65\u5de5\u5355\u7b2c (1) \u6b65\uff09\u3002
     *     \u672c\u6761**\u4e0d\u66ff\u4ee3**\u5b83\u3002 */
    if (t == u && hooks->fuel->red > 0u && lz2_get(a, t) != NULL) return lz2_v_yes();   /* R590: a handle must be readable to be reflexive */
    r = lz2_conv_rpi(a, env, delta, hooks, 0u, t, u);
    if (lz2_v_is_yes(r)) return r;
    /* ★ **RPIA-02（2026-11）**：R-PI 的 `INC` **也**要退回结构比较。
     *
     * ## 缺陷（实测，改 RPIA-02 时抓到的自反性回归）
     *
     *   修前这里 `if (lz2_v_is_inc(r)) return r;` —— R-PI 说"判不了"
     *   ⇒ **整个 conv 直接 INC**，**不试结构比较**。
     *
     *   这在修前"看起来对"，是因为 `lz2_conv_rpi` 的 `INC` **只**可能来自
     *   预算耗尽（那时"别试了"是对的）。而 RPIA-02 之后 `INC` 多了两个
     *   来源：`is_prop` 报"不知道"、钩子缺失。
     *   ⇒ 那两种情形下**结构比较仍然可以判定**。
     *
     *   `[实测]` 只改 `lz2_conv_rpi`、不改这里 ⇒ 语料里 **24 条自反配对
     *   `conv(t,t)` 从 YES 掉成 INC**（`#check reflex 200_tested 24_bad`）。
     *   那不是"更保守"，那是**把本来能定的判成判不了**（回退性丢失）。
     *
     * ## 修法：与 Lean 的 `||` 结构逐字对齐
     *
     *   `Conv.lean` 的 `conv` 是
     *       `convCoreBudgetDrain … || convCore …`
     *   ⇒ **两侧都试**，任一侧 YES 即 YES。R-PI 的结论只有两种用法：
     *       YES ⇒ 直接 YES
     *       NO / INC ⇒ **都**继续试结构比较
     *
     * ## 为什么这不引入假 YES
     *
     *   `lz2_conv_core` 是**纯结构**判定（无反 R-PI），它说 YES 就真的是
     *   结构相等 ⇒ 无论 R-PI 怎么答，YES 都成立。
     *   ⇒ 方向永远是**变窄**（更多 YES 只来自结构相等这个**可证**的理由）。 */
    return lz2_conv_core(a, env, delta, hooks, 0u, t, u);

    /* Branch B: structural comparison. */
    return lz2_conv_core(a, env, delta, hooks, 0u, t, u);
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
