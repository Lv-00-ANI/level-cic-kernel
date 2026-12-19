/* whnf.c -- weak head normal form.
 *
 * WHAT THIS MODULE DOES
 *
 *   Reduces a term until its head is in normal form, and stops there. Arguments and
 *   abstraction bodies are left untouched, because that is exactly as much reduction as
 *   the conversion checker needs.
 *
 *   Five rules can fire on a head: beta, delta, zeta, iota, and the guarded unfolding of
 *   a fixed point whose argument has reduced to a constructor. Everything else is already
 *   a head normal form: `Ind`, `Construct` and `Var` heads have no rule at all.
 *
 *   The fixed-point rule carries a guard rather than a side condition on types: it fires
 *   only on a constructor-headed argument, so unfolding descends on a subterm and cannot
 *   loop. Whether the guard is well formed is `infer`'s question, not this module's.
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
/* 两个表操作件（ι 与 ζ 共用）                                        */
/* ------------------------------------------------------------------ */
/* ## 为什么它们在本文件，而不在 `subst.c` 或 `term.c`
 *
 * `subst.c` 不是"表操作"模块：它只做"越过 binder 之后"的项改写
 * （`lz2_subst_var` / `lz2_lift` / `lz2_lower`），语义完全由 de Bruijn 位移定义。
 * `term.c` 也不是：它是表示层（存取一个节点、一张表），而这里执行的是归约策略
 * ——"把实参贴上去"是 β/δ/ι 共有的组合动作，表示层不知道"一次归约是一步"。
 *
 *     `arg_at`     在一张 arena 表里取第 i 个元素并校验它是有效项（纯读）
 *     `apply_args` 把 n 个项依次 `lz2_app` 贴到一个头项上（纯写、分配）
 *
 * 放在本文件是因为 ι 与 ζ 贴的是同一批实参：前者贴 `branches[idx]` × 构造子实参，
 * 后者贴代入体 × 应用串剩余实参。两者不是第二份代入实现；代入仍只有
 * `lz2_subst_var` 一处。β 与 δ 的重贴各自就地完成（β 需逆序还原，δ 只需正序），
 * 不经由 `apply_args`：它存在的理由是 ι 与 ζ 能共用同一段，而不是统一所有重贴。
 *
 * 表视图（"把一个表头当作 `lz2_table` 读"）不在本文件：那是表示层的契约，
 * 已收敛到 `term.h` 的 `lz2_table_view`。`arg_at` 收到的已经是 `lz2_table`，
 * 它不造视图。 */

/* 取 `t` 中第 `i` 个元素（0 表示最先 `lz2_fill` 的那一个，正序），并校验它是有效项句柄。
 *
 * 不直接调 `lz2_table_get`：后者的契约只保证"表元的值是 32 位"，不保证它是有效句柄
 * （表可以由外部构造）。多问一句"它是不是本 arena 的项"之后，坏节点在本处被拒，
 * 而不会在下一个读者手里变成一个看起来合法的句柄。
 *
 * `i` 越界、表元为 0、或表元超出 arena 的项数 ⇒ `LZ_E_BAD_REF`，不崩溃。
 * `branches` 的长度是 arena 里唯一的真相，本文件不另存一份。 */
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

/* `head a[0] … a[n-1]`（正序：`args[0]` 是最外层的第一个实参）。
 *
 * 每一次 `lz2_app` 都可能失败（arena 满、深度超限），错误必须传出去：
 * 返回一条"贴了一半"的项会让调用者把半成品当作归约结果，而那个错误
 * 从此无法从项本身看出来，后续判断会把半成品当成完整的归约结果。 */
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

/*  四个原语对 NULL 都做了守卫，且 `ids == NULL` 一律按空 Δ 处理。
 *
 * 这不是防御性冗余：公开入口 `lz2_conv` 接受 `delta == NULL`，其语义就是空 Δ
 * （`conv.c` 明写 `delta != NULL` 的分支）。若原语不守 NULL，
 * `conv(Const c, Sort 0, delta = NULL)` 会在解引用空指针处崩溃，
 * 而它是一条受支持的调用路径：崩溃不在 conv 的契约里。
 *
 * 容量与缓冲区是两个独立入参：只把 `cap` 置 0 不足以表达"没有 Δ"，
 * `init(&d, NULL, 4)` 之后 `add` 仍须安全。 */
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

int lz2_delta_has_sig(const lz2_delta *d, uint32_t obj, uint32_t sig) {
    uint32_t i;
    if (d == NULL || d->ids == NULL) return 0;
    for (i = 0u; i < d->n; i += 1u) {
        if (i >= (uint32_t)LZ2_DELTA_SIG_CAP) return 0;
        if (d->ids[i] == obj && d->sigs[i] == sig) return 1;
    }
    return 0;
}

lz2_err lz2_delta_add_sig(lz2_delta *d, uint32_t obj, uint32_t sig) {
    if (d == NULL || d->ids == NULL) return LZ_E_INTERNAL;
    if (d->n >= d->cap) return LZ_E_ARENA_FULL;
    if (d->n >= (uint32_t)LZ2_DELTA_SIG_CAP) return LZ_E_ARENA_FULL;
    d->ids[d->n] = obj;
    d->sigs[d->n] = sig;
    d->n += 1u;
    return LZ_OK;
}

lz2_err lz2_delta_add(lz2_delta *d, uint32_t obj) {
    return lz2_delta_add_sig(d, obj, 0u);
}

lz2_fuel lz2_fuel_default(void) {
    lz2_fuel f;
    f.red = 100000u;
    f.depth = LZ2_MAX_STRUCT_DEPTH;       /* 递减预算：whnf 消耗 */
    f.depth_cap = LZ2_MAX_STRUCT_DEPTH;   /* 绝对上界：infer/conv 读 */
    return f;
}

/* ------------------------------------------------------------------ */
/* 代入：把 body 里索引为 [0, k) 的 Var 依次换成 args[0..k-1]           */
/* ------------------------------------------------------------------ */

/* 代入走 `subst.c` 的公开实现：全内核只有这一处。
 *
 * 若在此处就地实现替换，`infer` 需要时只能再写一遍，同一语义于是有两处实现，
 * 而两份替换的分歧恰好出现在遮蔽、提升、捕获这些最难测的角上。 */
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
/* 可见面：本文件中不存在这个概念                                     */
/* ------------------------------------------------------------------ */
/* 本文件不构造"面"或位集。把多个面拼成一个位集只对"有多个面"这件事有意义，
 * 而逐项比较三个面在所有取值组合下的结果，面间差异为零 —— 三个位在语义上
 * 就是一个布尔量。拼接因此只是对一个布尔量的装饰，而恒真的闸门不控制任何东西。
 *
 * 归约的可观察差异只有一条：`allow_delta`（常量能否展开），由签名直接表达。
 * 因此 `whnf.h` 内不应出现位集符号，入口也不应再收面参数。 */

/* ------------------------------------------------------------------ */
/* whnf 主循环                                                         */
/* ------------------------------------------------------------------ */

typedef struct {
    lz2_lookup (*get_type)(void *ctx, uint32_t obj, lz2_term *out);
    lz2_lookup (*get_body)(void *ctx, uint32_t obj, lz2_term *out);
    int        (*is_transparent)(void *ctx, uint32_t obj);
    lz2_lookup (*get_level_arity)(void *ctx, uint32_t obj, uint32_t *out);
    lz2_lookup (*get_recursor)(void *ctx, uint32_t obj,
                               lz2_recursor_shape *out);
    lz2_lookup (*get_recursor_rule)(void *ctx, uint32_t obj, uint32_t ctor_index,
                                    uint32_t *nfields_out, lz2_term *rhs_out);
} whnf_ops;

/*  引用完整性的唯一实现。
 *
 * 若分成两份，一份查循环当前的整个项（裸 `Const` 走它），另一份查这一轮真正
 * 要用的头部常量（`App(Const c, …)` 走它）。两份都声称"引用不存在的常量必须报错"，
 * 却已经漂移：同一个 `App(Const9, junk)` 在 `allow_delta = 0` 的入口下答 YES，
 * 在 `conv` 下报 `LZ_E_BAD_REF`。同一个项在两条路上得到不同的合法性判断，
 * 而两条注释读起来都像规范。
 *
 * ⇒ 现在只有一个实现；两个调用点只差"查哪个节点"。
 * 不能合并的部分是返回的见证（一个报 `cur`，一个报 `head`），那一点留在调用点。 */
static int ref_missing(const whnf_ops *ops, void *env_ctx, const struct lz2_tnode *nd)
{
    lz2_term bod = LZ2_TERM_NONE;

    return ops->get_body(env_ctx, nd->a, &bod) == LZ2_LOOKUP_MISSING;
}

/* P4: the level-argument count of a Const must match the environment's
 * declared arity.  A missing arity callback means arity 0 (compat); a callback
 * failure is an error, never an implicit 0.  Missing/extra arguments are
 * BAD_REF.  `arity` receives the declared arity on success. */
static lz2_err const_arity_match(const lz2_arena *a, const whnf_ops *ops,
                                 void *env_ctx, lz2_term term,
                                 const struct lz2_tnode *nd, uint32_t *arity)
{
    uint32_t ar = 0u, cnt;
    if (arity != NULL) *arity = 0u;
    if (ops->get_level_arity != NULL) {
        lz2_lookup lk = ops->get_level_arity(env_ctx, nd->a, &ar);
        if (lk == LZ2_LOOKUP_MISSING) return LZ_E_BAD_REF;
        if (lk != LZ2_LOOKUP_OK) return LZ_E_STUCK;
    }
    cnt = lz2_const_level_count(a, term);
    if (cnt != ar) return LZ_E_BAD_REF;
    if (arity != NULL) *arity = ar;
    return LZ_OK;
}

/* 前置声明：ι 要递归归约 `scrut`，而递归的入口就是这个函数本身
 * （同一个 `ops`、同一个 `allow_delta`、同一份 Δ）。
 *
 * 另写一个"只归约 scrut"的函数会形成第二套归约语义，两者之间的任何一处差异
 * 都会变成"Case 里的子项和外面归约得不一样"。 */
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

/* ------------------------------------------------------------------ */
/* Recursor iota                                                       */
/* ------------------------------------------------------------------ */

typedef enum {
    REC_ACTION_NOT       = 0,  /* not a recursor: the caller may try delta */
    REC_ACTION_STUCK     = 1,  /* a recursor, but iota cannot fire here    */
    REC_ACTION_FIRED     = 2,  /* out_red is the one-step reduct           */
    REC_ACTION_INC       = 3,  /* inconclusive, out_cut is valid           */
    REC_ACTION_ERR       = 4   /* named error, out_err is valid            */
} rec_action;

/* Try the single iota step for App(Const(obj), args[0..nargs)).
 *
 * The argument layout is fixed by lz2_recursor_shape:
 *
 *   params  motives  minors  indices  major  extras
 *
 * The rule RHS is a lambda telescope over params, motives, minors and the
 * constructor fields.  Indices and the major are not passed to the RHS; the
 * indices were used only to locate the major and the major supplies the
 * constructor fields.  Extra arguments after the major are re-applied to the
 * result, exactly as the existing Case iota re-applies the args it peeled.
 *
 * This helper never touches delta: it does not consult allow_delta, does not
 * read get_body and does not add anything to the delta set.  It may call
 * whnf_impl on the major, which consumes the caller's depth budget (the same
 * guard as the Case scrutinee and the Fix argument). */
static rec_action recursor_iota(lz2_arena *a, const whnf_ops *ops, void *env_ctx,
                                int have_env, int allow_delta, lz2_delta *delta,
                                lz2_fuel *fuel, lz2_whnf_cache *cache,
                                uint32_t obj, lz2_term const_head,
                                const lz2_term *args, uint32_t nargs,
                                lz2_term *out_red, lz2_cut *out_cut,
                                lz2_err *out_err) {
    lz2_recursor_shape sh;
    lz2_term mred = LZ2_TERM_NONE;
    lz2_term ahd = LZ2_TERM_NONE;
    lz2_term abuf[LZ2_MAX_STRUCT_DEPTH];
    lz2_term cargs[LZ2_MAX_STRUCT_DEPTH];
    lz2_term rule_args[LZ2_MAX_STRUCT_DEPTH];
    lz2_term rhs = LZ2_TERM_NONE;
    lz2_term red = LZ2_TERM_NONE;
    lz2_table sargs;
    lz2_verdict v;
    uint64_t prefix64, major64;
    uint32_t prefix, nf = 0u, cidx = 0u, ns = 0u, na = 0u, nc, i;
    int ovf = 0;
    lz2_err e;

    if (ops->get_recursor == NULL || ops->get_recursor_rule == NULL)
        return REC_ACTION_NOT;
    if (ops->get_recursor(env_ctx, obj, &sh) != LZ2_LOOKUP_OK)
        return REC_ACTION_NOT;

    prefix64 = (uint64_t)sh.nparams + (uint64_t)sh.nmotives + (uint64_t)sh.nminors;
    major64  = prefix64 + (uint64_t)sh.nindices;
    if (prefix64 > (uint64_t)UINT32_MAX) return REC_ACTION_STUCK;
    if (major64 >= (uint64_t)nargs) return REC_ACTION_STUCK;
    /* Fewer than one rule, or an empty constructor table, cannot match any
     * major.  This is a legal recursor (e.g. a Prop recursor with no iota
     * rules) and must simply stay in whnf. */
    if (sh.n_rules == 0u || sh.nctors == 0u) return REC_ACTION_STUCK;
    if (major64 > (uint64_t)LZ2_MAX_STRUCT_DEPTH) return REC_ACTION_STUCK;
    prefix = (uint32_t)prefix64;

    /* The major is a subterm whose reduction must be bounded in the same way
     * as the Case scrutinee.  Passing fuel by pointer mirrors the Case call. */
    if (fuel->depth == 0u) {
        *out_cut = LZ2_CUT_DEPTH;
        return REC_ACTION_INC;
    }
    fuel->depth -= 1u;
    v = whnf_impl(a, ops, env_ctx, have_env, allow_delta, delta, *fuel,
                  args[(uint32_t)major64], &mred, fuel, cache);
    if (lz2_v_has_err(v)) {
        *out_err = v.err;
        return REC_ACTION_ERR;
    }
    if (!lz2_v_is_yes(v)) {
        *out_cut = lz2_v_is_inc(v) ? v.cut : LZ2_CUT_UNKNOWN;
        return REC_ACTION_INC;
    }

    /* The major whnf must be constructor-headed.  An applied constructor is
     * an App whose head is Construct; peel the application spine once, with
     * the same helper the Case iota uses. */
    na = lz2_get_app_args(a, mred, &ahd, abuf,
                          (uint32_t)LZ2_MAX_STRUCT_DEPTH, &ovf);
    if (ovf || na == LZ2_APP_ARGS_OVERFLOW) {
        *out_cut = LZ2_CUT_DEPTH;
        return REC_ACTION_INC;
    }
    {
        const struct lz2_tnode *ahn = lz2_get(a, ahd);
        if (ahn == NULL) {
            *out_err = LZ_E_BAD_REF;
            return REC_ACTION_ERR;
        }
        if (ahn->tag != (uint8_t)LZ2_T_CONSTRUCT)
            return REC_ACTION_STUCK;
    }

    e = lz2_try_construct_idx(a, ahd, &cidx);
    if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }
    if (cidx >= sh.nctors) return REC_ACTION_STUCK;
    if (ops->get_recursor_rule(env_ctx, obj, cidx, &nf, &rhs) != LZ2_LOOKUP_OK)
        return REC_ACTION_STUCK;
    if (rhs == LZ2_TERM_NONE) return REC_ACTION_STUCK;
    {
        uint32_t nlv = lz2_const_level_count(a, const_head);
        if (nlv != 0u) {
            lz2_lvl lvargs[LZ2_MAX_STRUCT_DEPTH];
            lz2_lvl_ws ws;
            unsigned char ws_buf[LZ2_LEVEL_WS_BYTES];
            lz2_lscope sc;
            lz2_term rhs_inst = LZ2_TERM_NONE;

            if (nlv > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
                *out_cut = LZ2_CUT_DEPTH;
                return REC_ACTION_INC;
            }
            for (i = 0u; i < nlv; i += 1u) {
                e = lz2_const_level_get(a, const_head, i, &lvargs[i]);
                if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }
            }
            e = lz2_lvl_ws_init(&ws, ws_buf, sizeof ws_buf);
            if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }
            sc.n_params = nlv;
            e = lz2_term_instantiate_levels(a, &ws, rhs, lvargs, nlv, sc,
                                            &rhs_inst);
            if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }
            rhs = rhs_inst;
        }
    }

    e = lz2_try_construct_args(a, ahd, &sargs);
    if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }
    e = lz2_table_len_ex(a, sargs, &ns);
    if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }
    if ((uint64_t)ns + (uint64_t)na > (uint64_t)LZ2_MAX_STRUCT_DEPTH) {
        *out_cut = LZ2_CUT_DEPTH;
        return REC_ACTION_INC;
    }
    nc = ns + na;
    if ((uint64_t)nc != (uint64_t)sh.nparams + (uint64_t)nf)
        return REC_ACTION_STUCK;
    if ((uint64_t)prefix + (uint64_t)nf > (uint64_t)LZ2_MAX_STRUCT_DEPTH) {
        *out_cut = LZ2_CUT_DEPTH;
        return REC_ACTION_INC;
    }

    /* Constructor arguments: its own table arguments first (params), then
     * the application arguments (fields for the normal applied form). */
    for (i = 0u; i < ns; i += 1u) {
        e = arg_at(a, sargs, i, &cargs[i]);
        if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }
    }
    for (i = 0u; i < na; i += 1u) cargs[ns + i] = abuf[i];

    /* Rule RHS arguments: all params, motives and minors in the outer
     * application, followed by the fields.  Indices are deliberately omitted. */
    for (i = 0u; i < prefix; i += 1u) rule_args[i] = args[i];
    for (i = 0u; i < nf; i += 1u)
        rule_args[prefix + i] = cargs[sh.nparams + i];

    e = apply_args(a, rhs, rule_args, prefix + nf, &red);
    if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }

    /* Re-apply arguments that came after the major. */
    for (i = (uint32_t)major64 + 1u; i < nargs; i += 1u) {
        lz2_term nxt = LZ2_TERM_NONE;
        e = lz2_app(a, red, args[i], &nxt);
        if (e != LZ_OK) { *out_err = e; return REC_ACTION_ERR; }
        red = nxt;
    }

    *out_red = red;
    return REC_ACTION_FIRED;
}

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
    /*  Δ 的**入口**长度。它既是查表的键，也是插入条目的键。本函数内唯一会改它
     *  的是 δ 展开；"入口长度 ≠ 出口长度"意味着这次结果只对另一套 Δ 有效
     *  ⇒ 那时不插入（见 `lz2_whnf_cache_should_insert`）。 */
    uint32_t dn_before = (delta != NULL) ? delta->n : 0u;

    if (a == NULL || out == NULL) return lz2_v_err(LZ_E_INTERNAL, t);

    /* ====================================================================
     * 记忆化：**查表**。`cache == NULL` 时整段跳过，行为与无缓存逐字相同。
     * ====================================================================
     *  键 = (输入句柄, allow_delta, Δ 长度)，三者都承重，理由见 `whnf_cache.h`。
     *
     *  命中 ⇒ 返回此前**插入过**的 whnf，绝无"猜"。`*fuel_out` 取入口预算：
     *  本次一次归约都没做，`steps` 仍为 0，而 `red` 在本模块里只被读、不被减
     *  （见下面 `steps >= fuel.red` 那句），所以"没花预算"与入口预算等价。
     *
     *  为什么查表放在**函数入口**而不是"快路径之后"：whnf_impl 会被自己递归
     *  调用（Case 的 scrut、Fix 的实参），每个这样的子调用都带同一个 `cache`；
     *  放在入口才能覆盖整棵调用树。 */
    if (cache != NULL) {
        lz2_term memo = LZ2_TERM_NONE;

        if (lz2_whnf_cache_get(cache, t, allow_delta, dn_before, &memo)) {
            *out = memo;
            if (fuel_out) *fuel_out = fuel;
            return lz2_v_yes();
        }
    }

    for (;;) {
        const struct lz2_tnode *n = lz2_get(a, cur);

        if (n == NULL) return lz2_v_err(LZ_E_BAD_REF, cur);

        /* ====================================================================
         * ① 引用完整性：无条件，且必须先于快路径
         * ====================================================================
         * 看到一个 `Const`，它必须存在。这与"这一次要不要展开它"是两件事：
         *
         *     ① 引用完整性   无条件：c 存在吗？
         *     ② 是否需要 δ   有条件：这一次允许展开吗？
         *
         * 两者混在一条闸门里会产生可观测的分歧。若把 ① 放进应用串循环内部，
         * 它只覆盖 `App(Const c, …)`，裸 `Const c` 在下面的快路径上直接跳出，
         * 永远走不到那个检查：同一棵树，`conv` 报 `LZ_E_BAD_REF`，而
         * `lz2_whnf_nodelta` 答 YES，且 `get_body` 一次都没有被调用。
         * ⇒ ① 的唯一正确位置是快路径之前：此时 `allow_delta` 尚未参与判断，
         *   而 `cur` 正是本轮的头部项。
         *
         * 只有 `MISSING` 才是"引用不存在"（`whnf.h` 的三态）：
         *     LZ2_LOOKUP_OK       有体           ⇒ 合法
         *     LZ2_LOOKUP_NO_BODY  有常量但无体   ⇒ 合法（opaque / assume / 只有签名），
         *                                         只是不可展开
         *     LZ2_LOOKUP_MISSING  无此常量       ⇒ 必须报 `LZ_E_BAD_REF`
         * 把 NO_BODY 也当错误会让 opaque 常量无法通过 whnf。
         *
         * "没有对象层"的唯一判据是 `have_env == 0`，即 `env == NULL`。
         * `env != NULL` 但 `env->get_body == NULL` 不算"没有对象层"：入口把
         * 缺少的回调兜底成 `no_body`，而 `no_body` 恒回 `MISSING`。于是那种
         * env 回答不了"这个常量存在吗"，而它正是被要求回答的一方（它是一份
         * 具体的对象层 ctx，只是没装查体通道）⇒ 报 `LZ_E_BAD_REF` 是对的。
         * 若把"缺回调"当作"不查"，一个漏装回调的 env 会把所有常量静默当作
         * 合法 —— 坏环境看起来像好环境，那正是本模块最需要避免的失败形态。
         *
         * 开销：`get_body` 在本仓实现中均为 O(1) 下标访问。每个被访问到的
         * Const 至多 1 次；`App(Const c, …)` 的头部由 ① 与 ①' 各查一次，
         * ② 再查一次取体，即每个 redex 至多 3 次 O(1)，与 δ 展开本身相比可忽略。
         * ⇒ 关 δ 时新增的是 O(1) × 每个被访问的 Const，不是 O(n) 全项遍历。 */
        if (have_env && n->tag == (uint8_t)LZ2_T_CONST) {
            lz2_err ea = const_arity_match(a, ops, env_ctx, cur, n, NULL);
            if (ea != LZ_OK) {
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_err(ea, cur);
            }
            if (ref_missing(ops, env_ctx, n)) {
                /* 引用不存在的常量必须报错，不能安静成功；这与 `allow_delta` 无关。 */
                if (fuel_out) *fuel_out = fuel;
                return lz2_v_err(LZ_E_BAD_REF, cur);
            }
        }

        /* 快路径：非 App 且不满足 δ 前提的裸项已是 whnf。
         *
         * ====================================================================
         *  裸 Const 必须走到下面的 δ 闸门
         * ====================================================================
         *
         * 快路径不能写成 `if (n->tag != LZ2_T_APP) break;`。那句话在"裸常量
         * 已是弱头范式"的意义上成立，但它推不出"本仓的 whnf 也不该展开裸常量"：
         *
         *   ① 当 `allow_delta` 为真时，一个可展开的常量仍需归约，无论它是否带参数；
         *      没有规则把"仅当带参数"作为限定。
         *   ② `conv` 依赖这一点：缺了 δ，`infer(id) = Pi(x:Prop).Prop` 与
         *      `whnf(c) = c` 永远不相等 ⇒ 假 NO，类型检查因此系统性假否定。
         *   ③ 当 `allow_delta` 为假时，裸常量确实已是弱头范式，走下面的 `break`。
         *      `lz2_whnf_nodelta` / `lz2_whnf_no_delta` 与 `env == NULL` 三条入口都属此类。
         *
         * ⇒ 快路径的判据是"是不是 App，或是不是一个可展开的常量"。
         *
         * 不允许把它改成"裸 Const 一律展开"：那会把负向用例与 opaque 的语义
         * 一起丢掉 —— opaque 常量的 whnf 必须停在常量上。
         *
         * ====================================================================
         *  快路径上另有两个"有归约规则"的形状：LetIn 与 Case
         * ====================================================================
         *
         * 只放行 `App` 与"可展开的裸 Const"时，`LetIn` 与 `Case` 会和
         * `Ind` / `Construct` / `Fix` 一起一律 `break`：安全，但没有计算。
         *
         *     ζ   `LetIn(ty, val, bod)`  →  `bod[0 := val]`   有 val/bod 就能走
         *     ι   `Case(_, scrut, br)`   →  `br[idx] args…`    要先看 scrut 归约成什么
         *
         * ⇒ 它们必须进循环，否则下面两个 `case` 永远不可达。
         * `Ind` / `Construct` / `Fix` 不进：它们没有归约规则（在 whnf 上就是停在原处），
         * 进循环只会白白消耗 `steps`。
         *
         * 它们不受 `allow_delta` 约束（后者只管"常量能否展开"）：
         * `lz2_whnf_nodelta` 也必须做 ι/ζ，否则"关 δ"会顺手关掉归纳计算，
         * 而那是两件不同的事。 */
        if (n->tag != (uint8_t)LZ2_T_APP &&
            n->tag != (uint8_t)LZ2_T_LETIN &&
            n->tag != (uint8_t)LZ2_T_CASE &&
            !(n->tag == (uint8_t)LZ2_T_CONST && allow_delta)) {
            /* 
             *  这里没有 ε 例外：`LetIn` 与 `Case` 一律进循环，由下面的分支自己
             *  决定能不能归约。
             *
             *  曾经在这里加过一条"scrut 已经不会变 ⇒ `break`"的快路径
             *  （`case_is_stuck`）。它把伪判据当成了判据：需要回答的是"这一轮会
             *  不会真的少做事"，而 `Case(_, Var 0, _)` 进循环之后的行为是
             *  "递归归约 scrut（返回自己）+ 发现不是构造子 + 停在 `cur`"，
             *  结果与 `break` 逐位相同，路径不同。
             *
             *  代价是可测的：`case_is_stuck` 返回 1 时 `Case(_, Var 0, _)` 走
             *  `break`，`*out = cur`，看起来没错；但在
             *  `let d := C0 in Case(_, d, _)` 这条链上，ζ 把 `Var 0` 换成 `C0`
             *  之后本应继续做 ι，快路径把它判成"stuck" ⇒ 停住 ⇒ 静默少归约一步。
             *  ⇒ 判据越接近实现，越容易只对一半输入正确。
             *
             *  现在删掉它：唯一来源是 `break`（真·不可归约的写法）与下面两条分支
             *  （ι / ζ）。少了"分类"这层，就没有"分类错"这回事。 */
            break;
        }

        if (steps >= fuel.red) {
            /* 超预算是 Inconclusive，不是 Yes：耗尽预算不能当作成功。 */
            if (fuel_out) *fuel_out = fuel;
            return lz2_v_inc(LZ2_CUT_FUEL, cur);
        }

        /* ------------------------------------------------------------------
         * ζ：`LetIn(ty, val, bod)` → `bod[0 := val]`
         * ------------------------------------------------------------------
         * 代入的是 1 个变量、位置是 0，与 β 的重贴实参是同一个操作
         * （`lz2_subst_var(体, 1, 实参表)`）；两者只是实参表的来源不同：
         *
         *     β  : 实参来自应用串（`args`，从外面剥下来）
         *     ζ  : 实参来自节点字段（`n->b`，就地一个）
         *
         * 于是下面这段与 β 分支共用代入的唯一实现 `lz2_subst_var`，以及重贴参数
         * 的 `apply_args`（见本文件顶部）。没有第二份代入。
         *
         * `ty` 不参与归约：`LetIn` 的计算规则只有
         * `let x : T := v in b ≡ b[x := v]` 一条，`T` 是从属类型标注，
         * 既不进入结果也不被检查（检查是 `infer` 的事）。
         * ⇒ 这里不读 `n->a`。读它会让"改了一个无关字段"改变归约结果，
         *   而那样的归约规则无法从项的形状读出来。
         *
         * `bod` 里不出现 `Var 0` 时也必须代入：`lz2_subst_var` 对不命中的变量
         * 做的是降 1（`v >= k` ⇒ `Var(v-k)`），那不是"什么都没发生"，
         * 而是离开一层绑定。⇒ 归约必须执行到底，否则 `LetIn` 消失之后
         * 外层变量会整体错位一层（静默算错，不是报错）。
         * 判据：`tests/test_reduce_iota_zeta.c` 覆盖了"体不使用绑定变量"这一形状，
         * 期望结果是体的降 1 版。 */
        if (n->tag == (uint8_t)LZ2_T_LETIN) {
            lz2_term val = LZ2_TERM_NONE;
            lz2_term bod = LZ2_TERM_NONE;
            lz2_term inst = LZ2_TERM_NONE;
            lz2_err ez;

            /*  必须先取 `val`，再取 `bod`，而且两个都必须在这里取。
             *
             * `lz2_subst_var` 内部会调 `lz2_rewrite`，而 rewrite 分配新节点
             * （`lz2_lam` / `lz2_letin` …），`a->terms` 可能因扩容被重分配。
             * 句柄是下标而不是指针，句柄本身仍然有效；但本函数用的是 `lz2_get`
             * 返回的指针，所以绝不能在 rewrite 之后继续用 `n`。
             *
             * 反过来说，缓存 `const` 节点指针、或"在 rewrite 之后读 `n->b` / `n->c`"，
             * 是危险的：那会读到已被覆盖的节点（扩容之后的句柄复用）。
             * ⇒ 纪律：一次取完字段，之后只用句柄。 */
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

            /* 与 β 同一个代入：1 个变量、位置 0、实参表只有一个元素。
             * （`instantiate` 的 args 是逆序；k == 1 时正序与逆序相同，
             *   所以直接取地址就是对的 —— 这不是巧合，是 k == 1 的算术语义。）
             *
             * `args` 里放的是 `LetIn.val`，它可以是任意项（包括 `Case` /
             * `Construct`）。`lz2_subst_var` 对命中的 `args[i]` 会调
             * `lz2_lift(…, offset)`，而 `offset == 0` 时 lift 是恒等
             * （`subst.c` 对 offset 0 的短路）⇒ 不进 `lz2_rewrite`
             * ⇒ 不需要 `Case` 在 rewrite 的白名单里。
             * 若把 ζ 实现成"先把 val 归约出来"，就会隐含要求 `lift(val)` 走
             * rewrite，那才需要白名单，而那是不必要的收紧。
             * ⇒ 按定义走：只代一次，不预先归约 `val`（下一轮 whnf 会自己归约它，
             *    与 β 的实参一样）。
             *
             * "下一轮会归约它"有例外：若 `val` 变成应用串的头部且那个头是 `CASE`，
             * 本循环会 `break`（CASE 头不在头部派发里），于是 whnf 返回的项不是 whnf。
             * 这是既有的不完整性（直接写的 `App(Case…, x)` 同样卡住）；
             * conv 侧由 `app_head_gated` 的 CASE 臂守成 INC。 */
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
         * ⇒ `LZ_E_BAD_REF`（外部不可信输入不能崩）。 */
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

            /* ① scrut 归约到 whnf。走同一个 `whnf_impl`（同一个 `ops`、
             * 同一个 `allow_delta`、同一份 Δ）—— ι 不受 Δ 约束，但 scrut 里面的
             * δ 受：Δ 是"本次调用内已展开的常量"，它是调用级的不变量，
             * 不是某条规则的开关。
             *
             * `fuel.red` 是每一帧的步数预算，不是跨递归的总步数：`steps` 是
             * `whnf_impl` 的局部量，子调用（scrut / Fix 实参）拿到的是未扣减的 `fuel`。
             * 测量：2 步的项、以及深度 5 的 Case 链，首次 YES 的 `red` 都是 1。
             *
             * 把 `red` 当作总步数预算不可行：子调用在父帧扣费之前就拿到预算。
             * 若要总量，必须改成"下降前预留一步 + 扣费后判耗尽"，那会改动每个
             * 调用点，并需要重推各模块的阈值，不是一个宏能解决的。
             *
             * ⇒ 本注释陈述的是每帧语义（`red` 是这一层的步数上界）。它是安全的
             * （每层都有上界），但不是总工作量上界。 */
            /* Depth budget. The reducer makes two recursive calls -- the scrutinee
             * here and the fixed-point argument further down; both consume this
             * budget, and neither may run without it.
             *
             * `fuel.depth` used to have no reader at all: `lz2_fuel_default` set it to
             * LZ2_MAX_STRUCT_DEPTH (128) and nothing consumed it, so nesting was
             * unbounded -- a Case chain about 240 levels deep died with
             * STATUS_STACK_OVERFLOW. Refilling the budget here whenever it reached 0
             * bounded nothing either: the counter never reached its limit twice.
             *
             * => the budget is normalised once, at the public entry (`whnf_named`, to 64),
             *    and only decremented from here on; 0 therefore means SPENT and is
             *    reported as INC/CUT_DEPTH. A 0 arriving here never means "the caller set
             *    no budget": that case is resolved before this point.
             *
             * The bound is derived from the stack, not from the nominal structural limit:
             * the `whnf_impl` frame is 1648 bytes at -O0 (measured with -fstack-usage),
             * so 2 MiB of stack holds about 1200 frames. 64 leaves more than an order of
             * magnitude of margin, and the depth test requires INC (never a crash) on
             * chains up to 900 levels.
             *
             * Real code never nests deeper than 1 (stack instrumentation over the test
             * suite measured depth 1), so the bound costs nothing and removes a crash. */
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
                /* scrut 自己没跑完 ⇒ ι 也不能判 ⇒ 把 INC 传出去（不许乐观）。
                 * `at` 仍然指向本轮的 Case —— 那是"卡在哪"的正确答案，
                 * scrut 只是它的子项。 */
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
                /* An APPLIED constructor has tag APP, not CONSTRUCT; testing only
                 * CONSTRUCT would give up and leave the Case stuck:
                 *     O   = Construct(nat, 0, )          tag CONSTRUCT -> reducible
                 *     S O = App(Construct(nat, 1, ), O)  tag APP       -> stuck
                 * So the APP head is peeled down to its head node before the tag
                 * test, and the application arguments are kept separately: the
                 * branch expects the constructor's own table arguments first and
                 * the application fields after them. */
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

                    /* `idx` 越界 ⇒ `LZ_E_BAD_REF`：在取分支的地方拒绝，而不是稍后使用时崩。 */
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
                    /* Concatenate, never replace.
                     *
                     * `na = n_app` drops the constructor's own table arguments
                     * (parameters and indices). For `Construct(list, cons, [A])`
                     * applied to `x`, the branch would receive only `x` instead of
                     * `[A, x]`: a wrong reduct where the old behaviour was stuck
                     * (safe), and `infer` would accept that item as YES.
                     *
                     * The branch contract is `Pi^{n_binds}`: table arguments come
                     * FIRST (parameters and indices), application fields come LAST.
                     * For Nat (`n_sargs == 0`) the two orders are bit-identical. */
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

        /* --- 剥应用串 --- */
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

            /* Guarded unfolding of `Fix`.
             *
             * The reducer has no other rule for `Fix`: without this one,
             * `whnf(App(Fix(...), v))` returns itself, so a recursive function
             * type-checks and then never computes.
             *
             * The rule is the standard one-step guarded unfolding:
             *
             *     Fix(_,_,_,_,F) @ v  ->  F @ Fix(_,_,_,_,F) @ v
             *
             * and it may fire ONLY when `v` is CONSTRUCTOR-HEADED. That is the
             * guard: recursion then descends on a subterm, so unfolding is
             * structurally decreasing and cannot loop forever.
             *
             * Scope: `whnf` assumes a WELL-TYPED term, i.e. `infer` has already
             * accepted the `Fix`. Guard CHECKING belongs to `infer`, not here. If a
             * badly-guarded `Fix` ever reaches this rule, `fuel` bounds the work --
             * it cannot hang.
             *
             * The guard check in `infer` is not yet audited; that remains open and
             * must be closed before soundness is claimed. */
            if (num_args >= 1u) {
                const struct lz2_tnode *fxh = lz2_get(a, f0);
                if (fxh != NULL && fxh->tag == (uint8_t)LZ2_T_FIX) {
                    lz2_term fR = LZ2_TERM_NONE;
                    lz2_term fwf = LZ2_TERM_NONE;
                    lz2_term fA = LZ2_TERM_NONE;
                    lz2_term vred = args[0];
                    int auto_sentinel = 0;
                    lz2_err ge = LZ_OK;

                    /* The AUTO sentinel: `Fix(A, R=NONE, wf=NONE, P, F)` must NOT
                     * compute. Conservative: if the two fields cannot even be READ,
                     * we also refuse to compute -- "cannot verify" is not
                     * "verified good". */
                    if (lz2_try_fix_r(a, f0, &fR) != LZ_OK ||
                        lz2_try_fix_wf(a, f0, &fwf) != LZ_OK ||
                        fR == LZ2_TERM_NONE ||
                        fwf == LZ2_TERM_NONE) {
                        auto_sentinel = 1;
                    }
                    if (lz2_try_fix_a(a, f0, &fA) != LZ_OK) ge = LZ_E_BAD_REF;

                    /* The guard spec says "AFTER REDUCTION". Testing the SYNTAX of
                     * `args[0]` instead leaves `Fix @ (Case ... )` stuck even when
                     * the `Case` reduces to a constructor. Reduce it first, with the
                     * same recursive call the iota rule uses. */
                    if (ge == LZ_OK && !auto_sentinel) {
                        /*  这里必须有 depth 守卫。
                         *
                         * 上面 Case 的 scrutinee 递归已有 `fuel.depth == 0` 守卫与递减，
                         * 而这条 Fix 实参递归是第二处递归调用：没有守卫时，嵌套
                         * `Fix @ (Fix @ …)` 链在约 243 层即 STATUS_STACK_OVERFLOW，
                         * 而同形状的 Case 链到 1600 层只返回 INC/CUT_DEPTH。
                         * `whnf.h` 对域外形状明文承诺 must still NOT CRASH。
                         * 新增递归调用点时，守卫与递减必须与它一起加。 */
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
                                    /* A 0 from `lz2_struct_eq` means "different" **or**
                                     * "ran out of steps / pending-pair slots". A table
                                     * large enough to exhaust either budget makes the 0
                                     * ambiguous, and treating it as "different" reports a
                                     * false NO; treating it as YES would be worse.
                                     *
                                     * => a 0 is trustworthy ONLY when both sides are
                                     *    provably inside the trust region
                                     *    (`LZ2_WHNF_EQ_NODES` nodes, where the pending-pair
                                     *    stack and the step budget cannot be exhausted).
                                     *    Otherwise the honest verdict is INC, never YES. */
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
                                    /* `F @ v @ Fix` -- the argument first, then the
                                     * recursive hypothesis. */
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
                                    /* Never swallow an allocation failure: doing so
                                     * produced a FALSE YES report on a term that was
                                     * never built. */
                                    if (fe2 != LZ_OK) {
                                        if (fuel_out) *fuel_out = fuel;
                                        return lz2_v_err(fe2, cur);
                                    }
                                    cur = acc;
                                    /*  这一步重贴了整个实参向量，而 `steps += 1` 只记
                                     *  "展开了一次" ⇒ `fuel` 是步数上界，不是工作量上界
                                     *  （测量：2 倍 fuel 允许 4 倍节点，Θ(fuel²)）。
                                     *  因此把实参个数也计入步数。 */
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
                 * ①' 引用完整性：App 的头部也要查（与上面 ① 同一件事）
                 * ------------------------------------------------------------------
                 * 这是 ① 的一半，不是第二套规则。上面的 ① 查的是 `n`
                 * （循环当前的整个项）；当 `n` 是 `App(Const c, …)` 时 tag 是 APP，
                 * ① 不触发，真正被当作头部常量使用的 `c` 从未被查过。
                 *
                 * 漏掉这一半时的分歧是可观测的：`App(Const9, junk)` 与
                 * `App(Const1, App(Const9, junk))` 在 nodelta 下返回 YES，
                 * 而 conv 报 `LZ_E_BAD_REF` ⇒ 引用完整性仍然受 δ 影响，
                 * 缺陷只修好了一半。
                 *
                 * ⇒ 判据必须在这里：`head` 是这一轮真正要用的那个 Const。
                 *   放在剥应用串之后、λ/δ 分派之前，与"要不要展开它"彻底解耦。 */
                /*  `hn` 是剥掉应用串之后的头部。本段只判 `tag == CONST`：
                 *
                 *   · λ 情况只在 `hn->tag == LAM` 时进入 ⇒ 不会误用；
                 *   · δ 情况只判 `hn->tag == CONST` ⇒ 也不会误用；
                 *   · ζ（`LETIN` 头）与 ι（裸 `CASE` 头）由各自的块处理，不在这里。
                 *
                 *  ζ 作为头部规则就地执行（见本函数的 ζ 块，用 `apply_args` 正序重贴实参），
                 *  所以 `App(LetIn …)` 不再停在这里。下面关于"不能对 `hn` 递归 whnf"
                 *  的论证只适用于其余不可应用的头（例如非归纳应用的 `Const`）；
                 *  ζ 不属于"对 `hn` 递归"，它是就地代入，不深入子项。
                 *
                 *  `CASE` 头仍然停在这里：`App(Case(ctor, […] ), x)` 原样返回。这是既有的
                 *  不完整性，不是 ζ 引入的；conv 侧由 `app_head_gated` 的 CASE 臂守成 INC。
                 *
                 * ⇒ 剩下的分派都不成立时仍 `break`（停在 whnf）。那个 `break` 对这个头
                 *   是对的：它的归约必须先归约那个节点，而它在子项位置
                 *   （与 `App(Var, a)` 停在 whnf 同构）。
                 *
                 *  这里绝不能改成"对 `hn` 递归 whnf"：那会让这类应用变成内层先归约，
                 *  与弱头归约的定义相反；而且会把头部换成一个新分配的展开体
                 *  ⇒ "头部不变"这条性质丢掉 ⇒ 应用串的实参顺序会错位
                 *  （`cur` 与 `args` 来自同一个剥皮动作，两者必须同源）。
                 *
                 * ⇒ 只有 CONST 头部才在这里查引用完整性。其余头部的子项由各自的分支
                 *   递归检查 —— 不重复、不遗漏。
                 *
                 *  与 ① 的分工：① 查循环当前的整个项（裸 `Const` 走这里），
                 *  ①' 查这一轮真正要用的那个头部常量（`App(Const c, …)` 走这里）。 */
                if (have_env && hn->tag == (uint8_t)LZ2_T_CONST) {
                    lz2_err ea = const_arity_match(a, ops, env_ctx, head, hn, NULL);
                    if (ea != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ea, head);
                    }
                    if (ref_missing(ops, env_ctx, hn)) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(LZ_E_BAD_REF, head);
                    }
                }

                /* 情况 1：头部是 Lambda ⇒ β（**一次剥多层**，照 Lean:504-513） */
                if (hn->tag == (uint8_t)LZ2_T_LAM) {
                    /* args 已经是正序（a1 … an）；instantiate 要倒序 */
                    uint32_t m = 1u;
                    lz2_term body = hn->b;

                    /* Lean 用 `get_app_rev_args`（倒序）；`lz2_get_app_args` 给正序，
                     * 这里反转成倒序，以便与 `instantiate` 的 `args[vidx - s1]`
                     * 语义一致。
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

                        /* 代入被 m 个 lambda 消耗的那 m 个参数。
                         *
                         * 若写成 `instantiate(a, body, m, args, &inst)`，即取 rev 的
                         * 头部，那只在 `m == num_args`（恰好用完全部实参）时才对。
                         *
                         * 过度应用（`m < num_args`）时整体反序，测量结果：
                         *     ((λx.x) S5) S6       => (S6 S5)   应为 (S5 S6)
                         *     (λx.λy.x) S5 S6 S7   => (S7 S5)   应为 (S5 S7)
                         *     (λx.S2) S5 S6        => (S2 S5)   应为 (S2 S6)
                         * 而 `tests/test_whnf.c` 的三个 β 用例全是 `m == num_args`
                         * ⇒ 42/42 全绿而 β 本身是错的。
                         *
                         * ## 正确的切片（与 Lean `whnf_core` 逐字对齐）
                         *
                         *   Lean：`instantiate(b, m, args.data() + num_args - m)`
                         *         `mk_rev_app(inst, args, num_args - m)`
                         *
                         *   `args` 是逆序（见上方反转）。rev[i] 是第 (num_args-1-i) 个
                         *   应用的参数 ⇒ 前 m 个应用的参数 = rev 的尾部
                         *   `rev[num_args-m .. num_args-1]`。
                         *
                         *   ⇒ 代入取尾部；剩下的 `rev[0 .. num_args-m-1]`
                         *     按逆序贴回（rev 是反的，逆着贴还原应用顺序）。
                         *
                         *  不要把"反转整个数组"改成"只反转前 m 个" —— 那只把
                         *   `((λx.x) A) B` 碰巧改对，`(λx.λy.x) A B C` 仍然错。
                         *   唯一正确形态是切片。 */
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

                /*  ζ 是一条 weak-head 规则。认为"`LetIn` 头不是可应用的东西"
                 *  会把"不是 λ/δ redex"与"不是头部规则"混为一谈；
                 *  CIC 里 `whnf (LetIn _ v b) = whnf (b[v/0])`。
                 *
                 *  代入形状：`lz2_subst_var(bod, k = 1, [val])` 对 `Lam(S0, Ind)`
                 *  结构相等（被 λ 绑定的 `Var 0` 不动），对自由 `Var 1` 降位成
                 *  `Var 0`。若传 `k = 0`，那是恒等代入：`LetIn` 会反复重写同一个项，
                 *  只能由 `fuel` 截断为 INC。
                 *
                 *  与紧邻的 β 块同形：代入 → 把已收集的实参重贴 → `continue`。 */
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
                    /*  `args` 是正序（`lz2_get_app_args` 已经反转成正序）。
                     *  β 块之所以能用倒序循环，是因为它先就地反转了数组；照抄循环
                     *  形状却漏掉那次反转，`num_args ≥ 2` 时实参就会倒序贴回
                     *  ⇒ whnf 返回错误的 reduct（同时造成假 NO 与假 YES）。
                     *  ⇒ 改用本文件已有的唯一组合动作 `apply_args`，不再写第四份
                     *  贴实参的循环。 */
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
                 * ② 需要 δ 吗：有条件（allow_delta ∧ 可展开 ∧ 不在 Δ）
                 * ------------------------------------------------------------------
                 * 这里曾还有一项可见面判据。它不是被简化，而是被证伪：逐项比较
                 * 三个面在所有取值组合下的结果，面间差异为零 —— 那一项在所有
                 * 真实入口下恒真，而恒真的闸门不控制任何东西。
                 * ⇒ 只保留 `allow_delta`。 */
                /* Recursor iota is an iota rule, not a delta rule: it is
                 * dispatched BEFORE the delta gate and is not conditioned on
                 * allow_delta.  A recursor is recognised by its environment
                 * metadata; if iota cannot fire (under-applied, non-ctor
                 * major, no rule, wrong field count), the reducer stops at
                 * the original application with `break`.  It must not fall
                 * through to delta: recursors have no body and reduce only
                 * by these rules. */
                if (hn->tag == (uint8_t)LZ2_T_CONST &&
                    ops->get_recursor != NULL &&
                    ops->get_recursor_rule != NULL) {
                    lz2_term rred = LZ2_TERM_NONE;
                    lz2_cut rcut = LZ2_CUT_NONE;
                    lz2_err rerr = LZ_OK;
                    rec_action ra = recursor_iota(a, ops, env_ctx, have_env,
                                                  allow_delta, delta, &fuel, cache,
                                                  hn->a, head, args, num_args, &rred,
                                                  &rcut, &rerr);
                    if (ra == REC_ACTION_ERR) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(rerr, cur);
                    }
                    if (ra == REC_ACTION_INC) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_inc(rcut, cur);
                    }
                    if (ra == REC_ACTION_FIRED) {
                        cur = rred;
                        steps += 1u;
                        continue;
                    }
                    if (ra == REC_ACTION_STUCK) break;
                    /* NOT: ordinary constant, let the delta gate below run. */
                }

                if (hn->tag == (uint8_t)LZ2_T_CONST && allow_delta &&
                    ops->is_transparent != NULL &&
                    ops->get_body != NULL &&
                    ops->is_transparent(env_ctx, hn->a)) {
                    uint32_t arity = 0u, sig;
                    lz2_err ea = const_arity_match(a, ops, env_ctx, head, hn, &arity);
                    if (ea != LZ_OK) {
                        if (fuel_out) *fuel_out = fuel;
                        return lz2_v_err(ea, cur);
                    }
                    sig = lz2_const_level_signature(a, head);
                    if (!lz2_delta_has_sig(delta, hn->a, sig)) {
                        lz2_term bod = LZ2_TERM_NONE;
                        lz2_lookup lk = ops->get_body(env_ctx, hn->a, &bod);

                        if (lk == LZ2_LOOKUP_MISSING) {
                            /* 不可达（上面 ① 已拦）：留着是**纵深防御**，不是冗余逻辑。 */
                            if (fuel_out) *fuel_out = fuel;
                            return lz2_v_err(LZ_E_BAD_REF, cur);
                        }
                        if (lk == LZ2_LOOKUP_OK) {
                            lz2_term ibod = bod;
                            lz2_err e;
                            if (arity != 0u ||
                                (hn->flags & (uint8_t)LZ2_F_CONST_LVLS) != 0u) {
                                lz2_lvl cargs[LZ2_MAX_STRUCT_DEPTH];
                                uint32_t i;
                                lz2_lscope sc;
                                if (arity > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
                                    if (fuel_out) *fuel_out = fuel;
                                    return lz2_v_inc(LZ2_CUT_RESOURCE, cur);
                                }
                                for (i = 0u; i < arity; i += 1u) {
                                    if (lz2_const_level_get(a, head, i, &cargs[i]) != LZ_OK) {
                                        if (fuel_out) *fuel_out = fuel;
                                        return lz2_v_err(LZ_E_BAD_REF, cur);
                                    }
                                }
                                sc.n_params = arity;
                                e = lz2_term_instantiate_levels(a, NULL, bod,
                                                                cargs, arity, sc, &ibod);
                                if (e != LZ_OK) {
                                    if (fuel_out) *fuel_out = fuel;
                                    return lz2_v_err(e, cur);
                                }
                            }
                            e = lz2_delta_add_sig(delta, hn->a, sig);
                            if (e != LZ_OK) {
                                if (fuel_out) *fuel_out = fuel;
                                return lz2_v_err(e, cur);
                            }
                            /* 展开后把参数贴回去 */
                            {
                                lz2_term rebuilt = ibod;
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
            }

            /* 头部不能归约 ⇒ 已是 whnf */
            break;
        }
    }

    /*  记忆化：**插入**。只在这一个成功出口插入 —— 上面所有失败 / INC 出口一个
     *  都不插：缓存只允许返回此前插入过的**成功**结果。
     *
     *  两条闸门：
     *    ① `should_insert(dn_before, dn_now)`：Δ 在本次计算期间变长了 ⇒ 结果是
     *       另一套 Δ 下的结果，键里对不上。插入它会在"同样的 Δ 长度"上给出
     *       "不同 Δ 集合"的答案 —— 那不是少命中，那是错答案。
     *    ② 表满（`LZ_E_ARENA_FULL`）⇒ 放弃这次插入，表从不驱逐别的条目。缓存
     *       是尽力而为的加速，插不进去不影响正确性 ⇒ 不向上报错。 */
    if (cache != NULL &&
        lz2_whnf_cache_should_insert(dn_before, (delta != NULL) ? delta->n : 0u)) {
        (void)lz2_whnf_cache_put(cache, t, allow_delta, dn_before, cur);
    }
    if (fuel_out) *fuel_out = fuel;
    *out = cur;
    return lz2_v_yes();
}

/* ------------------------------------------------------------------ */
/* 归约只有一个概念：allow_delta                                      */
/* ------------------------------------------------------------------ */
/* 归约入口不暴露"面"或位集：那会让读者以为归约策略有三个以上的取值，
 * 而它只有两个，开 δ 与关 δ。
 *
 * 这里曾有的两个入口只用于把"面"喂给 `whnf_impl` 的闸门，而闸门本身
 * 已被证伪（三个面在归约上不可区分）。迁移之后 `src/` 与 `tests/` 下
 * 没有剩余调用点。
 *
 * ⇒ 归约只有一个概念：`allow_delta`，由具名入口表达。 */

/* 前置声明：`lz2_whnf_no_delta`（定义在上方）要调它，而它的定义在下方。
 * 两者共用同一个 `whnf_named`，δ 语义只有一处。 */
static lz2_verdict whnf_named(lz2_arena      *a,
                              const lz2_env  *env,
                              int             allow_delta,
                              lz2_delta      *delta,
                              lz2_fuel        fuel_io,
                              lz2_term        t,
                              lz2_term       *out,
                              lz2_fuel       *fuel_out,
                              lz2_whnf_cache *cache);

/* 「不展开 δ 的 whnf」——按名字实现。
 *
 * 不可以用 `lz2_delta_init(&d, buf, 0u)` 表达"不展开"：容量 0 不是"关 δ"，
 * 而是"把 δ 变成错误"。`whnf_impl` 在展开之前先 `lz2_delta_add`，
 * 容量 0 时它返回 `LZ_E_ARENA_FULL` ⇒ 整个 whnf 报错。
 *
 * 裸 `Const` 也走 δ 闸门之后，这条路径是可达的：任何可展开的裸常量都会让
 * 那种实现返回 ARENA_FULL，而不是"停在常量上"。
 *
 * ⇒ 现在传 `allow_delta = 0`：`whnf_impl` 的 δ 闸门不成立，本函数不可能
 *   展开任何常量。
 *   Δ 仍然初始化（`allow_delta == 0` 时 `whnf_impl` 不碰它），保留它是为了
 *   避免"没有 Δ 时行为如何"成为隐式依赖。 */
lz2_verdict lz2_whnf_no_delta(lz2_arena *a, lz2_term t, lz2_term *out) {
    lz2_delta d;
    uint32_t buf[1];
    lz2_fuel f = lz2_fuel_default();
    lz2_delta_init(&d, buf, 1u);
    return whnf_named(a, NULL, 0, &d, f, t, out, NULL, NULL);
}

/* ================================================================== */
/* 三个具名入口                                                       */
/* ================================================================== */
/*
 * ## 三个函数体相同，但不是重复代码
 *
 * 它们都落到同一个 `whnf_impl(..., allow_delta, ...)`。区别只有一条：
 *
 *     typing  : allow_delta = 1
 *     conv    : allow_delta = 1
 *     nodelta : allow_delta = 0
 *
 * 归约策略只有两个取值（开 δ / 关 δ）。`typing` 与 `conv` 名字不同、行为相同，
 * 这不是缺陷：它把"两者在归约上不可区分"这件事实写在签名里，
 * 比藏在一个位集参数里更清楚。
 *
 * ## 它们不构造任何隐藏状态
 *
 * 早期入口传"全部可见"常量，好让闸门恒真。那个闸门与它的两个形参已经删除，
 * 因此不再需要"恒真"这个技巧：δ 只由 `allow_delta` 决定，而这一点由签名
 * 直接表达。⇒ 入口里没有"面"这个概念，只有一个布尔量。 */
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

    /* Normalise the depth budget ONCE, here: a caller that passes 0 (a legitimate
     * "no budget set") gets the default, and anything above the stack-derived bound
     * is clamped. Deeper recursion then only DECREMENTS, so 0 means SPENT at the
     * recursion site. */
    if (fuel_io.depth == 0u || fuel_io.depth > 64u) fuel_io.depth = 64u;

    /* The absolute ceiling is a separate value and is normalised the same way: 0 means
     * "use the build-time cap", and a caller cannot raise it past the cap the stacks were
     * sized for. It is not decremented -- that is `depth`'s job. */
    if (fuel_io.depth_cap == 0u || fuel_io.depth_cap > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
        fuel_io.depth_cap = (uint32_t)LZ2_MAX_STRUCT_DEPTH;
    }

    if (env != NULL) {
        ops.get_type = env->get_type ? env->get_type : no_type;
        ops.get_body = env->get_body ? env->get_body : no_body;
        ops.is_transparent = env->is_transparent ? env->is_transparent : no_trans;
        ops.get_level_arity = env->get_level_arity;
        ops.get_recursor = env->get_recursor;
        ops.get_recursor_rule = env->get_recursor_rule;
        return whnf_impl(a, &ops, env->ctx, 1, allow_delta,
                         delta, fuel_io, t, out, fuel_out, cache);
    }
    ops.get_type = no_type;
    ops.get_body = no_body;
    ops.is_transparent = no_trans;
    ops.get_level_arity = NULL;
    ops.get_recursor = NULL;
    ops.get_recursor_rule = NULL;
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

/* 第三个具名入口。
 *
 * 全签名入口最初只有 typing 与 conv 两个，nodelta 只有一个无 env、无 Δ、
 * 无 fuel 出参的简化版 `lz2_whnf_no_delta`。后果是：想测"有 env 且关 δ"
 * 没有入口可用，只能靠旧位集入口传空可见集那条通道表达；位集一删，
 * 那些用例就没有对应物。
 *
 * ⇒ 补齐它，让「开 δ / 关 δ」成为两个同名参数的具名入口，而不是让关 δ 只剩
 *   一个无 env 的简化版。语义与 `lz2_whnf_no_delta` 相同，但收 env 与 Δ：
 *   Δ 仍然初始化（`allow_delta == 0` 时 `whnf_impl` 不碰它），保留它是为了
 *   避免"没有 Δ 时行为如何"成为隐式依赖。 */

/*  带缓存的转换侧归约入口。
 *
 * 与 `lz2_whnf_conv` 的唯一差别是它接受一块调用者提供的记忆化表。缓存的**生存期必须
 * 等于一次判定**：键里含 `delta` 的长度，而该长度在判定边界被清零，跨越一次清零的
 * 缓存会把上一次判定的结果用在这一次上。
 *
 * `cache == NULL` 时与 `lz2_whnf_conv` 逐字等价。
 *
 *  缓存只在 `delta` 的长度于本次计算期间未改变时写入条目（见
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
