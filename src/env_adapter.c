/* env_adapter.c -- presenting the object layer to the kernel as an environment.
 *
 * WHAT THIS MODULE DOES
 *
 *   Implements the four environment callbacks the reducer and the inference engine ask
 *   for, by reading them out of an object pool. It is the one place where the kernel's
 *   view of "a constant" is connected to how constants are actually stored.
 *
 * WHY IT IS A SEPARATE FILE
 *
 *   The object layer must not know what the kernel does with its constants, and the
 *   kernel must not know how constants are stored. Putting the connection in a third
 *   place keeps both statements true: neither side includes the other, and this file is
 *   the only thing that includes both.
 *
 *   That also makes the direction checkable. If a future change makes the object layer
 *   need something from the judgement layer, it will have to include a judgement header
 *   from obj.c -- which the include graph forbids -- rather than quietly reaching through
 *   this adapter.
 *
 * THE POOL IS OPAQUE HERE
 *
 *   This file casts the callback context to an opaque pool pointer and calls the read
 *   functions declared in obj.h. It does not know the pool's layout and does not depend
 *   on it: it knows what to ask for, not how the answer is stored.
 *
 * EVERY READ IS VALIDATED AGAINST THE GENERATION
 *
 *   A handle carries a generation, and a declaration read through a stale handle must be
 *   refused rather than served. The check is performed here, on the way out, so that a
 *   caller cannot obtain a body belonging to an object that has since been destroyed.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not judge anything. It answers questions about constants; whether a constant
 *   may be unfolded in a given context is the reducer's decision, expressed by the
 *   transparency flag this file reports and the caller interprets.
 */

#include "env_adapter.h"

/* 四个回调的 `ctx` 都是 `lz2_obj_pool *`（由 `lz2_env_from_obj` 设置）。
 *
 *  `lz2_obj_pool` 是**不透明**类型，所以这里只能 `(const lz2_obj_pool *)`
 *   造型后交给 `obj.h` 的读函数 —— 本模块**不**知道池的布局。
 *   这正是 K-7.7 想要的方向：适配器只知道"问什么"，不知道"怎么存"。 */

/* 从 ctx 取出 pool 与世代号，并校验该声明属于同一世代。
 * 不符 ⇒ MISSING（仅"**这个世代未知道这个常量**"）。 */
static int ea_epoch_ok(const lz2_env_obj_ctx *c, uint32_t obj)
{
    const lz2_arena *da = NULL;
    uint32_t dg = 0u;

    if (c == NULL) return 0;
    if (c->magic != LZ2_ENV_OBJ_CTX_MAGIC) return 0;   /* freed / forged ctx */
    if (c->pool == NULL) return 0;
    if (c->arena == NULL || c->gen == 0u) return 0;    /* unknown generation */
    /*  旧版只比"两边都记录过的" (arena, gen)，从不问 arena
     * **当前** gen ⇒ 同一个 arena 重新 init 之后，陈旧 ctx 仍会作答，而 `infer` 会拿到
     * 上一代的类型（假 YES）。当前 gen 与 ctx 记录的不符 ⇒ 这个 ctx 已过期。 */
    if (lz2_arena_gen(c->arena) != c->gen) return 0;
    /*  **D7（诚实边界）**：本守卫能抓住"对同一个活 arena 重新 init"（gen 递增），
     * 但抓不住"先把 arena 的内存 memset（magic 丢失）再 init" —— 那时 gen 从 1 重新开始，
     * 而陈旧 ctx 记录的也恰好是 1，于是 (arena, gen) 双双命中。要抓住它需要一个**不随 arena
     * 内存复位而归零**的序列号，而那种东西不属于对象层。
     * ⇒ 契约：**ctx 不得比它所记录的 arena 活得久**；拆掉一个 arena 之前先丢弃所有 ctx。 */
    if (lz2_obj_decl_origin(c->pool, obj, &da, &dg) != LZ_OK) return 0;
    /* BOTH must match: a different arena, or the SAME arena re-initialised. */
    if (da != c->arena) return 0;
    return (dg == c->gen) ? 1 : 0;
}

static lz2_lookup ea_get_type(void *ctx, uint32_t obj, lz2_term *out)
{
    const lz2_env_obj_ctx *c = (const lz2_env_obj_ctx *)ctx;
    lz2_term t = LZ2_TERM_NONE;

    if (out == NULL) return LZ2_LOOKUP_MISSING;
    if (!ea_epoch_ok(c, obj)) return LZ2_LOOKUP_MISSING;
    ctx = (void *)c->pool;
    *out = LZ2_TERM_NONE;
    /* `p == NULL`（对象层为空）也走这条：所有查询 MISSING。 */
    if (lz2_obj_decl_type((const lz2_obj_pool *)ctx, obj, &t) != LZ_OK) {
        return LZ2_LOOKUP_MISSING;
    }
    *out = t;
    return LZ2_LOOKUP_OK;
}

static lz2_lookup ea_get_body(void *ctx, uint32_t obj, lz2_term *out)
{
    const lz2_env_obj_ctx *c = (const lz2_env_obj_ctx *)ctx;
    lz2_term t = LZ2_TERM_NONE;
    int has = 0;

    if (out == NULL) return LZ2_LOOKUP_MISSING;
    if (!ea_epoch_ok(c, obj)) return LZ2_LOOKUP_MISSING;
    ctx = (void *)c->pool;
    *out = LZ2_TERM_NONE;
    if (lz2_obj_decl_body((const lz2_obj_pool *)ctx, obj, &t, &has) != LZ_OK) {
        return LZ2_LOOKUP_MISSING;
    }
    if (has == 0) return LZ2_LOOKUP_NO_BODY;
    *out = t;
    return LZ2_LOOKUP_OK;
}

static int ea_is_transparent(void *ctx, uint32_t obj)
{
    const lz2_env_obj_ctx *c = (const lz2_env_obj_ctx *)ctx;

    if (!ea_epoch_ok(c, obj)) return 0;
    return lz2_obj_decl_transparent(c->pool, obj);
}

static uint32_t ea_get_height(void *ctx, uint32_t obj)
{
    const lz2_env_obj_ctx *c = (const lz2_env_obj_ctx *)ctx;

    if (!ea_epoch_ok(c, obj)) return 0u;
    return lz2_obj_decl_height(c->pool, obj);
}

static lz2_lookup ea_get_level_arity(void *ctx, uint32_t obj, uint32_t *out)
{
    const lz2_env_obj_ctx *c = (const lz2_env_obj_ctx *)ctx;

    if (out == NULL) return LZ2_LOOKUP_MISSING;
    *out = 0u;
    if (!ea_epoch_ok(c, obj)) return LZ2_LOOKUP_MISSING;
    if (lz2_obj_decl_level_arity(c->pool, obj, out) != LZ_OK) {
        return LZ2_LOOKUP_MISSING;
    }
    return LZ2_LOOKUP_OK;
}

/* Recursor metadata is looked up by the declaration's cid.  The object layer's
 * reader decodes and validates the stored metadata term, so a corrupt table
 * never looks like an answer (the reducers then decline to fire iota). */
static lz2_lookup ea_get_recursor(void *ctx, uint32_t obj,
                                  lz2_recursor_shape *out)
{
    const lz2_env_obj_ctx *c = (const lz2_env_obj_ctx *)ctx;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_recursor_shape sh;
    lz2_err e;

    if (out == NULL) return LZ2_LOOKUP_MISSING;
    if (!ea_epoch_ok(c, obj)) return LZ2_LOOKUP_MISSING;
    if (lz2_obj_find(c->pool, obj, &h) != LZ_OK) return LZ2_LOOKUP_MISSING;
    e = lz2_obj_decl_recursor(c->arena, c->pool, obj, &sh);
    if (e == LZ_OK) {
        *out = sh;
        return LZ2_LOOKUP_OK;
    }
    if (e == LZ_E_OBJ_NOT_FOUND) return LZ2_LOOKUP_NO_BODY;  /* not a recursor */
    return LZ2_LOOKUP_MISSING;                               /* corrupt metadata */
}

static lz2_lookup ea_get_recursor_rule(void *ctx, uint32_t obj, uint32_t ctor_index,
                                       uint32_t *nfields_out, lz2_term *rhs_out)
{
    const lz2_env_obj_ctx *c = (const lz2_env_obj_ctx *)ctx;
    lz2_handle h = LZ2_HANDLE_NONE;
    uint32_t nf = 0u;
    lz2_term rhs = LZ2_TERM_NONE;
    lz2_err e;

    if (nfields_out == NULL || rhs_out == NULL) return LZ2_LOOKUP_MISSING;
    if (!ea_epoch_ok(c, obj)) return LZ2_LOOKUP_MISSING;
    if (lz2_obj_find(c->pool, obj, &h) != LZ_OK) return LZ2_LOOKUP_MISSING;
    e = lz2_obj_decl_recursor_rule(c->arena, c->pool, obj, ctor_index, &nf, &rhs);
    if (e == LZ_OK) {
        *nfields_out = nf;
        *rhs_out = rhs;
        return LZ2_LOOKUP_OK;
    }
    if (e == LZ_E_OBJ_NOT_FOUND) return LZ2_LOOKUP_NO_BODY;  /* no rule for ctor */
    return LZ2_LOOKUP_MISSING;                               /* corrupt metadata */
}

void lz2_env_obj_ctx_init(lz2_env_obj_ctx *c, const lz2_obj_pool *p,
                          const lz2_arena *a)
{
    if (c == NULL) return;
    c->magic = LZ2_ENV_OBJ_CTX_MAGIC;
    c->pool = p;
    c->arena = a;
    c->gen = lz2_arena_gen(a);
}

void lz2_env_from_obj(lz2_env_obj_ctx *c, lz2_env *out_env)
{
    if (out_env == NULL) return;

    out_env->get_type = ea_get_type;
    out_env->get_body = ea_get_body;
    out_env->get_level_arity = ea_get_level_arity;
    out_env->is_transparent = ea_is_transparent;
    out_env->get_height = ea_get_height;
    /* The object layer has no WellFounded declaration today; leaving this NULL
     * keeps Fix at its previous INC/CUT_LOOKUP exit.  A future declaration
     * mechanism must supply its own hook rather than inferring one from a type. */
    out_env->is_well_founded = NULL;
    out_env->get_recursor = ea_get_recursor;
    out_env->get_recursor_rule = ea_get_recursor_rule;
    out_env->ctx = (void *)c;
}

/* \u2605 \uff1a\u9002\u914d\u5668\u56de\u7b54"\u8fd9\u6761\u58f0\u660e\u7684 kind \u4e0e mod"\u3002\u4e0e\u5176\u4f59\u56db\u4e2a\u56de\u8c03\u540c\u4e00\u6761\u7eaa\u5f8b\uff1a
 * \u8de8\u4ee3\u7684\u58f0\u660e\uff08`ea_epoch_ok` \u4e0d\u6210\u7acb\uff09\u5bf9\u524d\u7aef\u662f MISSING\u3002
 * \u8fd9\u4e24\u4e2a\u51fd\u6570\u662f `lz2_obj_decl_kind` / `lz2_obj_decl_mod` \u7684**\u771f\u5b9e\u6d88\u8d39\u8005**\uff08\u5b83\u4eec\u52a0\u4e86\u4e16\u4ee3\u5b88\u536b\uff09\u3002 */
lz2_err lz2_env_obj_kind(const lz2_env_obj_ctx *c, uint32_t obj, lz2_kind *out)
{
    if (c == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!ea_epoch_ok(c, obj)) return LZ_E_OBJ_NOT_FOUND;
    return lz2_obj_decl_kind(c->pool, obj, out);
}

lz2_err lz2_env_obj_mod(const lz2_env_obj_ctx *c, uint32_t obj, lz2_kind_mod *out)
{
    if (c == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!ea_epoch_ok(c, obj)) return LZ_E_OBJ_NOT_FOUND;
    return lz2_obj_decl_mod(c->pool, obj, out);
}

/* OM-18 \u7684\u4e09\u4e2a\u6295\u5f71\u5728**\u58f0\u660e\u4e0a**\u7684\u53d6\u503c\uff1b\u540c\u6837\u5148\u8fc7\u4e16\u4ee3\u5b88\u536b\u3002 */
lz2_err lz2_env_obj_view_341(const lz2_env_obj_ctx *c, uint32_t obj,
                             lz2_kind_row_341 *out)
{
    if (c == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!ea_epoch_ok(c, obj)) return LZ_E_OBJ_NOT_FOUND;
    return lz2_obj_decl_view_341(c->pool, obj, out);
}

lz2_err lz2_env_obj_view_sig(const lz2_env_obj_ctx *c, uint32_t obj,
                             lz2_kind_row_sig *out)
{
    if (c == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!ea_epoch_ok(c, obj)) return LZ_E_OBJ_NOT_FOUND;
    return lz2_obj_decl_view_sig(c->pool, obj, out);
}

lz2_err lz2_env_obj_view_trust(const lz2_env_obj_ctx *c, uint32_t obj,
                               lz2_kind_row_trust *out)
{
    if (c == NULL || out == NULL) return LZ_E_INTERNAL;
    if (!ea_epoch_ok(c, obj)) return LZ_E_OBJ_NOT_FOUND;
    return lz2_obj_decl_view_trust(c->pool, obj, out);
}
