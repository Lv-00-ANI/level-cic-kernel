/* LevelZero 内核 v2 · `env_adapter`（§7B.3 的单向阀 —— **内核级**）
 *
 * ============================================================================
 * 为什么这个模块存在（架构裁定，2026-11）
 * ============================================================================
 *
 * `lz2_env` 的四个回调（`get_type` / `get_body` / `is_transparent` /
 * `get_height`）是对象层喂给内核判定的**唯一通道**。
 *
 * 若它们由**调用者**实现，那就是把对象系统推给前端：内核自己无法回答
 * "这个 `Const(c)` 的类型是什么 / 它的体是什么 / 能不能 δ 展开"。
 *
 * ⇒ 本模块把这条通道**收回内核**：它只读 `lz2_obj_pool` 里的声明
 *   （`lz2_obj_decl_*`），不要求调用者写任何回调。
 *
 * ============================================================================
 * 为什么它是**独立模块**而不是加在 `obj.c` 里
 * ============================================================================
 *
 * `K-7.7` 要求"对象层错误不得改变判定"，而它的**结构性**保证是：
 * `obj.h` **不** include 任何判定头（`whnf.h` / `conv.h` / `infer.h`）。
 *
 * 而 `lz2_env` 定义在 `whnf.h` 里 ⇒ 适配器**必须**同时看到两边
 * ⇒ 它只能是一个**新的**模块（`MX_EA`），依赖 `{M0, M2, MX_OBJ}`。
 * 把适配器写进 `obj.c` 会立刻把 `MX_OBJ` 的依赖从 `{M0}` 抬到 `{M0,M2}`，
 * 从而摧毁 K-7.7 的结构性保证。
 *
 * ============================================================================
 * 契约
 * ============================================================================
 *
 *   · 未声明的常量：`get_type` / `get_body` 返回 `LZ2_LOOKUP_MISSING`
 *     （⇒ 判定必须报 `BAD_REF`，**不是**"静默当成不透明"）。
 *   · 声明了但没有体：`get_body` 返回 `LZ2_LOOKUP_NO_BODY`（合法的 opaque）。
 *   · `is_transparent` / `get_height` 对未声明常量返回 0 / 0（纯函数，DIS-1）。
 *   · `out_env == NULL` ⇒ 什么都不做（不崩）。
 *   · `p == NULL` 是**合法**输入：那表示"对象层为空"，所有查询都 MISSING。
 */
#ifndef LZ2_ENV_ADAPTER_H
#define LZ2_ENV_ADAPTER_H

#include "obj.h"
#include "whnf.h"

/* 用对象池 `p` 填充一个内核级的 `lz2_env`。
 * 四个回调由本模块提供；`env->ctx` 指向 `p`（**不拷贝**池）。 */
/* ★ **EA-EPOCH**（R194，审核 #10 D8）**：适配器必须拒绝**旧世代**的声明。
 *
 * `[R190 审核实测]` 池复用 + arena 重置 ⇒ 声明仍指向旧句柄
 * ⇒ `infer(Const)` **假 YES**（类型是错的），`whnf` δ 展开到**无关项**。
 *
 * 内核看不出"arena 有没有重置"，且文件级可变状态在本仓禁止（P-51.1）
 * ⇒ **调用者提供世代号**；不符 ⇒ 回答 `MISSING`（判定层报 `BAD_REF`）。
 *
 * `ctx` 是**调用者拥有的**结构体（不做静态存储：可重入、可并发）。 */
#define LZ2_ENV_OBJ_CTX_MAGIC 0x454F424Au   /* "EOBJ" */

typedef struct lz2_env_obj_ctx {
    uint32_t            magic;   /* R197 (audit #11 D7): a freed ctx => MISSING, not UB */
    const lz2_obj_pool *pool;
    const lz2_arena    *arena;   /* the generation the caller is asking about */
    uint32_t            gen;     /* = arena->gen at construction time (0 = unknown) */
} lz2_env_obj_ctx;

/* R197: the generation comes FROM THE ARENA, not from the caller. */
void lz2_env_obj_ctx_init(lz2_env_obj_ctx *c, const lz2_obj_pool *p,
                          const lz2_arena *a);
/* R269: the adapter answers "what kind / what mod does this declaration have",
 * and "what do OM-18's projections say about it". They are the consumers of
 * lz2_obj_decl_kind / _mod / _view_341 (epoch-guarded like the other four). */
lz2_err lz2_env_obj_kind(const lz2_env_obj_ctx *c, uint32_t obj, lz2_kind *out);
lz2_err lz2_env_obj_mod(const lz2_env_obj_ctx *c, uint32_t obj, lz2_kind_mod *out);
lz2_err lz2_env_obj_view_341(const lz2_env_obj_ctx *c, uint32_t obj,
                             lz2_kind_row_341 *out);
lz2_err lz2_env_obj_view_sig(const lz2_env_obj_ctx *c, uint32_t obj,
                             lz2_kind_row_sig *out);
lz2_err lz2_env_obj_view_trust(const lz2_env_obj_ctx *c, uint32_t obj,
                               lz2_kind_row_trust *out);

void lz2_env_from_obj(lz2_env_obj_ctx *c, lz2_env *out_env);

#endif /* LZ2_ENV_ADAPTER_H */