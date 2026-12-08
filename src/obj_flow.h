/* LevelZero 内核 v2 · 对象层**合成根**（ObjectFlow）
 *
 * ============================================================================
 * 这个文件为什么存在
 * ============================================================================
 *
 * §7A.4 要求总流程文件是 `lz2_env` 的**唯一装配点**。但两个门禁
 * 同时规定：
 *
 *     · `MX_KF`（kernel_flow）**只依赖判定层**，不得依赖对象层
 *     · `MX_EA`（env_adapter）**只依赖 term/whnf/obj**，不得依赖总流程
 *
 * ⇒ 两者互相不能直接相见。"谁把它们接起来"必须是**第三个**模块，
 * 而且它只能做一件事：**把两层的已有能力连起来**。
 * 这就是合成根（composition root）—— 本文件。
 *
 * ============================================================================
 * 它只做一件事（零业务逻辑）
 * ============================================================================
 *
 *     池 + arena 世代号 ⇒ `lz2_env`（由 env_adapter 搭）
 *                       ⇒ 交给 `lz2_kernel_init`（由 kernel_flow 接管生命周期）
 *
 * 没有 `switch (tag)`、没有 `LZ2_T_*`、没有节点字段访问、没有判定结果。
 *
 * ============================================================================
 * 存储
 * ============================================================================
 *
 * NATO 约束：装配产物存在**调用者拥有的** `lz2_obj_kernel` 里（不做静态存储）
 * ⇒ 可重入、可并发、无全局状态（P-51.1）。
 *
 * ⚠ `lz2_obj_kernel` **必须比 `lz2_kernel` 活得久**，且 `pool` 必须比它两者都活得久。
 */

/* ==== FLOW CONTRACT（I-3；判据 tools/check_flow_semantics.py / 规则见 design/kernel/LAYERS.md）====
 * FLOW obj_flow
 * 输入域     调用者拥有的 `lz2_obj_kernel *ok` 与未初始化的 `lz2_kernel *k`；`pool`（可为 NULL ⇒ 四个回调都回 MISSING）、`a`、Θ 的存储 `th_buf` 与两张表
 * 输出域     成功 ⇒ `ok->ready = 1` 且 `ok->env` 是完整 `lz2_env`；失败 ⇒ `ok->ready = 0`（不留半搭状态）；本文件**不产生** YES/NO/INC 判定
 * 失败方式   `ok == NULL` ⇒ `LZ_E_INTERNAL`；其余一律透传 `lz2_kernel_init` 的错误码（成功路径即 `LZ_OK`）。失败一律 `ok->ready = 0`，**无静默跳过**
 * 组合语义   pipeline（单遍、无补偿）—— 先由 env_adapter 装配 `lz2_env`，再交给 `lz2_kernel_init`；失败靠 `ready = 0` 而非回滚
 * 不变量     `ok` 必须比 `k` 活得久、`pool` 必须比 `ok` 与 `k` 都活得久；不做静态存储、无全局状态（P-51.1）；不引入任何新能力
 * ============================================================================================ */
#ifndef LZ2_OBJ_FLOW_H
#define LZ2_OBJ_FLOW_H

#include "env_adapter.h"
#include "kernel_flow.h"
#include "obj.h"

/* 装配产物：一个世代结构体 + 一个完整 `lz2_env`。**字段不对外开放**。 */
typedef struct lz2_obj_kernel {
    lz2_env_obj_ctx ctx;
    lz2_env         env;
    int             ready;
} lz2_obj_kernel;

/* 搭配完成后调用：把 `env` 交给总流程。
 *
 * 参数与 `lz2_kernel_init` 完全相同，只多了对象池与世代号。
 *
 * 失败 ⇒ `LZ_E_INTERNAL`（参数错）或透传 `lz2_kernel_init` 的错误码。
 * 失败时 `ok->ready == 0`，不会留下半搭完的状态供下次调用误用。 */
lz2_err lz2_obj_kernel_init(lz2_obj_kernel *ok, lz2_kernel *k, lz2_arena *a,
                            lz2_obj_pool *pool, void *th_buf,
                            lz2_term *th_types, uint32_t *th_names, uint32_t th_cap);

#endif /* LZ2_OBJ_FLOW_H */
