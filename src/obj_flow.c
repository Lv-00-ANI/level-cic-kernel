#include "obj_flow.h"

lz2_err lz2_obj_kernel_init(lz2_obj_kernel *ok, lz2_kernel *k, lz2_arena *a,
                            lz2_obj_pool *pool, void *th_buf,
                            lz2_term *th_types, uint32_t *th_names, uint32_t th_cap)
{
    lz2_err e;

    /* 只检本函数**自己要写**的那个指针。
     * `k`/`a`/`th_buf` 已经由 `lz2_kernel_init` 自己校验（`kernel_args_ok`）；
     * `pool == NULL` 在适配器侧是**安全的**（四个回调都回 `MISSING`）。
     * ⇒ 重复检查只会抬高圈复杂度（本仓上限 5），不增任何保障。 */
    if (ok == NULL) return LZ_E_INTERNAL;
    ok->ready = 0;

    /* 唯一装配点：池 + arena（世代号由 arena 自己持有）⇒ 完整 `lz2_env`。 */
    lz2_env_obj_ctx_init(&ok->ctx, pool, a);
    lz2_env_from_obj(&ok->ctx, &ok->env);

    e = lz2_kernel_init(k, a, &ok->env, th_buf, th_types, th_names, th_cap);
    if (e != LZ_OK) return e;

    ok->ready = 1;
    return LZ_OK;
}
