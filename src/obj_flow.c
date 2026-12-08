/* obj_flow.c -- the one place where a pool, an arena and a kernel are joined.
 *
 * WHAT THIS MODULE DOES
 *
 *   Assembles the three things a running kernel needs into one structure: the object pool
 *   that supplies constants, the term arena that holds them, and the kernel state itself.
 *   It builds the environment callbacks over the pool and hands the result to the kernel
 *   initializer.
 *
 * WHY IT IS SO SMALL
 *
 *   Because the assembly is the whole point and the assembly is short. Every extra line
 *   here would be a decision made outside the modules that own the corresponding rule:
 *   the pool decides how constants are stored, the adapter decides how they are read, and
 *   the kernel decides when a term is well typed. This file only connects them.
 *
 *   A larger version of this file would be a sign that one of those three had started
 *   leaking its decisions upward.
 *
 * IT CHECKS ONLY WHAT IT WRITES
 *
 *   The single null check is on the output structure, because that is the only pointer this
 *   function writes through. The other arguments are validated by the initializers they are
 *   passed to, and a null pool is a supported configuration: the adapter answers "missing"
 *   for every lookup, which is a coherent environment in which every constant is opaque.
 *
 *   Re-checking them here would raise the branching factor without adding any guarantee --
 *   the checks would be testing the same condition twice, and the second test is what would
 *   eventually disagree with the first.
 *
 * `ready` IS SET LAST
 *
 *   The flag means "every step of the assembly succeeded". Setting it before the last step
 *   would publish a structure that cannot yet be used, and a caller that observed it in
 *   that window would have no way to tell.
 */
#include "obj_flow.h"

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
