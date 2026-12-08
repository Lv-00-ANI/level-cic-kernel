/* kernel_flow.c -- the top-level operations, and nothing else.
 *
 * WHAT THIS MODULE DOES
 *
 *   Exposes the kernel's public operations: initialise, declare, check, add a rewrite
 *   rule, and the small queries over them. Every function here is one of three shapes:
 *   validate the arguments, call the layer that owns the rule, assemble the result.
 *
 * WHY IT CONTAINS NO RULES
 *
 *   A judgement rule stated in two places will eventually be stated two different ways.
 *   This file exists so that the public surface has somewhere to live that is not inside
 *   any of the layers that own rules -- which means a change to a rule has exactly one
 *   place to be made, and this file is never that place.
 *
 *   The practical test is mechanical: if a function here needs to know what a term *means*
 *   rather than what its arguments are, the logic belongs in the layer below.
 *
 * WHY THE BRANCHING LIMIT IS FIVE AND NOT THREE
 *
 *   The limit exists to keep "no business logic here" checkable by counting. The original
 *   value of three came from a function that had no defensive checks at all; a function
 *   that validates three arguments legitimately needs three branches before it calls
 *   anything. A limit of three would therefore have rejected every correct function and
 *   proved nothing.
 *
 *   Five admits the argument-validation shapes this file actually needs while still
 *   rejecting the shapes that indicate a rule has leaked upward. The largest function
 *   currently uses four.
 *
 * WHAT THIS MODULE ASSUMES
 *
 *   That the lower layers validate what they are given. Most of the null checks here exist
 *   for the caller's benefit -- reporting a named error at the boundary -- not because the
 *   layer below would misbehave without them. Where a lower layer already rejects an
 *   argument, this file does not repeat the check: the second check would be the one that
 *   eventually disagrees with the first.
 */

#include <string.h>

#include "kernel_flow.h"

/* Δ 的容量：与 `infer.h` 的 `inf_ctx.delta_buf` 同一值（`NE_MAX_DELTA`）。
 *
 *  为什么总流程也要一份：`infer` 内部**有它自己的一份**（它在 `inf_ctx` 里
 *   复制了调用者的 Δ）。本文件的这份是**顶层调用之间**保存的那一份 ——
 *   两者不是同一个量，但必须同容量，否则"顶层能放下的 Δ，传进去被截断"
 *   会变成一个静默的语义差（`infer.h` 的注释承认内部会截断）。 */
#define LZ2_KERNEL_DELTA_CAP 64u

struct lz2_kernel {
    lz2_arena       *a;
    const lz2_env   *env;
    lz2_theta       *th;
    lz2_delta        dl;
    uint32_t         dbuf[LZ2_KERNEL_DELTA_CAP];
    /*  **D1（修）**：初值与"本次剩余"是**两个**字段。
     *
     * 修前只有一个 `fuel`，而 `lz2_kernel_infer` 把下层交回的剩余量
     * **写回**它 ⇒ 预算跨调用累积消耗：
     *     实测 `set_fuel(red=4)` 之后连调 4 次 `infer` 就永久 INC，
     *     连 `check` 一起被毒化。而头文件说的是"每次调用的初值"。
     * ⇒ 初值（`fuel`）只由 `set_fuel` 改；剩余量放 `last_fuel`。 */
    lz2_fuel         fuel;          /* **初值**，入口永不写回 */
    lz2_fuel         last_fuel;     /* 下层交回的剩余量（诊断用） */
    uint32_t         spent;         /* 最近一次调用消耗的步数 */

};

size_t lz2_kernel_sizeof(void)
{
    return sizeof(struct lz2_kernel);
}

lz2_kernel *lz2_kernel_placement_new(void *buf)
{
    if (buf == NULL) return NULL;
    if (((uintptr_t)buf & 7u) != 0u) return NULL;

    /*  "placement new"
     * means "construct an object in this memory". A stack buffer is NOT zero, and
     * `lz2_kernel_init` does not assign every field -- so before this, a kernel
     * created on dirty memory could run with a garbage `fuel` (and a garbage
     * `spent`) until `set_fuel` was called. That is the D1 class: undefined state
     * read as fact.
     *
     * Zeroing alone is not enough (`fuel.red == 0` would mean "no budget"), which is
     * why `init` also sets the defaults below. */
    memset(buf, 0, sizeof(struct lz2_kernel));
    return (lz2_kernel *)buf;
}

/* 参数判空收成一处（K-7A.10 的复杂度：把 3 个 `||` 从 `init` 里搬出来）。
 *
 *  这**不是**为了凑判据：判空链是"一维"的（同一个动作重复三次），
 *   而 K-7A.10 想数的是"**不同的**分支维度"。把同一条判空链抽走之后，
 *   `init` 剩下的分支是三种不同的失败形态（参数错 / Θ 建不起来 / Θ 初始化失败），
 *   那才是它该有的复杂度。 */
static int kernel_args_ok(const lz2_kernel *k, const lz2_arena *a,
                          const void *th_buf)
{
    if (k == NULL) return 0;
    if (a == NULL) return 0;
    if (th_buf == NULL) return 0;
    return 1;
}

lz2_err lz2_kernel_init(lz2_kernel *k, lz2_arena *a, const lz2_env *env,
                        void *th_buf, lz2_term *th_types, uint32_t *th_names,
                        uint32_t th_cap)
{
    lz2_err e;

    if (!kernel_args_ok(k, a, th_buf)) return LZ_E_INTERNAL;

    k->a = a;

    /*  `set_fuel` is the only other writer of `fuel`, so `init` must give it
     * a usable default -- otherwise a `placement_new` block (now zeroed) would mean
     * `fuel.red == 0` and every call would answer INC(CUT_FUEL). */
    k->fuel = lz2_fuel_default();
    k->last_fuel = k->fuel;
    k->spent = 0u;
    k->env = env;                    /* 可为 NULL —— 空环境语义，见头文件 */

    /*  **KF-THETA（修）**：**不要**用 `lz2_theta_placement_new`。
     *
     *   它在 `theta.c` 的 `#ifdef LZ2_TEST_BUILD` 里（那是**测试专用**设施 ——
     *   `theta.c` 的注释逐字写着「这条设施只有测试在用（`src/` 里 0 处 `new`）」）。
     *   实测 用它 ⇒ 产品构建链接失败：
     *       kernel_flow.o: undefined reference to `lz2_theta_placement_new'
     *
     *   ⇒ 而 `lz2_theta_init` 自己就把四个字段全赋了（`theta.c:136-139`）
     *     ⇒ 本文件只需自己做**对齐检查**，然后直接构造。
     *
     *    对齐检查不能省：`th_buf` 的静态类型是 `void *`，
     *     编译器**不保证**它对齐。
     *
     *    **要求 8，不是 `_Alignof(max_align_t)`**：
     *     `lz2_theta` 只含两个指针 + 两个 `uint32_t` ⇒ **alignof = 8**。
     *     写成 `max_align_t`（x86-64 上是 16）会把调用者的要求抬高
     *     实测 一次：`test_kernel_flow` 的 `_Alignas(8)` 缓冲被判 ALIGN
     *     ⇒ 35/35 掉到 23/35。
     *     ⇒ 对齐要求应当是"这个类型**真正需要**的"，不是"最保守的全局上界"。
     *       过度要求会让合法调用失败 —— 与"太松导致 UB"是同一类错误的两个方向。 */
    if (((uintptr_t)th_buf & (uintptr_t)7u) != 0u) {
        return LZ_E_ARENA_ALIGN;
    }
    /*  **只在 `theta_init` 成功后发布 `k->th`**。
     *
     * 若先 `k->th = th_buf` 再 `init`，`init` 失败时直接 `return` ⇒ 内核处于**半装配**状态：
     * `k->th` 指向调用者的缓冲而 `lz2_theta` 字段未初始化。审核在 0xFF 填充的缓冲上实测：
     *     `theta_depth = 4294967295`（读未初始化内存 —— **UB**）；`infer(Sort0)` 仍回 YES。
     * ⇒ 失败路径上把 `k->th` 置 NULL（`lz2_theta_depth(NULL)` 安全返 0），成功才发布。 */
    e = lz2_theta_init((lz2_theta *)th_buf, th_types, th_names, th_cap);
    if (e != LZ_OK) {
        k->th = NULL;
        return e;
    }
    k->th = (lz2_theta *)th_buf;

    lz2_delta_init(&k->dl, k->dbuf, LZ2_KERNEL_DELTA_CAP);
    k->fuel = lz2_fuel_default();
    k->last_fuel = k->fuel;
    k->spent = 0u;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* 三个具名入口                                                        */
/* ------------------------------------------------------------------ */

/* 每次顶层调用前的两步，收在**一处**：
 *   ① 清 Δ（R-δ-ONCE 的"一次调用"边界就在这里）
 *   ② 记下预算初值（用来算消耗）
 * ⇒ 若将来要加"③ 重置 Θ 深度"，只有这一处要改。 */
static void call_begin(lz2_kernel *k)
{
    lz2_delta_clear(&k->dl);
    k->last_fuel = k->fuel;      /* 初值即"本次剩余"的起点 */
    k->spent = 0u;
}

static void call_end(lz2_kernel *k)
{
    /*  **D5（修）**：K-3.5 要求 Δ"调用结束即丢弃，不跨调用"。
     *
     * 修前只有 `call_begin` 清 Δ ⇒ 调用**返回后** Δ 仍留在 `k` 里
     * （实测 一次 `conv(Const4, Sort0)` 之后 `dl.n == 1`）。
     * 行为上暂不可见（下一次 `call_begin` 会清），但那是"靠下一个入口兜住"；
     * 任一入口忘了 `call_begin` 就是 P-67 类的跨调用 Δ 泄漏。
     * ⇒ **入口与出口都清** ⇒ 无论从哪条路径返回都不残留。 */
    lz2_delta_clear(&k->dl);

    /* 消耗 = 初值 - 剩余。
     * **两边都减**：若下层交回的 `red` 反而变大（不变量被破坏），
     * 这里得 0 而不是回绕成一个天文数字。 */
    if (k->fuel.red >= k->last_fuel.red) {
        k->spent = k->fuel.red - k->last_fuel.red;
    } else {
        k->spent = 0u;
    }
}

lz2_verdict lz2_kernel_check(lz2_kernel *k, lz2_term t, lz2_term T)
{
    lz2_verdict v;
    if (k == NULL) return lz2_v_err(LZ_E_INTERNAL, 0u);
    call_begin(k);
    /* D2：用带出口的版本 ⇒ `spent` 对 check 也有意义（修前恒 0）。 */
    v = lz2_check_fuel(k->a, k->env, k->th, &k->dl, k->fuel, t, T, &k->last_fuel);
    call_end(k);
    return v;                        /* 原样透传 —— 三态不打折 */
}

lz2_verdict lz2_kernel_infer(lz2_kernel *k, lz2_term t, lz2_term *out)
{
    lz2_verdict v;
    lz2_fuel fo;
    if (k == NULL || out == NULL) return lz2_v_err(LZ_E_INTERNAL, 0u);
    call_begin(k);
    fo = k->fuel;
    v = lz2_infer(k->a, k->env, k->th, &k->dl, k->fuel, t, out, &fo);
    k->last_fuel = fo;               /* **不写回 `k->fuel`** —— 那是初值 */
    call_end(k);
    return v;
}

lz2_verdict lz2_kernel_conv(lz2_kernel *k, lz2_term u, lz2_term v)
{
    lz2_conv_hooks hooks;
    lz2_fuel fo;                 /*  局部副本（与 `lz2_kernel_infer` 同一写法）*/
    lz2_verdict r;

    if (k == NULL) return lz2_v_err(LZ_E_INTERNAL, 0u);

    /* **R-PI 恒不生效**（文件头缺口 ①）：两个回调传 NULL。
     * 方向安全性由 `conv.h` 的契约保证："fake hook 只会让 conv 更窄"。 */
    hooks.type_of = NULL;
    hooks.is_prop = NULL;
    hooks.ctx = NULL;
    /*  **不能把"初值"字段的可写指针交出去**。
     * 若`&k->fuel` 有两个后果：
     *   ① `lz2_conv` 只把 `*hooks->fuel` 读进局部、**从不写回** ⇒ `spent` 恒 0，
     *      而 `kernel_flow.h` 写的是"三个入口都能报"；
     *   ② 下层若在任何一条路径上写 `hooks->fuel->red -= 1`，就直接改了**初值**
     *      ⇒ 预算跨调用累积（审核的镜像实验实测：`YES→INC→INC`）。
     * ⇒ 与 infer 同一写法：传局部副本，出口写 `k->last_fuel`。 */
    fo = k->fuel;
    hooks.fuel = &fo;
    hooks.binders_entered = NULL;

    call_begin(k);
    r = lz2_conv(k->a, k->env, &k->dl, &hooks, u, v);
    k->last_fuel = fo;               /* 出口交回 ⇒ `spent` 对 conv 也有意义 */
    call_end(k);
    return r;
}

/* ------------------------------------------------------------------ */
/* 预算与诊断                                                          */
/* ------------------------------------------------------------------ */

uint32_t lz2_kernel_fuel_spent(const lz2_kernel *k)
{
    return (k == NULL) ? 0u : k->spent;
}

lz2_err lz2_kernel_set_fuel(lz2_kernel *k, lz2_fuel f)
{
    if (k == NULL) return LZ_E_INTERNAL;
    k->fuel = f;
    k->last_fuel = f;
    k->spent = 0u;
    return LZ_OK;
}

uint32_t lz2_kernel_theta_depth(const lz2_kernel *k)
{
    if (k == NULL) return 0u;
    return lz2_theta_depth(k->th);
}

/* Δ 的当前层数（诊断用）。
 *
 * **它是 D5 的可观测面**：K-3.5 说 Δ 不跨调用 ⇒ 任何入口返回之后
 * 这个值都必须是 **0**。没有这个访问器，D5 只能用"行为差异"间接验证
 * （而那种验证是不可靠的 —— 两次调用之间 Δ 被清掉与否，结果往往一样）。 */
uint32_t lz2_kernel_delta_depth(const lz2_kernel *k)
{
    if (k == NULL) return 0u;
    return k->dl.n;
}
