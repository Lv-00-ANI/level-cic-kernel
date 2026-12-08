/* LevelZero 内核 v2 · 显式栈的**容量判据**（全内核唯一写法）
 *
 * ============================================================================
 * ★ 为什么这里不定义任何数值常量
 * ============================================================================
 *
 * 本文件只提供**函数**（`static inline`），常量仍集中在 `config/limits.h`。
 * 理由与 `config.h` 相同：`-Wswitch` 要求枚举在头里完整，
 * 而数值常量必须集中 —— 判据 `tools/check_dup.py` 的
 * 「全部可调常量在 config/limits.h」守着。
 *
 * ============================================================================
 * ★ 收敛了什么（A / MERGE-STACK）
 * ============================================================================
 *
 * 之前"还剩几个槽"这个判断在 `src/kernel2` 里有 **12 处**、**两个方向**：
 *
 *   need 型（"还能再压 need 个吗"）
 *     term.c:534      sp >= cap
 *     term.c:569      sp + 2u > cap
 *     term.c:639      sp + 2u > cap
 *     posjudge.c:182  sp + 2u > (uint32_t)LZ2_MAX_STRUCT_DEPTH
 *     posjudge.c:507  *sp + 1u > cap
 *     posjudge.c:521  *sp + 3u > cap
 *     posjudge.c:546  *sp + 1u + na > cap
 *     posjudge.c:678  sp + 1u > (uint32_t)SP_CAP
 *
 *   full 型（"已经到顶了吗" = need 0）
 *     rewrite.c:73    s->sp >= LZ2_MAX_STRUCT_DEPTH * LZ2_FRAMES_PER_LEVEL
 *     rewrite.c:76    s->sp >= (uint32_t)(sizeof s->stk / sizeof s->stk[0])
 *     rewrite.c:91    s->rp >= (uint32_t)(sizeof s->res / sizeof s->res[0])
 *     posjudge.c 12 处  rp >= (uint32_t)SP_CAP
 *
 * 它们是**同一个量的两个读数**，只是"要几个"不同 ⇒ "要几个"是**参数**。
 * 统一成下面两个函数之后，`grep ' > cap'` / `grep '>= SP_CAP'` 应当归零
 * （登记在 DUP-AUDIT）。
 *
 * ## ⚠ **禁止**把 `need` 型改写成 `cap - used < need`
 *
 * 两者在**无符号**下不等价：
 *
 *     used <= cap 时        used + need <= cap   <=>   cap - used >= need     （等价）
 *     used >  cap（已越界） cap - used 回绕成**巨大值**
 *                           ⇒ `cap - used < need` 判成**假**
 *                           ⇒ 结论是"还够" ⇒ **放行一次越界写**
 *
 * 而本仓的 `used + need` 在 `used <= cap`、`need <= 3` 时最大为 `cap + 3`，
 * 距 `UINT32_MAX` 有 40 亿的余量 ⇒ **不可能回绕**。
 * ⇒ 统一时**保持加法形式**，只把 `need` 参数化。这是本文件存在的全部理由。
 *
 * ## ⚠ 为什么 `occurs_free` 用 1×D 而其它用 2×D —— **不是笔误**
 *
 * 实测（`work/merge_stack/measure_occ.py`）：lam 链 n 层，sp 峰值**严格 = n + 1**
 *
 *     n=100 ⇒ peak=101 (1.010)
 *     n=500 ⇒ peak=501 (1.002)
 *     n=700 ⇒ peak=701 (1.001)
 *
 * ⇒ `occurs_free` 每层只需 **1** 个槽（它一次只追一个子项）
 * ⇒ 而 `struct_eq` / `rewrite` / `lz2_sp` 每层需要 **2–3** 个（要同时持有两个子项）
 *
 * ⇒ 所以"1024 层"在不同遍历里含义不同是**必然的**，不是缺陷。
 *   真正的缺陷是：**"每层几个槽"这个事实没有在类型上表达**
 *   （应当在 scratch 里由调用者声明，而不是各函数自带常量）。
 *   ⇒ 这正是 B（`lz2_sp` 的 scratch 化）要做的事。
 *
 * ## ⚠ 本文件**不**改任何容量常量
 *
 * 改容量 = 改可达深度 = **改行为**。A 只统一**判据的写法**，不碰数值。
 */
#ifndef LZ2_STACKCAP_H
#define LZ2_STACKCAP_H

#include "config.h"

#include <stdint.h>

/* 还能再压 `need` 个吗？
 *
 *   `used`  当前已占用的槽数（<= `cap`，越界即前置条件破坏）
 *   `need`  本次还要压几个（1 / 2 / 3 / 1+na …）
 *   `cap`   容量
 *   ⇒ 返回 1 = 够；0 = 不够（调用者必须转成 `LZ_E_DEPTH_EXCEEDED` 或它自己的保守值） */
static inline int lz2_rem_ok(uint32_t used, uint32_t need, uint32_t cap)
{
    /* ★★ **R628（审核 #626）**：**防回绕式**。旧式 `used + need <= cap` 在 uint32 上会回绕
     * （`used=0xFFFFFFF0, need=0x20` 得 **1 = 够**，而正确答案是不够）—— H3"容量折成成功"。 */
    return (used <= cap) && (need <= cap - used);
}

/* 不够了吗？—— `lz2_rem_ok` 的**补**。
 *
 * ⚠ 两者的边界**互补**（`<=` 与 `>`）。不要把一个写成 `!(另一个)` 之外的代数变形。 */
static inline int lz2_rem_short(uint32_t used, uint32_t need, uint32_t cap)
{
    /* R628：取补由构造保证 ⇒ 两者不可能分头写对。 */
    return !lz2_rem_ok(used, need, cap);
}

#endif /* LZ2_STACKCAP_H */
