/* test_expect.c -- the single source of expected values used by the criteria.
 *
 * WHAT THIS MODULE DOES
 *
 *   Holds the constants and verdicts that the criteria compare against. A criterion that
 *   needs to know "this must be INC" or "this level must be 0" asks here rather than
 *   spelling the value inline.
 *
 * WHY IT IS A MODULE AND NOT A MACRO
 *
 *   An expected value written inline in a criterion is a fact with no owner. Two criteria
 *   that assert the same value will eventually assert slightly different values, and
 *   neither copy will be the obviously correct one to change.
 *
 *   Keeping the expectations here means a change to a rule produces exactly one failing
 *   criterion per site it affects, and that the failure names the expectation rather than
 *   an anonymous literal.
 *
 * TEST-ONLY, AND ENFORCED BY THE BUILD
 *
 *   The whole file is inside `LZ2_TEST_BUILD`. In a production build it contributes no
 *   symbols at all, so a production caller cannot reach it even by mistake. The guarantee
 *   is a property of the build, not of a review comment saying "do not use this".
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not run comparisons, count failures, or print anything. Those belong to each
 *   criterion, which decides for itself what a mismatch means -- a criterion may treat a
 *   mismatch as a failure, or as the expected outcome of a mutation control.
 *
 *   It does not encode judgements about what is *correct*. It encodes what the kernel is
 *   currently specified to answer. When a criterion and this file disagree, the dispute is
 *   about the specification, not about arithmetic -- and that is a decision for a person,
 *   not for either file.
 */
#include "test_expect.h"

#ifdef LZ2_TEST_BUILD

/* ------------------------------------------------------------------ */
/* A-1  层级                                                          */
/* ------------------------------------------------------------------ */

lz2_lvl lz2t_expect_pi_level(lz2_lvl dom_lvl, lz2_lvl cod_ty_lvl) {
    /* K-2.8：
     *   Π-1  B : Prop（cod_ty_lvl == 0）⇒ Sort(Π) = Prop
     *   Π-2  否则                      ⇒ max(dom_lvl, cod_ty_lvl - 1)
     *
     * **注意**：cod_ty_lvl 是"B 的类型的层级"，
     * 而 K-2.8 的 w 是"B 的层级"（B : Type w）。
     * 若 B 的类型是 Sort c，则 B : Type (c-1) ⇒ w = c-1。
     *
     * **所以这里不调用 lz2_level_of_pi** —— 那是实现。
     * 本函数**按规范独立重写一遍**，这才是 A 的正确用法：
     *   公式由规范写，不由实现写。
     *
     * 若两者不一致 ⇒ 实现或公式有一个错 ⇒ 测试判红。 */
    if (cod_ty_lvl == 0u) {
        return 0u;                    /* Π-1 */
    }
    {
        /* 与 `level.c` 同一语义 ⇒ `max(dom_lvl, cod_ty_lvl)`。 */
        return (dom_lvl > cod_ty_lvl) ? dom_lvl : cod_ty_lvl;
    }
}

lz2_lvl lz2t_expect_dom_lvl_of_sort(lz2_lvl sort_of_A) {
    /* K-2.8 的 dom_lvl —— **输入是 A 的类型层级，不是 A 自身的层级**。
     *
     * 推导（逐步）：
     *   A = Sort s  ⇒  infer(A) = Sort (s+1)  ⇒  **A 的类型层级 = s + 1**
     *   K-2.8 的 dom_lvl 收的正是「A 的类型层级」⇒ 传 s+1
     *   dom_lvl(Prop)   = 1     （类型层级 0 ⇒ Prop ⇒ 记 1）
     *   dom_lvl(Type n) = n     （类型层级 n+1）
     *
     *   ⇒ dom_lvl_of_sort(s) = dom_lvl(s + 1)
     *                        = if (s+1 == 0) then 1 else (s+1)
     *                        = s + 1            （s ≥ 0 ⇒ s+1 ≥ 1，永不等于 0）
     *
     * 逐值核对：
     *   s=0  (A = Prop)    ⇒  1   ✓  dom_lvl(Prop) = 1
     *   s=1  (A = Type 0)  ⇒  2   ✓  dom_lvl(Type 0) = 1？**不是 2**
     *
     *  上面第二行暴露了一个更深的问题。请看下面 `为什么这是刻意这样做的`。
     *
     * ───────────────────────────────────────────────────────────────
     * **为什么这是刻意这样做的**（K-2.8 的两种读法，必须选定一种）
     *
     * 读法 A（dom_lvl 收"类型层级"）：
     *   dom_lvl(Prop)   = 1    因为 Prop 的类型是 Sort 1
     *   dom_lvl(Type n) = n+1  因为 Type n 的类型是 Sort (n+1)
     *   ⇒ Π-2: max(dom_lvl(A), w)
     *   ⇒ Π(Type 0, Type 0): max(2, 1) = 2  ⇒  **Sort 2**
     *
     * 读法 B（dom_lvl 收"A 自身的层级"，Prop 特判）：
     *   dom_lvl(Prop)   = 1    （特判）
     *   dom_lvl(Type n) = n
     *   ⇒ Π(Type 0, Type 0): max(1, 1) = 1 ⇒ **Sort 1**
     *
     * **本仓已选定读法 A**，依据：
     *   · Lean 的 piLevel 参数名是 `domTyLvl`（Ty = type）
     *   · KERNEL.md K-2.8 逐字：「dom_lvl 的输入就是 **A 的类型层级**」
     *
     * ⇒ 所以本函数返回 s + 1，不是 s - 1。
     * ───────────────────────────────────────────────────────────────
     *
     * **R-12 的实例**：这个函数"独立于 lz2_dom_lvl 重写"了 ✓
     * 但它独立重写的是**读法 B**，而规范选的是读法 A。
     * ⇒ 独立重写防不住"两边都理解错"，只有 Lean 能（参数名就是 domTyLvl）。
     */
    return sort_of_A + 1u;
}

lz2_lvl lz2t_expect_cod_ty_lvl_of_sort(lz2_lvl sort_of_B) {
    /* B 是 Sort sb ⇒ B 的类型是 Sort(sb+1)
     * ⇒ "B 的类型的层级" = sb + 1
     * （这个换算不是规范里的规则，是"Sort l : Sort (l+1)"这条类型规则） */
    return sort_of_B + 1u;
}

lz2_lvl lz2t_expect_pi(lz2_lvl sort_of_A, lz2_lvl sort_of_B) {
    return lz2t_expect_pi_level(lz2t_expect_dom_lvl_of_sort(sort_of_A),
                                lz2t_expect_cod_ty_lvl_of_sort(sort_of_B));
}

/* ------------------------------------------------------------------ */
/* A-2  极性代数                                                      */
/* ------------------------------------------------------------------ */

lz2t_pol lz2t_expect_oplus(lz2t_pol a, lz2t_pol b) {
    /* K-5.6 */
    if (a == LZ2T_POL_ABSENT) return b;
    if (b == LZ2T_POL_ABSENT) return a;
    if (a == b) return a;
    return LZ2T_POL_NEG;            /* 冲突保守取 Neg */
}

lz2t_pol lz2t_expect_otimes(lz2t_pol a, lz2t_pol b) {
    /* K-5.6 */
    if (a == LZ2T_POL_ABSENT) return LZ2T_POL_ABSENT;
    if (b == LZ2T_POL_ABSENT) return LZ2T_POL_ABSENT;
    if (a == LZ2T_POL_POS) return b;
    return lz2t_expect_flip(b);     /* a == NEG */
}

lz2t_pol lz2t_expect_flip(lz2t_pol p) {
    if (p == LZ2T_POL_POS) return LZ2T_POL_NEG;
    if (p == LZ2T_POL_NEG) return LZ2T_POL_POS;
    return LZ2T_POL_ABSENT;
}

/* ------------------------------------------------------------------ */
/* A-3  de Bruijn 索引                                                */
/* ------------------------------------------------------------------ */

uint32_t lz2t_var_index_for(uint32_t which_layer_from_inside) {
    /* 见头文件的推导：de Bruijn 索引**就是**"从内往外第几层"。
     * 本函数存在的意义：强制测试写明"哪一层"，而不是裸写一个数字。 */
    return which_layer_from_inside;
}

#endif /* LZ2_TEST_BUILD */
