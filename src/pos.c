/* pos.c -- the polarity algebra: the sign an occurrence of a type variable carries.
 *
 * WHAT THIS MODULE DOES
 *
 *   Provides the three polarities an occurrence can have -- absent, positive, negative --
 *   and the three operations the strict-positivity judgement needs on them: `flip`, which
 *   negates a sign; `plus`, which combines two signs that describe the same position; and
 *   `times`, which combines two signs where one occurrence lies inside the other. It maps
 *   polarities to polarities and never looks at a term.
 *
 * WHY THE OPERATIONS ARE EXHAUSTIVE switch TABLES
 *
 *   A total function on a three-valued domain can be written as an admission chain ending
 *   in a fallback. That form has a failure mode no test reaches: a missing branch and a
 *   fallback that happens to return the intended value are indistinguishable on every
 *   input of the domain, so the missing branch produces a plausible answer instead of a
 *   diagnostic. Written as a table with no `default`, the same mistake becomes a compiler
 *   diagnostic under `-Wswitch`, and the project build raises that diagnostic to a
 *   failure with `-Werror=switch`.
 *
 *   The price is that the tables are longer than the chain they replace, and that a
 *   missing branch fails the build rather than a test. Both are accepted: a build failure
 *   appears at the change that causes it.
 *
 * WHAT IS GIVEN UP
 *
 *   The three operations are total on the three representable values and undefined on
 *   nothing else, because the enum type represents nothing else. A value produced by a
 *   cast is outside the domain, and the algebra does not reject it: `plus` and `times`
 *   answer ABSENT for such an operand, which is also a value they answer for well-formed
 *   input. The two cases therefore cannot be told apart from the result alone, and
 *   `lz2_pol_valid` exists so that a caller who may receive an out-of-range value can ask
 *   the question separately.
 *
 *   Returning the conservative polarity instead was rejected: it would let an out-of-range
 *   operand look like an ordinary negative occurrence, and the strict-positivity check
 *   would then reject a declaration for a reason that does not exist.
 *
 * WHAT THIS FILE DOES NOT DO
 *
 *   It does not decide whether a declaration is strictly positive, and it does not walk a
 *   term to find the positions a variable occupies. Both belong to the strict-positivity
 *   judgement, which calls into here for the arithmetic of signs and supplies the walking.
 */
#include "pos.h"

/* ------------------------------------------------------------------ */
/* 极性                                                               */
/* ------------------------------------------------------------------ */

/* 符号翻转：absent 保持不变，pos 与 neg 互换。
 *
 * 三个 case 全部列出，没有 default。漏掉一个 case 时 `-Wswitch` 报诊断，项目构建以
 * `-Werror=switch` 把它当作错误，因此"漏一个 case"不会以返回值的形态出现。
 *
 * 函数末尾的 return 只用于满足"控制流到达函数末尾必须有返回值"，在三个 case 穷尽时
 * 可以证明走不到。它不是兜底：若把它当作兜底，漏 case 就会静默通过。 */
lz2_pol lz2_pol_flip(lz2_pol p)
{
    switch (p) {
    case LZ2_POL_ABSENT: return LZ2_POL_ABSENT;
    case LZ2_POL_POS:    return LZ2_POL_NEG;
    case LZ2_POL_NEG:    return LZ2_POL_POS;
    }
    /* 不可达：三个 case 已穷尽 `lz2_pol`，漏一个就会在编译期被 `-Wswitch` 拦下。
     *
     * C 要求控制流到达函数末尾时一定有返回值，所以这里必须有出口。 */
    return LZ2_POL_ABSENT;
}

/* 同位置合成：两个符号描述同一位置时的合成结果，冲突（pos 与 neg 相遇）取 neg。
 *
 * 九个组合全部列出，与直接按规则写出的 if-链逐条对应：两个吸收情形
 * （absent ⊕ b = b、a ⊕ absent = a）、两个同号情形，以及四个冲突情形。
 *
 * 冲突取 neg 是保守方向：neg 表示变量在该位置以负出现，严格正性检查据此拒绝声明，
 * 因此冲突只会让检查多拒，不会让它接受本应拒绝的声明。
 *
 * 越界操作数先被判出：返回 absent 而不进入表，调用者经 `lz2_pol_valid` 可以知道
 * 该结果不承载语义。 */
lz2_pol lz2_pol_plus(lz2_pol a, lz2_pol b)
{
    if (!lz2_pol_valid(a) || !lz2_pol_valid(b)) {
        /* 越界：显式返回 absent，并让调用者去查 `lz2_pol_valid`。
         * 不静默当成 neg —— 那会掩盖缺陷。 */
        return LZ2_POL_ABSENT;
    }
    switch (a) {
    case LZ2_POL_ABSENT:
        return b;                                   /* Absent ⊕ b = b */
    case LZ2_POL_POS:
        switch (b) {
        case LZ2_POL_ABSENT: return a;              /* a ⊕ Absent = a */
        case LZ2_POL_POS:    return LZ2_POL_POS;    /* Pos ⊕ Pos = Pos */
        case LZ2_POL_NEG:    return LZ2_POL_NEG;    /* Pos ⊕ Neg = 冲突 ⇒ Neg */
        }
        return LZ2_POL_ABSENT;
    case LZ2_POL_NEG:
        switch (b) {
        case LZ2_POL_ABSENT: return a;              /* a ⊕ Absent = a */
        case LZ2_POL_POS:    return LZ2_POL_NEG;    /* Neg ⊕ Pos = 冲突 ⇒ Neg */
        case LZ2_POL_NEG:    return LZ2_POL_NEG;    /* Neg ⊕ Neg = Neg */
        }
        return LZ2_POL_ABSENT;
    }
    return LZ2_POL_ABSENT;
}

/* 嵌套合成：一个符号描述的变量出现在另一个符号所描述的位置内部。
 *
 * 九个组合全部列出：absent 两侧都吸收（任一操作数为 absent，结果即 absent），pos 保持
 * 右操作数，neg 把右操作数翻转，即
 *     pos ⊗ x = x,   neg ⊗ x = flip x,   absent ⊗ x = x ⊗ absent = absent。
 *
 * 越界操作数返回 absent，理由与 `lz2_pol_plus` 相同。 */
lz2_pol lz2_pol_times(lz2_pol a, lz2_pol b)
{
    if (!lz2_pol_valid(a) || !lz2_pol_valid(b)) {
        return LZ2_POL_ABSENT;
    }
    switch (a) {
    case LZ2_POL_ABSENT:
        return LZ2_POL_ABSENT;                      /* Absent ⊗ b = Absent */
    case LZ2_POL_POS:
        switch (b) {
        case LZ2_POL_ABSENT: return LZ2_POL_ABSENT; /* a ⊗ Absent = Absent */
        case LZ2_POL_POS:    return LZ2_POL_POS;    /* Pos ⊗ Pos = Pos */
        case LZ2_POL_NEG:    return LZ2_POL_NEG;    /* Pos ⊗ Neg = Neg */
        }
        return LZ2_POL_ABSENT;
    case LZ2_POL_NEG:
        switch (b) {
        case LZ2_POL_ABSENT: return LZ2_POL_ABSENT; /* a ⊗ Absent = Absent */
        case LZ2_POL_POS:    return LZ2_POL_NEG;    /* Neg ⊗ Pos = flip Pos = Neg */
        case LZ2_POL_NEG:    return LZ2_POL_POS;    /* Neg ⊗ Neg = flip Neg = Pos */
        }
        return LZ2_POL_ABSENT;
    }
    return LZ2_POL_ABSENT;
}

/* ------------------------------------------------------------------ */
/* 诊断用（不参与判定）                                                */
/* ------------------------------------------------------------------ */

/* 值是否落在枚举范围内（诊断用，不参与判定）。
 *
 * 枚举只有三个值，而类型不阻止别的整数经强转进来。若 `plus` / `times` 对越界值静默
 * 返回一个合法极性，越界输入会以"正常的负出现"的面貌继续流动，缺陷无从发现；把范围
 * 检查做成可调用的函数之后，调用者可以区分"结果是 neg"与"输入无意义"。 */
int lz2_pol_valid(lz2_pol p)
{
    switch (p) {
    case LZ2_POL_ABSENT: return 1;
    case LZ2_POL_POS:    return 1;
    case LZ2_POL_NEG:    return 1;
    }
    return 0;   /* 越界 ⇒ 0，不是 1 */
}

const char *lz2_pol_name(lz2_pol p)
{
    switch (p) {
    case LZ2_POL_ABSENT: return "ABSENT";
    case LZ2_POL_POS:    return "POS";
    case LZ2_POL_NEG:    return "NEG";
    }
    return "?";
}
