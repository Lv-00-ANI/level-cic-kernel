/* LevelZero 内核 v2 · 极性代数（公开接口）
 *
 * 对照物：design/kernel/lean-spec/Positivity.lean §1
 * 条文：K-5.6（极性的合成）、K-5.7（代数律）
 *
 * ============================================================================
 * 这个模块的边界（R-INV）
 * ============================================================================
 * **极性判定只读签名，不读体。**
 *
 *   ⇒ 本头文件里**没有** Env / arena / whnf 的任何类型
 *   ⇒ 反过来说："想在这里做 δ 展开"在类型上就写不出来
 *
 * 本文件只提供**代数部分**（flip / plus / times）。
 * `sp` 的判定在下一个文件（`posjudge.h`），它依赖 `term`。
 */
#ifndef LZ2_POS_H
#define LZ2_POS_H

/* 极性：类型变量在某个位置的三种出现方式。
 *
 * 与 Lean 的 `inductive Pol where | absent | pos | neg` 一一对应。
 *
 * **注意**：这里**没有**第四个值（比如 `UNKNOWN` / `ERROR`）。
 * 理由：K-5.2 的 SP-5 说"其余 ⟹ Neg"，所以任何情形都有值。
 * ⇒ 若将来需要第四态，那是**规格变更**，不是实现细节。 */
typedef enum {
    LZ2_POL_ABSENT = 0,   /* 不出现 */
    LZ2_POL_POS    = 1,   /* 正出现 */
    LZ2_POL_NEG    = 2    /* 负出现 */
} lz2_pol;

/* 极性翻转（对合：flip(flip p) == p，见 T-P-6）。
 *
 * Lean: `def Pol.flip : Pol → Pol` */
lz2_pol lz2_pol_flip(lz2_pol p);

/* 同位置合成 ⊕（K-5.6）。
 *
 *   Absent ⊕ b = b
 *   a ⊕ Absent = a
 *   Pos ⊕ Pos  = Pos
 *   Neg ⊕ Neg  = Neg
 *   Pos ⊕ Neg  = **Neg**（冲突取负，保守）
 *   Neg ⊕ Pos  = **Neg**
 *
 * Lean: `def Pol.plus : Pol → Pol → Pol` */
lz2_pol lz2_pol_plus(lz2_pol a, lz2_pol b);

/* 嵌套合成 ⊗（K-5.6）。
 *
 *   Absent ⊗ b = Absent
 *   a ⊗ Absent = Absent
 *   Pos ⊗ b    = b
 *   Neg ⊗ b    = flip b
 *
 * Lean: `def Pol.times : Pol → Pol → Pol` */
lz2_pol lz2_pol_times(lz2_pol a, lz2_pol b);

/* 值是否在枚举范围内（诊断用，不参与判定）。 */
int lz2_pol_valid(lz2_pol p);

/* 名字（诊断用）。 */
const char *lz2_pol_name(lz2_pol p);

#endif /* LZ2_POS_H */
