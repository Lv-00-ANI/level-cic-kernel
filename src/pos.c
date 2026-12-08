/* LevelZero 内核 v2 · 极性代数（pos 模块）
 *
 * ============================================================================
 * 对照物
 * ============================================================================
 *   Lean 规范：design/kernel/lean-spec/Positivity.lean
 *              §1 的 Pol / Pol.flip / Pol.plus / Pol.times
 *   条文：K-5.2（SP 的四条规则）、K-5.6（极性的合成）
 *
 * ============================================================================
 * 为什么用 switch 而不是 if-链（P-10 的对策，本轮实测有效）
 * ============================================================================
 * P-10：值域小的全函数，测试覆盖不了分支结构。
 *
 *   实测：`plus` / `times` 有 9 条组合对拍，全绿。
 *         但「漏掉两处 return ABSENT」这个错法，9 条组合**一条都测不出**
 *         （兜底 `return ABSENT` 恰好给对值）。
 *
 *   根因：值域只有 3 个值 ⇒ 非法输入不可表达 ⇒
 *         "漏一条分支"与"兜底返回"在很多输入上不可区分。
 *
 *   对策：**用编译器的 `-Wswitch` 替代测试覆盖。**
 *         `-Wswitch` 会在 switch 未覆盖所有枚举值时报警。
 *
 * ⇒ **构建用 `-Wswitch -Werror=switch`**，
 *   于是"漏一个 case"从"测试测不出"变成"**编译不过**"。
 *
 *   这是本项目第一次用「编译器检查」替代「测试覆盖」。
 *
 * ============================================================================
 * 一个必须说清的代价（诚实项）
 * ============================================================================
 * Lean 侧 `Pol.plus` 是"从上到下第一个匹配"的 **if-链，有兜底**：
 *
 *     | .absent, b => b
 *     | a, .absent => a
 *     | .pos, .pos => .pos
 *     | .neg, .neg => .neg
 *     | _, _       => .neg          ← 兜底
 *
 * C 侧用 switch **没有兜底**（这正是 `-Wswitch` 要的），
 * 而是把 3×3 = 9 个组合**全部列出**。
 *
 * ⇒ 两边的**表达形式**不同（规则+兜底 vs 穷举表），
 *   但在枚举值域内**结果相同** ⇒ 对拍仍然有效。
 *   等价性由 9 条对拍（`pol_plus_*` / `pol_times_*`）逐条钉住。
 *
 * 若有越界值传入：
 *   Lean 侧不可能发生（类型系统保证）
 *   C 侧由 `lz2_pol_valid` 显式检查
 */
#include "pos.h"

/* ------------------------------------------------------------------ */
/* 极性                                                               */
/* ------------------------------------------------------------------ */

/* Lean（Positivity.lean:42-45）：
 *
 *   def Pol.flip : Pol → Pol
 *     | .absent => .absent
 *     | .pos    => .neg
 *     | .neg    => .pos
 *
 * **switch 无 default** ⇒ `-Wswitch` 保证三个 case 全在。
 */
lz2_pol lz2_pol_flip(lz2_pol p)
{
    switch (p) {
    case LZ2_POL_ABSENT: return LZ2_POL_ABSENT;
    case LZ2_POL_POS:    return LZ2_POL_NEG;
    case LZ2_POL_NEG:    return LZ2_POL_POS;
    }
    /* 不可达：-Wswitch 保证上面三个 case 穷尽 `lz2_pol`。
     *
     * 但 C 要求有返回值，所以这里必须有个出口。
     * **不是兜底语义** —— 兜底会让"漏 case"静默通过，
     * 而这里漏 case 会让 `-Wswitch` **编译失败**，走不到这一行。 */
    return LZ2_POL_ABSENT;
}

/* Lean（Positivity.lean:48-53）：
 *
 *   def Pol.plus : Pol → Pol → Pol
 *     | .absent, b  => b
 *     | a, .absent  => a
 *     | .pos, .pos  => .pos
 *     | .neg, .neg  => .neg
 *     | _, _        => .neg      -- 冲突 ⇒ 取 neg
 *
 * C 侧是 3×3 的**全枚举**（9 个 case）。
 */
lz2_pol lz2_pol_plus(lz2_pol a, lz2_pol b)
{
    if (!lz2_pol_valid(a) || !lz2_pol_valid(b)) {
        /* 越界：**显式**返回 ABSENT 并让调用者去查 `lz2_pol_valid`。
         * 不静默当成 NEG —— 那会掩盖缺陷。 */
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

/* Lean（Positivity.lean:56-60）：
 *
 *   def Pol.times : Pol → Pol → Pol
 *     | .absent, _ => .absent
 *     | _, .absent => .absent
 *     | .pos, x    => x
 *     | .neg, x    => Pol.flip x
 *
 * 同样用 3×3 全枚举。
 */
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

/* 三个值是否落在枚举范围内。
 *
 * **为什么需要它**：switch 的"不可达出口"会掩盖越界。
 * 把检查显式化，调用者可以主动查。
 *
 * ⇒ 这与 GAP-2（getBody 三态）是同一个教训：
 *   "压成两态"会让错误的输入看起来像正常的输入。
 */
int lz2_pol_valid(lz2_pol p)
{
    switch (p) {
    case LZ2_POL_ABSENT: return 1;
    case LZ2_POL_POS:    return 1;
    case LZ2_POL_NEG:    return 1;
    }
    return 0;   /* 越界 ⇒ 0，**不是** 1 */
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
