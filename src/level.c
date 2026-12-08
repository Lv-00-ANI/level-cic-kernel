/* level.c -- universe levels.
 *
 * WHAT THIS MODULE DOES
 *
 *   Universe levels here are natural numbers: 0 is Prop, n+1 is `Type n`. That single
 *   choice collapses most of the usual machinery: normalisation is the identity,
 *   equivalence is numeric equality, and ordering is numeric comparison. The functions
 *   exist to give those operations names, so that call sites read as level operations
 *   rather than as arithmetic on a field.
 *
 * WHAT IS GIVEN UP
 *
 *   Level polymorphism. A level that is a variable, or an expression over variables,
 *   cannot be represented, so a declaration cannot be polymorphic in its universe. Every
 *   level is concrete at the point the declaration is elaborated.
 *
 *   This is a real limitation, not an oversight. It is acceptable here because the
 *   practical cost is that the same declaration may need to be written at more than one
 *   level; it is not acceptable as a claim that the calculus being represented is more
 *   general than it is.
 *
 * THE ONE ARITHMETIC RULE THAT MATTERS
 *
 *   The level of `Pi (x : A), B` is decided in one place, `lz2_level_of_pi`, by two
 *   branches:
 *
 *     B : Prop     =>  the product is Prop, and the domain does not enter the answer;
 *     B : Type w   =>  the product's level is the maximum of the domain's type level --
 *                      read as `Type 0` when the domain is `Prop` -- and the codomain's
 *                      type level.
 *
 *   The subtlety is what "the level of A" means: it is the level of A's TYPE, not of A
 *   itself. A caller that computes either branch for itself gets the two parameters wrong,
 *   and the result is a level that is well formed and wrong; no later check can catch it,
 *   because nothing later knows what the level should have been.
 *
 *   Consequently this module exposes the computation, and no other file recomputes it.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not decide whether a level is admissible in a given position; that is the
 *   caller's judgement, expressed in the argument-checking layer. Keeping the decision
 *   out of here is what keeps this file small enough to be obviously correct.
 *
 *   It does not infer types. The one function here that reads terms,
 *   `lz2_level_of_pi_of_var_layer`, reads them only to follow a local context's bindings
 *   when a domain's type is itself a variable; it never asks what type a term has.
 */

#include "level.h"
/*  本文件用到 Θ 的两个访问器（`lz2_theta_depth` / `lz2_theta_lookup_ex`）与项层的
 *  `lz2_is_var` / `lz2_try_bvar_idx`。`level.h` 已经包含 `theta.h`；这里再显式包含
 *  一次，是为了让"本文件依赖 Θ"这件事不依赖另一个头文件的包含列表 —— 若 `level.h`
 *  将来去掉那一行，本文件仍应编译失败，而不是悄悄失去声明。
 */
#include "theta.h"

lz2_lvl lz2_dom_lvl(lz2_lvl level_of_domain) {
    /* 域的层级：`Sort 0`（Prop）读作 `Type 0`，其余原样返回。
     *
     * Π-2 的 `max` 以此为一侧操作数，因此"域是 Prop"在数值上取 1 而不是 0。Π-2 只在
     * 体的类型层级非 0 时进入，而那时另一侧至少为 1，所以抬高 0 不改变该 `max` 的
     * 结果；这条映射的数值效应由本函数自身的判据逐值钉住（`test_level.c` 对
     * Prop / Type 0 / 2 / 7 各断言一次）。
     *
     * 不变量：对 `>= 1` 的输入是恒等映射，且整体单调不减。 */
    return (level_of_domain == LZ2_LVL_PROP) ? LZ2_LVL_TYPE0 : level_of_domain;
}

lz2_lvl lz2_level_succ(lz2_lvl l, int *ok) {
    /* 层级的后继：全内核做层级 `+1` 的入口。
     *
     * `lz2_lvl` 是 `unsigned int`，`0xFFFFFFFF` 的后继无法表示。能表示时 `*ok = 1`
     * 并返回 `l + 1`；不能表示时 `*ok = 0` 并返回 0。
     *
     * 调用者必须检查 `*ok`。返回的 0 在 `*ok == 0` 时不代表 `Prop`：它只是"没有
     * 后继"的占位。现有调用者（`infer.c` 的两处、`infer.c` 的签名链叠层、
     * `posjudge.c` 的一处）在 `*ok == 0` 时返回 `INC + LZ2_CUT_LEVEL`，即"层级约束
     * 无法判定"，而不是把一个项静默放到 `Prop`。`ok` 可以为 NULL，仅当调用者已
     * 确定不会溢出。 */
    if (l == LZ2_LVL_MAX) {
        if (ok != NULL) *ok = 0;
        return 0u;
    }
    if (ok != NULL) *ok = 1;
    return l + 1u;
}

lz2_lvl lz2_level_of_pi(lz2_lvl dom_sort, lz2_lvl cod_ty_lvl) {
    /* Π 的层级：两个分支，别处不得重算。
     *
     *   cod_ty_lvl == 0  ⇒ 体的类型是 Prop ⇒ Π 也是 Prop；`dom_sort` 不参与。
     *   否则             ⇒ Sort(Π) = max(dom_lvl(dom_sort), cod_ty_lvl)。
     *
     * 参数语义（这里的差别最容易出错）：
     *   dom_sort    域的类型层级 —— `A : Sort n` 时为 n
     *   cod_ty_lvl  体的类型的层级 —— `B : Type w` 时为 w+1，即 `Sort (w+1)` 的层级
     *
     * 两者都是"某个东西的类型的层级"，不是"某个东西自身的层级"。若把第二个参数按
     * "B 的层级"（递减一级）传入，`Pi (x : Prop), Type 0` 的 cod 参数会从 1 变成 0、
     * 落入 Π-1，答案从 `Type 0` 变成 `Prop`（判据 `test_level.c` 断言
     * `lz2_level_of_pi(0, 1) == 1`）。 */

    if (cod_ty_lvl == 0u) {
        return 0u;
    }
    {
        /* 两侧都是类型层级 ⇒ 取较大者；`dom_lvl` 已把 Prop 抬到 `Type 0`。 */
        lz2_lvl w = cod_ty_lvl;
        lz2_lvl d = lz2_dom_lvl(dom_sort);
        return (d > w) ? d : w;
    }
}

/* `succ^k base` 的分解：本表示下 base 恒为 0，k 即层级本身。
 *
 * 接口形状保留下来，是为了让"层级可以拆成基与平移"这件事在类型上存在；判据
 * （`test_api_residual.c`）逐值断言 (0, l)，因此改分解方式会被判据抓住。 */
void lz2_to_offset(lz2_lvl l, lz2_lvl *base, unsigned *k) {
    if (base != NULL) *base = 0u;
    if (k != NULL) *k = (unsigned)l;
}

lz2_lvl lz2_level_normalize(lz2_lvl l) {
    return l;
}

/* 等价与序：都经 `normalize` 比较，因此表示一旦改变，改动只需落在 `normalize` 一处。
 *
 * 本表示下 `normalize` 是恒等，于是等价即数值相等、序即数值序。这三个函数存在的
 * 理由，是让调用点读作层级比较，而不是对字段做算术。 */
int lz2_level_equiv(lz2_lvl l1, lz2_lvl l2) {
    return lz2_level_normalize(l1) == lz2_level_normalize(l2);
}

int lz2_level_geq(lz2_lvl l1, lz2_lvl l2) {
    return lz2_level_normalize(l1) >= lz2_level_normalize(l2);
}

int lz2_level_lt(lz2_lvl l1, lz2_lvl l2) {
    return lz2_level_normalize(l1) < lz2_level_normalize(l2);
}

/* 从两个类型项直接算 Π 的类型层级。
 *
 * `A_ty` / `B_ty` 是类型项（如 `Sort 2`），不是层级：本函数自己取
 * `sort_level`，调用者不需要预先转换，也就不可能在转换上出错。 */

lz2_err lz2_level_of_pi_of_types(const lz2_arena *a,
                                 lz2_term A_ty, lz2_term B_ty,
                                 lz2_lvl *out)
{
    lz2_lvl la, lb;

    /* `A_ty` 是 A 的类型，`sort_level(A_ty)` 就是 A 的类型层级 ⇒ 直接作为
     * `dom_sort` 传入，不减 1。这里的取值方式与 `lz2_level_of_pi` 的参数语义
     * 必须一致，否则 `Pi` 的层级会差一级而任何后续检查都看不出来。
     *
     * 两次 `sort_level` 合并写成 `try` 形式：守卫与取值在同一行完成，两者之间
     * 无法再插入别的代码。
     *
     * 任一侧不是宇宙 ⇒ `LZ_E_STUCK`（"取不出层级"），不臆造一个层级。 */
    if (lz2_try_sort_level(a, A_ty, &la) != LZ_OK) return LZ_E_STUCK;
    if (lz2_try_sort_level(a, B_ty, &lb) != LZ_OK) return LZ_E_STUCK;
    *out = lz2_level_of_pi(la, lb);
    return LZ_OK;
}

/* ======================================================================
 *  类型项本身是 `Var` 时，Π 的 cod 层级怎么定
 * ======================================================================
 *
 * ## 缺口
 *
 *   `x : A`，而 `A` 的类型项本身是 `Var j`（A 是外层某个绑定）。此时
 *       infer(A)      = `Var k`     ← A 的类型，本身又是一个 Var
 *       whnf(`Var k`) = `Var k`     ← whnf 对 Var 停住
 *       sort_level    ⇒ 失败
 *
 *   若就此回答"依赖域 ⇒ 判不了"，一个层级其实确定的 Π 会被记成无法判定。而
 *   `Var k` 在 Θ 里指向的绑定有类型（如 `A : Sort 0`）⇒ 这个 Π 的 cod 层级是
 *   确定的；问题不是"不知道"，而是"没去查"。
 *
 * ## 规则：从第 `layer` 层出发，沿「层 → 该层的类型项」的边取最大层级
 *
 *   队列里放层号，每层只处理一次（`seen`）。对每层 `i`：
 *     · 类型项非 Var ⇒ 必须是宇宙，给出层级（`sort_level`）；取不出则它不是类型 ⇒ STUCK
 *     · 类型项是 `Var j` ⇒ 把 `j` 入队，继续
 *
 *   结果取所有已访问层的层级中的最大者，与 Π-2 的 `max` 同一偏序。
 *
 *   终止性由 `seen` 保证（每层至多访问一次，队列长度不超过 Θ 的深度），不由"层号
 *   必须递减"保证。因此指向更外层的边是合法的：`A` 比 `x` 早绑定，`x : A` 里的
 *   `A` 恰好指回更外层，那是最常见的情形。
 *
 *   `j >= 深度` 与 `seen[j]` 是两件不同的事：前者是"指向不存在的层"，后者是"回到
 *   已访问的层"，即环。两者的错误码不同，判据才能把两类坏输入分开。
 *
 * ## 暂存区由调用者提供
 *
 *   `scratch` 需要 `2 × 深度` 个 `uint32_t`：前一半是队列，后一半是已访问位。
 *   `lz2_theta` 是不透明类型且不导出容量，本文件也不分配内存 ⇒ 容量只能从签名
 *   进来：`scratch == NULL` 或 `n_scratch < 2 * 深度` 时返回 `LZ_E_ARENA_FULL`。
 *   不足时报错而不截断，因为截断会让 `seen` 的记账说谎，环检测随之失效。
 *
 * ## 失败方式
 *
 *   · `a` / `th` / `out` 为 NULL            ⇒ `LZ_E_INTERNAL`
 *   · `layer >= 深度`                       ⇒ `LZ_E_BAD_DEBRUIJN`
 *   · `scratch` 不足                        ⇒ `LZ_E_ARENA_FULL`
 *   · 链上某层的类型项既非 Var 也非宇宙     ⇒ `LZ_E_STUCK`
 *   · `Var` 的层号 >= 深度                  ⇒ `LZ_E_STUCK`
 *   · 回指到已访问的层                      ⇒ `LZ_E_BAD_DEBRUIJN`
 *   · 队列尾到达容量                        ⇒ `LZ_E_STUCK`
 *   · `lz2_theta_lookup_ex` 的错误          ⇒ 原样传出
 */
lz2_err lz2_level_of_pi_of_var_layer(lz2_arena *a, const lz2_theta *th,
                                     uint32_t layer, uint32_t *scratch,
                                     uint32_t n_scratch, lz2_lvl *out) {
    uint32_t sp;
    lz2_lvl acc = 0u;
    int got = 0;

    if (a == NULL || th == NULL || out == NULL) return LZ_E_INTERNAL;

    sp = lz2_theta_depth(th);
    if (layer >= sp) return LZ_E_BAD_DEBRUIJN;
    if (scratch == NULL || n_scratch < sp + sp) return LZ_E_ARENA_FULL;

    {
        uint32_t *queue = scratch;
        uint32_t *seen = scratch + sp;
        uint32_t head;
        uint32_t tail = 1u;
        uint32_t i;

        for (i = 0u; i < sp; i += 1u) seen[i] = 0u;
        queue[0] = layer;
        seen[layer] = 1u;

        for (head = 0u; head < tail; head += 1u) {
            uint32_t cur = queue[head];
            lz2_term ty = LZ2_TERM_NONE;
            lz2_lvl lv = 0u;
            lz2_err e;

            e = lz2_theta_lookup_ex(a, th, cur, &ty);
            if (e != LZ_OK) return e;

            if (lz2_is_var(a, ty)) {
                uint32_t j = 0u;
                if (lz2_try_bvar_idx(a, ty, &j) != LZ_OK) {
                    /* `lz2_is_var` 成立却取不出下标 ⇒ 维护的不变量已被破坏 */
                    return LZ_E_INTERNAL;
                }
                /* 只拦"指向不存在的层"，不拦"指向更外层"的边。
                 *
                 * 层号与 `Var` 下标同方向（0 = 最近推入）。在第 `i` 层的类型项里出现
                 * `Var j` 时，`j < i` 指向更内层，`j > i` 指向更外层；`x : A` 里的 A
                 * 比 x 早绑定，必然落在更外层。若拒绝 `j > i`，每一个依赖域都会被拒，
                 * 带索引的声明（如 `Acc`）将一律判不了。
                 *
                 * 放宽的代价只是多算几层：终止性由 `seen` 而非下标方向保证。 */
                if (j >= sp) return LZ_E_STUCK;    /* 指向不存在的层 */

                /* 两个保护，语义不同，都不可省。
                 *
                 * ① `seen[j]` 非 0 ⇒ `Var` 回指到已访问的层 ⇒ 引用成环。用
                 *    `LZ_E_BAD_DEBRUIJN`（引用成环）而不是 `LZ_E_STUCK`（判不出来）：
                 *    两者是不同的失败原因，混用同一个码，判据就无法区分"抓到了环"
                 *    与"走到了判定的边界"。
                 *
                 * ② `tail >= 深度` ⇒ 队列尾到了容量。正常情况下每层至多入队一次，
                 *    故 `tail <= 深度` 恒成立；越过它说明 ① 被绕过（记账已损坏），
                 *    或者这个不变量本来就不成立。此时 `queue[tail]` 会写进 `seen` 区，
                 *    所以这一行是独立于 ① 的兜底，不依赖 ① 的记账正确。
                 *
                 *    用 `STUCK` 而非 `ARENA_FULL`：容量按 Θ 的深度给出，越过容量是
                 *    "某层被算了两次"，不是"调用者给的缓冲区太小"。 */
                if (seen[j] != 0u) return LZ_E_BAD_DEBRUIJN;   /* ① 环 */
                if (tail >= sp) return LZ_E_STUCK;              /* ② 容量兜底 */
                seen[j] = 1u;
                queue[tail] = j;
                tail += 1u;
                continue;
            }

            if (lz2_try_sort_level(a, ty, &lv) != LZ_OK) {
                /* 不是 Var，也不是宇宙 ⇒ 它不是类型 */
                return LZ_E_STUCK;
            }
            if (got == 0 || lv > acc) acc = lv;
            got = 1;
        }
    }

    if (got == 0) return LZ_E_STUCK;
    *out = acc;
    return LZ_OK;
}
