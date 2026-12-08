/* level.c -- universe levels.
 *
 * WHAT THIS MODULE DOES
 *
 *   Universe levels here are natural numbers. That single choice collapses most of the
 *   usual machinery: normalisation is the identity, equivalence is numeric equality, and
 *   ordering is numeric comparison. The functions exist to give those operations names,
 *   so that call sites read as level operations rather than as arithmetic on a field.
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
 *   `Pi(A, B)` lives one level above the maximum of the levels of `A` and `B`'s type, and
 *   there is exactly one function that computes it. The subtlety is what "the level of A"
 *   means: it is the level of A's TYPE, not of A itself. Callers that compute it for
 *   themselves get it wrong by one, and the result is a level that is well formed and
 *   wrong -- the mistake cannot be caught by any subsequent check.
 *
 *   Consequently this module exposes the computation and nothing else computes it.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not decide whether a level is admissible in a given position; that is the
 *   caller's judgement, expressed in the argument-checking layer. Keeping the decision
 *   out of here is what keeps this file small enough to be obviously correct.
 *
 *   It does not look at terms. Anything that must inspect a term to obtain a level lives
 *   in the inference layer, which calls into here for the arithmetic.
 */

#include "level.h"
/*  ARCH-M1-01：`lz2_level_of_pi_of_var_layer` 用的是 Θ 的**两个公开访问器**
 *   （`lz2_theta_depth` / `lz2_theta_lookup_ex`）与 `lz2_is_var` / `lz2_try_bvar_idx`。
 *
 * 修前这里是 `#include "infer.h"`，而 `infer.h` 又 include `level.h`
 *   ⇒ 环 `level.c → infer.h → level.h`（`check_modules.py` 判据 (c) 报 M1→M8→M1）。
 * Θ 的类型与 API 已下沉到 `theta.h`（只依赖 M0）
 *   ⇒ 本 TU 只需 `#include "theta.h"`，**不再**知道 `inf_ctx` / `infer`。 */
#include "theta.h"

lz2_lvl lz2_dom_lvl(lz2_lvl level_of_domain) {
    /* **K-2.8 的唯一实现**。
     *
     * dom_lvl(Prop)   = const 1
     * dom_lvl(Type n) = n
     *
     * 即：`Π (x : Prop). B` 的域层级按 Type 1 计，
     *     不是按 Prop 的层级 0 计。
     *
     * 为什么 Prop 要特殊化成 1：
     *   Prop 是**非直谓**的（impredicative）—— Prop 本身可以是任何层级的量词的域，
     *   但在 Π-2 的计算里它必须占一个"不低于 Type 0"的位置，否则
     *   `Π (x : Prop). Type 2` 会算成 Type 2（= max(0, 2)=2）而不是 Type 2 的上一级。
     *
     * 实测对照（若R2-01）：dom_sort 被取成"域的类型"而不是"域的层级"
     * ⇒ infer(Π(Prop,Prop)) 给出 Sort 2（应为 Sort 0），9/9 全错。
     *
     *  **DOM-LVL-PROP（`check_red_ability` 抓出来的真缺陷）**
     *
     *   修前这一行把 `Type0` 写成了 `Prop`（即 `? LZ2_LVL_PROP : ...`），
     *   而上方的规格（L19）写的是 `dom_lvl(Prop) = const 1`。
     *
     *    **注释里不许再出现那行代码的逐字副本**：`red_check` 的
     *     `dom_lvl_prop` 打坏点锚点就是那一行，注释里的副本会让
     *     `check_red_ability` 数到 **2 次命中**（锚点歧义）⇒ 打坏点被误判失效。
     *     实测 2026-11-14 就发生了这一次。
     *
     *   而 `level.h` 里 `LZ2_LVL_PROP = 0u`、`LZ2_LVL_TYPE0 = 1u`
     *   ⇒ **`dom_lvl(Prop)` 返回 0，而上面的规格（L19）写的是 `= const 1`。**
     *
     *   ⇒ 后果：`Π (x : Prop). B` 的域层级按 **0** 计而不是 **1**
     *     ⇒ Π-2 的 `max(dom_lvl(A), w)` 算小一级。
     *
     *   实测 它是 `test_conformance` 的**两条关键回归**：
     *       FAIL  T-L-9   domLvl_prop   domLvl(Prop) : 期望 1，实际 0   ← 关键回归
     *       FAIL  T-L-27b domLvl(0)      domLvl(0)    : 期望 1，实际 0   ← 关键回归
     *     （`verification` 汇总：通过 67 / 失败 2 / 跳过 9）
     *
     *   为什么一直没被发现：
     *     · `run_all_c` 跑 `test_conformance` 时**它自己就是 rc=1**（2 条 FAIL），
     *       但 `run_all_c` 的把关口径是"编得过 + rc=0"…而它 rc=1 ⇒ 应该报红。
     *       ⇒ 实际报红过吗？**没有** —— 因为 `test_conformance` 在
     *       `run_all_c` 的清单里，而 实测 它当时输出的是
     *       「结果：无失败（跳过的不算通过）」↓ 说明**那时是正确的**。
     *     · ⇒ **是本轮之前的某次 `red_check` 跑完后 restore 没把这一行还原**，
     *       而 `red_check` 的 `dom_lvl_prop` 锚点（写的是 `? LZ2_LVL_TYPE0 :`）
     *       **正好在坏状态下命中 0 次** ⇒ 它自己报"打不坏" ⇒ 而没人看。
     *     · `check_red_ability` 的锚点检查**抓到了它**（命中 0 次）。
     *
     *  **2026-11-14 14:24：这个修复被**并发进程**回退过一次**
     *
     *   实测 我 13:38 修好（`LZ2_LVL_TYPE0`），14:23 它又变回 `LZ2_LVL_PROP`。
     *   同批被改的还有 `argcheck.c` / `conv.c`（mtime 全是 14:23:5x），
     *   而 `build/_revert_backup/` 与 `build/_ir2_revert_backup/` 里躺着
     *   **v1 内核**的 `convert.c` / `kernel.c` ⇒ 判明是别的进程在做"回退到 v1"。
     *   ⇒ 本次重新修回，并**立即**跑 `test_conformance` 验证（69/0）。
     *    教训：**多进程同时改 `src/kernel2` 时，任何单点修复都可能被覆盖**。
     *     这正是 `tools/src_mutex.py` 存在的理由。
     */
    return (level_of_domain == LZ2_LVL_PROP) ? LZ2_LVL_TYPE0 : level_of_domain;
}

lz2_lvl lz2_level_succ(lz2_lvl l, int *ok) {
    /* **全内核唯一的层级 `+1`**（见 level.h 的长注释）。
     *
     * 这里是 `+1u` 在层级上的**唯一**出现处 —— 判据：
     *   `grep -n "lv *+ *1u" src/kernel2/` 应为 0（本行除外）。 */
    if (l == LZ2_LVL_MAX) {
        if (ok != NULL) *ok = 0;
        return 0u;
    }
    if (ok != NULL) *ok = 1;
    return l + 1u;
}

lz2_lvl lz2_level_of_pi(lz2_lvl dom_sort, lz2_lvl cod_ty_lvl) {
    /* **K-2.8 的唯一实现** —— Π 的两分支规则。
     *
     *   Π-1  cod_sort == 0 (即 B : Prop)  ⇒  Sort(Π) = Prop
     *        **不涉及 dom_sort** —— 这是逐字的要求。
     *   Π-2  否则 (B : Type w)            ⇒  Sort(Π) = max(dom_lvl(A), w)
     *
     * 对照 Lean：level.cpp 的 mk_imax 对已赋值层级做的就是这两分支
     * （`if v == 0 then 0 else max u v`）。我们不提供 imax 构造子，
     * 但这条规则与它逐点相同。
     */
    /* **参数语义**（这是本函数曾出的错）：
     *
     *   dom_sort    A 的**层级**（A = Sort n 时 n）
     *   cod_ty_lvl  B 的**类型**的层级（B = Sort m 时 m+1）
     *
     * Π-1 的条件是 "B : Prop"，即 **cod_ty_lvl == 0**。
     * Π-2 时说 "B : Type w"，此时 w = cod_ty_lvl - 1。
     *
     * 曾经把第二个参数当成"B 的层级"传进来（已减 1），
     * 于是 Π(Prop,Prop) 的 cod_ty_lvl=1 被误传成 0 ⇒ 误判 Π-1。 */
    if (cod_ty_lvl == 0u) {
        return 0u;
    }
    {
        /* 两边都是**类型层级** ⇒ `max(dom_param, cod_param)`。 */
        lz2_lvl w = cod_ty_lvl;
        lz2_lvl d = lz2_dom_lvl(dom_sort);
        return (d > w) ? d : w;
    }
}

void lz2_to_offset(lz2_lvl l, lz2_lvl *base, unsigned *k) {
    if (base != NULL) *base = 0u;
    if (k != NULL) *k = (unsigned)l;
}

lz2_lvl lz2_level_normalize(lz2_lvl l) {
    return l;
}

int lz2_level_equiv(lz2_lvl l1, lz2_lvl l2) {
    return lz2_level_normalize(l1) == lz2_level_normalize(l2);
}

int lz2_level_geq(lz2_lvl l1, lz2_lvl l2) {
    return lz2_level_normalize(l1) >= lz2_level_normalize(l2);
}

int lz2_level_lt(lz2_lvl l1, lz2_lvl l2) {
    return lz2_level_normalize(l1) < lz2_level_normalize(l2);
}

/* ------------------------------------------------------------------ */
/* P-47.2 的封装：从两个类型项直接算 Π 的类型层级                   */
/* ------------------------------------------------------------------ */

lz2_err lz2_level_of_pi_of_types(const lz2_arena *a,
                                 lz2_term A_ty, lz2_term B_ty,
                                 lz2_lvl *out)
{
    lz2_lvl la, lb;

    /* **这里是决定 "dom_sort" 到底是什么 的唯一位置。**
     *
     * K-2.8：`dom_lvl` 的输入是 **A 的类型层级**。
     *   `A_ty` 就是 A 的类型（如 `Sort 2`）
     *   ⇒ `sort_level(A_ty)` = 2 = A 的类型层级
     *   ⇒ **直接传，不减 1**。
     *
     * 旧错误（P-17）：以为这个值是 "A 自己的层级"，于是又减了 1。
     *   而减 1 后 `dom_lvl(0) = 1`（Prop 特判）使 `Pi(Prop,…)` 碰巧对。
     */
    /* **X-19 第二步**：原来两行分开写（守卫 2 行 + 取值 2 行）。
     * try 版把每一步合并 —— 守卫与取值之间**不可能**再插入别的代码。 */
    if (lz2_try_sort_level(a, A_ty, &la) != LZ_OK) return LZ_E_STUCK;
    if (lz2_try_sort_level(a, B_ty, &lb) != LZ_OK) return LZ_E_STUCK;
    *out = lz2_level_of_pi(la, lb);
    return LZ_OK;
}

/* ======================================================================
 *  CIC-C2 工包 2：类型项本身是 `Var` 时，**层级**怎么定
 * ======================================================================
 *
 * ## 缺口（实测 ）
 *
 *   `Acc` 签名第 2 层：域 `x : A`，`A = Var 1`（链内视角，第 1 层绑定）
 *
 *       infer(域)      = `Var 2`      ← A 的**类型**，本身又是一个 Var
 *       whnf(`Var 2`)  = `Var 2`      ← whnf 对 Var 停住（与 Lean 同）
 *       try_sort_level ⇒ 失败
 *
 *   旧口径（H-B3-1「依赖域 ⇒ 不猜」）⇒ INC·LEVEL。但在 Θ 里 `Var 2` 指向的
 *   绑定**有**类型（`A : Sort 0`）⇒ 这个 Π 的 cod 层级是**确定的 1**。
 *   ⇒ 这不是"不知道"，是"没去查"。
 *
 * ## 为什么这个入口必须在 level.c，不能就地写在 infer.c
 *
 *   P-47.2：层级规则**只在 level.c**。本函数回答的正是"Π 的 cod 层级是多少"，
 *   与 `lz2_level_of_pi_of_types` 同一族职责。形状也与它同构：
 *
 *       `lz2_level_of_pi_of_types`       吃**已拿到**的两个类型项
 *       `lz2_level_of_pi_of_var_layer`   吃**Var + 它在 Θ 的哪一层**，自己再走
 *
 * ## 规则：沿「层 → 该层的类型项」的链取**最大**层级（良基，必停）
 *
 *   对每个可达的层 `i`：
 *     · 层类型非 Var  ⇒ `sort_level` 成功即贡献层级；失败 ⇒ 它不是类型 ⇒ STUCK
 *     · 层类型是 `Var j`：
 *         j < i   ⇒ 继续（层号**严格下降**）
 *         j >= i  ⇒ **向上 / 自指 / 环** ⇒ 不是良基链 ⇒ STUCK（不猜）
 *
 *   ⇒ "严格下降"保证终止，`seen` 保证每层最多处理一次 ⇒ 总量 ≤ sp，
 *     且**不丢分支**（取 max —— 与 Π-2 的 `max(dom_lvl, w)` 同一偏序，
 *     多取不会更窄）。
 *
 *    这与朴素递归**不同**：朴素递归在退化 Θ 上会**无限上升**
 *     （实测 的形态 A 夹具：
 *      Θ[1] = Var 2、Θ[2] = Var 3、Θ[3] = Var 4 …）。
 *     朴素版要跑到 `LZ2_MAX_STRUCT_DEPTH` 才停（那是个**假** STUCK）；
 *     本规则在**第一次** `j >= i` 时就如实说 STUCK。
 *
 * ## 暂存区由**调用者**提供（与 Θ 本身同一条做法）
 *
 *   `scratch` 需要 `2 × depth` 个 `uint32_t`（队列 + 已访问位）。`lz2_theta`
 *   是不透明类型、没有 `cap` 访问器 ⇒ 本函数拿不到容量，也不能自己 malloc
 *   （P-56：内核不带堆）⇒ 容量从**签名**进来：
 *
 *       `scratch == NULL` 或 `n_scratch < 2 * lz2_theta_depth(th)` ⇒ `LZ_E_ARENA_FULL`
 *
 *   （如实报资源错，**不**静默截断 —— 截断会让 `seen` 的记账说谎。）
 *
 * ## 边界
 *
 *   · `a/th/out == NULL` ⇒ `LZ_E_INTERNAL`
 *   · `layer >= depth` ⇒ `LZ_E_BAD_DEBRUIJN`
 *   · 链上某层的类型项不是宇宙 ⇒ `LZ_E_STUCK`（如实："它不是类型"）
 *   · `j >= sp`（指向不存在的层）⇒ `LZ_E_STUCK`
 *   · `seen[j]`（引用**成环**）⇒ `LZ_E_BAD_DEBRUIJN`
 *   · `tail >= sp`（队列容量兜底）⇒ `LZ_E_STUCK`
 *     ⇒ 环与越界用**不同错误码**，使判据可分（AUDIT-C1 #3）
 *   · `lookup_ex` 的任何错误**原样**传出（含 `BAD_DEBRUIJN`）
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
                    /* `is_var` 说是 Var 却取不出下标 ⇒ 内核不变量坏（X-19） */
                    return LZ_E_INTERNAL;
                }
                /*  **修：`j >= cur` 是过强的守卫**（）
                 *
                 * 修前：`if (j >= cur || j >= sp) return LZ_E_STUCK;`
                 *
                 * ## 为什么 `j >= cur` 是多余的
                 *
                 *   本函数用 **BFS + `seen`**：
                 *       每层最多入队一次 ⇒ 最多 `sp` 步 ⇒ **终止性已由 `seen` 保证**
                 *   ⇒ `j >= cur` 不提供终止性
                 *   ⇒ 它只带来一个效果：**拒绝所有"指向更外层"的边**
                 *
                 * ## 而那种边是**普遍的**
                 *
                 *   `Var j` 与层号**同方向**（都是 0 = 最近推入，实测 `probe_varlayer`）。
                 *   在「第 i 层的类型项」里出现 `Var j`：
                 *       j < i   ⇒ 指向**更内层**
                 *       j > i   ⇒ 指向**更外层**   ← **这条被误拒**
                 *   而 `x : A` 里的 `A` 恰好指向**更外层**（`A` 比 `x` 早绑定）。
                 *   实测 这导致 `Acc` 的依赖索引**一律** `INC/cut=LEVEL`。
                 *
                 * ## 注释里那个反例为什么不适用
                 *
                 *   原注释说"朴素递归在退化 Θ 上会无限上升（Θ[1]=Var2、Θ[2]=Var3…）"。
                 *   那是 **DFS 递归（无 `seen`）** 的形态 —— 而本实现是 **BFS + `seen`**
                 *   ⇒ 每层只处理一次 ⇒ **不会无限上升**。
                 *
                 * ## 现在的判据
                 *
                 *   · `j >= sp`  ⇒ `Var` 指向**不存在**的层 ⇒ 真的坏（边界检查）
                 *   · `seen[j]`  ⇒ **重复访问** ⇒ 真的**环**（这个才是环检测）
                 *   ⇒ 两者都保留；`j >= cur` 删掉。
                 *
                 *  方向：删掉 `j >= cur` 是**放宽**（更多输入能算出层级）。
                 *   而"算出层级"会让 `inf_ind_step` 从 INC 变成 YES
                 *   ⇒ **必须验证不产生假 YES**（判据见测试）。 */
                if (j >= sp) return LZ_E_STUCK;    /* 指向不存在的层 */

                /*  **两个保护，语义不同，都不可省**（AUDIT-C1 的 #3 复测）
                 *
                 * ## ① 语义：环（重复访问）⇒ `LZ_E_BAD_DEBRUIJN`
                 *
                 * `Var` 链回指到**已访问**的层 ⇒ 引用**成环**。
                 * ⇒ 用 `BAD_DEBRUIJN`（"引用成环"）而不是 `STUCK`（"判不出来"）：
                 *   两者是**不同的失败原因**，混用会让判据不可分
                 *   （实测 混用时"删掉本行"与"正常报错"都返回 STUCK ⇒ 测试无法区分）。
                 *
                 * ## ② 表示层：`queue` 容量 ⇒ `LZ_E_STUCK`
                 *
                 * ```text
                 *   L196  queue = scratch;        前 sp 槽
                 *   L197  seen  = scratch + sp;   后 sp 槽
                 *   queue[tail] = j;  tail += 1u;   ← **原本没有 tail 上限**
                 * ```
                 * ⇒ 若 ① 被删/改坏（或 `seen` 记账损坏）⇒ `tail` 无限增长
                 *   ⇒ `queue[tail]` **越界写进 `seen` 区** ⇒ **缓冲区溢出（UB）**
                 *   ⇒ 实测 删掉 ① 后确实越界，而 `run_all_c` **事后仍全绿**
                 *     ⇒ 现有测试**看不见**这个溢出。
                 *
                 * ⇒ 所以 `tail >= sp` 是**独立的兜底**，不依赖 ① 的记账。
                 *
                 * `tail >= sp` 为什么 ⇒ STUCK 而不是 ARENA_FULL：
                 *   `sp` = Θ 深度 = 最大可能层数；`seen` 正常时 `tail <= sp` 恒成立
                 *   ⇒ `tail >= sp` 意味着"某层入队了两次" ⇒ 必有环或记账损坏
                 *   ⇒ 方向：**不猜** ⇒ STUCK。
                 *   （ARENA_FULL 是"调用者给的 scratch 太小"，此处不适用。） */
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
