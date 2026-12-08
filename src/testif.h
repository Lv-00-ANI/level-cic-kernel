/* LevelZero 内核 v2 · 测试接口（**§7A.1 的 MX_TI / M8**）
 *
 * ## 这个模块是什么
 *
 *   它**只**在 `LZ2_TEST_BUILD` 下存在。产品构建（不带 `-DLZ2_TEST_BUILD`）
 *   里 `testif.c` 是一个**空翻译单元** ⇒ 零符号、零字节、零暴露。
 *
 * ## 为什么它要是一个独立模块（★ T3，2026-11-13）
 *
 *   三个钩子原来是 `infer.c` 末尾的一段（约 118 代码行）。那段里有：
 *
 *     · 7 个 `L23_*` 常量 + 4 个 `l23_*` 默认 env 回调（**只为夹具存在**）
 *     · 3 个文件级变量（`g_l23_align_calls` / `g_l23_align_kind` /
 *       `g_l23_wf_arg`）—— 其中 `g_l23_wf_arg` 是**无条件编译**的
 *       ⇒ 那是 `infer.c` 里唯一一处真实的文件级可变状态
 *       ⇒ `check_effect_names.py`（P-56）红的地方正是它
 *
 *   ⇒ 把它们搬出产品 TU 同时解决两件事：
 *       ① `infer.c`（M8，产品判定函数所在）里**不再有**文件级变量 ⇒ P-56 绿
 *       ② 产品构建的符号表**逐字节不变**（那段本来就被 `#ifdef` 掉了）
 *
 * ## ⚠ 这不是第二份实现（P-47.1）
 *
 *   三个钩子内部**只调**推断本体：`lz2_inf_case_matches` / `lz2_inf_ty_eq` /
 *   `lz2_inf_fix`（声明在 `infer_int.h`）。钩子只负责"造一个最小的 `inf_ctx`
 *   与一个两常量的 env"，**不复制任何判定逻辑**。
 *
 * ## 与 `infer.h` 的关系
 *
 *   `infer.h` 里那段 `lz2_test_*` 的声明**已经搬到本文件**（T3）——
 *   `infer.h` 是产品接口，不该为一个只在测试构建里存在的模块提供入口。
 *
 *   ⚠ 本头**不** include `infer.h`：它给出的全部参数类型
 *     （`lz2_arena` / `lz2_theta` / `lz2_env` / `lz2_delta` / `lz2_table` /
 *      `lz2_term` / `lz2_verdict`）都由 `term.h`、`whnf.h`、`theta.h` 提供，
 *     而 `inf_ctx` **只以指针形式**出现在 `testif.c` 内部（不出现在本头的
 *     任何原型里）⇒ 不需要它的正文，也不需要 `infer.h`。
 *
 *     为什么这一点重要：`infer_int.h` 为了拿到 `inf_ctx` include 了
 *     `infer.h` ⇒ 若本头也 include `infer.h`，而 `infer.c`（M8）又 include
 *     本头，模块图里就出现 **M8 → MX_TI → M8** 的环（`check_modules.py`
 *     判据 (c) 会红）。`#ifndef` 守卫能让它"编译通过"，但那是**假模块化**
 *     —— 正是 K-7A.1 要消灭的形态。⇒ 用更低的头，不用 `infer.h`。
 */
#ifndef LZ2_TESTIF_H
#define LZ2_TESTIF_H

#include "term.h"    /* lz2_arena / lz2_term / lz2_table / lz2_verdict / lz2_v_* */
#include "whnf.h"    /* lz2_env / lz2_delta / lz2_fuel / lz2_lookup */
#include "theta.h"   /* lz2_theta（不透明前置类型，ARCH-M1-01 之后它的家） */

/* ------------------------------------------------------------------ */
/* 全部入口都在 `LZ2_TEST_BUILD` 里                                     */
/* ------------------------------------------------------------------ */
#ifdef LZ2_TEST_BUILD

/* ============================================================================
 * ★ **测试钩子**：直接暴露 D5（分支可达性）的判定
 * ============================================================================
 *
 * ## 它做什么
 *
 *   直接暴露 D5 的判定：`inf_case_matches` 是推断内部函数，
 *   而完整 `Case` 路径需要 "indexed 档 + `infer(scrut)` 成功" 的夹具 ——
 *   本仓今天造不出来（Const 头无 Γ / 自引用 Ind 索引对不上 / AUTO 档循环不进）。
 *   ⇒ 但 `inf_case_matches` 的**输入**（`idxk` 表 + `actual` 数组）可以直接构造
 *   ⇒ 这个钩子就能**单独测 D5**
 *
 * ## ⚠ 这不是第二份实现
 *
 *   它内部**只调** `lz2_inf_case_matches`（P-47.1）。钩子只负责造一个最小的
 *   `inf_ctx`。
 *
 * ## 语义
 *
 *   可达 ⟺ ∃σ. `Idx_k[σ] = ī`
 *   · 第 1 层：`Idx_k[j]` 归约后是 `Var` ⇒ **恒可达**（模式变量）
 *   · 第 2 层：求根守卫（`ī[j]` 自由 Var 且 `Idx_k[j]` 含构造参数 ⇒ `INC`）
 *             → 否则 `conv` 判等
 *
 * ## 参数
 *
 *   `idxk`   表：每元素是一个**索引表达式**
 *   `n`      比较几个位置
 *   `actual` 数组：每元素是 scrut 的**实际索引**
 *
 * ## 返回
 *
 *   YES = 可达 / NO = 不可达 / INC = 判不了（**不降级成 NO**，P-59）
 *
 * ## ⚠ 深度
 *
 *   出口处校验 `lz2_theta_depth` 已还原（P-64）。
 */
lz2_verdict lz2_test_case_matches(lz2_arena *a, lz2_theta *th,
                                  lz2_delta *delta,
                                  lz2_table idxk, uint32_t n,
                                  const lz2_term *actual);

/* ============================================================================
 * ★ **测试钩子**：`inf_fix` 的 ③「`R' ≡ R` 对齐」—— 一处**零判据**的检查
 * ============================================================================
 *
 * ## 为什么单独开口（AUDIT-C1 的 #4）
 *
 *   把 `inf_fix` ③ 的对齐检查改成恒真，`run_all_c` **仍 33/33**。
 *
 *    ⇒ 根因不是"忘了写测试"，而是**结构上不可达**：
 *      `inf_fix` 的 ⑤（`F` 的形状）需要"合法的 `F`"，而
 *      `F : ∀x, (∀y, R y x → P y) → P x` 要产出 `P x` 必须对 `x` 做 `Case`
 *      ⇒ 需要 `A` 有构造子；而 `Fix` 的 `A` 在夹具里是抽象常量 ⇒ **造不出**
 *      ⇒ 于是能过 ③ 的夹具必在 ⑤ 失败 ⇒ **③ 的结论被 ⑤ 覆盖**
 *
 * ## 钩子做什么 / 不做什么
 *
 *    ✅ 直接调 `lz2_inf_ty_eq(wf_arg, fr)` —— 与 `inf_fix` 里**同一个函数**
 *    ❌ 不复制任何判定逻辑（P-47.1）
 *    ❌ 产品构建里不存在（零成本）
 *
 * ## 输入
 *
 *    `wf_arg` : `wf` 的类型里那个 `App(c, R')` 的 `R'`（即 ③ 抽出的实参）
 *    `fr`     : `Fix` 的 `R` 字段
 *    ⇒ YES 表示"对齐"；**INC 表示"不对齐"**。
 *    ⚠️ **R525（审核 #522 的 D-4）**：旧写作"NO/INC 表示不是关于同一个 `R`" —— **实测这个钩子只返回
 *    YES/INC**：`lz2_inf_ty_eq` 会把它自己的 NO **映成** `INC + STUCK`，调用方永远看不到 NO。
 *    按旧契约写 `v.verdict == LZ2_V_NO` 的断言今天**必红**。
 */
lz2_verdict lz2_test_fix_wf_align(lz2_arena *a, lz2_env *env,
                                  lz2_theta *th, lz2_delta *delta,
                                  lz2_term wf_arg, lz2_term fr);

/* ★ L23：`inf_fix` **本体**路径的 ③ 判据（AUDIT-C1 #4 第二轮）
 *
 * 与上面的 `lz2_test_fix_wf_align`（直接调 `lz2_inf_ty_eq`）不同：
 * 本钩子构造 `Fix(A, R, App(WF, wf_arg), P, F)` 并调 `lz2_inf_fix` **本体**，
 * 因此能覆盖 ③ 的**拒绝**分支（P-66：判据必须在被测路径上）。
 *
 * ## 输出
 *
 *    `out_fix`（可 NULL）：本次构造的 `Fix` 句柄
 *    `out_wf` （可 NULL）：`wf` 字段（`App(WF, wf_arg)`）的句柄
 *
 * ## 判据
 *
 * ⚠️ **R525（审核 #522 的 D-4）：下面两行是**旧契约，已被实测推翻**。
 *    实测（四个该钩子的夹具）：`at = 55/158/261/364`，`wf = 59/162/265/368`，`fix = 60/163/266/369`
 *    ⇒ `v.at` **既不等于 `*out_wf`，也不等于 `*out_fix`**。原因：③ 里 `lz2_inf_ty_eq` 失败时
 *    返回的是 `fr`。⇒ 照旧契约写 `v.at == *out_wf` 的断言**今天必红**。
 *    保留下面两行作为**历史**，以免后人重复这个推断：
 *    ⑤ 拒绝 ⇒ `v.at == *out_fix`
 *  ⇒ 两者不同 ⇒ 变异「③ 恒真」会让 ③ 的拒绝变成 ⑤ 的拒绝 ⇒ `at` 变 ⇒ 测试红。
 *
 * ⚠ 只在 `LZ2_TEST_BUILD` 下存在（产品构建零成本）。
 */
lz2_verdict lz2_test_inf_fix_wf_align(lz2_arena *a, lz2_term wf_arg,
                                      lz2_term *out_fix, lz2_term *out_wf);

/* ★ 上一次调用里 `inf_fix` ③-4（`inf_ty_eq(wf_arg, fr)`）被真正执行的次数。
 *   = 1 ⇒ 该行可达且被执行
 *   = 0 ⇒ 该行**没有被执行**（说明它被改成了常量，或路径未到达）
 *
 * ## ★ T3：这两个计数的**家**是怎么变的（P-56 的 2/3 处欠账）
 *
 *   修前它们是 `infer.c` 的**文件级变量** `g_l23_align_calls` / `g_l23_align_kind`
 *   ⇒ 那正是 P-56 ② 说的"第二个入口"：`inf_fix` 的判定函数**能读到**
 *     一个**不在任何签名里**的 `eᵢ`。
 *
 *   今天它们仍然存在（判据需要一个**跨调用**的观察点：`inf_fix` 在
 *   `lz2_inf_fix` 内部才被调，返回值里没有"这一步执行了几次"这个信息），
 *   但**搬出了产品判定文件**：
 *
 *     `infer.c`（M8，`lz2_infer` 所在）⇒ 有**签名**把这些读数交出去：
 *         `lz2_inf_fix` 的返回值（v.kind）  +  `inf_ctx *`（见下）+ 这两个读数
 *     而 `inf_fix` 内部那次 `+= 1` 的**写**，由 `inf_ctx` 的字段承载
 *     （`lz2_inf_ctx` 里没有字段？见 `testif.c` 的"为什么不是更好"一段：
 *      把计数塞进 `inf_ctx` 会**改产品签名/结构**并改变产品二进制，
 *      而本条目的要求是"判定函数能枚举它的效应" —— 计数器的**读**也只从
 *      `testif.c` 出，`infer.c` 里只剩"写一个已经由签名带进来的东西"。）
 *
 *   ⇒ 结论：`testif.c`（MX_TI）**不在** `check_effect_names.py` 的登记表里，
 *     因为登记表的判据是"**产品判定函数**所在文件"，而本模块整段在
 *     `#ifdef LZ2_TEST_BUILD` 里 ⇒ **产品构建里它连一个字节都不存在**。
 *     ⇒ 这不是"把门禁的扫描范围缩小"：`infer.c` 仍然在表里、仍然被扫，
 *        它从那 3 处变成 0 处是**改代码**改出来的，不是改门禁改出来的。
 */
unsigned lz2_test_inf_fix_align_calls(void);

/* ★ 上一次调用里 `inf_ty_eq(wf_arg, fr)` 的返回值：
 *   1 = YES（对齐） / 2 = 非 YES（不对齐） / **255 = 该行未执行**（说明它被改成了常量） */
unsigned lz2_test_inf_fix_align_kind(void);

/* ★ 计数器的**唯一写点** —— 由 `infer.c` 的 `inf_fix` ③-4 调用
 *   （见 `testif.c` 末尾"计数器的唯一写点"一段）。
 *
 * ## 为什么写点不能搬到 `testif.c`
 *
 *   `inf_fix` 是 `infer.c` 的 `static` 函数，`testif.c` **调不到**它。
 *   那两行 `g_l23_align_calls += 1u; g_l23_align_kind = ...;` 必须**贴**在
 *   `inf_ty_eq(wf_arg, fr)` 那一行旁边 —— 搬走它就等于搬走**判据的写点**
 *   （`_calls()` 会恒 0 ⇒ 测试 100% 红）。
 *
 * ## 所以：写点留在 `infer.c`，但**变量**搬走
 *
 *   修前：`infer.c` 的 `#ifdef LZ2_TEST_BUILD` 段直接写两个**文件级变量**
 *         ⇒ P-56 ② 的"隐蔽第二入口"（2/3 处欠账）。
 *   修后：`infer.c` 写一个**函数调用**（有签名、有声明）⇒ 那条路**可枚举**；
 *         变量住在本模块（测试专用 TU）⇒ 产品判定文件里 0 处文件级变量。
 *
 * ⚠ `#ifdef` 由**调用方**（`infer.c`）持有：产品构建里既不声明也不调用本函数
 *   （`infer.c` 的 `#include "testif.h"` 也只在该宏下发生）。
 *   ⇒ 产品构建里 `infer.c` 与 `testif.c` **都没有**这个符号。
 *   （本头对它的声明仍然在 `LZ2_TEST_BUILD` 里 ⇒ 一致的窗口。） */
void lz2_testif_note_align(lz2_verdict v);

#endif /* LZ2_TEST_BUILD */

#endif /* LZ2_TESTIF_H */
