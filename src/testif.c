/* LevelZero 内核 v2 · 测试接口（**§7A.1 的 MX_TI**）
 *
 * ## 整段只在 `LZ2_TEST_BUILD` 里
 *
 *   产品构建（不带 `-DLZ2_TEST_BUILD`）下本文件预处理成**空翻译单元**
 *   ⇒ 零符号、零字节、零暴露。`[实测]` 产品 `.o` 的 `nm` 输出：0 个定义符号。
 *
 * ## ★ T3（2026-11-13）：这三段原先是 `infer.c` 的末尾
 *
 *   搬过来的东西（**逐字**，只改了 `static` 函数的**调用名**，见下）：
 *
 *     · `lz2_test_case_matches`       （D5 钩子）
 *     · `lz2_test_fix_wf_align`       （③ 直调钩子）
 *     · `#define L23_*` ×7            （夹具常量）
 *     · `l23_get_body` / `l23_is_transparent` / `l23_get_height`
 *     · `l23_get_type`                （夹具 env 的 get_type）
 *     · `lz2_test_inf_fix_wf_align`   （走 `inf_fix` 本体的钩子）
 *     · `lz2_test_inf_fix_align_calls` / `_kind`（两个读数）
 *
 *   **调用名的变化**（唯一一处字面修改，语义零变化）：
 *
 *     `inf_case_matches(...)`  ⇒ `lz2_inf_case_matches(...)`
 *     `inf_ty_eq(...)`         ⇒ `lz2_inf_ty_eq(...)`
 *     `inf_fix(...)`           ⇒ `lz2_inf_fix(...)`
 *     `fill_env(...)`          ⇒ `lz2_inf_fill_env(...)`
 *
 *   理由：它们现在是**另一个 TU** 的符号 ⇒ 必须走 `infer_int.h` 的声明。
 *   `NE_MAX_DELTA` **不需要**改名：它是 `config/limits.h:166` 的宏，
 *   经 `term.h` → `config.h` 链对本 TU 可见 ⇒ 沿用同一个名字，
 *   **不**造第二份常量（见下方"NE_MAX_DELTA"一段）。
 *
 * ============================================================================
 * ★ P-56：`g_l23_wf_arg` 的**提升**（3 处欠账里唯一一处真缺陷）
 * ============================================================================
 *
 * ## 修前
 *
 *   ```c
 *   static lz2_term g_l23_wf_arg = LZ2_TERM_NONE;   // 文件级、**无条件编译**
 *   ...
 *   l23_get_type(void *ctx, ...) { ... g_l23_wf_arg ... }     // 读
 *   lz2_test_inf_fix_wf_align(...) { g_l23_wf_arg = wf_arg; } // 写
 *   ```
 *
 *   ⇒ 读点与写点之间**没有**任何签名联系：`l23_get_type` 的签名只有
 *     `(void *ctx, uint32_t id, lz2_term *out)`，而它要的第二个输入
 *     （"`wf` 的类型里那个 `R'`"）**不在签名里** ⇒ 正是 P-56 ② 说的
 *     "判定函数能读到、但签名里没有的 `eᵢ`"。
 *
 * ## 修后：**提升成参数**（候选 A），做法是把 env 的 `ctx` 换成一个带两块的结构
 *
 *   `lz2_env` 的全部回调都拿 `ctx`（`whnf.h:48`）—— 那是**唯一**由签名
 *   带进来的上下文。修前它被用来传 `lz2_arena *`；现在传
 *   `l23_ctx { lz2_arena *a; lz2_term wf_arg; }`：
 *
 *     ```text
 *     l23_get_type(ctx, ...)   ⇒  l23_ctx *k = ctx;
 *                                 a       = k->a;         // 原来就有
 *                                 wf_arg  = k->wf_arg;     // ★ 签名带进来的
 *     ```
 *
 *   ⇒ `l23_get_type` 的**参数**现在真的能枚举它用的每一个输入
 *     （`k->a` 与 `k->wf_arg` 都在 `ctx` 里，而 `ctx` 是一个参数）。
 *   ⇒ **文件级变量消失**，而不是改名或挪位置。
 *
 * ## 为什么不是"塞进 `inf_ctx`"
 *
 *   `inf_ctx`（`infer.h:87`）是**产品**结构：加一个字段会改
 *   `sizeof(struct lz2_inf_ctx)` ⇒ 产品二进制的布局变化 ⇒ 违反本轮的
 *   ★★ **2026-11 更正（Round 41，审核 agent-11 的 D4）**：
 *      上面这条"不得改 `inf_ctx` 布局"的约束**已经被 Round 31 打破了**
 *      （加了 `const lz2_resolver *res;`，`sizeof` 352→360）。
 *      ⇒ 本条**不再是约束**，改为一条**更强的**要求：
 *
 *        **CTX-ZERO**：本文件里**每一处** `inf_ctx c;` 都必须 `memset(&c,0,sizeof c);`
 *
 *      `[实测]` 本函数的兄弟 `lz2_test_case_matches` 一直有 memset（所以从没崩），
 *      而本函数与另一处漏了 ⇒ `res` 是栈上垃圾 ⇒ `inf_case` 解引用 ⇒
 *      `0xC0000005`（审核 5/5 复现）。**已修**，判据是在
 *      `-ftrivial-auto-var-init=pattern` 下 `test_fix_wf_align` 必须 16/0。
 *   "产品符号/行为零变化"。而且那个字段只有测试构建才被读 ⇒
 *   在产品结构里放一个产品永远不读的格子，正是 P-56 要消灭的形态。
 *   ⇒ env 的 `ctx` 是**调用者私有**的一块，改它不碰任何产品类型。
 *
 * ## 为什么不是"进白名单"
 *
 *   白名单是给"有理由的例外"的。这一处**没有理由**：它无条件编译进产品，
 *   而产品路径**从不**读它（`l23_get_type` 只在 `testif.c` 里注册）。
 *   ⇒ 一个产品永远不读、却真实存在的可写文件级状态 ⇒ 就该消失。
 *
 * ## ⚠ 剩下的 2 处（`g_l23_align_calls` / `g_l23_align_kind`）
 *
 *   它们随本文件一起**搬离** `infer.c`。它们仍然在这里是文件级的，理由是：
 *
 *   · 它们是**观察量**，不是判定输入：`lz2_test_inf_fix_align_calls()` 要回答
 *     "上一次调用里 ③-4 那一行执行了几次" —— 那个信息**不在** `inf_fix`
 *     的返回类型（`lz2_verdict`）里，也不在该次调用的任何参数里。
 *     要把它变成签名，就要改 `lz2_inf_fix` 的签名 ⇒ 改**产品**函数 ⇒
 *     违反"产品零变化"。⇒ 保留在**测试** TU 里、经两个函数读出，
 *     判定函数（`testif.c` 的三个钩子）**读它时有签名**（那两个函数就是签名）。
 *   · 本文件**不在** `check_effect_names.py` 的登记表里，也**不该**进：
 *     那张表的判据是"**产品判定函数**所在文件里不许有文件级变量"。
 *     本文件整段在 `#ifdef LZ2_TEST_BUILD` 里 ⇒ 产品构建里**它不存在**。
 *     ⇒ 把它登记进去是**扩大**扫描范围（而不是缩小），但那会与"产品判定
 *        文件"这个定义冲突，且 P-56 的动机（判据的**隐蔽第二入口**）在这里
 *        不成立 —— 这只影响测试观察，不影响任何产品判定。
 *        这一条**明说**在下方注释与 T3 报告里，不假装它已满足。
 */
#include "testif.h"
#include "infer_int.h"

#ifdef LZ2_TEST_BUILD

#include <string.h>

/* ------------------------------------------------------------------ */
/* `NE_MAX_DELTA`                                                      */
/* ------------------------------------------------------------------ */
/* 修前用 `infer.c` 的文件内宏（现在是 `config/limits.h:166` 的 `#define`，
 * 由 `term.h` → `config.h` → `config/limits.h` 链带进来，`infer.h` 也可见）。
 *
 * ⚠ 我第一版在这里写了一份 `#define LZ2_NE_MAX_DELTA 64u` —— 那是**第二份常量**
 *   （P-47.1：同一个语义只能有一个权威位置），而且 `config/limits.h` 的
 *   `#ifndef` 允许测试用 `-DNE_MAX_DELTA=8` 覆盖 ⇒ 硬编码会让夹具在
 *   "Delta 容量 = 8" 的构建里用 64 ⇒ 静默地测另一条路径。
 *   ⇒ 直接沿用那个宏，**不写副本**。 */

/* ============================================================================
 * 钩子 ①：D5（分支可达性）
 * ============================================================================
 *
 * `inf_case_matches` 是推断内部函数，而完整 `Case` 路径需要
 * "indexed 档 + `infer(scrut)` 成功" 的夹具 —— 本仓今天造不出来：
 *   · Const 头       ⇒ 无 Γ ⇒ BAD_REF
 *   · 自引用 Ind     ⇒ `indices` 表与签名域在 `inf_ind_step` ② 里对不上
 *   · AUTO 档        ⇒ 能跑通 Case，但 `n_indices == 0` ⇒ 循环不进
 *
 * ⇒ 而 `inf_case_matches` 的**输入**（`idxk` 表 + `actual` 数组）可以直接构造
 * ⇒ 加这个钩子就能**单独测 D5**，不走完整 Case
 *
 * ⚠ 它内部**只调** `lz2_inf_case_matches`（P-47.1），不重复任何判定逻辑。
 */
lz2_verdict lz2_test_case_matches(lz2_arena *a, lz2_theta *th,
                                  lz2_delta *delta,
                                  lz2_table idxk, uint32_t n,
                                  const lz2_term *actual) {
    inf_ctx c;
    uint32_t saved;
    lz2_verdict v;

    if (a == NULL || th == NULL || delta == NULL) {
        return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    }
    /* 最小 `inf_ctx`：只有 D5 需要的四个字段。
     * ⚠ 其余字段置 0/NULL —— `inf_case_matches` 不读它们（请核实现）。
     *
     * ★ **P-67**：`delta` 现在抄进本上下文的 `dl`（带自己的存储）。
     *   `inf_case_matches` 里两次 `lz2_conv` 用的是 `&c->dl` ⇒ 与产品路径
     *   **同一个 Δ 来源**（否则这里测的是另一条路）。 */
    memset(&c, 0, sizeof c);
    c.a = a;
    c.th = th;
    /* ★★ **R523（审核 #522 的 D1）**：**这里必须有非 NULL 的 `c.env`**。
     *
     * 旧写只设 `c.a/c.th`，且上面那句"其余字段置 0/NULL —— `inf_case_matches` 不读它们"
     * **是假的**：`lz2_inf_case_matches` 会把 `c->env` 传给 whnf/conv，conv 的 R-PI 回调再进 infer，
     * 那里直接 `c->env->get_type(...)` 解引用。审核实测：`idx=\u68c0下标`、`actual=Const 910` ⇒ **0xC0000005 崩溃**；
     * 两侧任一是 `Const` 都崩。产品路径不会走到这里（ctx 由 `infer_with` 构造），但测试不应该崩。 */
    lz2_inf_fill_env(NULL, &c.env_buf);
    c.env = &c.env_buf;
    {
        uint32_t k;
        lz2_delta_init(&c.dl, c.delta_buf, (uint32_t)NE_MAX_DELTA);
        for (k = 0u; k < delta->n && k < (uint32_t)NE_MAX_DELTA; k += 1u) {
            (void)lz2_delta_add(&c.dl, delta->ids[k]);
        }
    }
    c.fuel = lz2_fuel_default();
    c.depth = 0u;

    saved = lz2_theta_depth(th);
    v = lz2_inf_case_matches(&c, idxk, n, actual);
    lz2_delta_clear(&c.dl);
    /* **深度必须还原**（与 `argcheck.c` 同一个协议；P-64）。 */
    if (lz2_theta_depth(th) != saved) {
        return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    }
    return v;
}

/* ============================================================================
 * 钩子 ②：`inf_fix` 的 ③「对齐 R」—— 直接调 `inf_ty_eq`
 * ============================================================================
 *
 * ## 为什么需要它（AUDIT-C1 的 #4 —— 一处**零判据**的语义检查）
 *
 *    AUDIT-C1 把 `inf_fix` ③ 的 `inf_ty_eq(wf_arg, fr)` 改成**恒真**，
 *    `python tools/run_all_c.py` **仍然 33/33**。
 *
 *    ⇒ 而那是 `inf_fix` 里**唯一一处"形状之外"的语义检查**
 *      （①②④⑤ 都是形状/层级，只有 ③ 检查"`wf` 是关于**这个** `R` 的"）。
 *
 * ### 为什么现有测试抓不到（**不是我忘了写，是结构上不可达**）
 *
 *    ```text
 *    `inf_fix` 的字段顺序是 ① A → ② R → ④ P → ③ wf → ⑤ F
 *    ⇒ ③ 在 ⑤ **之前**，看起来"能走到"
 *    ⇒ 但 ⑤ 需要"合法的 `F`"，而本仓**造不出**：
 *        `F : ∀x, (∀y, R y x → P y) → P x`
 *        要产出 `P x`，只能对 `x` 做 `Case` ⇒ 需要 `A` 有构造子
 *        ⇒ 而 `Fix` 的 `A` 在夹具里是抽象常量 ⇒ **无构造子** ⇒ `F` 推不出类型
 *    ⇒ 于是**任何**能过 ③ 的夹具，都会在 ⑤ 上失败
 *      ⇒ ③ 的"对/错"最终被 ⑤ 的 STUCK **覆盖**
 *    ```
 *
 * ### ⇒ 唯一能测的方式：**直接调用 ③ 的那一行**
 *
 *    本钩子内部**只调** `lz2_inf_ty_eq`（P-47.1），输入是两个项
 *    （`wf_arg` 与 `fr`），输出是它们是否 conv。
 *
 * ## ⚠ 与 `lz2_test_case_matches` 同一协议
 *
 *    · 只在 `LZ2_TEST_BUILD` 下存在（产品构建零成本）
 *    · 内部**不**复制判定逻辑
 *    · 深度必须还原（P-64）
 */
lz2_verdict lz2_test_fix_wf_align(lz2_arena *a, lz2_env *env,
                                  lz2_theta *th, lz2_delta *delta,
                                  lz2_term wf_arg, lz2_term fr) {
    inf_ctx c;
    uint32_t saved;
    lz2_verdict v;

    if (a == NULL || th == NULL) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);

    /* ★★ **CTX-ZERO（2026-11，对抗性审核 agent-11 的 D1）**：必须 `memset`。
     *
     * `[实测]` 修前本函数**不** memset ⇒ `inf_ctx::res` 是栈上的**垃圾指针**
     * （gdb 实测 `0xfefefefefefefefe`），而 `inf_case` 会**解引用**它：
     *
     *     if (c->res != NULL && c->res->fn != NULL) { ... }   // infer.c:2789
     *
     * ⇒ `exit = -1073741819 (0xC0000005)`，5/5 复现。
     *   差分证据：`-ftrivial-auto-var-init=zero` ⇒ `YES, exit=0`；
     *             `-ftrivial-auto-var-init=pattern` ⇒ SIGSEGV。
     *
     * ⚠ 可达性比想象中宽：`inf_case` 不只在 `infer` 顶层可达 ——
     *   `conv` 的 R-PI 钩子 `inf_conv_type_of` 会**回指** `inf`，
     *   所以任何含 `Case` 子项的项只要进 `lz2_inf_ty_eq` 就会触发。
     *
     * ⇒ `memset` 是本文件里**兄弟函数早就用的**做法（`lz2_test_case_matches`），
     *   本函数当初漏了 —— 而新增字段让它从"无害"变成"崩溃"。 */

    /* 与 `lz2_test_case_matches` 逐字同形的 ctx 初始化（P-47.1）。 */
    memset(&c, 0, sizeof c);   /* ★ CTX-ZERO：见上一条注释（`inf_ctx::res` 不得是垃圾） */
    {
        /* ★ **R523（审核 #522 的 D2）**：**不能让 `c.env` 指向块作用域的 `tmp`**。
         * 旧写在 `{}` 内取地址，块结束后下面的 `lz2_inf_ty_eq(&c, …)` 仍在用它
         * ⇒ **use-after-scope UB**（C11 6.2.4p2）。审核：本工具链无 ASan 运行时，故无动态复现；
         * 但同文件的兄弟钩子就是正确写法（`c.env = &c.env_buf`）。这里一律改用静态存储。 */
        lz2_inf_fill_env(env, &c.env_buf);
        c.a = a;
        c.env = &c.env_buf;
        c.th = th;
        c.fuel = lz2_fuel_default();
        c.depth = 0u;
        lz2_delta_init(&c.dl, c.delta_buf, (uint32_t)NE_MAX_DELTA);
        if (delta != NULL && delta->ids != NULL) {
            uint32_t k;
            for (k = 0u; k < delta->n && k < (uint32_t)NE_MAX_DELTA; k += 1u) {
                (void)lz2_delta_add(&c.dl, delta->ids[k]);
            }
        }
    }

    saved = lz2_theta_depth(th);
    v = lz2_inf_ty_eq(&c, wf_arg, fr);
    lz2_delta_clear(&c.dl);
    if (lz2_theta_depth(th) != saved) {
        return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    }
    return v;
}

/* ============================================================================
 * 钩子 ③：L23 —— `inf_fix` 第 ③ 步（`R' ≡ R` 对齐）的**路径内**判据
 * ============================================================================
 *
 * ## 为什么需要它（AUDIT-C1 #4 第二轮）
 *
 * 上面那个 `lz2_test_fix_wf_align` **直接调 `inf_ty_eq`**，
 * 因此**不在 `inf_fix` 的代码路径上** ⇒ 把 `inf_fix` ③ 改成恒真，
 * 它 7/7 仍全过 ⇒ **零判据**（P-66：判据不在被测路径上）。
 *
 * ## 本钩子怎么不同
 *
 * 它调 `inf_fix` **本体**（见末尾 `lz2_inf_fix(&c, fx, NULL)`），走真实路径。
 *
 * ## 判据可分（**不需要 stop 开关**）
 *
 * ```text
 * ③ 的两处拒绝 → lz2_v_err(LZ_E_STUCK, fwf)  ⇒ v.at = wf 句柄
 * ⑤ 的拒绝     → lz2_v_err(..., t)           ⇒ v.at = fix 句柄
 * ⇒ at 不同
 * ```
 *
 *   · `wf = App(WF, R)`  ⇒ ③ 过 ⇒ ⑤ 拒 ⇒ `at = fix`
 *   · `wf = App(WF, R2)` ⇒ ③ 拒 ⇒ `at = wf`
 *
 * ⇒ 变异「③ 恒真」⇒ 第二支也落到 ⑤ ⇒ `at = fix` ⇒ **断言失败** ✓
 *
 * ## 夹具
 *
 * ```text
 *   A  : Type                    (Const 900)
 *   R  : A -> A -> Type          (Const 901)
 *   R2 : A -> A -> Type（另一个关系） (Const 903)
 *   P  : A -> Type               (Const 902)
 *   WF : (A -> A -> Type) -> Type (Const 910，**opaque**)
 *   F  : Prop（**故意错**）      (Const 904)   ← 让 ⑤ 必拒
 * ```
 *
 * ⇒ ①②④ 由 `l23_get_type` 供给 ⇒ 全部 YES ⇒ 到达 ③。
 */

#define L23_A   900u   /* A                                 */
#define L23_R   901u   /* R : A -> A -> Type                */
#define L23_P   902u   /* P : A -> Type                     */
#define L23_R2  903u   /* R2 : A -> A -> Type（另一个关系）  */
#define L23_F   904u   /* F : Prop（故意错，让 ⑤ 必拒）      */
#define L23_WF  910u   /* WellFounded : (A->A->Type) -> Type（**opaque**）*/
#define L23_WFTERM 920u /* wf（那个证明），声明类型 = App(WF, R) */

/* ★ **P-56 的修法**：修前这里是一个**文件级** `static lz2_term g_l23_wf_arg`，
 *   `l23_get_type` 直接读它 —— 那个输入**不在任何签名里**。
 *
 * 修后：它进 `lz2_env.ctx` 指向的这块结构。`lz2_env` 的**每一个**回调
 * 第一个参数就是 `ctx`（`whnf.h:46-60`）⇒ `l23_get_type` 要用的两个输入
 * （arena、`wf_arg`）现在**都在参数里**。
 *
 * ⚠ 生命周期：本结构是 `lz2_test_inf_fix_wf_align` 的**栈局部**，
 *   而 `env` 也只在那一次 `lz2_inf_fix` 调用期间有效 ⇒ `ctx` 不逃逸。
 *   （修前的文件级变量恰恰是**会逃逸**的那种：上一次调用的值留到下一次，
 *    只是被"每次都重新赋值"掩盖住了。） */
typedef struct l23_ctx {
    lz2_arena *a;
    lz2_term wf_arg;   /* `L23_WFTERM` 的类型 = `App(WF, wf_arg)` */
} l23_ctx;

/* ⚠ **必须**返回 `NO_BODY`（不是 `MISSING`）：
 *   `MISSING` 表示"无此常量" ⇒ `whnf` 报 `E_BAD_REF` ⇒ ③-2 拒绝。
 *   `NO_BODY` 表示"有常量但无体" ⇒ opaque ⇒ δ 不展开 ⇒ `App(WF,R)` 保持 App 形态。 */
static lz2_lookup l23_get_body(void *ctx, uint32_t id, lz2_term *out) {
    (void)ctx; (void)id;
    if (out != NULL) *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_NO_BODY;
}

/* **不透明**（δ 不展开）—— 与 `get_body` 的 `NO_BODY` 配对。 */
static int l23_is_transparent(void *ctx, uint32_t id) {
    (void)ctx; (void)id;
    return 0;
}

static uint32_t l23_get_height(void *ctx, uint32_t id) {
    (void)ctx; (void)id;
    return 0u;
}

/* `env->get_type`：按 id 返回上表里的类型。
 * ⚠ 返回 `lz2_lookup`（`LZ2_LOOKUP_OK` 表示"有"），**不是** `lz2_err`。
 *
 * ★ **P-56**：`ctx` 现在是 `l23_ctx *`（arena + `wf_arg`）。
 *   两个输入都在签名里 ⇒ 本函数**可枚举**它用的一切。 */
static lz2_lookup l23_get_type(void *ctx, uint32_t id, lz2_term *out) {
    const l23_ctx *k = (const l23_ctx *)ctx;
    lz2_arena *a;
    lz2_term A = LZ2_TERM_NONE, s0 = LZ2_TERM_NONE, s1 = LZ2_TERM_NONE;
    lz2_term t = LZ2_TERM_NONE;

    if (k == NULL || out == NULL) return LZ2_LOOKUP_MISSING;
    a = k->a;
    if (a == NULL) return LZ2_LOOKUP_MISSING;
    *out = LZ2_TERM_NONE;

    if (lz2_const(a, L23_A, &A) != LZ_OK) return LZ2_LOOKUP_MISSING;
    if (lz2_sort(a, 0u, &s0) != LZ_OK) return LZ2_LOOKUP_MISSING;
    if (lz2_sort(a, 1u, &s1) != LZ_OK) return LZ2_LOOKUP_MISSING;

    switch (id) {
    case L23_A:
        *out = s1;                                  /* A : Type */
        return LZ2_LOOKUP_OK;
    case L23_R:
    case L23_R2: {
        lz2_term inner = LZ2_TERM_NONE;
        if (lz2_pi(a, A, s1, 0u, &inner) != LZ_OK) return LZ2_LOOKUP_MISSING;
        if (lz2_pi(a, A, inner, 0u, &t) != LZ_OK) return LZ2_LOOKUP_MISSING;
        *out = t;
        return LZ2_LOOKUP_OK;
    }
    case L23_P:
        if (lz2_pi(a, A, s1, 0u, &t) != LZ_OK) return LZ2_LOOKUP_MISSING;
        *out = t;                                   /* A -> Type */
        return LZ2_LOOKUP_OK;
    case L23_WF: {
        lz2_term inner = LZ2_TERM_NONE, rel = LZ2_TERM_NONE;
        if (lz2_pi(a, A, s1, 0u, &inner) != LZ_OK) return LZ2_LOOKUP_MISSING;
        if (lz2_pi(a, A, inner, 0u, &rel) != LZ_OK) return LZ2_LOOKUP_MISSING;
        if (lz2_pi(a, rel, s1, 0u, &t) != LZ_OK) return LZ2_LOOKUP_MISSING;
        *out = t;                    /* (A -> A -> Type) -> Type */
        return LZ2_LOOKUP_OK;
    }
    case L23_F:
        *out = s0;                                  /* F : Prop（故意错） */
        return LZ2_LOOKUP_OK;
    case L23_WFTERM: {
        /* `wf` 的类型 = `App(WF, k->wf_arg)` —— ③ 要的正是这个形状。 */
        lz2_term wfapp = LZ2_TERM_NONE, wfc = LZ2_TERM_NONE;
        if (k->wf_arg == LZ2_TERM_NONE) return LZ2_LOOKUP_MISSING;
        if (lz2_const(a, L23_WF, &wfc) != LZ_OK) return LZ2_LOOKUP_MISSING;
        if (lz2_app(a, wfc, k->wf_arg, &wfapp) != LZ_OK) return LZ2_LOOKUP_MISSING;
        *out = wfapp;
        return LZ2_LOOKUP_OK;
    }
    default:
        return LZ2_LOOKUP_MISSING;
    }
}

/* ------------------------------------------------------------------ */
/* 判据计数器（AUDIT-C1 #4）：`inf_fix` ③-4 真正调用 `inf_ty_eq` 的次数   */
/* ------------------------------------------------------------------ */
/* ★ 修前它们在 `infer.c` 的**文件级**（`unsigned g_l23_align_calls = 0u;`
 *   在 `#ifdef LZ2_TEST_BUILD` 内 —— 所以它们**不**污染产品二进制，但仍然是
 *   `infer.c` 这个"产品判定文件"里的文件级可变状态）。
 *
 * ★ T3：随本段搬到 `testif.c` ⇒ `infer.c` 里**没有**这两个名字了。
 *   为什么它们仍在这里是文件级、以及为什么这不是白名单：见 `testif.h` 的
 *   "那 2 处"一段（**明说**：它们只能改产品签名才能提升，而产品签名本轮不许变）。
 *
 * ⚠ 不是 `static`：它们由 `lz2_test_inf_fix_align_calls/kind` 读 —— 那是**别的**
 *   函数、同一个 TU。用 `static` 也照样能读（同 TU）。这里保持 `static`，
 *   让它们**不**出现在链接期（产品构建里本文件是空的，测试构建里也不需要
 *   外部可见）—— `-Wall -Wextra` 下"定义了但没用到"会报，所以必须被读。 */
static unsigned g_l23_align_calls = 0u;
static unsigned g_l23_align_kind = 255u;   /* 哨兵：`inf_ty_eq` 未被调用 */

/* 钩子本体：构造 `Fix(A, R, App(WF, wf_arg), P, F)` 并调 `inf_fix` **本体**。 */
lz2_verdict lz2_test_inf_fix_wf_align(lz2_arena *a, lz2_term wf_arg,
                                      lz2_term *out_fix, lz2_term *out_wf) {
    inf_ctx c;
    lz2_env env;
    l23_ctx k;

    /* ★ **CTX-ZERO**：与 `lz2_test_fix_wf_align` 同一条理由 ——
     * `inf_ctx::res` 若不是 0，`inf_case` 会解引用它（崩溃，见上）。 */
    memset(&c, 0, sizeof c);    lz2_theta *th;
    lz2_term A = LZ2_TERM_NONE, R = LZ2_TERM_NONE, P = LZ2_TERM_NONE;
    lz2_term WF = LZ2_TERM_NONE, F = LZ2_TERM_NONE;
    lz2_term wf = LZ2_TERM_NONE, fx = LZ2_TERM_NONE;
    lz2_table refs;
    lz2_verdict v;
    _Alignas(8) unsigned char thbuf[256];   /* R435：`placement_new` 可合法返 NULL，那便是一个真实的安装错误 */
    lz2_term tht[16], thn[16];

    if (a == NULL) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    if (out_fix != NULL) *out_fix = LZ2_TERM_NONE;
    if (out_wf != NULL) *out_wf = LZ2_TERM_NONE;

    if (lz2_const(a, L23_A, &A) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    if (lz2_const(a, L23_R, &R) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    if (lz2_const(a, L23_P, &P) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    if (lz2_const(a, L23_WF, &WF) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    if (lz2_const(a, L23_F, &F) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);

    /* ★ `wf` 是一个**常量**（不是 `App(WF, wf_arg)`），
     *   而它的**类型**由 `l23_get_type` 给出 `App(WF, wf_arg)` ——
     *   这正是 ③ 要的形状（`infer(wf)` 的 whnf 必须是 `App(c, R')`）。
     *   ★ T3/P-56：`wf_arg` 现在随 `l23_ctx` 经 `env.ctx` **作为参数**传进
     *     `l23_get_type`（修前是写一个文件级变量）。 */
    if (lz2_const(a, L23_WFTERM, &wf) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);

    if (lz2_table_new(a, &refs) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    {
        uint32_t j;
        lz2_term fld[5];
        fld[0] = A; fld[1] = R; fld[2] = wf; fld[3] = P; fld[4] = F;
        for (j = 0u; j < 5u; j += 1u) {
            if (lz2_fill(a, &refs, fld[j]) != LZ_OK) {
                return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
            }
        }
    }
    if (lz2_fix(a, refs, &fx) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    if (out_fix != NULL) *out_fix = fx;
    if (out_wf != NULL) *out_wf = wf;

    /* ★ P-56：`wf_arg` 进 `ctx`（**栈局部**，生命周期 = 本次调用）。 */
    k.a = a;
    k.wf_arg = wf_arg;

    env.get_type = l23_get_type;
    env.get_body = l23_get_body;          /* ⚠ 不是 NULL（NULL 会补成返回 MISSING 的 no_body）*/
    env.is_transparent = l23_is_transparent;
    env.get_height = l23_get_height;
    env.ctx = (void *)&k;

    th = lz2_theta_placement_new(thbuf);
    if (th == NULL) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);
    /* R435：`init` 的失败不能吞掉 —— 审核 #433 实测：旧版吞掉后 `c.th` 是未初始化的内存。 */
    if (lz2_theta_init(th, tht, thn, 16u) != LZ_OK) return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);

    c.a = a;
    lz2_inf_fill_env(&env, &c.env_buf);
    c.env = &c.env_buf;
    c.th = th;
    c.fuel = lz2_fuel_default();
    c.depth = 0u;
    lz2_delta_init(&c.dl, c.delta_buf, (uint32_t)NE_MAX_DELTA);

    g_l23_align_calls = 0u;              /* 每次调用前清零 */
    g_l23_align_kind = 255u;             /* 哨兵 */
    v = lz2_inf_fix(&c, fx, NULL);
    lz2_delta_clear(&c.dl);
    (void)lz2_theta_clear(th);
    (void)R;                             /* 只用于构造 `refs`（与修前一致） */
    return v;
}

/* ★ 查询：上一次 `lz2_test_inf_fix_wf_align` 调用里 `inf_ty_eq` 被调了几次。
 *   ⇒ A（对齐）/ B（不对齐）都应当是 **1**；变异「恒真」⇒ **0**。
 *
 * ⚠ 这两个读数**必须**由 `infer.c` 的 ③-4 那一行写。修前写点是
 *   `infer.c:3213-3214` 的 `#ifdef LZ2_TEST_BUILD` 段；T3 之后那一段
 *   **仍然在 `infer.c`**（判定代码不搬），只是它写的两个名字搬到了这里。 */
unsigned lz2_test_inf_fix_align_calls(void) { return g_l23_align_calls; }

/* ★ 上一次调用里 `inf_ty_eq(wf_arg, fr)` 的**返回值**（`lz2_vkind`）：
 *   1 = YES（对齐）、2 = INC/NO（不对齐）、**255 = 该行根本没执行**。 */
unsigned lz2_test_inf_fix_align_kind(void) { return g_l23_align_kind; }

/* ============================================================================
 * ★ 计数器的**唯一写点**（从 `infer.c` 的 `#ifdef LZ2_TEST_BUILD` 段搬来）
 * ============================================================================
 *
 * 修前 `infer.c` 的 ③-4 是：
 *
 * ```c
 *     v = inf_ty_eq(c, wf_arg, fr);
 * #ifdef LZ2_TEST_BUILD
 *     g_l23_align_calls += 1u;
 *     g_l23_align_kind = (unsigned)v.kind;
 * #endif
 * ```
 *
 * `inf_fix` 是 `infer.c` 的 `static` 函数，`testif.c` 调不到 ⇒ 那两行**只能**
 * 留在 `infer.c`（搬走它就等于**搬走判据的写点**，会让 `_calls()` 恒 0 ⇒
 * 测试 100% 红）。⇒ 修法是：写点留在原地，但改成调**本函数**：
 *
 * ```c
 * #ifdef LZ2_TEST_BUILD
 *     lz2_testif_note_align(v);
 * #endif
 * ```
 *
 * 于是 `infer.c` 里**不再有**文件级变量（那正是 P-56 的 2/3 处欠账），
 * 只剩一次**有签名的函数调用** —— 效应 `eᵢ` 从"一个隐形的格子"变成了
 * "一个可以从签名枚举的目标"。
 *
 * ⚠ 为什么不是"把计数器塞进 `inf_ctx`"：那要改 `infer.h` 的
 *   `struct lz2_inf_ctx` ⇒ 改**产品**结构布局 ⇒ 产品二进制变化 ⇒
 *   违反本轮"产品零变化"。而本函数在 `#ifdef` 里 ⇒ 产品构建里那一行
 *   **不存在**（`infer.c` 的那两行同样在 `#ifdef` 里）。
 */
void lz2_testif_note_align(lz2_verdict v) {
    g_l23_align_calls += 1u;
    g_l23_align_kind = (unsigned)v.kind;
}

#endif /* LZ2_TEST_BUILD */
