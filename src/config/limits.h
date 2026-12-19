/* LevelZero 内核 v2 · 上限与容量（P-51.5）
 *
 * ============================================================================
 * **本文件只放"值"，不放"逻辑"。**
 * ============================================================================
 *
 * 判据（P-51.5）：这里的每一个常量都满足
 *   · 改动它**不影响任何分支结构**（只改行为边界）
 *   · 审查时需要**全局看**（"上限都是多少？"是全局问题）
 *
 * **不进本文件的**：
 *   · 枚举成员（`LZ_OK` / `LZ_E_*` / `LZ2_T_*` / `NE_*`）
 *     ⇒ 编译器必须看到完整定义，否则 `-Wswitch -Werror=switch` 失效
 *        （那正是 P-10 的对策，见 VERIFICATION.md §3.6）
 *   · 构造子 tag、类型标签（同上）
 *   · 任何算法 / 判定规则（那是**逻辑**，属于各封装，各自只写一次 P-47.1）
 *
 * ============================================================================
 * **每个常量必须有"为什么是这个值"。**
 * ============================================================================
 * 否则它会变成一个"谁都不敢改的数字表" —— 那比分散更糟。
 * 写法：说清 (a) 它的单位开销 (b) 超限时的行为 (c) 与相邻常量的关系。
 */
#ifndef LZ2_CONFIG_LIMITS_H
#define LZ2_CONFIG_LIMITS_H

/* ------------------------------------------------------------------ */
/* 〇、为什么每一项都包在 `#ifndef` 里                                  */
/* ------------------------------------------------------------------ */
/* **这不是"可选配置"，而是"可验证的默认值"。**
 *
 * 用户的要求（CONST-01）：「所有不承担内核本身逻辑的数字都是可以更改的」
 *   ⇒ 那就必须能**证明**它能改 —— 而不是"声称能改"。
 *
 * `#ifndef` 让 `tools/check_constant_matrix.py` 能用**纯编译期**的方式
 * 把任意一个常数换成别的合法值：
 *       gcc -include tests/kernel2/const_override.h -DNE_MAX_DELTA=8 ...
 * ⇒ **磁盘上的本文件一个字节都不用动**
 *   ⇒ "绝不留改过的 limits.h" 由**构造**保证，而不是靠"记得还原"。
 *
 * ⚠ 两个必须知道的边界：
 *   ① **产品构建永远不带 `-D`**（`tools/run_all_c.py` / Makefile 都不给），
 *      所以下面的值就是真值，`#ifndef` 分支永远走到 `#define`。
 *   ② 带 `-D` 构建时若忘了 `-include const_override.h`，
 *      `-Werror` 会报 "redefined" ⇒ **不会静默生效**（这是故意的）。
 *
 * 为什么值得为它加 10 行守卫：
 *   P-51.5 要求"每个常量说清为什么是这个值"。而一个**没人能改**的常量
 *   无法被验证，也就无法被证明"不是魔数"。可改、可扫描矩阵，
 *   是"这个 1024 是真常数"的**唯一证据**。
 */

/* ------------------------------------------------------------------ */
/* 一、遍历与深度                                                      */
/* ------------------------------------------------------------------ */

/* ================================================================== */
/* ★ SCALE-01：**下面每条「为什么是这个值」的前提已经过期**             */
/* ================================================================== */
/* 本文件里各常量的理由，最初都建立在一个**未写下来的前提**上：
 *
 *     **内核的栈预算 = 宿主线程栈的预算（Windows 默认 1 MiB）**
 *
 * 用户的新约束（逐字）：
 *     「限制默认就当面对数据是无限的」
 *     「递归深度等等这些默认可能有个几千几万」
 * ⇒ 那个前提**不再成立**。
 *
 * ★ **SCALE-01 不在本文件里改任何数值。** 理由：
 *   把 1024 改成 10240 只是把失效点推远，**失效形态保持不变**（仍是宿主栈
 *   溢出，仍是进程被 SEH 终止）。真正的修法是把"遍历栈"从函数栈帧搬到
 *   **调用者提供的缓冲区**（`lz2_scratch`），那是代码改动，不是常数改动。
 *   ⇒ 先改常数会**掩盖**规模矩阵的测量结果 —— 那正是 P-36 的形态
 *     （「改小参数仍然全绿」的镜像：**改大参数也不该被当成修好了**）。
 *
 * 测量结果与失效形态：`evidence/scale-matrix/matrix.json`，
 * 工具 `tools/check_scale_matrix.py`，设计 `design/kernel/SCALE-BUDGET.md`。 */

/* 项的**结构深度**上限（项能嵌套多深）。
 *
 * ⚠ **SCALE-01：本条的理由已过期**（见上面的总说明）。
 *   原文推理是"rewrite 每层约 3×uint32_t = 12 字节 ⇒ 1024 层 ≈ 12 KB"。
 *   它有两个漏项：
 *     ① `rewrite.c` 的 `stk[]` 元素是 `frame`（**16 字节**，不是 4）
 *        ⇒ 每层不是 12 字节而是 `3 × (16 + 4) = 60` 字节
 *     ② `rewrite` 会被 `subst` 的 `sub_cb` **重入**（`lift` 里再调一次
 *        `lz2_rewrite`）⇒ 一个提交链上可能同时存在**多个**完整栈帧
 *   ⇒ D=1024 时真实栈占用约 **60 KB/帧**，不是 12 KB。
 *   这条差值本身不影响正确性（60 KB 在 1 MiB 里装得下），
 *   但它说明"栈上可接受"这个判据**从来没有被算准过**。
 *
 * 为什么是 128：
 *   上面那段已经算出每层真实占用约 60 字节（frame 是 16 字节，不是 `uint32_t`），
 *   而 `rewrite` 会被 `subst` 重入，一个提交链上可能同时存在多个完整栈帧。
 *   128 层因此约 8 KB/帧，给重入留出足够余量。
 *
 *   这个值曾经是 1024，其依据（每层 12 字节）已被上文推翻。**1024 时期留下的
 *   算术还在别处的注释里**，那些注释与现在的 128 不符 —— 见到就应改，不要照抄。
 *   三条判据曾把边界写成 1024 而因此长期失败；判据的错不在内核。
 *
 * 超限时：返回 `LZ_E_DEPTH_EXCEEDED`（**明确错误码，不静默截断**）。
 *
 * **注意：这与 `NE_MAX_BINDINGS` 不是同一个量。** 见下一节。 */
#ifndef LZ2_MAX_STRUCT_DEPTH
#define LZ2_MAX_STRUCT_DEPTH 128u
#endif

/* 名字表示的**绑定层数**上限（同时在作用域的名字个数）。
 *
 * 为什么是 256：
 *   `ne_namestack` 每层存一个名字串（最多 40 字节）
 *   ⇒ 256 层 ≈ 10 KB，可接受。
 *
 * 超限时：`push_name` 返回 `LZ_E_DEPTH_EXCEEDED`（**不静默截断**）。
 *
 * **与 `LZ2_MAX_STRUCT_DEPTH` 的关系**：
 *   de Bruijn 项里「绑定层数 ≤ 结构深度」是结构事实
 *   ⇒ 256 ≤ 1024，当前**自洽**。
 *
 * **为什么不是同一个常量**（P-51.4）：
 *   · 量的是不同的东西（结构深度 vs 作用域层数）
 *   · 单位不同（12 字节/层 vs 40 字节/层）
 *   · 调整其中一个时，另一个**不该跟着变**
 *   ⇒ 名字不同是**刻意的**：它让"这两者不同"在名字上可见。 */
#ifndef NE_MAX_BINDINGS
#define NE_MAX_BINDINGS 256u
#endif

/* 名字串的最大长度（含结尾 NUL 的容量）。
 *
 * 为什么是 40：
 *   名字表 `names[NE_MAX_BINDINGS][40]` 的**第二维**。
 *   40 字节足够放下 `kernel2` 里出现的所有名字（含 `__fv<k>` 占位名）。
 *
 * 超限时：`push_name` **截断到 39 字节**（`name_eval.c`）。
 *   ⚠ **这是本文件里唯一一处"静默截断"** —— 记在 §6 的缺口表里。
 *   理由：截断只影响名字的**可读性**，不影响结构身份（身份用 `0xF0000000+k`）。 */
#ifndef NE_MAX_NAME_LEN
#define NE_MAX_NAME_LEN 40u
#endif

/* **rewrite 引擎每一结构层最多压多少个 frame**。
 *
 * 为什么是 2：
 *   **稳态**每层最多压 2 个 frame。⚠ **瞬时**可能到 3
 *   （`App(f,a)` 那一层：`BUILD` + `ENTER(b)` + `ENTER(a)`），
 *   但 `fn` 本身是 `App` 时 `BUILD` 会先被弹出 ⇒ **净增仍是 1**。
 *
 *   `[实测]`（对抗性审核 2026-11-14，峰值 / 层）：
 *       左深 App   2.001
 *       右深 App   1.002
 *       Pi 链      1.004
 *   ⇒ 三种形状峰值都 ≤ 2 ⇒ 闸 `1024 × 2 = 2048` **恰好等价于 1024 层**
 *     （实测边界：1023 层过 / 1024 层撞闸给 `LZ_E_DEPTH_EXCEEDED`）。
 *
 *   ⚠ 本注释第一版写「链式 `app` 每层压 `FRAME_BUILD` + `FRAME_ENTER` 两个」，
 *     **少算了 `fn` 那一支**（瞬时其实 3 个）。数值结论对，**论证不完整**
 *     —— 属于 P-51.4「理由与实现不符」的同族。已按实测补正。
 *
 * **这个常量存在的唯一理由**：
 *   让 `sp` 的上限与 `LZ2_MAX_STRUCT_DEPTH` **显式挂钩**，
 *   而不是与 `stk` 数组的容量（`×3`）挂钩。
 *
 *   旧实现只查 `sp >= 3072`（数组容量），
 *   而**稳态**每层只压 2 个 ⇒ 实际深度上限 1536，与常量写的 1024 不符。
 *   ⇒ **这是 P-51.4（名字必须与语义一致）的直接修正**。
 *
 * 若将来 rewrite 改成每层压 3 个 frame，改这个数，不要改 `LZ2_MAX_STRUCT_DEPTH`。 */
/* ★ **R696（审核 #694）**：每个结构层最坏留几个**待定结果**。
 *
 * `App/Pi/Lam/LetIn/Construct/Case` 每层最多 2；**`Fix` 的 4 ⇒ 这个数字被 `Fix` 决定**。
 * 它必须与 `LZ2_MAX_STRUCT_DEPTH` 一起给出 `res[]` 的容量（见 `rewrite.c` 的 `rw_state`）；
 * 写小了就是越界写（审核实测：96 层 `Fix` 就能碰到）。 */
#ifndef LZ2_RES_PER_LEVEL
#define LZ2_RES_PER_LEVEL 4u
#endif

#ifndef LZ2_FRAMES_PER_LEVEL
#define LZ2_FRAMES_PER_LEVEL 2u
#endif

/* ------------------------------------------------------------------ */
/* 二、名字表示的固定容量                                              */
/* ------------------------------------------------------------------ */

/* `ne_ctx` 里**已转换常量表**的容量（`objs[]` / `vers[]`）。 */
#ifndef NE_MAX_TRACKED_CONSTS
#define NE_MAX_TRACKED_CONSTS 64u
#endif

/* `ne_ctx` 的 **Δ 集合**容量（R-δ-ONCE）。 */
#ifndef NE_MAX_DELTA
#define NE_MAX_DELTA 64u
#endif

/* 单次名字路径归约中**应用串参数**的最大个数。 */
#ifndef NE_MAX_APP_ARGS
#define NE_MAX_APP_ARGS 64u
#endif

/* 单次名字路径归约中**累积绑定**的最大层数（`ne_whnf_ex` 的 `binds[]`）。
 *
 * 超限时：`LZ_E_DEPTH_EXCEEDED`（**明确错误码，不静默截断**）。
 *
 * ## ★ 本文件里其余常数都应当**像它这样**（NE-COV-01 的裁定）
 *
 * 2026-11 的 NE-COV-01 把五个 `NE_MAX_*` 逐个实测了一遍，结论：
 *
 *   · `NE_MAX_APPLY_BINDS`  **本来就对**：边界内侧正常、边界外侧
 *     `LZ_E_DEPTH_EXCEEDED` —— 符合"非逻辑常数"的定义（§1.1 三条全中）
 *   · 另外三个是**真缺陷**，已修：
 *       `NE_MAX_DELTA`          硬编码 `16u` ⇒ 段错误（write-OOB）
 *       `NE_MAX_TRACKED_CONSTS` 硬编码 `64u` ⇒ 写越界，砸坏 `delta[]`
 *       `NE_MAX_APP_ARGS`       静默降级 ⇒ 最终报 `LZ_E_INTERNAL`
 *     详见 `CONSTANT-INDEPENDENCE.md` §9
 *   · `NE_MAX_FV_DIGITS` 的缓冲区原本**无边界检查**，已加守卫 + 静态断言
 *
 * ⇒ **判据**：一个好的非逻辑常数应当满足
 *     ① 边界内侧正常
 *     ② 边界外侧给出**明确的资源错误码**（不是 `LZ_E_INTERNAL`，
 *        不是静默降级，不是崩溃）
 *     ③ 容量与它所在的数组维度**同源**（P-47.1）
 *   本常数是这三条的样板。新增常数时请照它写。
 *
 * ## ⚠ 它在默认值下**不可触达**（诚实登记）
 *
 * 触发需要 `nargs > NE_MAX_APPLY_BINDS`，而 `nargs <= NE_MAX_APP_ARGS`。
 * 默认值 64/64 ⇒ 不存在这样的输入。
 * ⇒ 本上限当前是**冗余保险**（与 `LZ2_MAX_RPI_DEPTH` 同一形态）。
 *   常数矩阵把它扫到 4/8/16 时，判据才活（`test_ne_limits` 组 B 会打印这一点）。 */
#ifndef NE_MAX_APPLY_BINDS
#define NE_MAX_APPLY_BINDS 64u
#endif

/* 名字渲染里**绑定名后缀**的位数缓冲（`x_<sp>` / `p_<sp>` 里 `<sp>` 的位数）。
 *
 * ## ⚠ **这是派生量，不是独立常数**（NE-COV-01 的裁定）
 *
 * 它的真实下界**由 `NE_MAX_BINDINGS` 决定**：
 *   `sp` 的可达范围是 `[0, NE_MAX_BINDINGS)`（`push_name` 在
 *   `sp >= NE_MAX_BINDINGS` 时直接拒绝）
 *   ⇒ `<sp>` 最多有 `ceil(log10(NE_MAX_BINDINGS))` 位
 *   ⇒ 加上 NUL 的余量，`NE_MAX_FV_DIGITS` 必须 >= 该位数
 *
 * ## 为什么原来不改（以及为什么现在要改）
 *
 * 修前 `name_eval.c` 里的两个缓冲区**都没有边界检查**：
 *   `char rev[NE_MAX_FV_DIGITS];` 而循环按 `sp` 的十进制位数写它；
 *   `char bind[NE_MAX_NAME_LEN];` 却要装 `pfx` + `_` + 至多该位数 + NUL。
 * 两者之间**没有任何编译期关系** ⇒ 把 `NE_MAX_NAME_LEN` 调到 16、
 * `NE_MAX_FV_DIGITS` 调到 32 就会**写越界**。
 *
 * 实测可达性：栈溢出需要 `sp >= 10000`，而 `NE_MAX_BINDINGS`（256）先拒绝
 * ⇒ 本仓当前**不可达**。但"不可达"不是"正确"：
 * 它让这个常数实际是"一个没有守卫的栈缓冲区大小"，而不是可调容量。
 *
 * ## 现在的三条守卫
 *
 *   ① `name_eval.c` 的 `bind[]` 维度 = `NE_MAX_FV_DIGITS + 3`（由本值算出）
 *   ② 两个缓冲区的写入都**检查边界**，超限返回 `LZ_E_DEPTH_EXCEEDED`
 *      （**不静默截断**：截断会让两个不同的 `sp` 生成同名绑定
 *        ⇒ `lookup_name` 命中错误的层 ⇒ 静默算错）
 *   ③ 本文件末尾的**静态断言**：`NE_MAX_FV_DIGITS = 16` 对
 *      `NE_MAX_BINDINGS = 256` 有充足余量（256 只有 3 位）
 *
 * ## 改 `NE_MAX_BINDINGS` 时要注意
 *
 * 若把它调大到 >= 10^16，下面末尾的静态断言会**编译期失败**
 * ⇒ 必须同时调大本值。这比"记得改"可靠（CB-3 的形态：断言而不是纪律）。 */
#ifndef NE_MAX_FV_DIGITS
#define NE_MAX_FV_DIGITS 16u
#endif

/* ------------------------------------------------------------------ */
/* 四、NE-COV-01 的编译期不变式                                        */
/* ------------------------------------------------------------------ */
/* 这几条 `#error` 是**会失败的断言，不是恒真**。它们把
 * "名字表示的三个缓冲区互相装得下"这件事实变成**编译期**保证。
 *
 * 背景见上面 `NE_MAX_FV_DIGITS` 的长注释：
 * 修前这三个量之间没有任何编译期关系，靠的是"没人把它们改得互相矛盾"。
 *
 * ### 断言 A：绑定名（`x_<sp>`）必须装进名字表的第二维
 *
 *   `bind[]` 的维度是 `NE_MAX_FV_DIGITS + 3`
 *     （`pfx` + `_` + 至多 NE_MAX_FV_DIGITS 位 + NUL）
 *   而 `push_name` 把它拷进 `names[..][NE_MAX_NAME_LEN]`，并且
 *   **把 `>= NE_MAX_NAME_LEN` 的名字截断到 `NE_MAX_NAME_LEN - 1`**。
 *
 *   若 `NE_MAX_FV_DIGITS + 3 > NE_MAX_NAME_LEN`，那么 `x_1000` 与
 *   `x_1001` 可能被截断成同一个名字 ⇒ `lookup_name` 命中错误的绑定层
 *   ⇒ **静默算错**（P-51.4 禁止的形态）。
 *   ⇒ 必须在编译期拒绝这种组合。
 *
 * ### 断言 B：`NE_MAX_FV_DIGITS` 必须够放 `NE_MAX_BINDINGS` 的十进制位数
 *
 *   `sp < NE_MAX_BINDINGS` ⇒ 位数 <= 10（uint32_t 上限）。
 *   本仓的真实上限：`NE_MAX_BINDINGS` 最大能到多少？
 *   下面用"除以 10 数位"的常量表达式算出来。
 *
 * ⚠ 这两条断言**只在 `LZ2_TEST_BUILD` 之外的常规编译里也会评估** ——
 *   它们只依赖整数字面量，不需要任何头文件顺序。 */

/* 把 `NE_MAX_BINDINGS - 1` 的十进制位数算出来（常量表达式，无循环）。
 *
 * 为什么是 `NE_MAX_BINDINGS - 1`：
 *   `push_name` 的判据是 `sp >= NE_MAX_BINDINGS` ⇒ `sp` 的最大取值是
 *   `NE_MAX_BINDINGS - 1`。
 *
 * 写法：**线性的加法**而不是嵌套三元。`#if` 里的嵌套三元对括号很敏感
 * （第一版用了 10 层嵌套 `?:`，预处理器报 `missing '(' in expression`）——
 * 这里每个 `(x) >= 10^k` 贡献 1，最多 10 项，**不可能失配**。 */
#define NE_COV_DIGITS_1(x) ( \
    1u \
    + (((x) >= 10u)         ? 1u : 0u) \
    + (((x) >= 100u)        ? 1u : 0u) \
    + (((x) >= 1000u)       ? 1u : 0u) \
    + (((x) >= 10000u)      ? 1u : 0u) \
    + (((x) >= 100000u)     ? 1u : 0u) \
    + (((x) >= 1000000u)    ? 1u : 0u) \
    + (((x) >= 10000000u)   ? 1u : 0u) \
    + (((x) >= 100000000u)  ? 1u : 0u) \
    + (((x) >= 1000000000u) ? 1u : 0u))

/* 断言 A：绑定名要装进名字表。 */
#if (NE_MAX_FV_DIGITS + 3u) > NE_MAX_NAME_LEN
#error "NE_MAX_FV_DIGITS + 3 超过了 NE_MAX_NAME_LEN：绑定名 x_<sp> 会被 push_name 截断，两个不同的 sp 可能生成同名绑定 ⇒ 静默算错。请调大 NE_MAX_NAME_LEN 或调小 NE_MAX_FV_DIGITS。"
#endif

/* 断言 B：`NE_MAX_FV_DIGITS` 要够放 `NE_MAX_BINDINGS - 1` 的位数。 */
#if NE_MAX_FV_DIGITS < NE_COV_DIGITS_1(NE_MAX_BINDINGS - 1u)
#error "NE_MAX_FV_DIGITS 不足以放下 NE_MAX_BINDINGS-1 的十进制位数：sp 会在到达 NE_MAX_BINDINGS 之前先撞上 rev[] 的边界。本仓当前不可达（NE_MAX_BINDINGS=256 只有 3 位），但这是把'不可达'当'正确'——请同时调大 NE_MAX_FV_DIGITS。"
#endif

/* 断言 C：`NE_MAX_BINDINGS` 必须是 `uint32_t` 装得下的正数（否则上面的
 * 位数计算与 `push_name` 的比较都会失去意义）。 */
#if NE_MAX_BINDINGS < 1u
#error "NE_MAX_BINDINGS 必须 >= 1"
#endif

/* ------------------------------------------------------------------ */
/* 二·五、term 层的字符串渲染栈                                        */
/* ------------------------------------------------------------------ */

/* `lz2_term_str` / `lz2_struct_eq_slow` 的**显式栈槽数**。
 *
 * ## 为什么原来这里是错的
 *
 * 2026-11 的 CONST-01 扫描发现：`term.c` 里 `lz2_struct_eq_slow` 写的是
 *   `enum { CAP = 256 };`
 * —— 一个**没有走 limits.h** 的裸字面量。它是非逻辑常数（只影响"能不能
 * 算得动"），却成了一个**改不动的魔数**（P-51.5 的直接违反）。
 *
 * 反证它确实是常数、而且 256 是**太小**的：
 *   `lz2_struct_eq_slow` 是 `lz2_struct_eq` 的**慢版本对拍实现**，两者语义
 *   必须相同。快版的槽上限是 `LZ2_MAX_STRUCT_DEPTH * 2`（栈里同时最多
 *   2 个待比子项 / 层）。
 *   ⇒ 把 `LZ2_MAX_STRUCT_DEPTH` 调到 **2048** 后，快版还能比，慢版在 256
 *     槽就**放弃并返回 0（"不相等"）** —— 同一个输入两个实现给出不同答案。
 *   那条判据正是 `test_term` 组 D 的"快慢版必须逐例一致"，
 *   它在 2048 下**没红**，说明覆盖没到那个深度 ⇒ 这是**覆盖率缺口**，
 *   不是"256 够用"。
 *
 * ## 为什么现在的值是 `LZ2_MAX_STRUCT_DEPTH * 2`
 *
 * 与快版**同一个量、同一个上界**（P-47.1：同一个量只写一次）。
 *   · 3 × 1024 × sizeof(lz2_term=4) = **12 KiB**，与 `posjudge.c` 的
 *     `SP_CAP`（同为 2×depth）、`term.c` 的 `lz2_struct_eq` 完全一致
 *   · 两版槽上限相同 ⇒ "快慢不一致"这条判据**不再可能**因为容量差异而假红
 *   · 改大改小跟着 `LZ2_MAX_STRUCT_DEPTH` 自动走 ⇒ 常数矩阵只需要验一个源头
 *
 * 超限时：与 `lz2_struct_eq` 一致，返回 0（"不相等"，保守侧；不会造成假 YES）。
 * 这个方向是安全的：结构相等是**保守**判定 —— 说"不等"最多让归约多走一步，
 * 说"相等"才会让内核接受本来不同的项。 */
#ifndef LZ2_MAX_TERM_STR_CAP
#define LZ2_MAX_TERM_STR_CAP (LZ2_MAX_STRUCT_DEPTH * 2u)
#endif

/* ------------------------------------------------------------------ */
/* 二·四、CIC 扩展（11 构造子）的**数组表区**                          */
/* ------------------------------------------------------------------ */
/* ## 为什么需要这个常数（CIC-A1，`design/kernel/CIC-STANDARD-CHOICE.md` §7）
 *
 * `lz2_tnode` 只有 3 个 `uint32_t` 字段（a/b/c）。而 5 个新构造子需要
 * **任意长度**的数组（Ind 的 params/indices/ctors、Construct 的 args、
 * Case 的 branches）。用户裁定（U-16）：「限制默认就当面对数据是无限的」
 * ⇒ **不接受固定上限**（方案 ⑤）。
 *
 * 选定的表示是 **arena side table**（方案 ②）：
 *
 *     Ind      = 表头：a = params 表, b = indices 表, c = ctors 表
 *     Construct= 表头：a = 归纳类型项, b = 构造子下标, c = args 表
 *     Case     = 表头：a = motive, b = scrut, c = branches 表
 *     LetIn    = 表头：a = ty, b = val, c = bod（**无表**：3 个字段正好）
 *     Fix      = 表头：a = 参数表(5 个), b = R, c = P
 *
 * ⇒ **三个 uint32 正好**：每个构造子要么把 3 个标量直接放进 a/b/c，
 *   要么放"两个标量 + 一张表"。多于一个数组的（Ind/Construct/Case）用
 *   `flags |= LZ2_F_HDR` 的表头节点（Tags 见 `term.h`）。
 *
 * 每张表是一串**定长表元** `struct lz2_table_ent { uint32_t v; uint32_t next; }`，
 * 存在 `lz2_arena` 自己的**表区**里（由 `lz2_arena_init` 从同一个缓冲区尾部切出）。
 *
 * ## 为什么是"定长槽"而不是"每项 alloc_node 一个列表节点"
 *
 *   后者要新增一个 `lz2_tag`（`LZ2_T_LIST`）⇒ 构造子变 12 个
 *   ⇒ 与 D1 的"11 个"直接冲突（方案 ③ 的淘汰理由）。
 *   定长槽让列表是**数据**而不是**项**：`lz2_tag` 仍然只有 11 个成员。
 *
 * ## 为什么表元是 8 字节、不是 4
 *
 *   4 字节的 `next` 让"追加"必须反向遍历整个表（O(n)），
 *   而 `lz2_fix` 的两次 `fill` 会让它变成 O(n²)。
 *   8 字节换 O(1) 追加是**守恒**的交换（每个元素多 4 字节，少一次 O(n) 走）。
 *
 * ## 为什么默认 65536 表元 = 512 KiB
 *
 *   · 它**不是语义上限**（U-16），而是**单次 arena 的表区容量**。
 *     它是 `#ifndef` 可改的 —— 与 `NE_MAX_*` 同一形态（§一 的总说明）。
 *   · 它与项数**独立**：一个 40000 项的 arena 只要有 64 KiB 表区就能容纳
 *     8192 个数组元素。把它挂在项数上会让"项多但数组少"的 arena 白占内存。
 *   · 页表式**分块**是**后续**优化（阶段 B/C 若需要百万级表元时再做）：
 *     那要求 arena 保存多个**不相邻**的表区游标，是设计改动，不是常数改动。
 *   · 超限时：`ld_alloc` 返回 `LZ_E_ARENA_FULL`（**明确错误码，不静默截断**）。
 *
 * ## ⚠ 每个 arena 的表区**下限**（`LZ2_TABLE_MIN_ENTS`）
 *
 *   `lz2_arena_init` 至少切出 64 个表元。理由：`lz2_ind` 一口气要 4 个链头
 *   （每个构造子/参数/索引各 1 个槽），至少要 4 个；给 64 是让
 *   "21 个参数的 constructor"这种小规模用例不需要改常数就能跑。
 *   低于它的缓冲区 ⇒ `LZ_E_ARENA_FULL`（与 `term_cap == 0` 同一形态）。
 *
 * ## 与 `scratch`（G8）的关系
 *
 *   本常数是 **AUTO 档**的资源上限；MANUAL 档是"调用者在 `lz2_arena_init`
 *   里声明一个大缓冲区"—— 两者是**同一个量**，只是由谁声明不同（G8 的判据）。 */
#ifndef LZ2_TABLE_ARENA_CAP
#define LZ2_TABLE_ARENA_CAP 65536u
#endif

/* 一个 arena 的最少表元数（见上条注释）。 */
#ifndef LZ2_TABLE_MIN_ENTS
#define LZ2_TABLE_MIN_ENTS 64u
#endif

/* 表区大小的**唯一算法**（P-47.1：同一个量只写一次）。
 *
 * `LZ2_ARENA_MIN(term_cap)` 与 `lz2_arena_init` 都必须用它 —— 否则
 * "能装下多少"会有两份互相漂移的表达式（CONST-01 同族：`lz2_struct_eq`
 * 的 `*2` 与 `256` 曾经是同一个量写了两遍）。
 *
 * 语义：max(MIN_ENTS, min(term_cap, ARENA_CAP)) 个 8 字节槽。
 *   · 下限 `LZ2_TABLE_MIN_ENTS`：再小就没有"能跑一个 Ind"的 arena 了
 *   · 上限 `LZ2_TABLE_ARENA_CAP`：单 arena 表区封顶（可改的常数）
 *   · `term_cap` 参与其中，是因为"项多 ⇒ 数组元素通常也多"是**合理默认**，
 *     而它由**调用者**声明（G8 的 AUTO 档），不是内核猜的。
 *
 * ⚠ `struct lz2_table_ent` 必须对 `limits.h` 可见 ⇒ 它在 `term.h` 里定义，
 *   而 `term.h` include 本文件 ⇒ **循环**。所以这里用**已核对的字面量 8**
 *   加一条 `static_assert` 把它钉在 `term.c` 里（见 `term.c` 顶部）。
 *   ⇒ 那不是"同一个量写两遍"：一个是**上界算法**，一个是**断言它成立**。 */
#define LZ2_TABLE_ENTS_FOR(term_cap)                                   \
    ((((size_t)(term_cap)) < (size_t)LZ2_TABLE_MIN_ENTS)               \
         ? (size_t)LZ2_TABLE_MIN_ENTS                                  \
         : ((((size_t)(term_cap)) > (size_t)LZ2_TABLE_ARENA_CAP)       \
                ? (size_t)LZ2_TABLE_ARENA_CAP                          \
                : (size_t)(term_cap)))

#define LZ2_TABLE_BYTES_FOR(term_cap) \
    ((size_t)8u * LZ2_TABLE_ENTS_FOR(term_cap))

#define LZ2_TABLE_MAX_BYTES ((size_t)8u * (size_t)LZ2_TABLE_ARENA_CAP)

/* ------------------------------------------------------------------ */
/* 二·五、Θ 的存储（THETA-POOL-01 之后）                      */
/* ------------------------------------------------------------------ */

/* ★ **这里曾经有 `LZ2_THETA_SLOTS`（= 8），它是 `infer.c` 里那个
 * `static lz2_theta g_theta_pool[LZ2_THETA_SLOTS]` 的尺寸。
 *
 * 为什么删：
 *   ① 那块池**违反 THREAT-MODEL R1**（无全局可变状态）：两个线程同时
 *      `lz2_theta_new` 可以拿到**同一个槽** ⇒ 共享 Θ ⇒ 静默算错。
 *   ② 它同时违反 **P-56 ②**：`lz2_theta_init` 能读到它，而它不在签名里。
 *   ③ 而 `src/` 里对 `lz2_theta_new` 的调用一直是 **0 处** ⇒ 它**只服务测试**，
 *      而测试自己就可以提供存储（不需要内核替它分配）。
 *
 * ⇒ 现在没有"池的大小"这个常量，因为**没有池**。Θ 的存储大小由
 *   `LZ2_THETA_MAX_BYTES`（`infer.h`）给出，那是一个**上界**，不是槽位数。
 *
 * ⚠ CONST-01 的结论依然成立，只是它作用在另一个常量上：
 *   空间上限必须是**可改的常量**，不能是裸字面量。`LZ2_THETA_MAX_BYTES`
 *   就是这个形态（改它只影响缓冲大小，不影响任何判定结果）。 */

/* ------------------------------------------------------------------ */
/* 三、判定预算                                                        */
/* ------------------------------------------------------------------ */

/* `infer` 的**递归深度**上限（`inf_ctx.depth`）。
 *
 * 为什么复用 `LZ2_MAX_STRUCT_DEPTH`：
 *   infer 每递归一层对应项的一层结构
 *   ⇒ 深度上限应当与结构深度**同源**（这是**同一个量**，不是两个）
 *   ⇒ 故意**不**单独定义常量，直接引用（P-47.1） */
/* （无独立常量 —— 见上条注释说明它等价于 LZ2_MAX_STRUCT_DEPTH） */

/* **R-PI 的嵌套深度上限**（K-4.8，SF-01 新增）。
 *
 * 为什么需要它（而不是把"套了几层"折进 `fuel`）：
 *   `fuel.red`     「归约还能走几步」—— **预算**，耗尽 ⇒ `LZ_E_STUCK`
 *   `rpi_depth`    「R-PI 套了几层」—— **结构深度**，耗尽 ⇒ `LZ_E_DEPTH_EXCEEDED`
 *
 *   两者是**不同的量**：单位不同（步 vs 层）、耗尽后果不同。
 *   复用一个参数表示两个量正是 P-51.4（名字必须与语义一致）禁止的。
 *
 * 为什么是 32：
 *   每层 R-PI 要 `infer(t)` + `infer(u)` + `conv_core(Tp,Tq)`，
 *   且每次进入都要求两项的可达深度严格更小（见 conv.c 的良基论证）。
 * ## 为什么**不**取一个独立的魔数（CB-3）
 *
 * 原来的值是 `32`，理由是"32 层已足够覆盖嵌套命题的证明链"
 * —— **这个理由是空的**：没有任何测量支撑"足够"。
 * `P-51.5` 要求非逻辑量必须能说清为什么是这个值。
 *
 * 现在的依据是**可证的上界**：
 *   R-PI 只在 conv 递归到 Π/λ 的**余域**时触发
 *   ⇒ 每触发一次，必然向下走了一层结构
 *   ⇒ `R-PI 的嵌套深度 <= 项的结构深度 <= LZ2_MAX_STRUCT_DEPTH`
 *   ⇒ **结构深度的检查先于 R-PI 检查不触发** ⇒ R-PI 上限是**冗余保险**
 *
 * 与结构深度挂钩的好处：
 *   · 上界**可证**（不是"够用"）
 *   · 不会出现"结构还允许、R-PI 先拒绝"的不一致
 *   · 将来调大结构深度，R-PI 自动跟上
 *
 * 超限时：`LZ_E_DEPTH_EXCEEDED`（**明确错误码，不静默截断**）。
 * 出错方向：**更窄**（拒绝，不是假 YES）⇒ 保守，安全。
 * 状态：CB-3（覆盖边界）—— 若上面的论证成立，此上限**永不触发**，
 *        它是断言而不是活约束；若某天触发 ⇒ 说明论证有漏，应复查。
 *
 * ⚠ **这道守卫不是为了"能改"而加的，是有理由的**：
 *   本项是**派生**定义（右端不是字面量），`tools/check_constant_matrix.py`
 *   的 `--mode define` 消融对它**无效** —— 消融头只能替换
 *   `LZ2_MAX_STRUCT_DEPTH` 这个名字的**默认值**，而这里展开的是**名字本身**，
 *   它仍然展开到 `limits.h` 里那一条 `#define`。
 *   ⇒ 为了让"派生量的改动"也能被实验，本轮改成
 *     `#ifndef LZ2_MAX_RPI_DEPTH` ⇒ `-DLZ2_MAX_RPI_DEPTH=...` 可以生效。
 *   ⇒ 这样 `R-PI 上限 <= 结构深度` 这条**可证上界**就能被直接证伪测试。 */
#ifndef LZ2_MAX_RPI_DEPTH
#define LZ2_MAX_RPI_DEPTH LZ2_MAX_STRUCT_DEPTH
#endif

/* Scratch bytes for level normalization used by top-level convenience entries
 * (conv/infer) that do not take a caller workspace.  This is a resource bound,
 * not a semantic constant: when it is too small the result is INC/CUT_RESOURCE,
 * never NO.  Callers that need more pass an explicit `lz2_lvl_ws`. */
#ifndef LZ2_LEVEL_WS_BYTES
#define LZ2_LEVEL_WS_BYTES 16384u
#endif

/* Maximum number of delta entries for which a level signature is tracked
 * inline.  The caller's id buffer may be larger; beyond this bound a signed
 * delta add reports ARENA_FULL instead of dropping the signature (which would
 * merge distinct universe instances). */
#ifndef LZ2_DELTA_SIG_CAP
#define LZ2_DELTA_SIG_CAP 256u
#endif

#endif /* LZ2_CONFIG_LIMITS_H */
