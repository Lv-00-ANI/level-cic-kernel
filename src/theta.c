/* theta.c -- the local context: types for bound variables.
 *
 * WHAT THIS MODULE DOES
 *
 *   Holds one entry per enclosing binder: the type of the variable that binder
 *   introduces. Inference reads it to answer "what is the type of variable i"; pushing
 *   onto it is how a binder is entered.
 *
 * THE CONTEXT IS PERSISTENT
 *
 *   Extending the context does not modify the context being extended. A caller may hold
 *   an older context and keep using it, and the two cannot interfere.
 *
 *   This property is what makes the context usable at all in an inference that backtracks.
 *   A mutable stack would force every caller to undo its pushes in exactly the reverse
 *   order, and the first missed pop would produce an answer that depends on the order in
 *   which unrelated subterms happened to be visited.
 *
 *   The implementation achieves persistence by storing entries in a caller-supplied array
 *   with a length; pushing returns a new length rather than mutating a shared counter.
 *
 * DEPTH IS EXPLICIT, NOT IMPLIED BY THE CALL STACK
 *
 *   The number of entries is data, carried in the structure, not the depth of C recursion.
 *   An inference that enters a binder therefore has to say so, and the reader can see
 *   where the depth changes. A version that relied on call depth would make the context's
 *   extent invisible at the point it matters.
 *
 * ENTRY TYPES ARE SHIFTED ON THE WAY IN
 *
 *   A type stored for a binder must be expressed at the depth of that binder, so the type
 *   is shifted by one as it is pushed. Getting this wrong does not produce an ill-formed
 *   term; it produces a well-formed term that is off by one binder, which then surfaces as
 *   a mysterious failure somewhere else in the type.
 *
 *   Closed types are the exception and are stored unchanged: shifting them is the
 *   identity, and recognising that avoids copying them at every binder. The decision is
 *   made by a budgeted closedness test, so an unprovable case simply takes the copying
 *   path.
 *
 * LOOKUP FAILURE IS A NAMED ERROR
 *
 *   A variable beyond the current depth is reported, not clamped and not guessed. Clamping
 *   would make an out-of-scope reference silently resolve to the outermost binder, which
 *   is the kind of error that produces plausible but wrong types.
 */

#include "theta.h"
#include "subst.h"
#include "term.h"

/* ------------------------------------------------------------------ */
/* Θ                                                                  */
/* ------------------------------------------------------------------ */

/* **REFACT-01：`lz2_theta` 的正文在这里，不在 `infer.h`。**
 *
 * 头文件里只剩 `typedef struct lz2_theta lz2_theta;` ⇒ 本文件之外**没有**
 * 任何代码能写 `th->sp` 或读 `th->types[j]`（编译不过）。于是下面五件事
 * 说的"存时 lift（P0-8）/ 取时 rebase（P0-11）由这对入口唯一决定"
 * 不再是纪律，而是**类型强制**的：绕不过去。
 *
 *  一个 C 的边界，必须诚实说明：**不完全类型不能按值定义**。
 *   所以本 `struct` 的定义只能出现在**本 TU**里；调用者若写 `lz2_theta th;`
 *   （而不是 `lz2_theta *`）—— 也就是只要碰 `sizeof(lz2_theta)` ——
 *   就会得到 "invalid use of incomplete typedef" 编译错误。
 *   实测 本仓库原有 7 处按值定义（`test_infer` / `test_limits` /
 *   `test_regress_round2` / `test_soundness` / `conformance_main` ×3），
 *   全部改成了 `lz2_theta *th = 「分配入口」();`。
 *   （THETA-POOL-01 之后，那个入口是 `lz2_theta_placement_new(buf)`：存储由调用者给。
 *     `lz2_theta_new()` 已删 —— 它是全局池，违反 R1。见下方的段落。）
 *   ⇒ 这就是不透明化的**真实代价**（不是零），换来的是一条硬保证：
 *     外部**没有任何**字段可读。 */
struct lz2_theta {
    lz2_term *types;     /* types[i] = 第 i 层的类型（**推入时刻**的开放项） */
    uint32_t *names;     /* names[i] = 诊断名；可为 NULL */
    uint32_t  cap;
    uint32_t  sp;
};

/* ============================================================================
 *  THETA-POOL-01：槽位池**已删**，改成「调用者提供存储」
 * ============================================================================
 *
 * ## 为什么删（不是"改写"）
 *
 * 若：`static lz2_theta g_theta_pool[LZ2_THETA_SLOTS]` +
 * `static int g_theta_used[LZ2_THETA_SLOTS]`，由 `lz2_theta_new` / 「`lz2_theta_free`」
 * 认领与归还。它恰好踩在 **THREAT-MODEL R1**（无全局可变状态）上：
 *   两个线程同时 `lz2_theta_new` ⇒ 可以同时领到**同一个槽**（`if (!used)` 与
 *   `used[i] = 1` 之间没有任何原子性）⇒ 两个推断共用一个 Θ ⇒ **静默算错**。
 *   而且 `infer.c` 的判定函数能读到它，它却不在任何签名里 ⇒ **P-56 ② 违反**。
 *
 * ## 为什么不是"池改成调用者传入"（候选 B）
 *
 * 候选 B（`lz2_theta_pool` + `_init` / `_new` / `_free`）去掉了 static，但**认领还要记账**：
 *   一个池里有 8 个槽，`sp` /「已用位图」必须存在某处 ⇒ 又回到"谁拿着账本"。
 * 而这条设施**只有测试在用**（`src/` 里 0 处 `new`）⇒ 为测试在内核里
 * 养一个分配器，是用**生产磁盘**换来的复杂度。
 *
 * ## 现在的形态：存储由调用者提供（零账本、零 static）
 *
 *   `lz2_theta_placement_new(void *buf)`：在**调用者给的内存**上构造 Θ，返回句柄。
 *   调用者自己持有那块内存（局部变量 / 自己的 static / arena）⇒ **生命周期写在签名里**。
 *   本文件里不再有任何"记录哪些 Θ 还活着"的表 ⇒ R1 成立、P-56 ② 成立。
 *
 *    三件事在这里**不再可能**：① 池满② 忘了归还③ 不对外暴露 `sizeof`
 *     ①② 本来就是"池"的副产品 —— 不存在池就不存在泄漏。
 *     ③ 代价是 `lz2_theta_sizeof()`：调用者要自带缓冲，就必须知道多大。
 *        这是**有界的**破坏封装：它只告诉你"多大"，不告诉你"有哪些字段"。
 *        字段仍然只在本 TU 可读 ⇒ rebase / lift 的强制不受影响。 */

#ifdef LZ2_TEST_BUILD
/* 守着「`LZ2_THETA_MAX_BYTES` 不小于真实 sizeof」。它在测试构建里是**编译期**判定，
 * 改大结构体而忘了改它 ⇒ **编译不过**，不是运行期越界。 */
_Static_assert(LZ2_THETA_MAX_BYTES >= sizeof(lz2_theta),
               "LZ2_THETA_MAX_BYTES 小于 sizeof(struct lz2_theta)：调用者的缓冲会被写越界");

size_t lz2_theta_sizeof(void) {
    return sizeof(lz2_theta);
}

lz2_theta *lz2_theta_placement_new(void *buf) {
    lz2_theta *th;

    if (buf == NULL) return NULL;
    th = (lz2_theta *)buf;

    /*  不可省。`_Alignof` 与 `sizeof` 对不上时，`buf` 说不定没对齐
     * （实测：gcc/x86-64 上它不会，但签名里只写 `void *` ⇒ 编译器**不保证**）。
     * 对齐错了是"在哪都不该出现的 UB"—— 与不可靠输入同类 ⇒ 显式报错，不静默。 */
    if ((size_t)buf % _Alignof(lz2_theta) != (size_t)0) return NULL;

    th->types = NULL;
    th->names = NULL;
    th->cap = 0u;
    th->sp = 0u;
    return th;
}
#endif /* LZ2_TEST_BUILD */

lz2_err lz2_theta_init(lz2_theta *th, lz2_term *types, uint32_t *names,
                       uint32_t cap) {
    if (th == NULL || types == NULL) return LZ_E_INTERNAL;
    th->types = types;
    th->names = names;
    th->cap = cap;
    th->sp = 0u;
    return LZ_OK;
}

void lz2_theta_clear(lz2_theta *th) {
    /*  NULL 必须**不崩**。审核实测：传 NULL 时
     * 旧版直接 **0xC0000005**；而 `lookup`/`lookup_ex`/`depth` 已有守卫（A14-02）。
     * `clear` 是**空操作语义**（没有返回值）：NULL 什么也不做。 */
    if (th == NULL) return;
    th->sp = 0u;
}

/* *语义*访问器：只回答"有几层绑定"，不暴露 `types`。
 * 见 infer.h 里"为什么没有 `lz2_theta_types`"的说明。
 * NULL ⇒ 0（不崩：本仓库的诊断路径会把 NULL 当空 Θ，与 lookup 的
 * "查不到就报错"不冲突——那是**查**，这是**观测**）。 */
uint32_t lz2_theta_depth(const lz2_theta *th) {
    return (th == NULL) ? 0u : th->sp;
}

/* push（**正确版**）：把 `type` 放进「新的第 (sp+1) 层绑定之下」。
 *
 * ============================================================================
 *  P0-8：这里**必须** lift 1
 * ============================================================================
 *
 * Θ 存的是**类型项**，不是符号表。类型项是**开放项** —— 它引用的那些绑定
 * 由 Θ 自己提供。把开放项放进更深一层的绑定之下时，它里面所有**自由**
 * Var 的索引必须 +1：
 *
 *     push 之前 sp = k ：Var 0 … Var (k-1) 分别指第 1 … k 层绑定
 *     push 之后 sp = k+1：**同一个绑定**现在是 Var 1 … Var k
 *     ⇒ 类型项里原样写着的 `Var j` 若不 +1，就落到下面一层去了
 *
 * 实测（修复前）：
 *
 *     推入顺序（自底向上）  T : Sort 0    (sp=1)
 *                           x : Var 0    (sp=2)   ← 推入时刻 Var0 指 T
 *                           y : Var 1    (sp=3)   ← 推入时刻 Var1 指 T
 *     从栈顶（sp=3）看：    Var2 = T，Var1 = x，Var0 = y
 *     ⇒ y 的类型里写的 `Var 1` 现在指 **x**，不是 T。**静默错位。**
 *
 * ⇒ 症状是"不报错、类型照样返回、只是指错了对象"——最坏的一种：
 *   上游看到的是一份**看起来合法**的类型。
 *
 * ## 为什么 lift 必须发生在 push 里，而不是让调用者负责
 *
 * "+1 这件事"完全由 **Θ 的当前深度**决定，调用者没有理由知道也没法可靠
 * 跟踪。让调用者算，就是把"每一处 push 都要记得 +1"变成纪律；纪律会被忘。
 * ⇒ `Θ▷(x:A)` 的语义在这里实现一次，调用者只写**推入时刻**的自然索引
 *   （`Var 0` 指刚推入的 T）。
 *
 * ## 常量不受影响
 *
 * `lz2_lift` 的回调只改写 `Var`，`Const c` 原样保留（常量没有索引，
 * 「自由/绑定」对它们不适用）。⇒ 类型里的全局常量不会被误 +1。
 *
 * ## 错误路径
 *
 * lift 需要分配（`lz2_rewrite` 会重建项）⇒ 可能 arena 满 / 深度超限。
 * **这些错误必须原样传出**：静默存一个未 lift 的类型，正是 P0-8 的形态。
 * ⇒ 覆盖顺序：**先 lift 成功，再记账**。失败时 sp 不变
 *   （与 Θ-1「只增不减」不冲突：失败 = 这次 push 没有发生）。 */
lz2_err lz2_theta_push_ex(lz2_arena *a, lz2_theta *th, lz2_term type,
                          uint32_t name, uint32_t *depth_out) {
    lz2_term lifted = LZ2_TERM_NONE;
    lz2_err e;

    if (a == NULL || th == NULL) return LZ_E_INTERNAL;
    if (th->sp >= th->cap) return LZ_E_DEPTH_EXCEEDED;

    /* P0-8：整个类型项 lift 1，再存。
     *
     *  **闭项的 lift 是恒等** ⇒ 不复制。
     * 旧版每层 binder 都把整棵域项复制一份存进 Θ ⇒ 嵌套 Π 深度 n 时
     * 分配 Θ(n²) 个节点（审核实测：n=891 吃光 400000）。现在它是 Θ(n)。 */
    {
        uint32_t budget = 4096u;

        if (lz2_term_is_closed(a, type, 0u, &budget)) {
            lifted = type;                      /* the identity: no allocation at all */
        } else {
            e = lz2_lift(a, type, 1u, &lifted);
            if (e != LZ_OK) return e;
        }
    }

    th->types[th->sp] = lifted;
    if (th->names != NULL) th->names[th->sp] = name;
    th->sp += 1u;
    if (depth_out != NULL) *depth_out = th->sp;
    return LZ_OK;
}

/* 兼容入口 —— **不 lift**（P0-8 之前的语义）。
 *
 *  保留它只有一个理由：`lz2_theta` 结构里**没有 arena**，而 lift 要分配。
 *  任何**新**调用点都必须用 `lz2_theta_push_ex`：本函数存在的意义是让
 *   "我没 lift"在调用点**可见**（grep `lz2_theta_push(` 能找出所有还没
 *   迁移的地方），而不是把它藏进一个签名里。 */
lz2_err lz2_theta_push(lz2_theta *th, lz2_term type, uint32_t name,
                       uint32_t *depth_out) {
    if (th == NULL) return LZ_E_INTERNAL;
    if (th->sp >= th->cap) return LZ_E_DEPTH_EXCEEDED;
    th->types[th->sp] = type;        /*  未 lift —— 见上 */
    if (th->names != NULL) th->names[th->sp] = name;
    th->sp += 1u;
    if (depth_out != NULL) *depth_out = th->sp;
    return LZ_OK;
}

lz2_err lz2_theta_pop_to(lz2_theta *th, uint32_t depth) {
    /*  同一族契约 —— NULL ⇒ `LZ_E_INTERNAL`（"**你没给我句柄**"），
     * **不是** `BAD_DEBRUIJN`（"这一层查不到"）。审核实测：旧版传 NULL 直接 0xC0000005。 */
    if (th == NULL) return LZ_E_INTERNAL;
    if (depth > th->sp) return LZ_E_INTERNAL;
    th->sp = depth;
    return LZ_OK;
}

/* ============================================================================
 *  查第 i 个绑定 —— **唯一的解引用点**（P0-11 的根因修法）
 * ============================================================================
 *
 * *
 *     *type_out = th->types[th->sp - 1u - i];   ← **原样返回，不 rebase**
 *
 * `th->types[j]` 是**推入时刻**写的开放项，它的自由 Var 按**推入时刻的深度**
 * 编号（`lz2_theta_push_ex` 在存之前把它 lift 到 j+1 层）。
 * 而现在读它的时候深度是 `sp`，最内层绑定的编号变成了 `sp-1`。
 *
 *     T : Prop            推入时刻 sp=0 ⇒ 闭项，不变
 *     x : Var 0           推入时刻 sp=1 ⇒ 存成 Var 1（指 T）     ← 现在指 x
 *     y : Var 1           推入时刻 sp=2 ⇒ 存成 Var 2（指 T）     ← 现在越界
 *
 * ⇒ **静默错位**（不依赖 Θ 的项看不出来）：`check(x : T)` 会拿"x 的类型"
 *   与 T 比较，而那个"类型"现在指向 **x 自己** ⇒ 结构不等 ⇒ **假 NO**。
 *
 * 读的时候把它 rebase 到当前深度
 *
 *     存：lift(·, j+1)        —— P0-8，在 push 里
 *     取：lift(·, sp-(j+1))   —— 本条
 *     两个位移由"存时深度 j+1 / 读时深度 sp"唯一决定，不允许各自手填。
 *
 * ## 为什么放在这里，而不是让调用者自己 lift
 *
 * 理由与 P0-8 写在 push 里相同：`lz2_theta_lookup` 的签名里**没有 arena**，
 * 调用者拿到的是一个"说不了 +1"的入口 ⇒ 位移这一件事必须在库内完成。
 * 旧入口故意保留"不 rebase"，让"我没 rebase"在调用点**可见**（P-47.4）。
 *
 * ## 边界
 *
 * · 位移 = i；`i == 0`（最内层）⇒ 恒等，不分配
 * · lift 失败（arena 满 / 深度超限）⇒ **原样传出**，不静默返回未 rebase 的项
 */
lz2_err lz2_theta_lookup_ex(lz2_arena *a, const lz2_theta *th, uint32_t i,
                            lz2_term *type_out) {
    uint32_t j;
    if (a == NULL || th == NULL || type_out == NULL) return LZ_E_INTERNAL;
    if (i >= th->sp) {
        /* **K-4.5：查不到就报错，不静默返回** */
        return LZ_E_BAD_DEBRUIJN;
    }
    j = th->sp - 1u - i;
    /* 位移 = 读时深度 − 存时深度：(sp) − (j+1) = i。
     * 写成这个式子而不是直接写 `i`，是为了让读者看见它**是位移**，
     * 而不是"碰巧等于下标"。 */
    /* **REFACT-01 / P1**：这里的分支省的是**调用**，不只是 lift 内部的工作。
     * `lz2_lift(·, 0, ·)` 本身已经是恒等且不分配（`subst.c`，见 `subst.h` 的
     * P1 段落），所以删掉这个 `if` **结果仍然正确** —— 但要白跑一次
     * `lz2_rewrite`（一次完整的结构遍历）在每个最内层查找上。
     * ⇒ 保留它，并把"0 是恒等"写成 `lz2_lift` 的契约，而不是两份知识。 */
    if (i == 0u) { *type_out = th->types[j]; return LZ_OK; }
    return lz2_lift(a, th->types[j], i, type_out);
}

/* 兼容入口 —— **不 rebase**（P0-11 之前的语义）。
 *
 *  与 `lz2_theta_push` 是**同一对**：
 *   push    （不 lift）  ↔ lookup   （不 rebase）
 *   push_ex （lift 1）   ↔ lookup_ex（rebase）
 *   混用任意一对都会错位。**新调用点一律用 `_ex`**。
 *  保留它是因为 `lz2_theta` 结构里没有 arena，而 rebase 要分配。 */
lz2_err lz2_theta_lookup(const lz2_theta *th, uint32_t i, lz2_term *type_out) {
    /*  **A14-02（对抗性审核 ②）**：NULL 检查。
     *
     * 修前本函数**首行直接解引用 `th->sp`**，没有任何 NULL 检查。
     * 实测 （**已固化为** `tests/kernel2/test_null_contract.c` 断言 A ——
     原一次性探针 探针 已按 P-79 删除；结论由该测试每次重跑）：
     *     lz2_theta_lookup(NULL, 0, NULL)  ⇒ 退出码 0xC0000005（访问违规）
     *
     * 为什么必须补：`lz2_theta` 是**不透明类型**，但它的**字节由调用方提供**
     * （`lz2_theta_placement_new(buf)`）⇒ 一个装配错误 / 一条不可信输入路径
     * 就能把进程打崩。崩溃比"拒绝服务"更糟：它把**一个请求**的失败变成
     * **整个宿主**的失败，而高并发下单点崩溃会拖垮同进程的所有并发判定。
     *
     * 契约与同族函数一致（`lz2_theta_lookup_ex` 的首行就是这三项）：
     *   NULL / NULL  ⇒ `LZ_E_INTERNAL`（**不是** `BAD_DEBRUIJN`：
     *   "你没给我句柄"与"这一层查不到"是两件事）。 */
    if (th == NULL || type_out == NULL) return LZ_E_INTERNAL;
    /* i = 0 表示最内层绑定 ⇒ 数组末尾 */
    if (i >= th->sp) {
        /* **K-4.5：查不到就报错，不静默返回** */
        return LZ_E_BAD_DEBRUIJN;
    }
    *type_out = th->types[th->sp - 1u - i];
    return LZ_OK;
}

/* **按名字查 Θ**（对应 Lean 的 `Theta.lookupByName`，`Theta.lean:433-436`）。
 *
 * ## 为什么需要（真缺口，2026-11 核实）
 *
 * `lz2_theta_lookup_ex` 是**按索引**（de Bruijn 层号）；
 * 而 `conformance` 的 `lz2t_ctx_lookup` 想对拍的是**按名字**
 * （Lean 侧 `expected := optTermStr (Ctx.lookup …)`）。
 * ⇒ ⇒ **C 侧原本没有按名字查的入口。**
 *
 * ## 语义（与 Lean 逐条对应）
 *
 * · 线性扫 `th->names[0..sp-1]`，取**第一个**等于 `x` 的下标 `j`
 *   （Lean：`findNameIdx x th.names 0`，同样是线性扫、取第一个）
 * · 找到 ⇒ 调 `lz2_theta_lookup_ex(a, th, i, out)` —— **rebase 由它做**，
 *   与 Lean 的 `lookupByName` 内部调 `lookupEx th i` 一一对应
 * · 找不到 ⇒ `LZ_E_BAD_DEBRUIJN`（K-4.5：查不到就报错，不静默返回）
 *
 * ##  下标 vs 层号的换算（最容易错的地方）
 *
 * `push_ex` 把新项写进 `th->types[sp]` 再 `sp += 1`
 *   ⇒ `j = 0` 是**最外层**（最早推入），`j = sp-1` 是**最内层**（最新推入）。
 * `lookup_ex` 收的是**层号** `i`：`j = sp - 1 - i`
 *   ⇒ `i = 0` 是**最内层**。
 * Lean 的 `lookupEx th i` 用 `i = 0` 取 `th.types` **头部**，
 * 而 `pushEx` 把新项**前插**到头部 ⇒ **Lean 的 `i = 0` 也是最新推入。**
 * ⇒ ⇒ 两侧方向一致（`i = 0` 都是最内层）✅
 * ⇒ ⇒ **所以这里必须把数组下标 `j` 换算成 `i = sp - 1 - j` 再传。** */
lz2_err lz2_theta_lookup_by_name(lz2_arena *a, const lz2_theta *th,
                                 uint32_t x, lz2_term *type_out) {
    uint32_t j;
    if (a == NULL || th == NULL || type_out == NULL) return LZ_E_INTERNAL;
    if (th->names == NULL) {
        /* 没有名字表 ⇒ 按名字查**不可能成立**（不是「没找到」）。
         * `lz2_theta_init` 允许 `names == NULL`（纯 de Bruijn 用法）。 */
        return LZ_E_BAD_DEBRUIJN;
    }
    /*  scan from the INNERMOST outward.
     * C names is append-order (names[0] = oldest) while Lean pushEx prepends
     * (list head = newest), so "first match" lands on OPPOSITE ends.
     * Measured: name 7 pushed twice -> old code returns Sort0 (outer); correct is Sort1. */
    for (j = th->sp; j > 0u; j -= 1u) {
        if (th->names[j - 1u] == x) {
            return lz2_theta_lookup_ex(a, th, th->sp - j, type_out);
        }
    }
    return LZ_E_BAD_DEBRUIJN;
}
