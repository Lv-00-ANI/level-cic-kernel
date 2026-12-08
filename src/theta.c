/* theta.c -- the local context: types for bound variables.
 *
 * WHAT THIS MODULE DOES
 *
 *   Holds one entry per enclosing binder: the type of the variable that binder
 *   introduces. Inference reads it to answer "what is the type of variable i"; pushing
 *   onto it is how a binder is entered, and restoring the depth is how it is left.
 *
 * THE CONTEXT IS A STACK OVER CALLER-OWNED STORAGE
 *
 *   The structure is four fields: a caller-supplied array of types, an optional array of
 *   diagnostic names, a capacity, and a depth. `lz2_theta_push_ex` increments the depth;
 *   `lz2_theta_pop_to` sets it back. Nothing is allocated here and nothing is file-scope,
 *   so two contexts cannot interfere unless a caller passes one to both.
 *
 *   Because the depth is a field rather than a C call depth, entering and leaving a binder
 *   are both visible at the call site. An inference that pushes and fails to restore leaves
 *   the context deeper than the term's binder count, and every later lookup of a layer then
 *   answers for the wrong binder -- a wrong type that is well formed and plausible.
 *
 *   The discipline is save-and-restore: read `lz2_theta_depth` before the pushes, and call
 *   `lz2_theta_pop_to` with that value on every exit path, including failures.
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
 *   made by a budgeted closedness test, so an unprovable case takes the copying path.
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

/* `lz2_theta` 的正文只在本 TU 可见；`theta.h` 里只有一个
 * `typedef struct lz2_theta lz2_theta;`。
 *
 * 后果是结构性的：本文件之外没有代码能读写 `th->sp` 或 `th->types[j]`（编译不过），
 * 因此"存时 lift、取时 rebase"这对位移不是纪律,而是绕不过去的类型约束。
 *
 * C 的边界必须说清：不完全类型不能按值定义。调用者只能持 `lz2_theta *`，写
 * `lz2_theta th;` 会得到 "invalid use of incomplete typedef"。需要自带存储的调用者
 * 用 `lz2_theta_placement_new(buf)`，缓冲区大小由 `LZ2_THETA_MAX_BYTES` 给出。 */
struct lz2_theta {
    lz2_term *types;     /* types[i] = 第 i 层的类型（推入时刻的开放项） */
    uint32_t *names;     /* names[i] = 诊断名；可为 NULL */
    uint32_t  cap;
    uint32_t  sp;
};

/* ============================================================================
 *  存储由调用者提供，本文件不保存"哪些 Θ 还活着"的记录
 * ============================================================================
 *
 * 早先的形态是文件级槽位池：一个 `static lz2_theta g_pool[]` 加一张占用位图，由
 * `new` / `free` 认领与归还。它有两个不能接受的后果：
 *
 *   两个线程同时认领可以拿到同一个槽（`if (!used)` 与 `used[i] = 1` 之间没有原子性）
 *   ⇒ 两个推断共用一个 Θ ⇒ 静默算错；而且池不在任何签名里，判定函数却能读到它。
 *
 * 改成"调用者传入池"并不消除问题：认领仍要记账，账本总得放在某处；而这套设施只
 * 有判据在用。为判据在内核里养一个分配器，是用真实代码换来的复杂度。
 *
 * 现在的形态没有账本：`lz2_theta_placement_new(void *buf)` 在调用者给的内存上构造，
 * 生命周期写在签名里。池满、忘记归还、以及"池在何处"这三类问题都不存在。
 *
 * 代价是封装被破坏了一角：调用者要自带缓冲区，就必须知道多大，于是有
 * `lz2_theta_sizeof()`。它只在判据构建里定义（`LZ2_TEST_BUILD`），产品构建改用常量
 * `LZ2_THETA_MAX_BYTES`。它只告诉你"多大"，不告诉你"有哪些字段"。 */

#ifdef LZ2_TEST_BUILD
/* 守着"`LZ2_THETA_MAX_BYTES` 不小于真实 sizeof"。判据构建里它是编译期判定：
 * 改大结构体而忘了改常量 ⇒ 编译不过，而不是调用者的缓冲被写越界。
 * 产品构建没有这条断言，常量与结构体的关系因此只在判据构建中被检查。 */
_Static_assert(LZ2_THETA_MAX_BYTES >= sizeof(lz2_theta),
               "LZ2_THETA_MAX_BYTES 小于 sizeof(struct lz2_theta)：调用者的缓冲会被写越界");

size_t lz2_theta_sizeof(void) {
    return sizeof(lz2_theta);
}

lz2_theta *lz2_theta_placement_new(void *buf) {
    lz2_theta *th;

    if (buf == NULL) return NULL;
    th = (lz2_theta *)buf;

    /* 不可省：`void *` 不携带对齐信息，而按不足的对齐访问 `lz2_theta` 是未定义
     * 行为。对齐不足属于"输入不可信"的一类 ⇒ 显式拒绝（返回 NULL），不静默接受。 */
    if ((size_t)buf % _Alignof(lz2_theta) != (size_t)0) return NULL;

    th->types = NULL;
    th->names = NULL;
    th->cap = 0u;
    th->sp = 0u;
    return th;
}
#endif /* LZ2_TEST_BUILD */

/* 绑定调用者的存储：`types` 必须有 `cap` 个 `lz2_term`，`names` 可为 NULL（此时只能
 * 按层号查）。
 *
 * `cap` 由调用者声明，本函数无法核对；越界使用由 push 的 `sp >= cap` 检查拦住，返回
 * `LZ_E_DEPTH_EXCEEDED`。`types == NULL` 被拒绝：一个不能存任何层的上下文没有意义，
 * 而让它在 push 时才失败会把错误推离出错的位置。 */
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
    /* NULL 是空操作：清空没有返回值，传 NULL 的唯一合理解释是"没有上下文"。
     * 同族的查询入口对 NULL 报错，因为那是"查"；这里是"改"。 */
    if (th == NULL) return;
    th->sp = 0u;
}

/* 层数：只回答"有几层绑定"，不暴露 `types` 数组。
 *
 * NULL 按 0 层处理：诊断与清理路径会传空上下文，让它们各自加守卫只会让守卫散开。
 * 查询入口对 NULL 报错则是另一回事 —— 那是"查"，查不到与没有上下文必须区分。 */
uint32_t lz2_theta_depth(const lz2_theta *th) {
    return (th == NULL) ? 0u : th->sp;
}

/* 推入一层：把 `type` 存成"新第 sp+1 层绑定之下的类型"。
 *
 * ============================================================================
 *  类型项是开放项，存入前必须整体 lift 1
 * ============================================================================
 *
 * Θ 存的是类型项而不是符号表，而类型项引用 Θ 自己提供的绑定。把开放项放进更深一层
 * 的绑定之下时，它里面所有自由 Var 的索引必须加一：
 *
 *     push 之前 sp = k ：Var 0 … Var (k-1) 分别指第 1 … k 层绑定
 *     push 之后 sp = k+1：同一个绑定现在是 Var 1 … Var k
 *     ⇒ 原样存下的 `Var j` 若不加一，就指到了相邻的绑定上
 *
 * 后果是不报错、类型照常返回，只是指错了对象：上游看到的是一份看起来合法的类型。
 *
 * 位移必须发生在 push 里，而不是交给调用者：位移量只由 Θ 的当前深度决定，调用者
 * 没有理由知道它，也无法可靠跟踪。于是"进入一个绑定"的语义在这里实现一次，调用者
 * 只写推入时刻的自然索引（`Var 0` 指刚推入的类型）。
 *
 * 常量不受影响：lift 的回调只改写 `Var`，`Const c` 原样保留，因此类型里的全局常量
 * 不会被误加一。
 *
 * 失败路径：lift 要分配（`lz2_rewrite` 会重建项），因此可能 arena 满或深度超限。
 * 这些错误原样传出；"先 lift 成功、再记账"的顺序保证失败时 `sp` 不变 —— 失败的
 * push 没有发生。 */
lz2_err lz2_theta_push_ex(lz2_arena *a, lz2_theta *th, lz2_term type,
                          uint32_t name, uint32_t *depth_out) {
    lz2_term lifted = LZ2_TERM_NONE;
    lz2_err e;

    if (a == NULL || th == NULL) return LZ_E_INTERNAL;
    if (th->sp >= th->cap) return LZ_E_DEPTH_EXCEEDED;

    /* 整个类型项 lift 1 后再存；闭项的 lift 是恒等 ⇒ 不复制，直接存原句柄。
     *
     * 闭性判定是预算制的：判定不出来就按开放项处理，走 lift 的正规路径。反过来的
     * 取舍（"判不出来就当闭项"）会让一个开放项被跳过 lift，正是上一段描述的静默
     * 错位。 */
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

/* 兼容入口：不 lift（旧语义）。
 *
 * 保留它只有一个理由：`lz2_theta` 里没有 arena，而 lift 要分配。新调用点必须用
 * `lz2_theta_push_ex`；本函数的存在让"我没有 lift"在调用点可见
 * （`grep lz2_theta_push(` 能找出所有尚未迁移的位置），而不是把这件事藏进签名。
 *
 * 本包内没有调用点。 */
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
    /* NULL ⇒ `LZ_E_INTERNAL`（"没有句柄"），不是 `LZ_E_BAD_DEBRUIJN`（"这一层
     * 查不到"）。`depth > sp` 同样按契约破坏报错：恢复到一个更深的层不是"弹栈"，
     * 而是凭空造出层。 */
    if (th == NULL) return LZ_E_INTERNAL;
    if (depth > th->sp) return LZ_E_INTERNAL;
    th->sp = depth;
    return LZ_OK;
}

/* ============================================================================
 *  查第 i 个绑定 —— 唯一的解引用点
 * ============================================================================
 *
 * `th->types[j]` 是推入时刻写下的开放项，其自由 Var 按推入时刻的深度编号
 * （`lz2_theta_push_ex` 在存之前把它 lift 到 j+1 层）。读取时的深度是 `sp`，最内层
 * 绑定的编号是 `sp-1`，因此存下的项必须再抬 `sp-(j+1)` 层才指回原来的绑定：
 *
 *     存：lift(·, j+1)        在 push 里
 *     取：lift(·, sp-(j+1))   在这里
 *
 * 两个位移由"存时深度 j+1、读时深度 sp"唯一决定，不允许各自手填。
 *
 * 若省略读取时的抬升，依赖项里的变量就会指到相邻的绑定上：`check(x : T)` 会拿
 * "x 的类型"与 T 比较，而那个类型现在指向 x 自己 ⇒ 结构不等 ⇒ 假 NO。
 *
 * 抬升放在这里而不是交给调用者，理由与 push 相同：`lz2_theta_lookup` 的签名里没有
 * arena，调用者拿不到"能 lift"的入口。不 rebase 的旧入口保留下来，让"我没有
 * rebase"在调用点可见。
 *
 * 边界：
 *   · 位移量 = i；`i == 0`（最内层）时是恒等，不分配
 *   · lift 失败（arena 满、深度超限）原样传出，不静默返回未抬升的项
 *   · `i >= sp` ⇒ `LZ_E_BAD_DEBRUIJN`，与"没有句柄"分开
 */
lz2_err lz2_theta_lookup_ex(lz2_arena *a, const lz2_theta *th, uint32_t i,
                            lz2_term *type_out) {
    uint32_t j;
    if (a == NULL || th == NULL || type_out == NULL) return LZ_E_INTERNAL;
    if (i >= th->sp) {
        /* 查不到就报错，不静默返回一个项 */
        return LZ_E_BAD_DEBRUIJN;
    }
    j = th->sp - 1u - i;
    /* 位移 = 读时深度 − 存时深度：(sp) − (j+1) = i。
     * 写成这个式子而不是直接写 `i`，是为了让读者看见它是位移，
     * 而不是"碰巧等于下标"。 */
    /* 这一段省下的是调用，不只是 lift 内部的工作：`lz2_lift(·, 0, ·)` 已是恒等且
     * 不分配，所以删掉这个分支结果仍正确，但每个最内层查找都要白跑一次完整遍历。
     * 保留它，并把"0 是恒等"写成 `lz2_lift` 的契约，而不是在这里再存一份知识。 */
    if (i == 0u) { *type_out = th->types[j]; return LZ_OK; }
    return lz2_lift(a, th->types[j], i, type_out);
}

/* 兼容入口：不 rebase（旧语义）。
 *
 * 与 `lz2_theta_push` 是一对：
 *   push（不 lift）      ↔ lookup（不 rebase）
 *   push_ex（lift 1）    ↔ lookup_ex（rebase）
 * 混用任意一对都会错位；新调用点一律用 `_ex`。保留它是因为结构里没有 arena，而
 * rebase 要分配。本包内没有调用点。 */
lz2_err lz2_theta_lookup(const lz2_theta *th, uint32_t i, lz2_term *type_out) {
    /* NULL 检查不是防御性冗余：`lz2_theta` 是不透明类型，但它的字节由调用方提供
     * （`lz2_theta_placement_new(buf)`），一个装配错误就能让进程崩溃。崩溃把一个
     * 请求的失败变成整个宿主的失败。
     *
     * 契约与同族入口一致：`th == NULL || type_out == NULL` ⇒ `LZ_E_INTERNAL`
     * （"没有句柄"），而不是 `LZ_E_BAD_DEBRUIJN`（"这一层查不到"）。 */
    if (th == NULL || type_out == NULL) return LZ_E_INTERNAL;
    /* i = 0 表示最内层绑定 ⇒ 数组末尾 */
    if (i >= th->sp) {
        /* 查不到就报错，不静默返回一个项 */
        return LZ_E_BAD_DEBRUIJN;
    }
    *type_out = th->types[th->sp - 1u - i];
    return LZ_OK;
}

/* 按名字查 Θ。
 *
 * `lz2_theta_lookup_ex` 按层号查找；名字是另一条查询轴：名字表非空时，可以问"最近
 * 推入的名为 x 的绑定是什么"。
 *
 * 语义：
 *   · 从最内层向外线性扫 `names[]`，取第一个匹配 —— 即最近推入的那个绑定
 *   · 找到 ⇒ 交给 `lz2_theta_lookup_ex` 读取，rebase 由它做，本函数不重复实现
 *   · 找不到 ⇒ `LZ_E_BAD_DEBRUIJN`（查不到就报错，不静默返回）
 *
 * 扫描方向容易写反。`push_ex` 把新项写进 `types[sp]` 再 `sp += 1`，因此 `j = 0` 是
 * 最早推入的、`j = sp-1` 是最新推入的，名字表按追加顺序存放、最新在尾部；层号 `i`
 * 的方向相反，`i = 0` 是最内层，对应 `j = sp-1`。匹配到数组下标 `m` 时必须传
 * `i = sp-1-m`，不能传 `m`。
 *
 * 若从 `j = 0` 向外扫，同名遮蔽会返回最外层那个绑定：同名绑定推入两次时，得到的
 * 是旧绑定的类型，而正确结果是新绑定的类型。 */
lz2_err lz2_theta_lookup_by_name(lz2_arena *a, const lz2_theta *th,
                                 uint32_t x, lz2_term *type_out) {
    uint32_t j;
    if (a == NULL || th == NULL || type_out == NULL) return LZ_E_INTERNAL;
    if (th->names == NULL) {
        /* 没有名字表 ⇒ 按名字查不可能成功。`lz2_theta_init` 允许 `names == NULL`
         * （纯 de Bruijn 用法）；此时返回的错误码与"没找到"相同，调用者无法据此
         * 区分这两者。 */
        return LZ_E_BAD_DEBRUIJN;
    }
    /* 从最内层向外扫。名字表按推入顺序追加（尾部最新），于是"第一个匹配"落在最新
     * 推入的一端 —— 与"最近的绑定"一致。 */
    for (j = th->sp; j > 0u; j -= 1u) {
        if (th->names[j - 1u] == x) {
            return lz2_theta_lookup_ex(a, th, th->sp - j, type_out);
        }
    }
    return LZ_E_BAD_DEBRUIJN;
}
