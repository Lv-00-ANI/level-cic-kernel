/* term.h -- terms, the arena that holds them, and the errors every module returns.
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   A term is an index into an arena. Handles are 32-bit integers, not pointers, which
 *   gives three properties the rest of the kernel relies on:
 *
 *     - a term can be compared for identity in one instruction;
 *     - an arena can be serialised, rewritten or copied byte for byte;
 *     - no destructor exists, so there is nothing to get wrong about ownership.
 *
 *   The arena is supplied by the caller and never grows. Allocation either succeeds or
 *   returns LZ_E_ARENA_FULL; nothing in this module ever calls malloc.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   That a handle is valid. Every accessor takes a handle and reports LZ_E_BAD_REF for
 *   one that is out of range or refers to a freed slot. Validity is a precondition of
 *   the cheap accessors and an explicit check in the "try" variants; see NOTATION below.
 *
 *   Structural equality for terms whose comparison does not finish within the budget.
 *   lz2_struct_eq returns 0 in that case too -- use lz2_struct_eq_decided when the
 *   difference between "different" and "could not compare" matters.
 *
 * THE ONE INVARIANT THAT MATTERS
 *
 *   Term constructors are the only writers. Every node's fields are set exactly once,
 *   when it is allocated, and never mutated afterwards. This is what makes it sound to
 *   share a handle between two owners and to keep a term in the table of an enclosing
 *   node: no aliasing question arises because nothing is ever written twice.
 *
 * NOTATION
 *
 *   Two families of accessors exist, and the difference is load-bearing:
 *
 *     lz2_app_fn / lz2_bvar_idx / ...      assume the handle is valid; return 0 or
 *                                          LZ2_TERM_NONE on a tag mismatch, which is
 *                                          indistinguishable from a legitimate field
 *                                          whose value happens to be 0.
 *     lz2_try_app_fn / lz2_try_bvar_idx    check the handle and the tag first, and
 *                                          return LZ_E_BAD_REF rather than a value that
 *                                          merely looks plausible.
 *
 *   New code should prefer the try family wherever "0" is a legal field value.
 *
 * RELATIONSHIP TO NEIGHBOURS
 *
 *   This module depends on nothing. It is depended on by every other module.
 *   It knows about shapes; it does not know what any shape means.
 */
#ifndef LZ2_TERM_H
#define LZ2_TERM_H

#include "config.h"

#include <stddef.h>
#include <stdint.h>

/* ------------------------------------------------------------------ */
/* Errors                                                             */
/* ------------------------------------------------------------------ */
/* A closed enumeration: an error code that no module can produce is a code the caller
 * cannot branch on, so codes are added only together with their emitting site. */
typedef enum {
    LZ_OK = 0,

    /* 内存 */
    LZ_E_ARENA_FULL      = 1,
    LZ_E_ARENA_ALIGN     = 2,

    /* 项构造 */
    LZ_E_DEPTH_EXCEEDED  = 16,
    LZ_E_BAD_REF         = 17,   /* 引用不存在的项（GAP-2 的消费者） */
    LZ_E_BAD_DEBRUIJN    = 18,

    /* 归约 / 判定 */
    LZ_E_STUCK           = 32,

    /* 对象 */
    LZ_E_OBJ_NOT_FOUND   = 64,
    LZ_E_OBJ_READONLY    = 65,
    LZ_E_OBJ_BAD_NAME    = 66,
    /* ★ **K-7.5 的专用码（2026-11 加回）**：v1 有它（`src/kernel/term.h:54-55`），
     * v2 曾经丢掉 ⇒ 层违规被报成 `LZ_E_BAD_REF`（把"你对象化了底座"
     * 说成"你的句柄坏了"）。`KERNEL.md` 的 K-8.1 闭集表与 K-7.5 都写着
     * `E-OM-WRONG-LAYER` ⇒ 这是实现与规范不一致，不是命名偏好。 */
    LZ_E_OBJ_WRONG_LAYER = 67,
    /* ★ **OBJECT-MODEL §9（R268）**：对象层的**具名**错误。每一个都有发射点
     * 与判据（未被发射的码不加 —— 那是装饰）。
     *
     * OM-12 的两档：
     *   用户可修复：ORPHAN_HANDLE / TYPEKEY_UNKNOWN / KIND_FIELD / KIND_CONSTRAINT
     *   内核缺陷（**不加**）：COUNT_DRIFT / ISO1_BROKEN —— 它们当前无法与
     *   `LZ_E_INTERNAL` 区分。⚠️ R624：它**并不是**"永远不被返回的码" —— 它被当坏实参码用（见 enum 处的 R624 说明）。 */
    LZ_E_OM_ORPHAN_HANDLE  = 69,   /* ref_count == 0 ∧ handle_count > 0（INV-OM-4） */
    LZ_E_OM_KIND_FIELD      = 73,  /* S-1：字段值域 / 重复注册 / 编号越界 */
    LZ_E_OM_KIND_CONSTRAINT = 74,  /* S-4：五条交叉约束 C-a..C-e */
    LZ_E_OM_KIND_RETIRED    = 75,  /* R332（U-2）：kind 编号已退役，不再分配（OM-17 S-5） */

    /* 状态 */
    LZ_E_NOT_INITED      = 80,
    LZ_E_ALREADY_INITED  = 81,
    LZ_E_REENTRANT       = 82,

    /* 记账 */
    LZ_E_MOD_CONFLICT    = 96,
    LZ_E_REPORT_AGGREGATED = 97,

    /* R624（审核 #619 的 D5）：**它确实会返回给调用者** —— 它是事实上的**坏实参/前置条件码**（NULL 指针、
 *       NULL 出参等）。旧注释写"永不返回给调用者"是**假的**，且与本文件另三处描述直接矛盾。
 *       要把它们分开需**新增一个 `LZ_E_BAD_ARG`**（闭集改动，API 决定）。 */
    LZ_E_INTERNAL        = 255
} lz2_err;

const char *lz2_err_name(lz2_err e);

/* ------------------------------------------------------------------ */
/* 十一个构造子（CIC 标准，`CIC-STANDARD-CHOICE.md` §0 D1）            */
/* ------------------------------------------------------------------ */
/* 原有 6（HARD-6）+ 新增 5（阶段 A 第一步，**只加数据结构，不改判定**）：
 *
 *     Sort / Var / Const / Pi / Lam / App
 *     Ind / Construct / Case / Fix / LetIn
 *
 * 不加：Cast（属上层）/ Proj（record 由 Ind 表达）/ Meta（属上层）。
 *
 * ⚠ **新增 5 个构造子之后，`whnf` / `conv` / `infer` 等 switch 必须穷尽它们**
 *   （CIC-STANDARD-CHOICE §4 ②：**不允许走 default**）。
 *   阶段 A 第一步里它们先返回 `LZ_E_INTERNAL`（"暂不支持"），
 *   阶段 E 再补全 —— 那**不是** default，而是一个**会被判据抓到的**显式行。 */
typedef enum {
    LZ2_T_SORT  = 0,
    LZ2_T_VAR   = 1,
    LZ2_T_CONST = 2,
    LZ2_T_PI    = 3,
    LZ2_T_LAM   = 4,
    LZ2_T_APP   = 5,
    LZ2_T_IND       = 6,
    LZ2_T_CONSTRUCT = 7,
    LZ2_T_CASE      = 8,
    LZ2_T_FIX       = 9,
    LZ2_T_LETIN     = 10,
    LZ2_TAG_COUNT   = 11
} lz2_tag;

/* **构造子个数**（判据用：`whnf` 的 switch 必须覆盖全部 11 个）。
 * ⚠ 不要写成 `sizeof(lz2_tag)` —— 那是编译器选的宽度，不是成员数。 */
/* **构造子个数**（不是容量，是语义）—— 用 enum 表达，与 lz2_tag 同族。
 * ⚠ 它是 `_Static_assert` 与 switch 覆盖检查的锚点。 */

/* 层级：0 = Prop，n+1 = Type n。没有 imax（K-2.7 / K-2.8）。 */
typedef unsigned int lz2_level;

/* 项句柄：32 位索引（1-based，0 = 无效） */
typedef uint32_t lz2_term;

#define LZ2_TERM_NONE ((lz2_term)0)

/* **全内核唯一的深/栈上限**。
 * 旧实现有四个（4096 / 1024 / 1024 / 256），8 个 bug 里 4 个来自多套栈协议。
 * ⇒ 新实现只有这一个常量，所有遍历/比较/归约共用。 */
/* **所有非逻辑常量已集中到 config.h**（P-51.5）。
 * 这里不再定义任何数值常量。
 * `LZ2_MAX_STRUCT_DEPTH` 的定义与"为什么是 1024"都在 config.h。 */

/* ------------------------------------------------------------------ */
/* Verdict（K-4.1 三值 + D-5 的 err 字段）                              */
/* ------------------------------------------------------------------ */

/* Cut：Inconclusive 时必须指名卡在哪（K-4.3 不允许空 Cut） */
typedef enum {
    LZ2_CUT_NONE = 0,
    LZ2_CUT_FUEL,        /* 归约预算耗尽 */
    LZ2_CUT_DEPTH,       /* 栈深超限 */
    LZ2_CUT_LEVEL,       /* 层级约束无法判定 */
    LZ2_CUT_LOOKUP,      /* 查不到常量的类型/体 */
    LZ2_CUT_RESOURCE,    /* arena / 缓冲区耗尽 */
    LZ2_CUT_UNKNOWN      /* 未分类 —— 出现即为缺陷 */
} lz2_cut;

typedef enum {
    LZ2_V_NO  = 0,
    LZ2_V_YES = 1,
    LZ2_V_INC = 2
} lz2_vkind;

/* **D-5**：verdict 带 err 字段。
 *
 * 对照 Lean 的 scope_rec_depth：错误不是靠返回值偷偷传的。
 * 我们没有异常，所以把 err 显式放进 verdict —— 调用者**不可能**忽略它
 * （必须解构 verdict 才能读 kind），这比"返回 bool + 全局 errno"强。 */
typedef struct lz2_verdict {
    uint8_t  kind;     /* lz2_vkind */
    uint8_t  has_err;  /* 1 = err 有效 */
    lz2_cut  cut;      /* kind == INC 时必填 */
    lz2_err  err;      /* has_err 时有效 */
    lz2_term at;       /* 卡住的项（诊断用，可为 NONE） */
} lz2_verdict;

lz2_verdict lz2_v_yes(void);
lz2_verdict lz2_v_no(void);
lz2_verdict lz2_v_inc(lz2_cut cut, lz2_term at);
lz2_verdict lz2_v_err(lz2_err err, lz2_term at);

int lz2_v_is_yes(lz2_verdict v);
int lz2_v_is_no(lz2_verdict v);
int lz2_v_is_inc(lz2_verdict v);
int lz2_v_has_err(lz2_verdict v);

/* ------------------------------------------------------------------ */
/* Arena                                                              */
/* ------------------------------------------------------------------ */

struct lz2_tnode {
    uint8_t  tag;      /* lz2_tag */
    uint8_t  flags;    /* lz2_flags：目前只有 LZ2_F_HDR */
    /* ★ **R482**：这两字节原来是 `_pad`（永远写 0），现用作 `free_min`：
     *   本子树里**自由变量的最小 de Bruijn 索引**（相对于本节点自己的 binder）。
     *   0      = **未知**（保守：任何使用处都必须退回遍历）
     *   0xFFFF = **没有自由变量**
     *   k      = 最小自由索引是 k
     * 不变量：只有 `term.c` 的构造器（且只有它们能**精确**算出来的那些）会写非 0 值；
     * 任何其他写路径都留 0 ⇒ **只会少优化，不会错**。 */
    uint16_t free_min;
    uint32_t a;
    uint32_t b;
    uint32_t c;
};

/* **flags 的位**（必须封闭 —— 与 `lz2_tag` 不同，它不是 switch 的对象，
 * 所以放这里而不是 `config/limits.h` 也行；放在头文件里是因为
 * "这是表示层的一部分"，不是可调的数值）。 */
/* `LZ2_F_HDR`：本节点是**表头**（Ind / Construct / Case / Fix）。
 *
 * 为什么需要它：
 *   `flags` 让"表头"与"普通节点"在**结构上**可区分，于是
 *   `lz2_arena_invariant` 可以断言"每个表元元素 < 本节点句柄"
 *   （⇒ 禁止前向引用），而不必按 tag 再写一遍表头集合（P-47.1）。
 *   它同时是**判据的载体**：`LZ2_F_HDR` 只能出现在恰好 4 个 tag 上。 */
enum lz2_flags {
    LZ2_F_NONE = 0,
    LZ2_F_HDR  = 1
};

/* ------------------------------------------------------------------ */
/* Arena                                                              */
/* ------------------------------------------------------------------ */

/* **数组表元**（CIC 扩展的"任意长度数组"）。
 *
 * 6 个构造子的字段是 3 个 uint32，而新构造子需要**任意长度**的数组。
 * 用户裁定（U-16）禁止固定上限 ⇒ 用 **arena side table**：
 *
 *     node.a / .b / .c  = 表句柄（0 = 空表）
 *     表句柄 i          = &tbl[i-1] 的**1-based 下标**（与项句柄同形）
 *     表元 {v, next}    = 值（词）+ 下一个表元（0 = 末元）
 *
 * 每张表是**单链表**，头是**最后分配的**那个元素（append 在头上）
 * ⇒ `next` 链走出来的顺序是**反的** ⇒ 读取时反转（见 `lz2_fill` 的说明）。 */
struct lz2_table_ent {
    uint32_t v;     /* 载荷：项句柄 / 对象句柄 / 构造子下标 / 标量 */
    uint32_t next;  /* 下一个表元（0 = 链尾） */
};

typedef struct lz2_arena {
    unsigned char   *base;
    size_t           cap;
    size_t           used;
    lz2_term         nterms;
    lz2_term         term_cap;
    struct lz2_tnode *terms;

    /* ---- CIC 扩展：表区（**同一块缓冲区的另一段**）---- */
    struct lz2_table_ent *tbl;   /* 表元数组（1-based） */
    uint32_t         ntbl;       /* 已用表元数 */
    uint32_t         tbl_cap;    /* 表元容量 */

    /* OBJ-ARENA-GEN (R197, audit #11 D4): the arena owns its generation.
     *
     * An epoch supplied by the CALLER was not an identity: two different arenas
     * with the same number compared equal, and 0 was indistinguishable from
     * "no protection". With this field the generation is an INSTANCE property of
     * the arena, bumped by `lz2_arena_init` on the same object.
     *
     *   magic  distinguishes "never initialised" from "initialised before"
     *   gen    is 1 after the first init, and +1 on every re-init of THAT object
     *
     * Consumers may record `(arena pointer, gen)` and refuse anything else. */
    uint32_t         magic;
    uint32_t         gen;
} lz2_arena;

/* P-51.5: term.h defines NO numeric constants. The magic lives in term.c, and
 * consumers ask the arena directly -- one knowledge, one place (P-47.1).
 *
 *   `lz2_arena_gen` returns 0 when the arena was never initialised (or a null
 *   pointer was given); a valid generation is >= 1 and advances on every re-init. */
int      lz2_arena_alive(const lz2_arena *a);
uint32_t lz2_arena_gen(const lz2_arena *a);

/* **LZ2_ARENA_MIN 的完整式子**：项区 + 表区 + 64 字节余量。
 *
 * ⚠ 它比 CIC 扩展之前**大了**（多了 `LZ2_TABLE_BYTES_FOR(term_cap)`）。
 * 任何按它分配缓冲的调用者会自动拿到够用的缓冲区；
 * **手算过 buffer 大小的测试必须改用它**（P-36：不要把输入大小写死）。 */
#define LZ2_ARENA_MIN(term_cap) \
    (sizeof(struct lz2_tnode) * (size_t)(term_cap) \
     + LZ2_TABLE_BYTES_FOR(term_cap) + 64u)

lz2_err lz2_arena_init(lz2_arena *a, void *buf, size_t cap, lz2_term term_cap);


/* ------------------------------------------------------------------ */
/* 构造                                                               */
/* ------------------------------------------------------------------ */

lz2_err lz2_sort(lz2_arena *a, lz2_level l, lz2_term *out);
lz2_err lz2_var(lz2_arena *a, uint32_t idx, lz2_term *out);
lz2_err lz2_const(lz2_arena *a, uint32_t obj, lz2_term *out);
lz2_err lz2_pi(lz2_arena *a, lz2_term dom, lz2_term cod, uint32_t name,
               lz2_term *out);
lz2_err lz2_lam(lz2_arena *a, lz2_term dom, lz2_term bod, uint32_t name,
                lz2_term *out);
lz2_err lz2_app(lz2_arena *a, lz2_term fn, lz2_term arg, lz2_term *out);

/* ------------------------------------------------------------------ */
/* 数组表（`CIC-STANDARD-CHOICE.md` §7 的"arena 的分配与访问器"）      */
/* ------------------------------------------------------------------ */
/* ## 用法（**建表 → 填表 → 建节点**）
 *
 *     lz2_table t;                 -- 值语义，调用者栈上
 *     if (lz2_table_new(a, &t) != LZ_OK) ...;
 *     if (lz2_fill(a, &t, elem) != LZ_OK) ...;     -- 可重复
 *     if (lz2_ind(a, t, t2, t3, &out) != LZ_OK) ...;
 *
 * ## 顺序**必须**是"先填后建"
 *
 * 表元的 `v` 是项句柄，而 K-2.6 要求"子项已存在且**严格小于自身**"
 * （保证项图无环）。若允许"先建 Ind 后往里填"，那条不变量就变成假言。
 * ⇒ `lz2_ind` / `lz2_construct` / `lz2_case` 会**检查**这一点：
 *    表元的所有元素必须 `< out`（否则 `LZ_E_BAD_REF`）
 *   而 `out` 在节点分配之后才知道 ⇒ 最稳的写法就是**先填后建**。
 *
 * ## 错误码
 *
 *   `LZ_E_ARENA_FULL` —— 表区满（`LZ2_TABLE_ARENA_CAP`）
 *   `LZ_E_BAD_REF`    —— 表句柄无效，或"元素不先于表头"
 *   `LZ_E_INTERNAL`   —— 前置条件破坏（NULL 指针等）；**它确实会返回给调用者**（R624） */

typedef struct lz2_table {
    size_t   mark;     /* 建表时的 `a->ntbl`；`mark == SIZE_MAX` ⇒ 未初始化 */
    uint32_t head;     /* 最新元素的表句柄（0 = 空表） */
    /* ★★ **R706（审核 #699 的 D-2）**：这张表是哪个 arena 开的。
     *
     * ## 为什么非得有这个字段
     *
     * 旧实现把 `mark` 当作"由本 arena 开出的表"的凭据（见 `lz2_fill` 的注释），但 `mark`
     * 只是**应用侧建表时的 `ntbl` 快照** —— **它不携带 arena 身份**。`[实测]` 两个新 arena
     * 都给 `mark=0`，于是把 Y 建的表填进 X 返回 **`LZ_OK`**，且新表元的 `next=1`
     * 被当成 **X** 的下标解释 ⇒ 混链（`len_ex` 报长度 2 却跨越两个 arena）。
     *
     * ⇒ `owner` 才是身份；`mark` 只干"陈旧/回退"这件事。
     * NULL 表示"未初始化"（与 `mark == SIZE_MAX` 同一时刻设置）。 */
    const lz2_arena *owner;
} lz2_table;

/* 开一张空表。`mark` 用来在 `lz2_table_discard` 里回滚。 */
lz2_err lz2_table_new(lz2_arena *a, lz2_table *t);

/* 把 `v` 追加到表尾（O(1)，因为头插 + 读取时反转）。 */
lz2_err lz2_fill(lz2_arena *a, lz2_table *t, uint32_t v);

/* 表长（O(n)）。**不缓存**：缓存要一个字段，而它会与 `lz2_fill` 的失败路径
 * 不同步（P-51.4 的"两个量必须同时更新"那类缺陷）。调用者若需要多次长度，
 * 自己存。 */
uint32_t lz2_table_len(const lz2_arena *a, lz2_table t);

/* **可失败的**表长（R2）。
 *
 * 为什么需要两个版本：`lz2_table_len` 返回纯 `uint32_t`，它**无法**表达
 * "这条链是坏的"。而一条坏链（`next` 指向不存在的表元）会让"长度"变成一个
 * **偏小的数** ⇒ 上层据此判"下标越界" ⇒ 错误码**碰巧**是对的，**原因却是错的**
 * （它把"内核的 arena 坏了"说成"你的下标错了"）。X-19 的同一条纪律。
 *
 * 契约：
 *   `LZ_OK`       ⇒ `*out` = 长度（空表 ⇒ 0）
 *   `LZ_E_BAD_REF`⇒ 坏链 / 环 / 坏表句柄
 *   `LZ_E_INTERNAL` ⇒ NULL 出参
 *
 * **新代码优先用它**；`lz2_table_len` 只为测试里的就地断言保留。 */
lz2_err lz2_table_len_ex(const lz2_arena *a, lz2_table t, uint32_t *out);

/* 第 i 个元素（**正序**：0 = 最先 fill 的）。失败 ⇒ `LZ_E_BAD_REF`。
 *
 * ⚠ 这是**"任意长度数组"的唯一读法**：内部走 `next` 链，`i` 越界即错。 */
lz2_err lz2_table_get(const lz2_arena *a, lz2_table t, uint32_t i,
                      uint32_t *out);

/* 从一个**已知的表头**造只读表视图（不分配、不校验链）。
 *
 * ## 什么时候该用它（而不是 `lz2_table_new`）
 *
 * 节点里**已经存着**一个表头（`Case.c` / `Construct.c` / `Ind.*` / `Fix.a`），
 * 调用者要把它当 `lz2_table` 传给读者时用它。
 *
 * ⚠ **`mark` 是契约的一部分**：它必须等于"此刻的 `a->ntbl`"。
 *   写成 `0` 会得到一个**看起来合法**的空表（`{mark=0, head=0}`），
 *   于是 `lz2_fill` 对"偷来的表"的防护失效 —— **静默**。
 *   ⇒ 所以这只有一个实现（P-47.1）：`rewrite.c` / `whnf.c` 的私有副本
 *     已在 CIC-A4 销掉。
 *
 * ⚠ **不校验**：坏链 / 坏表头由 `lz2_table_len_ex` / `lz2_table_get` 拒绝。 */
lz2_table lz2_table_view(const lz2_arena *a, uint32_t head);

/* 回滚到 `lz2_table_new` 时的状态（表区只回退 `ntbl`，**不回收项节点**）。
 *
 * 用途：`lz2_ind` 等构造失败时，不要让半张表占着表区（arena 不回收）。
 * ⚠ 它**只**回退本表；若在这之后又建了别的表，回滚会**砸掉别人**的
 *   ⇒ 判据：调用者必须"建表 → 填 → 构造 → 失败才 discard"的**紧邻**序列。
 *   这是表示层的诚实边界（没有所有权跟踪），记在 DUP-AUDIT 边界表。 */
/* \u2605\u2605 **\u5951\u7ea6\u5df2\u53d8\uff082026-11, Round 93\uff1b\u5bf9\u6297\u6027\u5ba1\u6838 R78 \u7684 D5\uff09**
 *
 * \u65e7\u8bed\u4e49\uff1a\u628a**\u5168\u5c40** `a->ntbl` \u56de\u9000\u5230 `t->mark`\uff08= \u56de\u6536\u7a7a\u95f4\uff09\u3002
 * \u65b0\u8bed\u4e49\uff1a**\u53ea\u91cd\u7f6e\u8c03\u7528\u8005\u624b\u4e0a\u7684\u8fd9\u4e2a\u89c6\u56fe**\uff0c**\u4e0d\u56de\u6536\u7a7a\u95f4**\u3002
 *
 * ## \u4e3a\u4ec0\u4e48\u5fc5\u987b\u6539
 *
 * `Ind` \u7684\u4e09\u5f20\u8868\u5b58\u7684\u662f\u8c03\u7528\u8005\u4f20\u6765\u7684\u88f8 `head`
 * \u2014\u2014 **\u4e0e\u8c03\u7528\u8005\u5171\u4eab\u540c\u4e00\u6bb5\u8868\u533a**\u3002\u800c\u56de\u9000\u662f**\u5168\u5c40**\u7684
 * \u21d2 \u8c03\u7528\u8005\u62ff\u7740\u539f\u59cb\u7ed3\u6784\u4f53 `discard` \u4e00\u6b21\uff0c\u5c31\u80fd\u628a
 * **\u5df2\u53d1\u5e03\u7684 `Ind` \u7684\u6784\u9020\u5b50\u8868\u201c\u91ca\u653e\u201d**\uff0c\u968f\u540e\u7684 `lz2_fill` \u4f1a\u590d\u7528\u90a3\u4e9b\u69fd\u4f4d
 * \u21d2 **\u9759\u9ed8\u6539\u5199\u5df2\u53d1\u5e03\u7684\u7c7b\u578b**\u3002
 *
 * `[\u5b9e\u6d4b]` `work/probe_d5b.c`\uff1a`ctors[0]` \u4ece `1 (Sort1)` \u53d8\u6210 `3 (Sort0)`\u3002
 *
 * `[\u4e3a\u4ec0\u4e48\u201c\u590d\u5236\u8868\u201d\u6551\u4e0d\u4e86]` \u590d\u5236\u54c1\u5728**\u66f4\u9ad8**\u7684\u69fd\u4f4d\uff0c\u800c\u56de\u9000\u662f\u5168\u5c40\u7684
 * \u21d2 `discard` \u8fde\u590d\u5236\u54c1\u4e00\u8d77\u56de\u6536 \u21d2 \u53ea\u8ba9\u8868\u533a\u7ffb\u500d\uff0c**\u4e0d\u4fee\u7f3a\u9677**\u3002
 *
 * ## \u4ee3\u4ef7\u4e0e\u4e3a\u4ec0\u4e48\u53ef\u63a5\u53d7
 *
 * \u7a7a\u95f4\u4e0d\u56de\u6536\uff08\u5728\u4e00\u6b21\u68c0\u67e5\u5185\u90e8\u7d2f\u79ef\uff09\u3002\u800c arena \u662f
 * **\u6bcf\u6b21\u68c0\u67e5\u4e00\u6b21\u6027\u5206\u914d\u3001\u6574\u4f53\u91ca\u653e**\u7684 \u21d2 \u5bf9\u603b\u91cf\u6ca1\u5f71\u54cd\u3002
 * \u21d2 **\u7528\u7a7a\u95f4\u6362\u8bed\u4e49\u5b89\u5168**\u3002
 *
 * \u26a0 \u82e5\u5c06\u6765\u771f\u8981\u56de\u6536\uff0c**\u4e0d\u80fd**\u6062\u590d\u5168\u5c40\u56de\u9000 \u2014\u2014 \u5fc5\u987b\u5148\u7ed9\u8868\u533a\u52a0
 *   \u201c\u5f52\u5c5e/\u5c01\u53e3\u201d\u4fe1\u606f\uff08\u54ea\u4e9b\u69fd\u4f4d\u5df2\u88ab\u8282\u70b9\u6302\u8f7d\uff09\uff0c\u5426\u5219 D5 \u539f\u6837\u56de\u6765\u3002
 *   `[判据]` `tests/kernel2/test_ind_backfill.c` \u7684 D5 \u56db\u6761\u4f1a\u5f53\u573a\u53d8\u7ea2\u3002 */
void lz2_table_discard(lz2_arena *a, lz2_table *t);

/* ------------------------------------------------------------------ */
/* 新增 5 个构造子（**只加数据结构**；判定规则在阶段 E）              */
/* ------------------------------------------------------------------ */

/* `Ind(params, indices, ctors)` —— 归纳类型的**定义**。
 *
 * ## 字段
 *   `params`  参数表：每元素是一个**项**（参数的绑定类型，如 `Type 0`）
 *   `indices` **索引**表：**空表 ⇒ AUTO 档**（普通归纳，G2 的 AUTO）；
 *             **非空 ⇒ MANUAL 档**（indexed inductive，G2）
 *   `ctors`   构造子表：每元素是**构造子声明**（见下）——**不得为空**
 *
 * ⇒ **能力梯度就落在这个字段上**：同一个 `Ind`，`indices` 空/非空决定档位。
 *   AUTO 与 MANUAL **共用同一个构造子、同一套规则**（CAPABILITY-GRADIENT §0 的判据）。
 *
 * ## 不变量
 *   ① `ctors` **非空**（CIC 不允许零构造子的归纳类型 —— 它是空类型，
 *      而空类型由 `∀(A:Type).A` 表达，不需要 `Ind`）
 *   ② 表元的所有元素**严格先于**本节点（见上面"顺序必须先填后建"）
 *   ③ `params` / `indices` **可以为空**（AUTO 档；零参数归纳如 `Bool`）
 *
 * ## 名字
 *   **没有名字字段**。判据：
 *     · P-04：名字不参与结构相等（`term.c` 的 `lz2_struct_eq` 已排除 `c`）
 *     · 对象层已有 `Const(obj)`：归纳类型在本书写里**就是一个对象**
 *   ⇒ 名字属于对象层，内核只认结构。若阶段 E 证明"对象层拿不到"，
 *     那要先改 P-04 的适用范围，不是在这里加字段。
 *
 * ## 错误码
 *   `LZ_E_BAD_REF` —— 表句柄无效 / 元素不先于本节点 / `ctors` 为空 */
lz2_err lz2_ind(lz2_arena *a, lz2_table params, lz2_table indices,
                lz2_table ctors, lz2_term *out);

/* `Construct(ind, idx, args)` —— 第 `idx` 个构造子的**实例**。
 *
 *   `ind`   该归纳类型的项（通常是 `Ind` 节点，但**不强制**：也可以是
 *           `Const`（对象层引用）—— 阶段 E 的 infer 才判它合不合法）
 *   `idx`   构造子下标（0-based）。**不变量**：`idx < ctors 的长度`。
 *           本函数**无法**检查它（`ind` 可能是 `Const`，内核查不到构造子表），
 *           所以它是 `infer` 的义务（阶段 E）；这里只存。
 *   `args`  构造子实参表（每元素是一个**项**）
 *
 * ## 错误码
 *   `LZ_E_BAD_REF` —— `ind` 句柄无效 / 表句柄无效 / 元素不先于本节点
 *   ⚠ **`ind` 可以是 `Const`**：那是合法的（前向引用由对象层保证）。 */
lz2_err lz2_construct(lz2_arena *a, lz2_term ind, uint32_t idx,
                      lz2_table args, lz2_term *out);

/* `Case(motive, scrut, branches)` —— 消去子（CIC 的 eliminator）。
 *
 *   `motive`   动机：`λ(x:T). P`（阶段 A 只存结构，不检查）
 *   `scrut`    被消去的项
 *   `branches` 每个构造子一个分支，顺序**必须**与 `ctors` 一致（ι 归约的前提）
 *
 * ## 不变量
 *   ① `branches` 的长度**必须**等于 `scrut` 的归纳类型的构造子数
 *      （阶段 E 才检查；阶段 A 只存）
 *   ② 表元元素先于本节点
 *
 * ## 错误码
 *   `LZ_E_BAD_REF` —— `motive` / `scrut` 句柄无效，或表句柄无效 */
lz2_err lz2_case(lz2_arena *a, lz2_term motive, lz2_term scrut,
                 lz2_table branches, lz2_term *out);

/* `Fix(refs, R, P)` —— 良基递归（`CIC-STANDARD-CHOICE.md` §2.1：5 个字段）。
 *
 * ## 5 个字段**一个不少**（G1 的载体）
 *
 *   规范形态 `Fix(A, R, wf, P, F)`，这里落成
 *
 *     `refs` = 表 [A, R, wf, P, F]（**长度恰为 5**，顺序固定）
 *     `R`, `P` = `refs[1]`, `refs[3]` 的**冗余副本**（O(1) 直接取）
 *
 * ⇒ **为什么 `wf` 必须是 5 个字段之一**：
 *   AUTO 档由内核自动构造（结构递归 ⟹ `structural_wf`），MANUAL 档由用户提供。
 *   两档**同一个构造子、同一套规则**，差别只在"谁填 `wf`"（G1 的判据）。
 *   ⇒ 阶段 A 只需要**能存**，阶段 C 才用得上 —— 但从一开始就得有位置，
 *     否则"加字段"会把一棵已校准的树重写一遍。
 *
 * ## 不变量
 *   ① `refs` 长度**恰为 5**（少一个就不是 `Fix`）
 *   ② **S4**：`refs[1]`（`R`）与 `refs[2]`（`wf`）必须**成对**：
 *      · 都是 `LZ2_TERM_NONE`（AUTO 档，`Fix` **不计算**），或
 *      · 都是真实项（完整档，`wf` 由调用者提供；类型由 `infer` 查）
 *      ⇒ **单边哨兵 ⇒ `LZ_E_BAD_REF`**，坏形状**不进 arena**
 *   ③ 表元元素先于本节点
 *
 * ⇒ **为什么 ② 是成对的**（不是"`wf` 可以是任意项"）：
 *   若 `R` 是一个"看起来像 subterm 的项"而 `wf` 是哨兵，`F` 的归纳假设
 *   `∀y, R y x → P y` 的类型就**关于这个 `R`**；`R` 是假项 ⇒ `F` 的类型错
 *   ⇒ 而阶段 A 的内核**不检查 `F`** ⇒ 假定理可过。
 *   ⇒ 成对是**唯一**能同时保住"能表示"与"不可计算"的形状
 *     （`CIC-STANDARD-CHOICE.md` 附录 B 更正 3）。
 *
 * ## 为什么不用 5 个节点字段而要一张表
 *   `lz2_tnode` 只有 3 个 `uint32_t`。加字段 = 12→20/24 字节 ⇒ **所有**已有节点
 *   变大（cache 与内存双输）。用一张 5 元表只让 `Fix` 付这个代价。
 *
 * ## 错误码
 *   `LZ_E_BAD_REF` —— `refs` 长度 ≠ 5 / 表句柄无效 / 元素不先于本节点 /
 *                     **S4 失败**（`R` 与 `wf` 单边哨兵） */
lz2_err lz2_fix(lz2_arena *a, lz2_table refs, lz2_term *out);

/* `LetIn(ty, val, bod)` —— 带类型标注的局部定义（ζ 归约的载体）。
 *
 *   `ty`   `val` 的类型（阶段 E 检查 `infer(val) == ty`）
 *   `val`  被绑定的值
 *   `bod`  体（`bod` 内 `Var 0` 指 `val`）
 *
 * ⚠ **`Var 0` 指 `val` 是语义；遍历时 `bod` 在 `offset+1` 是实现细节 —— 两者不矛盾。**
 *
 *   `rewrite.c` 说"`bod` 在 `offset+1`"，而这里说"`Var 0` 指 `val`"。
 *   这看起来冲突，其实是**两个层面**：
 *     · 语义：`bod` 里的 `Var 0` **就是** `val` 的绑定（谁指谁）
 *     · 遍历：进入 `bod` 时 offset +1、出来 -1
 *            因为 `Var 0` 是**绑定**的 ⇒ 不参与自由变量的平移
 *
 *   ⇒ 推论（`infer` 必须照做）：推出 `bod` 的类型后要 **`lower 1`**
 *     还原到外部视角，因为 `let` 消掉后不再占绑定层。
 *   ⇒ 这也是 `ζ` 归约（`LetIn(ty,val,bod) → bod[0:=val]`）能成立的原因：
 *     代入的那一刻，那一层恰好消失。
 *
 * ## 不变量
 *   ① 三个都是**项**（非表）⇒ 字段**正好 3 个**，不需要表头
 *   ② `bod` 的 `Var 0` 是**绑定的**（K-2.6：阶段 E 的 infer 检查）
 *
 * ## 错误码
 *   `LZ_E_BAD_REF` —— 任一字段句柄无效 */
lz2_err lz2_letin(lz2_arena *a, lz2_term ty, lz2_term val, lz2_term bod,
                  lz2_term *out);


/* ------------------------------------------------------------------ */
/* 访问（照 Lean expr.h 的 accessor 一族）                              */
/* ------------------------------------------------------------------ */

const struct lz2_tnode *lz2_get(const lz2_arena *a, lz2_term t);

int      lz2_is_sort(const lz2_arena *a, lz2_term t);
int      lz2_is_var(const lz2_arena *a, lz2_term t);
int      lz2_is_const(const lz2_arena *a, lz2_term t);
int      lz2_is_pi(const lz2_arena *a, lz2_term t);
int      lz2_is_lam(const lz2_arena *a, lz2_term t);
int      lz2_is_app(const lz2_arena *a, lz2_term t);
int      lz2_is_binding(const lz2_arena *a, lz2_term t);

int      lz2_is_ind(const lz2_arena *a, lz2_term t);
int      lz2_is_construct(const lz2_arena *a, lz2_term t);
int      lz2_is_case(const lz2_arena *a, lz2_term t);
int      lz2_is_fix(const lz2_arena *a, lz2_term t);
int      lz2_is_letin(const lz2_arena *a, lz2_term t);

/* ------------------------------------------------------------------ */
/* 新增 5 个构造子的**访问器**（X-19 风格：失败显式）                 */
/* ------------------------------------------------------------------ */
/* 与上面的 `lz2_try_*` 同契约：
 *   · 成功 ⇒ `LZ_OK` 并写 `*out`
 *   · 句柄无效 **或** 构造子不符 ⇒ `LZ_E_BAD_REF`，`*out` 写**明显错的值**
 *     （`LZ2_TERM_NONE` / 0）
 *   · `NULL` 出参 ⇒ `LZ_E_INTERNAL`
 *
 * ## `Ind` 的访问器返回**表**，不是"第 i 个元素"
 *
 *   调用者拿到 `lz2_table`（值语义）后，用 `lz2_table_len` / `lz2_table_get`
 *   读。这比"`lz2_ind_param(a,t,i)`"少一层循环，且让"遍历整张表"
 *   只有一种写法（P-47.1）。
 *
 * ## 表字段的**空表**判定
 *
 *   `lz2_try_ind_params` 对空表**返回 `LZ_OK` 且 `*out` 是空表**（`head == 0`）
 *   —— 因为 `Ind` 的 `params`/`indices` **允许为空**（AUTO 档）。
 *   而 `lz2_try_ind_ctors` 对空表同样返回 `LZ_OK`：**"ctors 非空"是 `lz2_ind`
 *   的构造时义务，不是访问时的形状**（访问器只回答"是什么"，不回答"合不合法"）。
 *   ⇒ 需要判合法性的调用者用 `lz2_ind_wellformed`（下面是判据入口）。 */

lz2_err lz2_try_ind_params(const lz2_arena *a, lz2_term t, lz2_table *out);
lz2_err lz2_try_ind_indices(const lz2_arena *a, lz2_term t, lz2_table *out);
lz2_err lz2_try_ind_ctors(const lz2_arena *a, lz2_term t, lz2_table *out);

/* `Ind` 的两个**派生判定**（不变量，不是新语义）：
 *   `lz2_ind_is_indexed`  1 = `indices` 非空（MANUAL 档 G2）/ 0 = AUTO 档
 *                         失败（非 Ind / 坏句柄）⇒ 返回 0，同时 `*err` 非 OK
 *   `lz2_ind_wellformed`  `LZ_OK` = 满足 §不变量（`ctors` 非空 + 表元先于本节点）
 *                         否则 `LZ_E_BAD_REF`（形状不合法）/ 坏句柄也是它 */
lz2_err lz2_ind_is_indexed(const lz2_arena *a, lz2_term t, int *out);
lz2_err lz2_ind_wellformed(const lz2_arena *a, lz2_term t);

/* ★★ **BACKFILL（2026-11）**：可变槽回填 —— 让 `Ind` 能引用自己（递归归纳）。
 *
 * 为什么：`table_pre_ok` 要求表元**严格先于**本节点 ⇒ 还未分配的
 * `Ind` 不可能出现在自己的构造子表里 ⇒ 递归归纳不可表达。
 *
 * 两阶段：
 *   `lz2_ind_begin`       先分配（三张表空），拿到句柄 h
 *   `lz2_ind_set_tables`  填表；允许表元 `== h`（自引用），
 *                         `> h`（前向引用）**仍拒绝**
 *
 * ⚠ `lz2_ind_begin` 之后、`set_tables` 之前，该节点**不** wellformed
 *   （`ctors` 空）⇒ 判定层拒绝 ⇒ 半成品不会被当真。
 * ⚠ `set_tables` 只能调一次（三张表必须全空）⇒ 不可改。 */
lz2_err lz2_ind_begin(lz2_arena *a, lz2_term *out);
lz2_err lz2_ind_set_tables(lz2_arena *a, lz2_term ind, lz2_table params,
                           lz2_table indices, lz2_table ctors);

/* D5 (R143): abandon a half-built `Ind` created by `lz2_ind_begin`.
 *
 * `[R139 audit]` before this, calling `lz2_ind_begin` and then deciding NOT to
 * call `lz2_ind_set_tables` left a node with `ctors == 0` in the arena
 * **forever** => `lz2_arena_invariant` reports INTERNAL with no way back.
 *
 * Preconditions:
 *   · `ind` is an `Ind` whose three tables are still all empty
 *   · `ind` is the **most recently allocated** term (`ind == a->nterms`)
 *     => nothing can reference it yet, so reclaiming is sound
 *
 * On success `a->nterms -= 1` and the handle becomes invalid. */
lz2_err lz2_ind_abort(lz2_arena *a, lz2_term ind);
lz2_err lz2_try_construct_ind(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_construct_idx(const lz2_arena *a, lz2_term t, uint32_t *out);
lz2_err lz2_try_construct_args(const lz2_arena *a, lz2_term t, lz2_table *out);
lz2_err lz2_try_case_motive(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_case_scrut(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_case_branches(const lz2_arena *a, lz2_term t, lz2_table *out);
lz2_err lz2_try_fix_refs(const lz2_arena *a, lz2_term t, lz2_table *out);
lz2_err lz2_try_letin_ty(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_letin_val(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_letin_bod(const lz2_arena *a, lz2_term t, lz2_term *out);

/* `Fix` 的 5 个字段的**具名**读取（顺序由 `LZ2_FIX_*` 固定）。
 *
 * 为什么不只给 `lz2_try_fix_refs`：
 *   `Fix(A,R,wf,P,F)` 的**位置**是规范的一部分（§2.1），把 `refs[2]` 交给
 *   调用者去数，就等于让"第 3 个是 wf"这件事分散到每个读者（P-47.1）。
 * ⇒ 签名里直接写 `wf` / `F`，位置只在 `lz2_fix` 一处出现。 */
enum {
    LZ2_FIX_A  = 0,   /* A : Type                    结果类型 */
    LZ2_FIX_R  = 1,   /* R : A → A → Type            递减关系（住 Type） */
    LZ2_FIX_WF = 2,   /* wf : WellFounded R          **G1 的载体** */
    LZ2_FIX_P  = 3,   /* P : A → Type                目标家族 */
    LZ2_FIX_F  = 4,   /* F : ∀x, (∀y, R y x → P y) → P x */
    LZ2_FIX_NFIELDS = 5
};

lz2_err lz2_try_fix_a(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_fix_r(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_fix_wf(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_fix_p(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_fix_f(const lz2_arena *a, lz2_term t, lz2_term *out);


/* ------------------------------------------------------------------ */
/* 旧访问器（**调用者必须先 `lz2_is_*` 守卫**）                        */
/* ------------------------------------------------------------------ */
/* **X-19（台账 §4.3）**：下面这 8 个函数在"类型不符"时**静默**返回
 *   `0` / `LZ2_TERM_NONE`，而那两个值**本身都是合法值**：
 *
 *     lz2_bvar_idx(a, Sort 0) == 0 == lz2_bvar_idx(a, Var 0)
 *     lz2_sort_level(a, App)  == 0 == "Sort 0 的层级"
 *
 *   ⇒ 调用者**无法区分**「这不是那个构造子」与「字段恰好是 0」。
 *   ⇒ 方向是**更宽**：把"类型不符"当成有效数据继续算（K-4.5 明文禁止）。
 *
 *   台账排查：`src/` 里目前 9 个调用点**都有** `lz2_is_*` 守卫 ⇒ 今天不会错。
 *   **但那正是最危险的状态：欠下的纪律债，靠"大家都记得"在还。**
 *
 * ⇒ **新代码请用 `lz2_try_*`（下一个区块）**；本区块的入口只为兼容保留。
 * ⇒ 判据：DUP-AUDIT 登记「旧访问器调用点 == 0」（X-19 第二步）。
 *
 * ⚠ `lz2_binding_name` 的 0 也是"没有名字"，语义上尚可容忍；
 *   但它与其它七个同形，所以一起标记。 */
lz2_level lz2_sort_level(const lz2_arena *a, lz2_term t);
uint32_t  lz2_bvar_idx(const lz2_arena *a, lz2_term t);
uint32_t  lz2_const_obj(const lz2_arena *a, lz2_term t);
lz2_term  lz2_app_fn(const lz2_arena *a, lz2_term t);
lz2_term  lz2_app_arg(const lz2_arena *a, lz2_term t);
lz2_term  lz2_binding_dom(const lz2_arena *a, lz2_term t);
lz2_term  lz2_binding_bod(const lz2_arena *a, lz2_term t);
uint32_t  lz2_binding_name(const lz2_arena *a, lz2_term t);

/* ------------------------------------------------------------------ */
/* `lz2_try_*`（**X-19 的修法**）：失败是显式的                          */
/* ------------------------------------------------------------------ */
/* 成功返回 `LZ_OK` 并把字段写进 `*out`；
 * 失败返回 `LZ_E_BAD_REF`（**句柄无效** 或 **该项不是对应构造子**）。
 *
 * ## 为什么两者**共用**一个错误码
 *
 *   `K-8.1` 是**封闭枚举**。加 `LZ_E_WRONG_TAG` 会：
 *     · 破坏封闭性（所有 `switch (lz2_err)` 都要加 case，否则 `-Wswitch` 红）
 *     · 而调用者拿到的**动作**是同一个："别用它，走错误路径"
 *   ⇒ 用了 `LZ_E_BAD_REF`，并把它的文档化含义扩成
 *     "引用不可用：句柄无效，或该项不是这个构造子"。
 *
 *   ⚠ **诚实边界**：这两者在返回值上仍然**不可区分**。
 *     若将来需要区分（比如为了诊断信息），那要先改 K-8.1，不是在这里加码。
 *
 * ## `*out` 失败时写什么
 *
 *   写 `LZ2_TERM_NONE` / `0u` —— 让"忽略返回值"的调用者拿到**明显错的值**，
 *   而不是"看起来对"的值。⚠ 但这只是缓解；真正的保险是判据
 *   （DUP-AUDIT：旧访问器调用点 == 0）。
 *
 * ## 为什么 `t` 是 `lz2_term` 而不是 `const lz2_term`
 *
 *   与本文件其它访问器一致（它们都是值传递）。不是笔误。 */
lz2_err lz2_try_sort_level(const lz2_arena *a, lz2_term t, lz2_level *out);
lz2_err lz2_try_bvar_idx(const lz2_arena *a, lz2_term t, uint32_t *out);
lz2_err lz2_try_const_obj(const lz2_arena *a, lz2_term t, uint32_t *out);
lz2_err lz2_try_app_fn(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_app_arg(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_binding_dom(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_binding_bod(const lz2_arena *a, lz2_term t, lz2_term *out);
lz2_err lz2_try_binding_name(const lz2_arena *a, lz2_term t, uint32_t *out);

/* ------------------------------------------------------------------ */
/* 应用串（**D-2**，照 Lean expr.h:288-300）                            */
/* ------------------------------------------------------------------ */

/* 把 e 剥成 (f a1 … an)，f 写入 *fn，参数写入 args（正序）。
 * 返回参数个数。若 e 不是 App，*fn = e，返回 0。
 *
 * **cap 是 args 的容量**。若参数多于 cap，返回 (uint32_t)-1
 * 并通过 *overflow 标记 —— 调用者必须检查。 */
#define LZ2_APP_ARGS_OVERFLOW ((uint32_t)-1)
uint32_t lz2_get_app_args(const lz2_arena *a, lz2_term e,
                          lz2_term *fn, lz2_term *args, uint32_t cap,
                          int *overflow);

/* 只要头部函数，不要参数 */
lz2_term lz2_get_app_fn(const lz2_arena *a, lz2_term e);

/* 只要参数个数 */
uint32_t lz2_get_app_num_args(const lz2_arena *a, lz2_term e);

/* ------------------------------------------------------------------ */
/* 结构相等（快：逐字段；慢：独立重实现，用于对拍）                      */
/* ------------------------------------------------------------------ */

int lz2_struct_eq(const lz2_arena *a, lz2_term x, lz2_term y);

/* ★★ **R751**：与 `lz2_struct_eq` 同结果，**另**告诉你这一次是"比完了"还是"没比完"。
 *
 *   · 返回 1                    ⇒ 结构相等（`*decided` 保持 1）
 *   · 返回 0 且 `*decided == 1` ⇒ **确实不相等**（比出了差异：tag / 索引 / 表长 / 字段）
 *   · 返回 0 且 `*decided == 0` ⇒ **没比完**（槽栈满 / 步数预算耗尽 / 坏句柄 / 空 arena）
 *
 * 为什么需要它：判定层（`conv`）对 `Ind` 判 NO 依据的正是"结构不等"，而 `lz2_struct_eq`
 * 的 0 有两个含义。旧写用**节点数 ≤ 255** 这个代理量猜"这一侧能不能比完"——
 * 那个代理**猜错过两次**（`conv.h` R720、`whnf.h` R747 各一次）。
 * 现在直接把"是否比完"作为**事实**报出来，代理量可以删掉。
 *
 * `decided == NULL` ⇒ 退化成 `lz2_struct_eq`。 */
int lz2_struct_eq_decided(const lz2_arena *a, lz2_term x, lz2_term y, int *decided);

/* **D-6** 对拍的慢版本：不假定任何东西，逐节点完全重走。
 * 只在测试编译（#ifdef LZ2_TEST_BUILD）。 */
#ifdef LZ2_TEST_BUILD
int lz2_struct_eq_slow(const lz2_arena *a, lz2_term x, lz2_term y);

#endif

/* OBJ-STRUCT-SIZE (R199, audit #12 1.1): a bounded, ITERATIVE node count.
 *
 * Why it lives in term.c: `lz2_struct_eq` returns 0 for BOTH "definitely different"
 * and "ran out of steps / slot stack". A caller that needs to tell those apart must
 * be able to bound the work, and that knowledge belongs next to `struct_eq` --
 * one implementation, used by the object layer AND by `whnf` (P-47.1).
 *
 *   limit  is both the node bound and the stack capacity (no C recursion)
 *   return 1 on success (writes *out_n); 0 if the term is larger than `limit`,
 *   malformed, or has an unknown tag.
 *
 * Callers combine it with `struct_eq` like this:
 *
 *     if (x == y)                     -> definitely equal
 *     else if (size(x) <= N && size(y) <= N && struct_eq(x, y))
 *                                     -> definitely equal
 *     else if (both sizes known and equal... )  -- NOT sound
 *     => the only sound use of a 0 from `struct_eq` is when BOTH sizes are known
 *        to be <= N, because `struct_eq`'s budget (cap * 8 steps, cap slots of
 *        stack) cannot be exhausted at that size. Everything else is UNKNOWN.
 
 *
 * ★ **R717（审核 #708 的 D6）**：上面那句「一份实现、对象层与 `whnf` 共用」
 * **曾经是假的**：对象层有一份逐字对应的私有副本（`node_count_bounded` + 两个 `nc_push_*`），
 * 而且它们**各自演化**了：R708 把这里的 `limit` 前置条件改成钳制，副本仍在「超限 ⇒ 返 0」。
 * R717 已删掉副本，三个调用点改用本函数 ⇒ **现在这句话才是真的**。
  */
int lz2_struct_size_bounded(const lz2_arena *a, lz2_term t, uint32_t limit,
                            uint32_t *out_n);

/* ------------------------------------------------------------------ */
/* 不变量                                                              */
/* ------------------------------------------------------------------ */
lz2_err lz2_arena_invariant(const lz2_arena *a);

/* ★ **R564**：把两个计数器**回退到一个已记下的值**（本会话审核 #468 的泄露主题）。
 *
 * **只能小能不能大**：任一引参大于当前值 ⇒ **什么都不做**（回退不能“发明”已发布的节点）。
 * 调用者的义务：**只在能证明弃弃的节点没有外部引用时**才调它（例如失败的声明：
 * 那些节点从未被返回给调用者）。手动把 `a->nterms` 改小会让仍被引用的表头失效。 */
void lz2_arena_rewind(lz2_arena *a, lz2_term nterms, uint32_t ntbl);

#endif /* LZ2_TERM_H */
