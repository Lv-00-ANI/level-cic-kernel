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
#include "level_rep.h"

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
    /* 层级算术的具体部分越过 `LZ2_LVL_MAX`。与 `LZ_E_STUCK` 分开：
     * 前者是"算出来装不下"，后者是"推不出层级"。旧 `lz2_level_succ`
     * 仍用 `ok = 0` 表达同一事实；新 `_ex` 接口返回本码。 */
    LZ2_E_LEVEL_OVERFLOW = 33,
    /* Recursor derivation is outside the current capability tier (P1:
       indices, level parameters, Prop/large elimination, ...).  This is a
       capability boundary, not a malformed recursor and not a NO. */
    LZ_E_RECURSOR_UNSUPPORTED = 34,
    /* The candidate recursor is definitely not the canonical one. */
    LZ_E_RECURSOR_MISMATCH    = 35,

    /* 对象 */
    LZ_E_OBJ_NOT_FOUND   = 64,
    LZ_E_OBJ_READONLY    = 65,
    LZ_E_OBJ_BAD_NAME    = 66,
    /*  **K-7.5 的专用码（加回）**：v1 有它（`src/kernel/term.h:54-55`），
     * v2 曾经丢掉 ⇒ 层违规被报成 `LZ_E_BAD_REF`（把"你对象化了底座"
     * 说成"你的句柄坏了"）。`KERNEL.md` 的 K-8.1 闭集表与 K-7.5 都写着
     * `E-OM-WRONG-LAYER` ⇒ 这是实现与规范不一致，不是命名偏好。 */
    LZ_E_OBJ_WRONG_LAYER = 67,
    /*  **OBJECT-MODEL §9**：对象层的**具名**错误。每一个都有发射点
     * 与判据（未被发射的码不加 —— 那是装饰）。
     *
     * OM-12 的两档：
     *   用户可修复：ORPHAN_HANDLE / TYPEKEY_UNKNOWN / KIND_FIELD / KIND_CONSTRAINT
     *   内核缺陷（**不加**）：COUNT_DRIFT / ISO1_BROKEN —— 它们当前无法与
     *   `LZ_E_INTERNAL` 区分。 它**并不是**"永远不被返回的码" —— 它被当坏实参码用（见 enum 处的 R624 说明）。 */
    LZ_E_OM_ORPHAN_HANDLE  = 69,   /* ref_count == 0 ∧ handle_count > 0（INV-OM-4） */
    LZ_E_OM_KIND_FIELD      = 73,  /* S-1：字段值域 / 重复注册 / 编号越界 */
    LZ_E_OM_KIND_CONSTRAINT = 74,  /* S-4：五条交叉约束 C-a..C-e */
    LZ_E_OM_KIND_RETIRED    = 75,  /* kind 编号已退役，不再分配（OM-17 S-5） */

    /* 状态 */
    LZ_E_NOT_INITED      = 80,
    LZ_E_ALREADY_INITED  = 81,
    LZ_E_REENTRANT       = 82,

    /* 记账 */
    LZ_E_MOD_CONFLICT    = 96,
    LZ_E_REPORT_AGGREGATED = 97,

    /* **它确实会返回给调用者** —— 它是事实上的**坏实参/前置条件码**（NULL 指针、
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
 *  **新增 5 个构造子之后，`whnf` / `conv` / `infer` 等 switch 必须穷尽它们**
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
 *  不要写成 `sizeof(lz2_tag)` —— 那是编译器选的宽度，不是成员数。 */
/* **构造子个数**（不是容量，是语义）—— 用 enum 表达，与 lz2_tag 同族。
 *  它是 `_Static_assert` 与 switch 覆盖检查的锚点。 */

/* 层级的兼容 typedef：旧源码仍可写 `lz2_level`，值类型已于 P1 迁为 64 位
 * `lz2_lvl`（见 `level_rep.h`）。 */
typedef lz2_lvl lz2_level;

/* 项句柄：32 位索引（1-based，0 = 无效） */
typedef uint32_t lz2_term;

#define LZ2_TERM_NONE ((lz2_term)0)

/* **全内核唯一的深/栈上限**。
 * 若有四个（4096 / 1024 / 1024 / 256），8 个 bug 里 4 个来自多套栈协议。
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
    /*  这两字节原来是 `_pad`（永远写 0），现用作 `free_min`：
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
    /*  **`d`：`Ind` 自己的类型（arity），别的 tag 恒为 0。**
     *
     *  CIC 的归纳声明有名字、参数、索引、**arity** 与构造子五部分；本节点原本只有
     *  参数 / 索引 / 构造子三张表，缺 arity ⇒ 归纳自身的宇宙无处可查，只能从构造子
     *  签名反推（`zero : Nat` 的尾是裸 `Ind`，反推不出 ⇒ INC）。
     *
     *  `d` 就是那块缺失的声明：一个**项**，其共域是 `Sort`（`Π(p̄). Π(ī). Sort l`，
     *  或直接 `Sort l`）。它是"这个归纳住哪个宇宙"的**第一手**答案，而不是从构造子
     *  推出来的估计。
     *
     *  取值：
     *    `LZ2_TERM_NONE` ⇒ **未声明**。此时退化成旧行为：能推就推，推不出给 INC。
     *    有效句柄         ⇒ 该句柄必须**严格小于本节点**（构造器保证；`arena_invariant`
     *                      全量复查）。因此 arity 的分配必须早于 `Ind` 节点。
     *
     *  **其他 tag 的 `d` 必须恒为 0**：`term.c` 的每个构造器都显式写它
     *  （`alloc_node` 不清零，靠构造器写；不写成"默认 0"是刻意的 —— 新增构造器时
     *  漏写会被 `arena_invariant` 抓到，而不是读到上一轮 arena 的残留字节）。
     *
     *  为什么加在节点里而不是塞进表：arity 是**一个**项，与三张表正交；塞表会
     *  让"第 0 元是 arity"成为每个读者的约定（P-47.1 的反面）。代价是所有节点
     *  从 16 字节变 20 字节（见 `01-architecture.md` 的布局说明）。 */
    uint32_t d;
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
    LZ2_F_HDR  = 1,
    /* Sort：`a` 是 1-based 层级节点句柄而非具体层级。只能出现在 Sort。 */
    LZ2_F_SORT_LVL = 2,
    /* Const：`b` 是 level 实参链表头（P4 接线；P1 只保留位与不变量）。
     * 只能出现在 Const。 */
    LZ2_F_CONST_LVLS = 4
};

/* Level nodes.  A node stores two complete level values because a level
 * expression can refer to arbitrary sublevels.  Nodes are immutable and
 * 1-based; their children must already exist at allocation time. */
struct lz2_lnode {
    uint8_t  tag;        /* lz2_lv_tag */
    uint8_t  flags;      /* reserved; must be 0 */
    uint16_t reserved;   /* must be 0 */
    uint32_t hash;       /* 0 = not computed (optional cache) */
    lz2_lvl  a;
    lz2_lvl  b;
};

/* A level-argument list node (1-based, linked list, last allocated first).
 * P4 will attach these to Const; P1 makes the region and clone real so that a
 * later Const cannot silently lose its arguments across an arena copy. */
struct lz2_lvlist {
    lz2_lvl  level;
    uint32_t next;
    uint32_t reserved;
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

/*  **布局：两个活区在缓冲区的两端，中间是空隙。**
 *
 *      表区  [base .......... base + ntbl*sizeof(tbl_ent))
 *      空隙
 *      项区  [... terms ......... terms + nterms*sizeof(tnode))
 *
 *  ⇒ **没有"已用字节数"这个量。** 一个数描述不了两端，而单看 `nterms` 或 `ntbl`
 *  都只是其中一区的长度。
 *
 *  这里原本有一个 `size_t used` 字段，`lz2_arena_init` 把它置 0 之后**再没有人写过**。
 *  它对调用者是一个陷阱：按它去复制 arena 会复制零字节，副本里的句柄全部指向零内存，
 *  而 `Sort 0` 恰好是一个合法的项 ⇒ 判定给出**假 YES**。这不是假设，是实测发生过的。
 *
 *  ⇒ 字段已删除。复制一个 arena 的正确做法是复制上面两个活区，偏移按 `terms` / `tbl`
 *  两个指针自己算，而不是按任何"用量"计数字段。 */
typedef struct lz2_arena {
    unsigned char   *base;
    size_t           cap;
    lz2_term         nterms;
    lz2_term         term_cap;
    struct lz2_tnode *terms;

    /* ---- CIC 扩展：表区（**同一块缓冲区的另一段**）---- */
    struct lz2_table_ent *tbl;   /* 表元数组（1-based） */
    uint32_t         ntbl;       /* 已用表元数 */
    uint32_t         tbl_cap;    /* 表元容量 */

    /* ---- 层级区（P1：独立于 term/tbl 的第三、第四个区域）---- */
    struct lz2_lnode  *levels;   /* 层级节点数组（1-based） */
    uint32_t           nlevels;
    uint32_t           level_cap;
    struct lz2_lvlist *lvls;     /* level 实参链表节点（1-based） */
    uint32_t           nlvls;
    uint32_t           lvl_cap;

    /* OBJ-ARENA-GEN : the arena owns its generation.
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
 *  它比 CIC 扩展之前**大了**（多了 `LZ2_TABLE_BYTES_FOR(term_cap)`）。
 * 任何按它分配缓冲的调用者会自动拿到够用的缓冲区；
 * **手算过 buffer 大小的测试必须改用它**（P-36：不要把输入大小写死）。 */
#define LZ2_ARENA_MIN(term_cap) \
    (sizeof(struct lz2_tnode) * (size_t)(term_cap) \
     + LZ2_TABLE_BYTES_FOR(term_cap) + 64u)

/* P1 extended minimum: term region + level-node region + level-list region +
 * table region + alignment slack.  Old `LZ2_ARENA_MIN` stays exactly as it was
 * and describes the old concrete-only arena. */
#define LZ2_ARENA_MIN_EX(term_cap, level_cap, lvl_cap) \
    (sizeof(struct lz2_tnode) * (size_t)(term_cap) \
     + sizeof(struct lz2_lnode) * (size_t)(level_cap) \
     + sizeof(struct lz2_lvlist) * (size_t)(lvl_cap) \
     + LZ2_TABLE_BYTES_FOR(term_cap) + 64u)

lz2_err lz2_arena_init(lz2_arena *a, void *buf, size_t cap, lz2_term term_cap);

/* Same as `lz2_arena_init` but declares the level-node and level-list
 * capacities.  `level_cap == lvl_cap == 0` is the compatibility mode in which
 * only concrete levels can be stored. */
lz2_err lz2_arena_init_ex(lz2_arena *a, void *buf, size_t cap,
                          lz2_term term_cap,
                          uint32_t level_cap, uint32_t lvl_cap);

/* Arena checkpoints.  The old rewind only rolled back terms and tables; the
 * `_ex` form also rolls back the two level regions.  A level mark may only be
 * used when no published term references the rolled-back level nodes. */
struct lz2_arena_mark {
    lz2_term nterms;
    uint32_t ntbl;
    uint32_t nlevels;
    uint32_t nlvls;
};
typedef struct lz2_arena_mark lz2_arena_mark;

/* C has one namespace for typedefs and functions, so the checkpoint type and
 * the checkpoint function cannot both be plain identifiers.  The function has
 * an internal name and a function-like macro preserves the documented call
 * spelling `lz2_arena_mark(a, &m)` while `lz2_arena_mark m;` remains a type. */
void lz2_arena_mark_fn(const lz2_arena *a, lz2_arena_mark *m);
void lz2_arena_rewind_ex(lz2_arena *a, lz2_arena_mark m);
#define lz2_arena_mark(a, m) lz2_arena_mark_fn((a), (m))

/* Clone every live region (terms, tables, level nodes, level lists).  Level
 * handles are indices and contain no pointers, so copying the arrays is
 * sufficient.  The target's generation is issued by its own initialization;
 * the source's generation is not copied. */
lz2_err lz2_arena_clone(lz2_arena *dst, void *buf, size_t cap,
                        const lz2_arena *src);


/* ------------------------------------------------------------------ */
/* 构造                                                               */
/* ------------------------------------------------------------------ */

lz2_err lz2_sort(lz2_arena *a, lz2_level l, lz2_term *out);

/* Construct a Sort and check that every `param i` in `l` satisfies
 * `i < sc.n_params`.  Concrete levels and handles both accepted; only the
 * scope check differs from `lz2_sort`. */
lz2_err lz2_sort_scoped(lz2_arena *a, lz2_lscope sc, lz2_lvl l, lz2_term *out);

/* Allocate one level node.  Children (when handles) must already exist in
 * this arena; `LZ_E_ARENA_FULL` means the level-node region is exhausted.
 * This is the only level-node writer; `level.c` uses it to build expressions. */
lz2_err lz2_level_node_new(lz2_arena *a, lz2_lv_tag tag,
                           lz2_lvl x, lz2_lvl y, lz2_lvl *out);

/* Level-argument list nodes.  `next` is a 1-based lvlist handle or 0. */
lz2_err lz2_lvlist_cons(lz2_arena *a, lz2_lvl level, uint32_t next,
                        uint32_t *out);
lz2_err lz2_lvlist_get(const lz2_arena *a, uint32_t h,
                       lz2_lvl *level, uint32_t *next);
lz2_err lz2_var(lz2_arena *a, uint32_t idx, lz2_term *out);
lz2_err lz2_const(lz2_arena *a, uint32_t obj, lz2_term *out);

/* P4: a Const carrying a level-argument list.  `nargs == 0` still sets
 * LZ2_F_CONST_LVLS (an explicit empty list), which is structurally distinct
 * from the legacy no-argument Const built by `lz2_const`.  Each argument is
 * scope-checked against `sc`. */
lz2_err lz2_const_lvls(lz2_arena *a, lz2_lscope sc, uint32_t obj,
                       const lz2_lvl *args, uint32_t nargs,
                       lz2_term *out);
lz2_err lz2_try_const_levels(const lz2_arena *a, lz2_term t,
                             lz2_lvl *buf, uint32_t cap,
                             uint32_t *nlevels_out);
uint32_t lz2_const_level_count(const lz2_arena *a, lz2_term t);
lz2_err lz2_const_level_get(const lz2_arena *a, lz2_term t,
                            uint32_t i, lz2_lvl *out);
/* Structural signature of the level arguments (0 for no-argument Const);
 * used as the level-signature half of a delta entry. */
uint32_t lz2_const_level_signature(const lz2_arena *a, lz2_term t);

/* P4: simultaneous level instantiation.  Replace every `param i` nested in
 * Sort levels and in Const level-argument lists by `args[i]`.  Term variables,
 * binders and table structure are untouched.  If no `param` occurs the input
 * handle is returned unchanged without allocating. */
lz2_err lz2_term_instantiate_levels(lz2_arena *a, lz2_lvl_ws *ws,
                                    lz2_term tmpl,
                                    const lz2_lvl *args, uint32_t nargs,
                                    lz2_lscope tmpl_scope,
                                    lz2_term *out);

/* P5: every level `param i` occurring in a Sort level or Const level-argument
 * list of `t` must satisfy i < sc.n_params.  Ind tables/arity of a root Ind are
 * checked with nested Ind nodes treated as leaves (self references are legal). */
lz2_err lz2_term_level_scope_check(const lz2_arena *a, lz2_lscope sc,
                                   lz2_term t);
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
 *   `LZ_E_INTERNAL`   —— 前置条件破坏（NULL 指针等）；**它确实会返回给调用者***/

typedef struct lz2_table {
    size_t   mark;     /* 建表时的 `a->ntbl`；`mark == SIZE_MAX` ⇒ 未初始化 */
    uint32_t head;     /* 最新元素的表句柄（0 = 空表） */
    /*  这张表是哪个 arena 开的。
     *
     * ## 为什么非得有这个字段
     *
     * 若把 `mark` 当作"由本 arena 开出的表"的凭据（见 `lz2_fill` 的注释），但 `mark`
     * 只是**应用侧建表时的 `ntbl` 快照** —— **它不携带 arena 身份**。实测 两个新 arena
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
 *  这是**"任意长度数组"的唯一读法**：内部走 `next` 链，`i` 越界即错。 */
lz2_err lz2_table_get(const lz2_arena *a, lz2_table t, uint32_t i,
                      uint32_t *out);

/* 从一个**已知的表头**造只读表视图（不分配、不校验链）。
 *
 * ## 什么时候该用它（而不是 `lz2_table_new`）
 *
 * 节点里**已经存着**一个表头（`Case.c` / `Construct.c` / `Ind.*` / `Fix.a`），
 * 调用者要把它当 `lz2_table` 传给读者时用它。
 *
 *  **`mark` 是契约的一部分**：它必须等于"此刻的 `a->ntbl`"。
 *   写成 `0` 会得到一个**看起来合法**的空表（`{mark=0, head=0}`），
 *   于是 `lz2_fill` 对"偷来的表"的防护失效 —— **静默**。
 *   ⇒ 所以这只有一个实现（P-47.1）：`rewrite.c` / `whnf.c` 的私有副本
 *     已在 CIC-A4 销掉。
 *
 *  **不校验**：坏链 / 坏表头由 `lz2_table_len_ex` / `lz2_table_get` 拒绝。 */
lz2_table lz2_table_view(const lz2_arena *a, uint32_t head);

/* 回滚到 `lz2_table_new` 时的状态（表区只回退 `ntbl`，**不回收项节点**）。
 *
 * 用途：`lz2_ind` 等构造失败时，不要让半张表占着表区（arena 不回收）。
 *  它**只**回退本表；若在这之后又建了别的表，回滚会**砸掉别人**的
 *   ⇒ 判据：调用者必须"建表 → 填 → 构造 → 失败才 discard"的**紧邻**序列。
 *   这是表示层的诚实边界（没有所有权跟踪），记在 DUP-AUDIT 边界表。 */
/* 放弃一个表视图：**只重置调用者手上的这个视图，不回收表区空间**。
 *
 * ## 为什么不能回收
 *
 * `Ind` 的三张表存的是调用者传来的裸 `head`，与调用者共享同一段表区。
 * 而 `a->ntbl` 是**全局**计数：把它回退到 `t->mark`，等于替所有持有者回收了空间。
 * 于是调用者只要 `discard` 一次，就能把**已发布的 `Ind` 的构造子表"释放"**，
 * 之后的 `lz2_fill` 会复用那些槽位，静默改写已发布的类型。
 *
 * 复制表不能修复这一点：复制品位于**更高**的槽位，而回退是全局的，
 * `discard` 会把复制品一起回收 —— 那只让表区翻倍。
 *
 * ## 代价
 *
 * 空间在一次检查内部累积而不回收。这可以接受，因为 arena 是
 * **每次检查一次性分配、整体释放**的，因此对总量没有影响。
 *
 * ⚠ 若将来确实需要回收，**不能**恢复全局回退。必须先给表区加上归属信息
 *   （哪些槽位已被节点挂载），否则上述问题原样回来。
 *   判据：`test_ind_backfill` 的 D5 四条会当场变红。 */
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
 *   ① `ctors` **可以为空**：标准 CIC 的 `Inductive Empty : Type :=` 是合法的。
 *      但**未声明 arity 的空 `Ind`** 与 `lz2_ind_begin` 的半成品在形状上不可区分
 *      ⇒ `lz2_ind_wellformed` / `lz2_arena_invariant` 仍把它判为不完整声明
 *      （见 `lz2_ind_decl` 的说明）。要表达空类型，用 `lz2_ind_decl`。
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
 *   `LZ_E_BAD_REF` —— 表句柄无效 / 元素不先于本节点
 *
 * 本入口**不声明 arity**（`d = LZ2_TERM_NONE`）。要声明归纳的宇宙，用
 * `lz2_ind_decl`；两个入口共用同一套表检查与同一个节点构造。 */
lz2_err lz2_ind(lz2_arena *a, lz2_table params, lz2_table indices,
                lz2_table ctors, lz2_term *out);

/* `lz2_ind_decl(arity, params, indices, ctors)` —— 带 arity 的归纳声明。
 *
 * ## 与 `lz2_ind` 的唯一差别
 *
 *   本入口把 `arity` 写进节点的 `d`。其余检查（表句柄、表元先于本节点）逐字相同。
 *
 *     `lz2_ind(a, p, i, c, &out)`              ⇒  `d = LZ2_TERM_NONE`
 *     `lz2_ind_decl(a, ar, p, i, c, &out)`     ⇒  `d = ar`
 *
 * ## `arity` 的形状（语义由判定层检查，本入口只查句柄）
 *
 *   一个**项**，其共域是 `Sort`：
 *
 *     `Sort l`                        —— 零参数零索引的归纳（`Nat : Type`）
 *     `Π(p1:P1). … Π(īk). Sort l`     —— 一般形，`l` 是归纳自己的层级
 *
 *   `arity == LZ2_TERM_NONE` 合法，等价于调 `lz2_ind`（"未声明"）。
 *
 * ## 为什么 arity 必须**先于**本节点分配
 *
 *   与三张表的表元同一条理由（K-2.6：项图无环）。`arena_invariant` 断言
 *   `d == 0 || d < 本节点`，构造器在这里就拒绝前向引用，而不是等全量自检。
 *
 * ## 空构造子 + arity
 *
 *   这是"空类型"的**唯一**合法表示路径：`ctors` 空且 `d != NONE` 时，
 *   `lz2_ind_wellformed` 接受它，`infer` 用 arity 的共域给出宇宙。
 *   未声明 arity 的空 `Ind` 可以被**构造**（形状层不拒绝），但没有宇宙可推
 *   ⇒ `infer` 给 `INC/CUT_LEVEL`，`wellformed` 给 `BAD_REF`。
 *
 * ## 错误码
 *   `LZ_E_BAD_REF` —— 表句柄无效 / 表元不先于本节点 / `arity` 不是有效项
 *                     或**不**严格先于本节点
 *   `LZ_E_INTERNAL` —— NULL 指针 */
lz2_err lz2_ind_decl(lz2_arena *a, lz2_term arity,
                     lz2_table params, lz2_table indices,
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
 *    **`ind` 可以是 `Const`**：那是合法的（前向引用由对象层保证）。 */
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
 *  **`Var 0` 指 `val` 是语义；遍历时 `bod` 在 `offset+1` 是实现细节 —— 两者不矛盾。**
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
 *   而 `lz2_try_ind_ctors` 对空表同样返回 `LZ_OK`：**"ctors 非空"不是 `Ind` 的
 *   形状不变量**（标准 CIC 允许零构造子；未声明 arity 的空 `Ind` 只是"不完整"，
 *   由 `lz2_ind_wellformed` 判）。访问器只回答"是什么"，不回答"合不合法"。
 *   ⇒ 需要判合法性的调用者用 `lz2_ind_wellformed`（下面是判据入口）。 */

lz2_err lz2_try_ind_params(const lz2_arena *a, lz2_term t, lz2_table *out);
lz2_err lz2_try_ind_indices(const lz2_arena *a, lz2_term t, lz2_table *out);
lz2_err lz2_try_ind_ctors(const lz2_arena *a, lz2_term t, lz2_table *out);

/* `Ind` 的 **arity**（`d`）。
 *
 *   `LZ_OK` + `*out == LZ2_TERM_NONE` ⇒ 未声明（旧形态，语义不变）
 *   `LZ_OK` + `*out` 是项句柄        ⇒ 声明了 arity（`lz2_ind_decl` 写入）
 *   非 `Ind` / 坏句柄                ⇒ `LZ_E_BAD_REF`，`*out = LZ2_TERM_NONE`
 *
 * 为什么"未声明"不报错：`LZ2_TERM_NONE` 是 `Ind` 的合法取值（兼容旧形态），
 * 与 `lz2_try_ind_ctors` 对空表返回 OK 同一条口径 —— 访问器只回答形状。 */
lz2_err lz2_try_ind_arity(const lz2_arena *a, lz2_term t, lz2_term *out);

/* `Ind` 的三个**派生判定**（不变量，不是新语义）：
 *   `lz2_ind_is_indexed`  1 = `indices` 非空（MANUAL 档 G2）/ 0 = AUTO 档
 *                         失败（非 Ind / 坏句柄）⇒ 返回 0，同时 `*err` 非 OK
 *   `lz2_ind_wellformed`  `LZ_OK` = 满足 §不变量（**非空 ctors，或已声明 arity**；
 *                         表元先于本节点）否则 `LZ_E_BAD_REF` / 坏句柄也是它
 *
 *   最后那条"或已声明 arity"是零构造子的入口：`Empty : Type :=` 的空 `ctors`
 *   与半成品同形，唯一能区分它们的事实就是 arity。 */
lz2_err lz2_ind_is_indexed(const lz2_arena *a, lz2_term t, int *out);
lz2_err lz2_ind_wellformed(const lz2_arena *a, lz2_term t);

/*  **BACKFILL（）**：可变槽回填 —— 让 `Ind` 能引用自己（递归归纳）。
 *
 * 为什么：`table_pre_ok` 要求表元**严格先于**本节点 ⇒ 还未分配的
 * `Ind` 不可能出现在自己的构造子表里 ⇒ 递归归纳不可表达。
 *
 * 两阶段：
 *   `lz2_ind_begin`       先分配（三张表空），拿到句柄 h
 *   `lz2_ind_set_tables`  填表；允许表元 `== h`（自引用），
 *                         `> h`（前向引用）**仍拒绝**
 *
 *  `lz2_ind_begin` 之后、`set_tables` 之前，该节点**不** wellformed
 *   （`ctors` 空**且未声明 arity**）⇒ 判定层拒绝 ⇒ 半成品不会被当真。
 *  `set_tables` 只能调一次（三张表中至少一张非空 ⇒ 已填；三张都空的调用不改变
 *   任何字段，因而不构成"填过一次"）。
 *
 *  **诚实边界**：`lz2_ind_begin` 没有 arity 参数 ⇒ 它造出的 `Ind` 恒为"未声明"，
 *   回填出来的空 `Ind` 因此是一个半成品而不是 `Empty`。需要 arity 的递归声明用
 *   `lz2_ind_decl_begin`（下一个入口）：递归归纳的构造子类型必须引用本节点，
 *   而 `lz2_ind_decl` 要求表元先于节点 ⇒ 那是唯一能表达"自引用 + arity"的路径。 */
lz2_err lz2_ind_begin(lz2_arena *a, lz2_term *out);

/*  `lz2_ind_decl_begin(a, arity, out)` —— `lz2_ind_begin` 的**带 arity** 版本。
 *
 *  与 `lz2_ind_begin` 逐位相同（三张表全空、不可重复设），只多写一个 `d`：
 *
 *      lz2_ind_decl_begin(a, arity, &h);
 *      ... 建构造子类型（可以引用 h）...
 *      lz2_ind_set_tables(a, h, params, indices, ctors);
 *
 *  ⇒ 这是递归归纳（`Nat := O | S Nat`）**唯一**能带 arity 的构造路径：
 *  `lz2_ind_decl` 要求表元严格先于节点，而 `S : Pi(Nat, Nat)` 的 `Pi` 必须在
 *  `Nat` 之后分配。
 *
 *  前置条件与 `lz2_ind_decl` 的 arity 相同：`NONE` 或**严格先于**本节点的合法项。
 *  `lz2_ind_abort` **不接受**带 arity 的节点（它可能是合法的 `Empty`，不是半成品）。
 *
 *  **注意**：`decl_begin` 之后、`set_tables` 之前的节点，按"空 ctors + 已声明
 *  arity"已经是一份合法的 `Empty` —— `lz2_ind_wellformed` 会给 `LZ_OK`。这不是
 *  漏洞：那个时刻它**确实**可以被当作 `Empty : arity` 使用；后续 `set_tables`
 *  只是把它细化成有构造子的声明（`ctors` 从空变非空），不改变 arity。
 *
 *  ## 错误码
 *    `LZ_E_BAD_REF`  —— arity 不是有效项 / 不严格先于本节点
 *    `LZ_E_INTERNAL` —— NULL 指针 / arena 满（`LZ_E_ARENA_FULL`） */
lz2_err lz2_ind_decl_begin(lz2_arena *a, lz2_term arity, lz2_term *out);
lz2_err lz2_ind_set_tables(lz2_arena *a, lz2_term ind, lz2_table params,
                           lz2_table indices, lz2_table ctors);

/* D5 : abandon a half-built `Ind` created by `lz2_ind_begin`.
 *
 * `` before this, calling `lz2_ind_begin` and then deciding NOT to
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
 *  `lz2_binding_name` 的 0 也是"没有名字"，语义上尚可容忍；
 *   但它与其它七个同形，所以一起标记。 */
lz2_lvl lz2_sort_level(const lz2_arena *a, lz2_term t);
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
 *    **诚实边界**：这两者在返回值上仍然**不可区分**。
 *     若将来需要区分（比如为了诊断信息），那要先改 K-8.1，不是在这里加码。
 *
 * ## `*out` 失败时写什么
 *
 *   写 `LZ2_TERM_NONE` / `0u` —— 让"忽略返回值"的调用者拿到**明显错的值**，
 *   而不是"看起来对"的值。 但这只是缓解；真正的保险是判据
 *   （DUP-AUDIT：旧访问器调用点 == 0）。
 *
 * ## 为什么 `t` 是 `lz2_term` 而不是 `const lz2_term`
 *
 *   与本文件其它访问器一致（它们都是值传递）。不是笔误。 */
lz2_err lz2_try_sort_level(const lz2_arena *a, lz2_term t, lz2_lvl *out);

/* Structural hash of a level, independent of node handles: two structurally
 * equal levels (even built twice) get the same hash.  Returns 1 on success and
 * writes `*out`; returns 0 when the tree exceeds the traversal budget, in
 * which case callers skip the hash bucket rather than treating it as a value. */
int lz2_level_hash(const lz2_arena *a, lz2_lvl l, uint32_t *out);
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

/*  与 `lz2_struct_eq` 同结果，**另**告诉你这一次是"比完了"还是"没比完"。
 *
 *   · 返回 1                    ⇒ 结构相等（`*decided` 保持 1）
 *   · 返回 0 且 `*decided == 1` ⇒ **确实不相等**（比出了差异：tag / 索引 / 表长 / 字段）
 *   · 返回 0 且 `*decided == 0` ⇒ **没比完**（槽栈满 / 步数预算耗尽 / 坏句柄 / 空 arena）
 *
 * 为什么需要它：判定层（`conv`）对 `Ind` 判 NO 依据的正是"结构不等"，而 `lz2_struct_eq`
 * 的 0 有两个含义。若用**节点数 ≤ 255** 这个代理量猜"这一侧能不能比完"——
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

/* OBJ-STRUCT-SIZE : a bounded, ITERATIVE node count.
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
 *  上面那句「一份实现、对象层与 `whnf` 共用」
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

/*  把两个计数器**回退到一个已记下的值**（本会话的泄露主题）。
 *
 * **只能小能不能大**：任一引参大于当前值 ⇒ **什么都不做**（回退不能“发明”已发布的节点）。
 * 调用者的义务：**只在能证明弃弃的节点没有外部引用时**才调它（例如失败的声明：
 * 那些节点从未被返回给调用者）。手动把 `a->nterms` 改小会让仍被引用的表头失效。 */
void lz2_arena_rewind(lz2_arena *a, lz2_term nterms, uint32_t ntbl);

#endif /* LZ2_TERM_H */
