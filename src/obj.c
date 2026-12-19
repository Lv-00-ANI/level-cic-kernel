/* obj.c -- the object layer: header layout, pool, names, and the declaration stream.
 *
 * WHAT THIS MODULE DOES
 *
 *   It provides the object table a CIC kernel addresses by handle: a slot array with
 *   generations, an optional-header mask with per-header value slots, an index from cid
 *   to slot, a name index used to keep names unique, the kind records, and the byte
 *   stream that carries declarations out and back in. The contract lives in obj.h; this
 *   file contains the behaviour.
 *
 * THREE DECISIONS, AND WHAT UPHOLDS EACH
 *
 * DECISION 1  A handle is a one-based slot index with generation bits, and 0 is the
 *             sentinel.
 *
 *             The encoding is the same shape as lz2_term, so a reader who has understood
 *             one handle representation has understood both. HANDLE_NONE and TERM_NONE
 *             mean the same thing by the same convention.
 *
 * DECISION 2  Slots are allocated from a free list and ARE reused. Reuse is made safe by
 *             the generation field, not by refusing to reuse.
 *
 *             A retired slot goes back on the free list; the next allocation takes it
 *             and increments its generation. A handle issued before the reuse therefore
 *             no longer matches, which is what "invalid handle" means here.
 *
 *             The alternative -- never reusing a slot -- removes the ABA question by
 *             construction, but it also changes the meaning of `cap` from "objects that
 *             fit" to "objects ever created". Under that rule a pool of capacity n
 *             supports n creations for its entire lifetime, which for a long-running
 *             editor is the wrong axis to be bounded on.
 *
 *             So the choice is deliberate: reuse with generations, at the cost of an
 *             allocator that must be correct rather than trivially correct. The cost is
 *             bounded and the bound is a constant: each slot serves
 *             LZ2_OBJ_REUSE_PER_SLOT generations before retiring permanently.
 *
 *             What upholds it: test_obj_churn_exhaustion pins that the churn ceiling is
 *             exactly capacity times the per-slot reuse count, and test_obj_gen_capacity
 *             pins that a retired slot is never handed out again.
 *
 * DECISION 3  This file includes no decision-layer header.
 *
 *             The object layer supplies constants and never observes how they are judged.
 *             That is enforced by the include graph rather than by an agreement, so the
 *             decision layer cannot reach into this file even if someone tries.
 *
 * WHAT IS GIVEN UP
 *
 *   A handle is a position, not an identity across the whole history of the pool. After
 *   LZ2_OBJ_REUSE_PER_SLOT reuses of one slot the generation space is exhausted and the
 *   slot retires for good, so a long-lived caller that keeps recreating one slot pays
 *   with capacity rather than with time. The trade is deliberate: an unbounded generation
 *   space would mean a wider handle, and the handle width is an ABI decision that this
 *   file may not make on its own.
 *
 *   The table is also arena-relative. Handles stored in entries are meaningful only
 *   against the arena that issued them at the generation recorded alongside; a table
 *   without that arena cannot be restored from the stream, because the stream carries
 *   term ids for the caller to translate.
 *
 * WHAT THIS FILE DOES NOT DO
 *
 *   It does not interpret payloads. The optional-header mask records that a header
 *   exists; the value lives in a per-header slot and means whatever the caller made it
 *   mean. Two callers can use the same header for different purposes, and this file
 *   cannot tell.
 *
 *   It does not allocate. Every buffer is supplied at pool construction, and its required
 *   length is reported by `lz2_obj_pool_bytes`.
 */

#include <stdio.h>
#include "obj.h"
#include "obj_limits.h"   /* 位宽与容量的唯一权威 */

/* ------------------------------------------------------------------ */
/* L0：对象头的位布局                                                   */
/* ------------------------------------------------------------------ */
/* 统一头 = `type_id` + `refcount` + `info_mask`。
 *
 * `refcount == 0` 就是空闲槽的标记，不另设 `used` 位。若"这个槽有没有对象"
 * 由两个量同时表达，两者就会不同步：总有某条路径只更新其中一个，于是同一槽
 * 在一个判断里是空的、在另一个判断里有对象。一个量就够，所以只留 `refcount`。 */
struct lz2_obj_ent {
    uint32_t type_id;
    uint32_t refcount;      /* 0 ⇒ 空闲槽 */
    /*  term 载荷：`env_adapter` 用它给内核提供 `Const` 的类型与体。0 = 无载荷。
     * 本模块不管理它的生命周期（arena 整体释放，池可复用）⇒ 调用者必须保证
     * 载荷指向的项仍活着；这一点本模块无法检查，只能在契约里写明。 */
    uint32_t payload;
    /* `Const` 绑定的对象编号（0 = 不是常量绑定）。见 `lz2_obj_bind_const`。 */
    uint32_t cid;
    uint8_t  info_mask;
    uint8_t  flags;         /* LZ2_OBJ_FLAG_* */
    uint16_t handle_count;   /*  未结束的 open 数；0xFFFF = 计数已满 */
    uint32_t name_hash;      /* 已存名字的哈希（0 = 无名字或不可哈希） */
    /*  名字下标里的链下一节点（槽下标，0 = 链尾）。
     *
     * 同一哈希的多个条目若各自线性探测下一个空键槽，簇内第 k 次插入就要走 k 步：
     * 8000 个同名对象的 `set_info_term` 实测 75 µs/次，即簇内 Θ(n²)。
     * 因此一个哈希只占一个键槽（键槽存链头），重复者挂在这条链上 ⇒ 插入 O(1)。
     * 代价是每条目多 4 B（实测每对象 138.33 → 约 142.3 B）。 */
    uint32_t name_next;
    /*  内核级声明：`lz2_env` 四个回调所需的数据。
     * 存在池里 ⇒ 适配器只读不猜 ⇒ 对象系统在内核内自足。 */
    uint32_t ty;            /* 声明的类型项（0 = 未声明） */
    uint32_t height;        /* 声明的高度（良基序） */
    uint32_t level_arity;   /* P4: universe parameter count (0 default) */
    /*  可选头的值：`info_scalar` 存标量类头（CREATOR/HANDLE/QUOTA/PROCESS/AUDIT/
     * PADDING），`info_termv` 存项类头（NAME/EXTENDED）。头是否存在仍只看
     * `info_mask` —— 一个量只表达一件事。 */
    /*  每个头一个槽。
     *
     * 若多个头共用一个槽，那么
     *
     *     set NAME = nm1 ; set EXTENDED = nm3   ⇒ nm1 被覆盖
     *
     * 是一个常见形态，不是罕见形态。八个头互不覆盖才是契约，因此一个槽只存一个头。
     * 索引用位的位置（0..7）而不是位掩码本身 ⇒ 直接下标，无需查找。 */
    uint32_t info_scalar[6];   /* 标量类头：CREATOR/HANDLE/QUOTA/PROCESS/AUDIT/PADDING */
    uint32_t info_termv[2];    /* 项类头：NAME/EXTENDED */
    /*  实例指向它的类型对象的句柄（0 = 不是实例）。
     * 类型与实例的二分由 `type_id` 决定；本字段只回答"属于哪个类型"。 */
    uint32_t meta;
    /*  写名字、类型等项时所在 arena 的世代号。不符 ⇒ 存着的项不能再用。 */
    uint32_t epoch;          /* = arena->gen at declare time */
    uintptr_t arena_id;      /* = the arena pointer at declare time */
    /*  有多少个活声明指名本 kind。
     * 若用普通引用计数表示"声明持有"，它与调用者的引用不可区分 ⇒ 两次 `unref`
     * 就能杀死一个仍被活声明指名的 kind（实测 invariant 返 255）。 */
    uint16_t kind_pin;
    /* 世代语义是 `LZ2_OBJ_GEN_BITS`(=8) 位 ⇒ 字段就用 `uint8_t`。
     * 若字段是 `uint16_t` 而只兑现低 8 位，读代码的人会以为它能到 65535：
     * 字段宽于语义是最容易出错的一种不一致。现在字段宽度、语义宽度、句柄里的位宽
     * 三处一致，且由 `obj_limits.h` 一处定义。 */
    uint8_t  gen;
    uint8_t  _gen_pad;       /* 显式补齐，避免依赖编译器的结构体对齐规则 */
    uint32_t next_free;      /*  free-list next slot (idx+1; 0 = end) */
};

/* 两张下标表：供 `invariant` 遍历"密集槽 ↔ 位"。 */
static const uint8_t g_scalar_bits[6] = {
    (uint8_t)LZ2_OBJ_INFO_CREATOR, (uint8_t)LZ2_OBJ_INFO_HANDLE,
    (uint8_t)LZ2_OBJ_INFO_QUOTA,   (uint8_t)LZ2_OBJ_INFO_PROCESS,
    (uint8_t)LZ2_OBJ_INFO_AUDIT,   (uint8_t)LZ2_OBJ_INFO_PADDING
};
static const uint8_t g_term_bits[2] = {
    (uint8_t)LZ2_OBJ_INFO_NAME, (uint8_t)LZ2_OBJ_INFO_EXTENDED
};


/*  可选头掩码的封闭性由类型保证，而不是由运行时检查保证（见 `create`）。
 *
 * `info_mask` 是 1 字节，而 `LZ2_OBJ_INFO_ALL == 0xFF` ⇒ 没有越界输入。
 * 若把字段加宽（比如为了第 9 个可选头），这个断言会红 ⇒ 那时必须补回显式
 * 越界检查；断言存在的意义就是让那次加宽停下来。 */
_Static_assert(sizeof(((struct lz2_obj_ent *)0)->info_mask) == 1,
               "info_mask 必须恰好 1 字节：K-7.2 的封闭性由类型保证。"
               "加宽它 = 需要显式越界检查 = 需要改 K-7.2");

/* 控制块的魔法值：让 `lz2_obj_invariant` 能区分
 * "一个初始化过的池" 与 "一块刚被踩坏的内存"。
 *
 * 它不保护 `cap` 本身：把 `cap` 改大之后，任何以 `cap` 为界的遍历都会越界读，
 * 而自检函数也以 `cap` 为界工作，无法把自己脚下的地基也验一遍（契约见
 * `obj.h` 中 `lz2_obj_invariant` 的注释）。 */
#define LZ2_OBJ_POOL_MAGIC 0x4C5A4F42u   /* "LZOB" */

/*  常量查找索引。`find_cid_c` 若不查索引就是线性扫描，而 `env_adapter` 在每一步
 * `Const` whnf 都要问 `decl_type`/`decl_body`：2000 个声明之下同一个常量查 20 万次
 * 实测 170 ms（约 850 ns/次）；而"每个常量各查一次"在同样规模下仍是 O(N)。
 *
 * 索引按 cap 定大小、而不是按固定槽数，两条路径才都是 O(1)。索引占用槽区之前的
 * 空间（控制块不能撑大：`pool_init` 用 `sizeof(struct lz2_obj_pool)` 判控制块是否
 * 与槽区重叠），其长度已由 `lz2_obj_pool_bytes(cap)` 计入 ⇒ 调用者必须按该函数
 * 给出的长度分配。
 *
 * 命中必须校验（`refcount != 0` 且 `cid` 匹配）⇒ 陈旧条目不会返回错对象 ⇒
 * 摘除记账只需打墓碑，不必回收。条目数组始终权威：索引未命中且负载 ≤ 0.5 时，
 * "探测断开"才可以当作不存在；否则回退线性扫描并回填。 */
/*  索引必须是开放寻址、且槽数 ≥ 2*cap（负载因子 ≤ 0.5）。
 *
 * 固定槽数的缓存（例如 16 槽直接映射）只能解同一个常量的热路径（170 ms → 1 ms），
 * 而"2000 个不同常量各查一次"仍是 O(N)：缓存大小与对象数无关时，命中率也无关于
 * 对象数。按 cap 配置后，两条路径都是 O(1)。 */
#define LZ2_OBJ_IDX_MIN     8u
/*  索引表槽数的上限。它必须高到使 `obj_idx_cap(cap) >= 2*cap` 对每个允许的 cap
 * 都成立：否则负载因子超过 0.5，就有 cid 装不进索引，未命中便不能被当成
 * "不存在"，写路径只能退回 O(N) 扫描（`declare` 整批随之成为 O(N²)）。 */
/*  本宏量的是索引表的槽数（随 cap 变），`LZ2_OBJ_IDX_MAX` 量的是句柄里 idx 字段
 * 的最大值（随位宽定）。两者是两件事，不能共用名字：同名时要么在同时可见处报
 * `redefined`，要么在值恰好相等时被当成同一个量而静默取错。 */
#define LZ2_OBJ_IDXTBL_MAX  (1u << 21)

/*  空槽写作 0，摘除写作墓碑，探测必须跨过墓碑。
 *  若把摘除直接写成 0，线性探测的冲突链就在此处断开：链上进过墓碑之后的条目
 *  从此找不到，而"没找到"会被当成"不存在"（见 `find_cid`）。 */
#define LZ2_IDX_TOMB        0xFFFFFFFFu

/* 条目下标 + 1；0 表示地址未被占用。靶位 0 表示空（cid 本身永不为 0）。 */
static uint32_t obj_idx_cap(uint32_t cap)
{
    uint32_t n = LZ2_OBJ_IDX_MIN;

    while (n < cap * 2u && n < LZ2_OBJ_IDXTBL_MAX) n <<= 1;
    return n;
}

static size_t obj_idx_bytes(uint32_t cap)
{
    return (size_t)obj_idx_cap(cap) * 8u;
}

#define LZ2_OBJ_LEVEL_NAMES_CAP 32u
struct lz2_obj_level_name {
    uint32_t cid;
    uint32_t names;
};

struct lz2_obj_pool {
    uint32_t magic;
    struct lz2_obj_ent *ents;
    uint32_t cap;
    uint32_t used;          /* 已分配过的槽数（只增；诊断用） */
    uint32_t live;          /* 活动对象数 */
    uint32_t free_head;     /*  free-list head (idx+1; 0 = empty) */
    uint32_t free_count;    /*  slots on the free list */
    /*  已退役的 kind 编号位图。一个 kind 记录被释放后，
     * 它的编号**不再被分配** —— 否则同一个号可以换一套字段重新注册，读回来的记录
     * 与先前那个**同号不同义**。cid 一侧采用同一纪律（墓碑，`LZ2_IDX_TOMB`）。 */
    uint32_t retired_mask;
    /* P4 optional parameter-name table for declarations.  Kept in the control
     * block (not in every entry) so the per-entry byte budget is unchanged;
     * names are front-end metadata and never read by the decision layer. */
    struct lz2_obj_level_name level_names[LZ2_OBJ_LEVEL_NAMES_CAP];
};

static lz2_err level_names_set(struct lz2_obj_pool *p, uint32_t cid,
                               uint32_t names);

/*  cid 的 home 桶由**一个函数**给出，不在每个使用点各写一次表达式。
 *
 * 表达式分散时，改一处而漏一处会让同一个 cid 有两条不同的探测起点，而那表现为
 * "有时找不到"，不是编译错误。此外掩码是 2 的幂减一，`cid & mask` 在低位上是
 * 双射：同余的 cid（如 `1 + j*ic`）全落同一个 home 桶，线性探测退化成链——
 * cap=20000 时 `find` 最坏 20000 步（16 µs，是 250 ns 的 64 倍），整批 `declare`
 * 成为 O(m²)（466 ms）。对正常输入这是零成本，对构造出来的输入则是拒绝服务的入口。
 *
 * → 取 splitmix64 的终混：低位不再与 cid 同余。 */
static uint32_t cid_home(uint32_t cid, uint32_t mask) {
    uint64_t z = (uint64_t)cid + 0x9E3779B97F4A7C15ull;

    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    z = z ^ (z >> 31);
    return (uint32_t)z & mask;
}

/* 布局：`[ key[ic] | slot[ic] | entries ]`，ic = obj_idx_cap(cap)。 */
static void idx_remove_cid(const struct lz2_obj_pool *p, uint32_t cid, uint32_t slot1);
static uint32_t *obj_name_key(const struct lz2_obj_pool *p);
static uint32_t *obj_name_slot(const struct lz2_obj_pool *p);

static uint32_t *obj_idx_key(const struct lz2_obj_pool *p)
{
    return (uint32_t *)(void *)((char *)(void *)p->ents - obj_idx_bytes(p->cap));
}

static uint32_t *obj_idx_slot(const struct lz2_obj_pool *p)
{
    return (uint32_t *)(void *)((char *)(void *)p->ents - (obj_idx_bytes(p->cap) / 2u));
}


/* ------------------------------------------------------------------ */
/* 池                                                                  */
/*  位宽派生自 `obj_limits.h`，不在此处硬编码。
 * 若掩码、位移与世代宽度各自是一处魔数，那么必须一致的那几个常量之间没有任何
 * 东西检查它们：改了其中一处，其余几处仍然自洽，只是彼此不再吻合。
 * 现在只有一个来源：`obj_limits.h`；改那个文件就改了全部。 */
#define LZ2_H_IDX_BITS  (LZ2_OBJ_IDX_BITS)
/*  位移取**下标**位宽，不是世代位宽。
 * 句柄的布局是 `(gen << 位移) | (idx+1)`，位移若取成世代位宽，编码与解码就用了
 * 不同的分界：解出的世代是垃圾值，于是每个槽复用一两次就被判为退役——判据
 * `test_obj_churn_exhaustion` 会立刻失败（cap=1 时只成功 2 次而不是 256 次）。
 * "派生"不等于"可以换个名字"：派生出来的量必须仍然是同一个量。 */
#define LZ2_H_GEN_SHIFT (LZ2_OBJ_IDX_BITS)
#define LZ2_H_IDX_MASK  ((uint32_t)LZ2_OBJ_IDX_MAX)
#define LZ2_H_GEN_MAX   ((uint32_t)LZ2_OBJ_GEN_MAX)

static uint32_t h_idx(lz2_handle h) { return (uint32_t)h & LZ2_H_IDX_MASK; }
static uint32_t h_gen(lz2_handle h) { return (uint32_t)h >> LZ2_H_GEN_SHIFT; }
static lz2_handle h_make(uint32_t gen, uint32_t idx_plus1)
{
    return (lz2_handle)(((gen & LZ2_H_GEN_MAX) << LZ2_H_GEN_SHIFT) | (idx_plus1 & LZ2_H_IDX_MASK));
}

/* ------------------------------------------------------------------ */

size_t lz2_obj_pool_bytes(uint32_t cap)
{
    /*  缓冲区里放 `cap` 个槽、索引区（按 `obj_idx_bytes(cap)` 的三倍预留）以及
     * 64 字节对齐余量；控制块不在这里，它走 `lz2_obj_pool_sizeof()`。
     *
     * 32 位 `size_t` 下 `cap * sizeof(ent) + 64` 会回绕：cap = 0x15555556 时真实
     * 需要 4,294,967,304 字节，而 `bytes()` 会返回 72 ⇒ 调用者按契约分配 72 字节
     * ⇒ `init` 的 `len < bytes(cap)` 通过 ⇒ 随后按 `cap` 写满 4 GB，即越界写。
     *
     * ⇒ 回绕时饱和到 `SIZE_MAX`：`init` 的 `len < bytes(cap)` 必然成立 ⇒ 报
     * `ARENA_FULL`，不可能放行一个会越界的调用。
     * （64 位下这个分支不可达：`bytes(UINT32_MAX) ≈ 5.15e10 < SIZE_MAX`，因此用
     *  `#if` 限定在 32 位；否则 `-Wtype-limits` 会正确指出比较恒假，而把那条诊断
     *  `(void)` 掉才是说谎。） */
#if SIZE_MAX < UINT64_MAX
    if ((size_t)cap > (SIZE_MAX - 64u) / sizeof(struct lz2_obj_ent)) {
        return SIZE_MAX;
    }
#endif
    return 3u * obj_idx_bytes(cap) + (size_t)cap * sizeof(struct lz2_obj_ent) + 64u;
}

size_t lz2_obj_pool_sizeof(void)
{
    return sizeof(struct lz2_obj_pool);
}

lz2_obj_pool *lz2_obj_pool_placement_new(void *buf)
{
    uintptr_t addr;
    struct lz2_obj_pool *p;

    if (buf == NULL) return NULL;
    addr = (uintptr_t)buf;
    if ((addr & 7u) != 0u) return NULL;      /* 未对齐 ⇒ 拒绝，不写越界 */

    /*  the caller's buffer may be DIRTY --
     * e.g. stack memory that happens to hold our magic -- and `pool_init` would
     * then read `p->used` from garbage and treat the pool as a REUSED one.
     * Zeroing the header here makes "placement new" mean what it says. */
    p = (struct lz2_obj_pool *)buf;
    p->magic = 0u;
    p->ents = NULL;
    p->cap = 0u;
    p->used = 0u;
    p->live = 0u;
    p->free_head = 0u;
    p->free_count = 0u;
    {
        uint32_t i;
        for (i = 0u; i < (uint32_t)LZ2_OBJ_LEVEL_NAMES_CAP; i += 1u) {
            p->level_names[i].cid = 0u;
            p->level_names[i].names = 0u;
        }
    }
    /*  `retired_mask` 也必须在这里清零：脏控制块（比如恰好含本池魔数的栈内存）
     * 会让新池一开局就认为某些 kind 已退役——`memset(0xFF)` 之后
     * `register(THEOREM)` 返 75，而那个池并没有任何退役历史。 */
    p->retired_mask = 0u;
    return (lz2_obj_pool *)p;
}

lz2_err lz2_obj_pool_init(lz2_obj_pool *p, void *buf, size_t len, uint32_t cap)
{
#ifdef LZ2_DBG_NAME
    printf("[dbg init] cap=%u\n", (unsigned)cap);
#endif

    uint32_t i;
    uintptr_t addr;
    int reuse;

    if (p == NULL || buf == NULL) return LZ_E_INTERNAL;
    if (cap == 0u) return LZ_E_INTERNAL;
    /*  句柄里 idx 字段只有 `LZ2_OBJ_IDX_BITS`(=24) 位。
     *
     * 没有这个上界时，cap 超过 `LZ2_OBJ_MAX_CAP` 会让 `(idx+1) & LZ2_H_IDX_MASK`
     * 静默截断，于是：
     *   · 两个不同的活对象拿到同一句柄（`unref` 一个会杀错）；
     *   · 截断成 0 的句柄等于 `LZ2_HANDLE_NONE`（create 返 OK 而句柄不存在）；
     *   · 此后 `declare` 在那个槽上算 `h_idx(h)-1u` 得 0xFFFFFFFF ⇒ 访问违例。
     * `invariant` 对这类池仍返 OK，因为它不检查句柄唯一性。
     * ⇒ 在入口拒绝，而不是让截断发生。 */
    if (cap > LZ2_OBJ_MAX_CAP) return LZ_E_BAD_REF;
    if (len < lz2_obj_pool_bytes(cap)) return LZ_E_ARENA_FULL;

    /*  `p` 与 `buf` 不得重叠：控制块会先被写，随后槽区按 `buf` 铺开，两者叠在一起
     *  就会互相覆盖到对方的字段上。 */
    {
        const char *pb = (const char *)p;
        const char *pe = pb + sizeof(struct lz2_obj_pool);
        const char *bb = (const char *)buf;
        const char *be = bb + len;

        if (bb < pe && pb < be) return LZ_E_INTERNAL;
    }
    if (((uintptr_t)p & 7u) != 0u) return LZ_E_ARENA_ALIGN;
    addr = (uintptr_t)buf;
    if ((addr & 7u) != 0u) return LZ_E_ARENA_ALIGN;

    reuse = (p->magic == LZ2_OBJ_POOL_MAGIC) ? 1 : 0;
    if (reuse != 0 && p->used > cap) return LZ_E_BAD_REF;
    if (reuse != 0 && p->live != 0u) return LZ_E_BAD_REF;
    /*  "耗尽"的正确形式是 **room == 0**（有回收后 `used == cap` 不再等于满）。
     * 在**清空之前**判定，否则清完就没信号了。 */
    if (reuse != 0) {
        uint32_t spare = (cap > p->used) ? (cap - p->used) : 0u;

        if (spare + p->free_count == 0u) return LZ_E_ARENA_FULL;
    }

    /*  `p->cap` 必须在算表地址之前写入。
     * `obj_idx_key(p)` / `obj_name_key(p)` 都用 `p->cap` 推地址；若先零索引表、
     * 后写 cap，则复用降容（例如 32→8）时会拿新的 `ents` 当基址、用旧的 cap 算
     * 偏移 ⇒ 向调用者缓冲区之前写（canary 实测 128 字节）。 */
    /*  几何检查必须在提交之前。被拒的池若已经写下 magic，就仍自称已初始化，
     * 而 `ents` 是 NULL ⇒ 此后任何按 cid 的读都会崩，且错误出现在远离此处的位置。 */
    /*  几何闸：索引槽数不足 `2*cap` 时拒绝。
     *
     *  **错误码是 `ARENA_FULL`，不是 `INTERNAL`。**
     *
     *  这条检查的失败原因是"这个容量配不出足够的索引槽"，那是**容量上限**，
     *  不是内核缺陷。曾报 `INTERNAL`，于是 `cap` 落在 (1M, 16M] 的调用者会看到
     *  "内部错误" —— 一个让人去读内核源码、而实际上只需降低容量就能解决的码。
     *
     *  这个区间的存在是因为 `LZ2_OBJ_MAX_CAP`(2^24) 与 `LZ2_OBJ_IDXTBL_MAX`(2^21)
     *  不同步：句柄位宽允许 16M 槽，而索引几何只支持 1M。两者的取舍未定，
     *  详见 `docs/04-criteria.md` §8。这里只保证"失败时说的是实话"。 */
    if (obj_idx_cap(cap) < 2u * cap) return LZ_E_ARENA_FULL;
    p->cap = cap;
    p->magic = LZ2_OBJ_POOL_MAGIC;
    /*  同一条件的第二道检查。第一道已经返回，因此这里只在钳位（`LZ2_OBJ_IDXTBL_MAX`）
     * 被调低、两处判断不再同步时才可达；写成显式检查是为了让那种改动以错误码
     * 响亮地失败，而不是让索引静默装不下 `2*cap`。 */
    if (obj_idx_cap(cap) < 2u * cap) {
        p->magic = 0u;
        p->cap = 0u;
        p->ents = NULL;
        return LZ_E_ARENA_FULL;   /* 同上：容量问题，不是内核缺陷 */
    }
    p->ents = (struct lz2_obj_ent *)(void *)((char *)buf + 3u * obj_idx_bytes(cap));
    {
        uint32_t ic = obj_idx_cap(cap);
        uint32_t *k = obj_idx_key(p);
        uint32_t *s2 = obj_idx_slot(p);

        for (i = 0u; i < ic; i += 1u) {
            k[i] = 0u;
            s2[i] = 0u;
            obj_name_key(p)[i] = 0u;
            obj_name_slot(p)[i] = 0u;
        }
    }

    if (reuse == 0) {
        p->used = 0u;
        /*  **非复用**的池没有退役历史 ⇒ 必须清零。复用的池**保留**它
         * （退役是表状态，与 `used` 同一纪律）。 */
        p->retired_mask = 0u;
    }
    p->live = 0u;
    {
        uint32_t li;
        for (li = 0u; li < (uint32_t)LZ2_OBJ_LEVEL_NAMES_CAP; li += 1u) {
            p->level_names[li].cid = 0u;
            p->level_names[li].names = 0u;
        }
    }

    /*  清槽之后必须重建 free-list。
     * 若只把 `free_head`/`free_count` 置 0，复用后 `room = (cap - used) + free_count`
     * 就永久丢掉那些空闲槽：cap=8、used=3 的池只能再建 5 个。 */
    for (i = 0u; i < cap; i += 1u) {
        p->ents[i].type_id = 0u;
        p->ents[i].payload = 0u;
        p->ents[i].cid = 0u;
        p->ents[i].refcount = 0u;
        p->ents[i].info_mask = 0u;
        p->ents[i].flags = 0u;
        p->ents[i].handle_count = 0u;
        p->ents[i].ty = 0u;
        p->ents[i].height = 0u;
        p->ents[i].level_arity = 0u;
        p->ents[i].meta = 0u;
        p->ents[i].epoch = 0u;
        p->ents[i].arena_id = 0u;   /*  回收槽不得把上一任的 arena 带给新对象 */
        p->ents[i].kind_pin = 0u;   /*  同一条纪律：不得继承上一任的 kind pin */
        /*  `kind_pin` 这一项曾经漏在上面那张清单里（另外 12 个字段都在）。
         *
         *  一块**脏缓冲**（未清零即 `init`）上的槽可能带着 `kind_pin = 0xFFFF`
         *  而其余字段全 0。若不清：`slot_is_free` 判它空闲 ⇒ 分给新对象 ⇒
         *  该对象的 `unref` 撞上 `refcount == 1 && kind_pin > 0`，返回一个**假的**
         *  `LZ_E_OM_KIND_CONSTRAINT` ⇒ 对象永远不被释放，池因此再也无法 `init` 复用。
         *
         *  这是"清理清单漏一个字段"的形态：清单里另外 12 个字段都在，唯独它不在。 */
        /*  复用时不加世代。
         *
         * 复用的前提是 `live == 0`，而每个 `refcount == 0` 的槽在释放时已经
         * `gen+1`（主槽与类型分支都是）；退役槽（`gen >= LZ2_H_GEN_MAX`）本来就不
         * 进链。所以这里再 `+1` 对句柄安全毫无贡献，只会把每槽仅有的
         * `LZ2_OBJ_REUSE_PER_SLOT`(=256) 代预算按"每次 init 一代"烧掉：一个单对象
         * 的池在约 256 次 init 之后就 `room == 0`，create/delete/init 交替只需一半。 */
        /*  清槽必须连 `name_hash` 一起清 ⇒ 否则重新 init 之后留下"幽灵活槽"：
         * `survey` 把它计入 live，而活记录带着陈旧哈希时 `invariant` 也看不到。 */
        p->ents[i].name_hash = 0u;
        p->ents[i].next_free = 0u;
        {
            uint32_t bi;
            for (bi = 0u; bi < 6u; bi += 1u) p->ents[i].info_scalar[bi] = 0u;
            for (bi = 0u; bi < 2u; bi += 1u) p->ents[i].info_termv[bi] = 0u;
        }
    }

    p->free_head = 0u;
    p->free_count = 0u;
    for (i = p->used; i > 0u; i -= 1u) {
        if ((uint32_t)p->ents[i - 1u].gen >= LZ2_H_GEN_MAX) continue;   /* 退役槽不入链 */
        p->ents[i - 1u].next_free = p->free_head;
        p->free_head = i;
        p->free_count += 1u;
    }
    return LZ_OK;
}

uint32_t lz2_obj_count(const lz2_obj_pool *p)
{
    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return 0u;   /*  作废的池不报陈旧计数 */
    return (p == NULL) ? 0u : p->live;
}

/*  克隆一个池：把 `src` 的槽区、索引区与全部条目复制到 `dst`，并把条目记录的
 *  归属重绑到 `dst_arena`。
 *
 *  ## 为什么需要它
 *
 *  并行检查的形态是"单线程装好一份环境，再分发给多个 worker"。项区可以逐字节复制
 *  （句柄是索引不是指针），但池不行：条目的 `arena_id` 存的是**签发它的 arena 指针**，
 *  `epoch` 存的是那个 arena 的世代，二者在每次写载荷时交叉校验（`arena_id` 不匹配
 *  或 `epoch` 不符即拒绝）。所以逐字节复制出来的副本一操作就被拒。
 *
 *  这不是"校验太严"，是池必须知道自己属于哪个 arena。因此克隆的语义是**重绑归属**：
 *  副本属于新 arena，条目指向的项因此必须存在于与 `dst_arena` 结构相同的 arena 里
 *  （即调用者同时克隆了 arena，或重放了同样的项）。这条前提本函数无法检查，写在契约里。
 *
 *  ## 清空顺序
 *
 *  `magic` 最后写。中途失败时 `dst` 保持"未初始化"，不会自称可用 —— 与 `init` 同一纪律。
 */
lz2_err lz2_obj_pool_clone(lz2_obj_pool *dst, void *buf, size_t len,
                           const lz2_obj_pool *src, const lz2_arena *dst_arena)
{
    uint32_t ic, idx_bytes, i;
    size_t need;
    const char *src_buf;

    if (dst == NULL || buf == NULL || src == NULL) return LZ_E_INTERNAL;
    if (dst_arena == NULL) return LZ_E_INTERNAL;
    if (src->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_BAD_REF;
    if (src->cap == 0u || src->ents == NULL) return LZ_E_BAD_REF;
    if (lz2_arena_alive(dst_arena) == 0) return LZ_E_BAD_REF;

    ic = obj_idx_cap(src->cap);
    idx_bytes = (uint32_t)obj_idx_bytes(src->cap);
    need = (size_t)3u * (size_t)idx_bytes +
           (size_t)src->cap * sizeof(struct lz2_obj_ent);
    if (len < need) return LZ_E_ARENA_FULL;
    if (((uintptr_t)buf & 7u) != 0u) return LZ_E_ARENA_ALIGN;
    if (((uintptr_t)dst & 7u) != 0u) return LZ_E_ARENA_ALIGN;

    /*  `dst` 与 `buf` 不得重叠，理由同 `init`：控制块会被写，槽区随后铺开。 */
    {
        const char *pb = (const char *)dst;
        const char *pe = pb + sizeof(struct lz2_obj_pool);
        const char *bb = (const char *)buf;
        const char *be = bb + len;

        if (bb < pe && pb < be) return LZ_E_INTERNAL;
    }

    /*  `src` 的缓冲区基址由 `ents` 反推：布局是 [key|slot|entries]。
     *
     *  只校验可验证的性质（对齐与容量），**不比较两个无关对象的地址大小** ——
     *  `src` 与它的缓冲区通常是两块独立的调用者内存，它们的相对地址顺序是未定义的。 */
    src_buf = (const char *)src->ents - (size_t)3u * (size_t)idx_bytes;
    if (((uintptr_t)src_buf & 7u) != 0u) return LZ_E_ARENA_ALIGN;
    (void)ic;

    /*  逐字节复制，不用 `memcpy`：本模块的依赖面只有 stdio，引入 string.h 只为一次
     *  复制不划算，而这个循环在编译后与 `memcpy` 同形。 */
    {
        char *d = (char *)buf;
        const char *s = src_buf;
        size_t k;

        for (k = 0u; k < need; k += 1u) d[k] = s[k];
    }

    dst->cap = src->cap;
    dst->used = src->used;
    dst->live = src->live;
    dst->free_head = src->free_head;
    dst->free_count = src->free_count;
    dst->retired_mask = src->retired_mask;
    for (i = 0u; i < (uint32_t)LZ2_OBJ_LEVEL_NAMES_CAP; i += 1u) {
        dst->level_names[i] = src->level_names[i];
    }
    dst->ents = (struct lz2_obj_ent *)(void *)(
        (char *)buf + (size_t)3u * (size_t)idx_bytes);

    /*  重绑归属。只改记录了归属的条目：`arena_id == 0` 是空闲槽，保持为 0。 */
    for (i = 0u; i < dst->cap; i += 1u) {
        struct lz2_obj_ent *e = &dst->ents[i];

        if (e->arena_id != 0u) {
            e->arena_id = (uintptr_t)dst_arena;
            e->epoch = lz2_arena_gen(dst_arena);
        }
    }

    dst->magic = LZ2_OBJ_POOL_MAGIC;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* L2：操作                                                            */
/*  取槽只有一处实现。
 * 若 `create_impl` 与 `bind_const` 各自手写分配逻辑，其中一份会不走 free-list、
 * 也不初始化 `gen` ⇒ 那条路径的对象永不回收，且从脏缓冲上取到的句柄一出门就是死的。
 * "同一语义两处实现"的代价不在第一次复制，而在两份此后各自演化。 */
/*  KIND 记录的形状由 `invariant` 校验；那是本文件唯一声明"什么形状合法"的地方。 */
#define LZ2_KT_RESERVED  0xFFFFF000u
static void kind_unpack(uint32_t v, lz2_kind k, lz2_kind_type *kt);
static lz2_err kind_validate(const lz2_kind_type *kt);



/*  释放时必须摘掉 cid 的键。
 * 若只清条目而留键，重新声明同一个 cid 时 `find_cid` 会命中一个已死条目，
 * 于是它不能信任"不存在"，只能退回全扫 ⇒ 重声明 N 个对象是 Θ(N²)
 * （200k 次重声明 50 s 未跑完）。
 *
 * 仅把键写成 0 也不够：线性探测下清空一个槽会截断冲突链，链上更远的条目从此
 * 找不到。因此摘除写作墓碑，探测跨过墓碑继续（`find_cid` 与 `idx_insert_cid` 同此）。 */
static void idx_remove_cid(const struct lz2_obj_pool *p, uint32_t cid, uint32_t slot1)
{
    uint32_t ic = obj_idx_cap(p->cap);
    uint32_t mask = ic - 1u;
    uint32_t *keys = obj_idx_key(p);
    uint32_t *slots = obj_idx_slot(p);
    uint32_t at = cid_home(cid, mask);
    uint32_t step;

    for (step = 0u; step < ic; step += 1u) {
        if (keys[at] == 0u) return;
        if (keys[at] == cid && slots[at] == slot1) {
            keys[at] = LZ2_IDX_TOMB;
            slots[at] = 0u;
            return;
        }
        at = (at + 1u) & mask;
    }
}

/* ==================================================================== */
/* The name bucket table */
/* ==================================================================== */
#define LZ2_OBJ_NAME_HASH_NODES 512u

static int obj_name_hash(const lz2_arena *a, lz2_term root, uint32_t *out)
{
    lz2_term stack[LZ2_OBJ_NAME_HASH_NODES];
    uint32_t sp = 0u;
    uint32_t h = 0x811C9DC5u;
    uint32_t seen = 0u;

    if (a == NULL || root == LZ2_TERM_NONE || out == NULL) return 0;
    stack[sp] = root;
    sp += 1u;
    while (sp > 0u) {
        const struct lz2_tnode *n;
        lz2_term t;

        sp -= 1u;
        t = stack[sp];
        seen += 1u;
        if (seen > LZ2_OBJ_NAME_HASH_NODES) return 0;
        n = lz2_get(a, t);
        if (n == NULL) return 0;
        h ^= (uint32_t)n->tag * 0x9E3779B1u;
        h = (h << 7) | (h >> 25);
        switch ((lz2_tag)n->tag) {
        case LZ2_T_SORT: {                      /* a = concrete or level handle */
            uint32_t lh = 0u;
            lz2_lvl lv;
            if ((n->flags & (uint8_t)LZ2_F_SORT_LVL) != 0u) {
                lv = LZ2_LVL_MAKE_HANDLE(n->a);
                h ^= (uint32_t)n->flags * 0x9E3779B1u;
                h *= 0x01000193u;
            } else {
                lv = (lz2_lvl)n->a;
                if (n->flags != 0u) {
                    h ^= (uint32_t)n->flags * 0x9E3779B1u;
                    h *= 0x01000193u;
                }
            }
            if (!lz2_level_hash(a, lv, &lh)) return 0;
            h ^= lh;
            h *= 0x01000193u;
            break;
        }
        case LZ2_T_VAR:                         /* a = de Bruijn index */
            h += (uint32_t)n->a * 0x85EBCA77u;
            break;
        case LZ2_T_CONST: {                     /* a = const id; b = level args */
            h += (uint32_t)n->a * 0x85EBCA77u;
            if ((n->flags & (uint8_t)LZ2_F_CONST_LVLS) != 0u) {
                uint32_t cur = n->b;
                uint32_t count = 0u;
                h ^= (uint32_t)n->flags * 0x9E3779B1u;
                h = (h << 7) | (h >> 25);
                while (cur != 0u) {
                    lz2_lvl lv = 0u;
                    uint32_t nx = 0u;
                    const struct lz2_lvlist *le;
                    uint32_t lh = 0u;
                    if (cur > a->nlvls || a->lvls == NULL) return 0;
                    le = &a->lvls[cur - 1u];
                    lv = le->level;
                    nx = le->next;
                    if (!lz2_level_hash(a, lv, &lh)) return 0;
                    h ^= lh;
                    h = (h << 7) | (h >> 25);
                    cur = nx;
                    count += 1u;
                    if (count > a->nlvls) return 0;
                }
                h ^= count * 0x9E3779B1u;
            } else if (n->flags != 0u) {
                h ^= (uint32_t)n->flags * 0x9E3779B1u;
                h = (h << 7) | (h >> 25);
            }
            break;
        }
        case LZ2_T_PI:
        case LZ2_T_LAM:
        case LZ2_T_APP:
            /*  不能把 `c` 算进去。
             *
             * `Pi`/`Lam` 的 `c` 是 binder 名（一个句柄），`App` 的 `c` 不参与结构，
             * 而 `struct_eq` 对三者都只比较 `a` 与 `b`。把它哈希进去 ⇒ 两个结构相等的
             * 名字得到不同的键 ⇒ "键不存在 ⇒ 结构不存在"这条短路失效 ⇒ `locate`
             * 报无冲突 ⇒ 重名被静默接受（实测：同样重名的 `Sort` 被拒，而经
             * `set_name` 写入的 `Pi`/`Lam` 返回 OK）。 */
            goto two_children;
        case LZ2_T_CASE:                       /* c = result table */
            if (n->c != 0u) {
                /* 表的**内容**入栈哈希，长度也入哈希 —— 与 struct_eq 的递归一致 */
                lz2_table tb;
                uint32_t tl = 0u, ti;

                tb.mark = (size_t)n->b;
                tb.head = (uint32_t)n->c;
                tb.owner = a;
                if (lz2_table_len_ex(a, tb, &tl) != LZ_OK) return 0;
                h ^= tl * 0x9E3779B1u;
                if (sp + tl > LZ2_OBJ_NAME_HASH_NODES) return 0;
                for (ti = 0u; ti < tl; ti += 1u) {
                    uint32_t v = 0u;
                    if (lz2_table_get(a, tb, ti, &v) != LZ_OK) return 0;
                    stack[sp] = (lz2_term)v;
                    sp += 1u;
                }
            }
            goto two_children;
        case LZ2_T_LETIN:
            if (sp + 3u > LZ2_OBJ_NAME_HASH_NODES) return 0;
            if (n->c != LZ2_TERM_NONE) { stack[sp] = (lz2_term)n->c; sp += 1u; }
            if (n->b != LZ2_TERM_NONE) { stack[sp] = (lz2_term)n->b; sp += 1u; }
            if (n->a != LZ2_TERM_NONE) { stack[sp] = (lz2_term)n->a; sp += 1u; }
            break;
        case LZ2_T_IND: {
            /* a = param table, b = index table, c = ctor table,
             * d = arity（本归纳自己的类型；0 = 未声明） */
            lz2_table tabs[3];
            uint32_t ti;

            /*  **`d` 必须进哈希**，理由与三张表相同：名字索引的键是
             *  "结构 ⇒ 桶"，而 `struct_eq` 现在把 `d` 算进结构
             *  （`Ind(Sort 1)` 与 `Ind(Sort 2)` 不是同一个类型）。
             *  漏掉它，两个 arity 不同的同名声明会落进同一个桶，`locate`
             *  把它们当成"同一个结构" ⇒ 重名冲突被静默接受。
             *
             *  arity 是**一个项**，所以把句柄压栈让通用循环哈希它的结构；
             *  未声明时异或一个固定标记，免得"有 arity"与"没有 arity"在
             *  标记上撞成同一个值（撞了也只是多一次结构比较，但让键尽量
             *  区分得开是这张表的用途）。 */
            if (n->d != 0u) {
                if (sp + 1u > LZ2_OBJ_NAME_HASH_NODES) return 0;
                stack[sp] = (lz2_term)n->d;
                sp += 1u;
            } else {
                h ^= 0x27D4EB2Fu;
            }

            tabs[0].mark = 0u; tabs[0].head = (uint32_t)n->a; tabs[0].owner = a;
            tabs[1].mark = 0u; tabs[1].head = (uint32_t)n->b; tabs[1].owner = a;
            tabs[2].mark = 0u; tabs[2].head = (uint32_t)n->c; tabs[2].owner = a;
            for (ti = 0u; ti < 3u; ti += 1u) {
                uint32_t tl = 0u, j;

                if (tabs[ti].head == 0u) { h ^= 0x5BF03635u; continue; }
                if (lz2_table_len_ex(a, tabs[ti], &tl) != LZ_OK) return 0;
                h ^= tl * 0x9E3779B1u;
                if (sp + tl > LZ2_OBJ_NAME_HASH_NODES) return 0;
                for (j = 0u; j < tl; j += 1u) {
                    uint32_t v = 0u;
                    if (lz2_table_get(a, tabs[ti], j, &v) != LZ_OK) return 0;
                    stack[sp] = (lz2_term)v;
                    sp += 1u;
                }
            }
            break;
        }
        case LZ2_T_FIX: {
            /* `Fix` 的 `a` 是那个 5 元引用表（`lz2_fix(a, refs, out)`）⇒ 与 Construct 不同形。
             * 两者曾经共用一个分支，而那一共用正是 Construct 字段读错的来源。 */
            lz2_table tb;
            uint32_t tl = 0u, ti;

            tb.mark = 0u; tb.head = (uint32_t)n->a; tb.owner = a;
            if (tb.head != 0u) {
                if (lz2_table_len_ex(a, tb, &tl) != LZ_OK) return 0;
                h ^= tl * 0x9E3779B1u;
                if (sp + tl > LZ2_OBJ_NAME_HASH_NODES) return 0;
                for (ti = 0u; ti < tl; ti += 1u) {
                    uint32_t v = 0u;
                    if (lz2_table_get(a, tb, ti, &v) != LZ_OK) return 0;
                    stack[sp] = (lz2_term)v;
                    sp += 1u;
                }
            }
            /* **不能走 `two_children`**：那会把 `a` 也当子项句柄入栈，而 `Fix` 的 `a`
             * 是**引用表的表头**，不是项。表元已在上面逐个入栈，这里不应再压任何东西。
             *
             * 后果（审计实测 15/17）：一个表头被当项句柄哈希 ⇒ 结构相同的两个 `Fix`
             * 只要表头不同就得到不同键 ⇒ `locate` 假否定、`set_name` 静默接受重名。
             * 与 `Construct` 那一处完全同型。 */
            break;
        }
        case LZ2_T_CONSTRUCT: {
            /* ⚠ 字段顺序由 `term.c` 的 `lz2_construct` 决定，不是这里能选的：
             *   `mk_hdr(a, LZ2_T_CONSTRUCT, ind, idx, args.head, out)`
             *   ⇒ `a = ind`（属于哪个归纳类型）、`b = idx`（构造子下标）、
             *     `c = args`（实参表头）。
             *
             * 此段曾经按 `a = args 表、b = type、c = ctor index` 读，与实际写入**正好相反**。
             * 后果不是崩溃，而是取不到名字键：`tb.head` 被赋成一个项句柄（`ind`），
             * `lz2_table_len_ex` 对它失败 ⇒ 本函数返回 0 ⇒
             * `locate` 对 Construct 假否定、`set_name` 静默接受重名。 */
            lz2_table tb;
            uint32_t tl = 0u, ti;

            h += (uint32_t)n->b * 0x27D4EB2Fu;          /* 构造子下标 */
            tb.mark = 0u; tb.head = (uint32_t)n->c;     /* 实参表头 */
            tb.owner = a;
            if (tb.head != 0u) {
                if (lz2_table_len_ex(a, tb, &tl) != LZ_OK) return 0;
                h ^= tl * 0x9E3779B1u;
                if (sp + tl > LZ2_OBJ_NAME_HASH_NODES) return 0;
                for (ti = 0u; ti < tl; ti += 1u) {
                    uint32_t v = 0u;
                    if (lz2_table_get(a, tb, ti, &v) != LZ_OK) return 0;
                    stack[sp] = (lz2_term)v;
                    sp += 1u;
                }
            }
            /* 只把 `a`（`ind`，一个子项）入栈。
             *
             * **不能走 `two_children`**：那会把 `b` 也当子项句柄入栈，而这里的 `b`
             * 是构造子下标（标量）。当 `idx > a->nterms` 时，随后的句柄校验失败
             * => 本函数返回 0 => 名字以 `name_hash = 0` 存下且**不进桶表**；
             * 而 arena 长过 `idx` 之后同一个名字又能正常哈希
             * => `locate` 沿桶链找不到 => **`set_name` 静默接受重名**。
             *
             * 同一函数上面刚把 `n->b` 当标量相乘，两处对同一字段的语义相反 ——
             * 这正是本缺陷的形态。 */
            if (sp + 1u > LZ2_OBJ_NAME_HASH_NODES) return 0;
            if (n->a != LZ2_TERM_NONE) { stack[sp] = (lz2_term)n->a; sp += 1u; }
            break;
        }
        case LZ2_TAG_COUNT:
            return 0;
        }
        continue;
    two_children:
        /*  不能把 `b`（子项句柄）算进去：子项的内容已由下面的入栈递归参与哈希，
         * 而句柄本身不是结构 ⇒ 两个结构相等、分别构造的项会得到不同的键。 */
        if (sp + 2u > LZ2_OBJ_NAME_HASH_NODES) return 0;
        if (n->b != LZ2_TERM_NONE) { stack[sp] = (lz2_term)n->b; sp += 1u; }
        if (n->a != LZ2_TERM_NONE) { stack[sp] = (lz2_term)n->a; sp += 1u; }
    }
    *out = h | 1u;
    /*  键空间是任意 32 位，而墓碑占用了其中一个值：level = 0xCCF4AD79 的 `Sort`
     * 恰好算出 0xFFFFFFFF，随后被读方当作墓碑跳过 ⇒ `locate` 假否定 ⇒ 重名被接受。
     * 一处归一即可（结果仍为奇数，且非 0）。 */
    if (*out == LZ2_IDX_TOMB) *out ^= 2u;
    return 1;
}
static uint32_t *obj_name_key(const struct lz2_obj_pool *p)
{
    return (uint32_t *)(void *)((char *)(void *)obj_idx_key(p) - obj_idx_bytes(p->cap));
}

static uint32_t *obj_name_slot(const struct lz2_obj_pool *p)
{
    return (uint32_t *)(void *)((char *)(void *)obj_name_key(p) +
                                ((size_t)obj_idx_cap(p->cap) * 4u));
}

static void obj_name_insert(const struct lz2_obj_pool *p, uint32_t hash, uint32_t slot1)
{
    uint32_t ic = obj_idx_cap(p->cap);
    uint32_t mask = ic - 1u;
    uint32_t at = hash & mask;
    uint32_t step;
    uint32_t tomb = LZ2_IDX_TOMB;

    if (hash == 0u) return;
    for (step = 0u; step < ic; step += 1u) {
        uint32_t *k = obj_name_key(p);

        /*  一个哈希只占一个键槽（键槽存链头），重复者挂在链上 ⇒ 插入 O(1)。
         * 若每个重复都继续线性探测下一个空槽，簇内第 k 次插入就要走 k 步。
         * 同时优先复用第一个墓碑位：若只看空槽，墓碑只能被跳过，探测越积越长。 */
        if (k[at] == hash) {
            p->ents[slot1 - 1u].name_next = obj_name_slot(p)[at];
            obj_name_slot(p)[at] = slot1;
            return;
        }
        if (k[at] == 0u) {
            uint32_t use = (tomb != LZ2_IDX_TOMB) ? tomb : at;

            obj_name_key(p)[use] = hash;
            obj_name_slot(p)[use] = slot1;
            p->ents[slot1 - 1u].name_next = 0u;
            return;
        }
        if (k[at] == LZ2_IDX_TOMB && tomb == LZ2_IDX_TOMB) tomb = at;
        at = (at + 1u) & mask;
    }
    if (tomb != LZ2_IDX_TOMB) {
        obj_name_key(p)[tomb] = hash;
        obj_name_slot(p)[tomb] = slot1;
        p->ents[slot1 - 1u].name_next = 0u;
    }
}

static void obj_name_remove(const struct lz2_obj_pool *p, uint32_t hash, uint32_t slot1)
{
    uint32_t ic, mask, at, step;

    if (hash == 0u) return;
    ic = obj_idx_cap(p->cap);
    mask = ic - 1u;
    at = hash & mask;
    for (step = 0u; step < ic; step += 1u) {
        uint32_t *k = obj_name_key(p);

        if (k[at] == 0u) return;
        if (k[at] == hash) {
            /* 在链上找 `slot1` 并摘除；链空 ⇒ 整个键槽变墓碑 */
            uint32_t cur = obj_name_slot(p)[at];
            uint32_t prev = 0u;

            while (cur != 0u && cur <= p->used) {
                if (cur == slot1) {
                    uint32_t nx = p->ents[cur - 1u].name_next;

                    if (prev == 0u) obj_name_slot(p)[at] = nx;
                    else p->ents[prev - 1u].name_next = nx;
                    p->ents[cur - 1u].name_next = 0u;
                    if (obj_name_slot(p)[at] == 0u) k[at] = LZ2_IDX_TOMB;
                    return;
                }
                prev = cur;
                cur = p->ents[cur - 1u].name_next;
            }
            return;
        }
        at = (at + 1u) & mask;
    }
}

/*  所有 cid 写者都必须入索引。
 *
 * 写路径的 `find_cid` 在 `used*2 <= ic` 时把"探到空槽"当作权威的不存在 ⇒ 一个
 * 建了 `cid` 却没入索引的条目，对写路径永远不存在；而读路径扫描时会顺手补写
 * ⇒ 同一输入按读历史得到不同判决。 */
static void idx_insert_cid(const struct lz2_obj_pool *p, uint32_t cid, uint32_t slot1)
{
    uint32_t ic = obj_idx_cap(p->cap);
    uint32_t mask = ic - 1u;
    uint32_t *keys = obj_idx_key(p);
    uint32_t *slots = obj_idx_slot(p);
    uint32_t at = cid_home(cid, mask);
    uint32_t step;

    for (step = 0u; step < ic; step += 1u) {
        if (keys[at] == 0u || keys[at] == LZ2_IDX_TOMB || keys[at] == cid) {
            keys[at] = cid;
            slots[at] = slot1;
            return;
        }
        at = (at + 1u) & mask;
    }
}

/*  声明对它的 kind 只持有 **pin**，不持有引用。
 * 释放时按 `cid = kind 号` 找回那个 KindType 并减 pin。若改成加一个普通引用，
 * 它与调用者的引用就不可区分（理由见 `kind_pin` 字段）。 */
static struct lz2_obj_ent *ent_get_mut(lz2_obj_pool *p, lz2_handle h);

static lz2_err decl_release_kind(lz2_obj_pool *p, uint32_t kind_no)
{
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err rc;

    if (kind_no == 0u) return LZ_OK;
    /*  pin 的释放失败必须交回调用者，而不能 `(void)` 掉：该 kind 确实被计过一个 pin，
     * 所以"找不到它"或"pin 为 0"意味着表已不一致（除非有人绕过 `set_decl_kind`）；
     * 静默吞掉只会把漏掉的 pin 留在表里，而它在计数上不可见。
     *
     * 这里减的是 pin 而不是引用：kind 何时回收由调用者的引用决定，声明只阻止它
     * 在仍被指名时死掉，不参与它的引用计数。 */
    rc = lz2_obj_find(p, kind_no, &h);
    if (rc != LZ_OK) return LZ_E_OBJ_NOT_FOUND;
    {
        struct lz2_obj_ent *ke = ent_get_mut(p, h);

        if (ke == NULL || ke->type_id != (uint32_t)LZ2_OBJ_TYPE_KIND) return LZ_E_OBJ_NOT_FOUND;
        if (ke->kind_pin == 0u) return LZ_E_INTERNAL;
        ke->kind_pin = (uint16_t)(ke->kind_pin - 1u);
    }
    return LZ_OK;
}

#define LZ2_MOD_SHIFT 1u
#define LZ2_MOD_MASK  0x06u
#define LZ2_KIND_SHIFT 3u
#define LZ2_KIND_MASK 0x78u

static lz2_err decl_release_kind(lz2_obj_pool *p, uint32_t kind_no);

static lz2_err alloc_slot(lz2_obj_pool *p, uint32_t *out_i)
{
    uint32_t i;

    if (p == NULL || out_i == NULL) return LZ_E_INTERNAL;
    if (p->free_head != 0u) {
        i = p->free_head - 1u;
        p->free_head = p->ents[i].next_free;
        p->ents[i].next_free = 0u;
        if (p->free_count > 0u) p->free_count -= 1u;
    } else {
        if (p->used >= p->cap) return LZ_E_ARENA_FULL;
        i = p->used;
        p->used += 1u;
        p->ents[i].gen = 0u;
    }
    *out_i = i;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */

int lz2_obj_layer_ok(uint32_t type_id)
{
    /*  CIC 的 11 个构造子所在的编号区间不是对象类型。
     *
     * `lz2_tag` 有 11 个取值（`LZ2_TAG_COUNT = 11`），而 `LZ2_OBJ_TYPE_MIN` 取 16
     * ⇒ 11 < 16，11 个构造子全部落在不可对象化的区间内，并留出 5 个编号的余量。
     * 若构造子增加到 16 个以上，这个常量必须跟着抬：判据是 `tests/test_obj.c` 中
     * `LZ2_TAG_COUNT < LZ2_OBJ_TYPE_MIN` 那条断言 —— 两个常量之间的序关系在编译期
     * 就被检查，不依赖记忆。 */
    return (type_id >= LZ2_OBJ_TYPE_MIN) ? 1 : 0;
}

static lz2_err create_impl(lz2_obj_pool *p, uint32_t type_id, uint8_t info_mask,
                        int allow_reserved, lz2_handle *out)
{
    uint32_t i;
    lz2_err rc;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    /*  先验池魔数。
     * `declare` / `kind_register_defaults` 对"从未成功 init 的池"返 `INTERNAL`，
     * 而 `create` / `bind_const` 若直接往下走，同一个坏池上就会 `create` 与
     * `bind_const` 都返 1、`declare` 返 255：同一种坏输入在不同入口得到不同的码，
     * 读代码的人无法相信其中任何一个。 */
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (!lz2_obj_layer_ok(type_id)) return LZ_E_OBJ_WRONG_LAYER;
    /*  不在此处拒绝 `type_id > KIND`。
     * 对象层的契约是"`type_id >= LZ2_OBJ_TYPE_MIN` 的都是用户定义的对象类型"
     * （现有测试用 20/41/77）。另有一个"未知类型键"的错误码，它针对的是另一种
     * 模型中的头类型（六种），在本模型里没有对应物 ⇒ 不发射它：未被发射的错误码
     * 是装饰，还会让调用者去处理一条不可能走到的分支。 */
    /*  `KIND` 与 `DECL` / `BIND` 同属保留值，也必须拒绝。
     *
     * 若只拒 `DECL` / `BIND`，`create(p, KIND, 0, &h)` 会成功，造出一个没有 kind 号的
     * kind：`kind_at` 返 `NONE`，而它仍能被 `bind_instance`。kind 号只能由
     * `kind_register` 分配（它走 `allow_reserved`）—— 公开的 `create` 拿不到号，
     * 就不应该能造出这个形状。 */
    if (!allow_reserved &&
        (type_id == LZ2_OBJ_TYPE_DECL || type_id == LZ2_OBJ_TYPE_BIND ||
         type_id == LZ2_OBJ_TYPE_KIND)) {
        return LZ_E_BAD_REF;
    }
    (void)info_mask;

    rc = alloc_slot(p, &i);
    if (rc != LZ_OK) return rc;

    p->ents[i].type_id = type_id;
    p->ents[i].payload = 0u;
    p->ents[i].cid = 0u;
    p->ents[i].ty = 0u;
    p->ents[i].height = 0u;
    p->ents[i].level_arity = 0u;
    p->ents[i].flags = 0u;
    {
        uint32_t bi;
        for (bi = 0u; bi < 6u; bi += 1u) p->ents[i].info_scalar[bi] = 0u;
        for (bi = 0u; bi < 2u; bi += 1u) p->ents[i].info_termv[bi] = 0u;
        p->ents[i].meta = 0u;
        p->ents[i].epoch = 0u;
        p->ents[i].arena_id = 0u;
    }
    p->ents[i].info_mask = info_mask;
    p->ents[i].handle_count = 0u;
    /*  `name_hash` 必须清零：复用槽若留着上一任的哈希，新对象就继承了它，而
     * "哈希非 0 ⇒ 必须有 NAME 值"是一条不变量 ⇒ 对象一出生即违反它。 */
    p->ents[i].name_hash = 0u;
    p->ents[i].kind_pin = 0u;    /* 同一纪律：新条目不得继承陈旧的 pin */
    /*  `name_next` 也必须在此清零，与 `name_hash` / `kind_pin` 同一条纪律：
     * 复用槽不得继承上一任的链指针。`invariant` 抓不到它——链指针是槽在名字链上
     * 的位置，条目本身无法据此自证。因此新增字段时必须回头改这张清理清单，
     * 这是本文件唯一靠人工维持的一致性。 */
    p->ents[i].name_next = 0u;
    p->ents[i].refcount = 1u;
    p->live += 1u;
    *out = h_make((uint32_t)p->ents[i].gen, i + 1u);
    return LZ_OK;
}

/* 句柄 → 槽指针。无效 ⇒ NULL（**所有读函数都经由它** ⇒ 一处边界检查）。 */
static const struct lz2_obj_ent *ent_get(const lz2_obj_pool *p, lz2_handle h)
{
    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return NULL;
    if (h == LZ2_HANDLE_NONE || h_idx(h) == 0u || h_idx(h) > p->used) return NULL;
    if (p->ents[h_idx(h) - 1u].gen != (uint16_t)h_gen(h)) return NULL;
    if (p->ents[h_idx(h) - 1u].refcount == 0u) return NULL;
    return &p->ents[h_idx(h) - 1u];
}

static struct lz2_obj_ent *ent_get_mut(lz2_obj_pool *p, lz2_handle h)
{
    return (struct lz2_obj_ent *)ent_get(p, h);
}

uint32_t lz2_obj_type(const lz2_obj_pool *p, lz2_handle h)
{
    const struct lz2_obj_ent *e = ent_get(p, h);
    return (e == NULL) ? 0u : e->type_id;
}

uint32_t lz2_obj_refcount(const lz2_obj_pool *p, lz2_handle h)
{
    const struct lz2_obj_ent *e = ent_get(p, h);
    return (e == NULL) ? 0u : e->refcount;
}

int lz2_obj_has_info(const lz2_obj_pool *p, lz2_handle h, uint8_t bit)
{
    const struct lz2_obj_ent *e = ent_get(p, h);
    if (e == NULL) return 0;
    /* 只问单个位：调用者传组合掩码是用法错误，不在这里"顺手支持"——那会把
     * "哪些位组合有意义"的知识从调用者挪进本函数，而本函数没有判断它的依据。 */
    if (bit == 0u || (bit & (uint8_t)(bit - 1u)) != 0u) return 0;
    return ((e->info_mask & bit) != 0u) ? 1 : 0;
}

lz2_err lz2_obj_ref(lz2_obj_pool *p, lz2_handle h)
{
    struct lz2_obj_ent *e = ent_get_mut(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    if (e->refcount == UINT32_MAX) return LZ_E_ARENA_FULL;   /* 不静默回绕 */
    e->refcount += 1u;
    return LZ_OK;
}

/*  条目的"死亡清理"只有一份实现。
 *
 * 若存在两份——普通释放一份、"类型降到 0 引用"的释放一份——后来者极易漏掉名字
 * 链键、cid 键、`arena_id` / `kind_pin` 或 KIND 退役位中的某几项。漏清一个字段
 * 会让空闲槽带着残留进入下一次复用，而这类缺陷在结构上是可复发的。
 *
 * 调用者保留自己的语义（普通释放还要 `decl_release_kind`，并处理"类型可能随之死亡"）。
 *
 * 顺序纪律：`dead_cid` / `dead_kind` 必须在清零之前取出；两个索引键必须在清零
 * 之前摘除。否则传给摘除函数的是 0 —— cid 键会留成陈旧键，名字链上则留下指向
 * 空闲槽的指针；两者都不报错，只会让后续查找看到一张错误的表。 */
static void ent_release(lz2_obj_pool *p, struct lz2_obj_ent *e, uint32_t slot)
{
    uint32_t dead_cid = e->cid;
    uint32_t dead_kind = (e->type_id == (uint32_t)LZ2_OBJ_TYPE_KIND) ? e->cid : 0u;

    if (dead_kind != 0u && dead_kind < 32u) {
        p->retired_mask |= (1u << dead_kind);
    }

    e->type_id = 0u;
    e->payload = 0u;
    e->cid = 0u;
    e->info_mask = 0u;
    e->meta = 0u;
    e->epoch = 0u;
    e->arena_id = 0u;
    e->handle_count = 0u;
    e->ty = 0u;
    e->height = 0u;
    e->level_arity = 0u;
    e->flags = 0u;
    {
        uint32_t bi;

        for (bi = 0u; bi < 6u; bi += 1u) e->info_scalar[bi] = 0u;
        for (bi = 0u; bi < 2u; bi += 1u) e->info_termv[bi] = 0u;
    }
    obj_name_remove(p, e->name_hash, slot);
    e->name_hash = 0u;
    e->name_next = 0u;
    e->kind_pin = 0u;
    idx_remove_cid(p, dead_cid, slot);

    if ((uint32_t)e->gen < LZ2_H_GEN_MAX) {
        e->gen = (uint16_t)(e->gen + 1u);
        e->next_free = p->free_head;
        p->free_head = slot;
        p->free_count += 1u;
    } else {
        e->next_free = 0u;
    }
    if (p->live > 0u) p->live -= 1u;
}

lz2_err lz2_obj_unref(lz2_obj_pool *p, lz2_handle h)
{
    struct lz2_obj_ent *e = ent_get_mut(p, h);

    if (e == NULL) return LZ_E_BAD_REF;
    /*  `refcount == 0 ∧ handle_count > 0` 是非法状态（`LZ_E_OM_ORPHAN_HANDLE`）。
     * 本实现在 `refcount → 0` 时回收，所以只要还有未结束的 open 就拒绝这次 unref：
     * 宁报错，不给错状态。 */
    if (e->refcount == 1u && e->handle_count > 0u) return LZ_E_OM_ORPHAN_HANDLE;
    /*  被 pin 住的 kind 不能因调用者的释放而死。 */
    if (e->refcount == 1u && e->kind_pin > 0u) return LZ_E_OM_KIND_CONSTRAINT;
    e->refcount -= 1u;
    if (e->refcount == 0u) {
        uint32_t tmeta = e->meta;
        uint32_t slot = (uint32_t)(e - p->ents) + 1u;
        /*  capture the kind BEFORE the clearing below zeroes `flags`. */
        uint32_t held_kind = (e->type_id == (uint32_t)LZ2_OBJ_TYPE_DECL)
                             ? ((((uint32_t)e->flags) & LZ2_KIND_MASK) >> LZ2_KIND_SHIFT)
                             : 0u;
        ent_release(p, e, slot);

        (void)decl_release_kind(p, held_kind);   /* the object is gone; see the note above */

        if (tmeta != 0u) {
            uint32_t ti = h_idx((lz2_handle)tmeta);
            if (ti != 0u && ti <= p->used &&
                p->ents[ti - 1u].gen == (uint16_t)h_gen((lz2_handle)tmeta)) {
                struct lz2_obj_ent *t = &p->ents[ti - 1u];
                if (t->refcount > 0u) {
                    /*  若这一次会把类型降到 0 而它仍有未结束的 open，那就是
                     * `ref=0 ∧ handle>0` 的非法状态。对象即将死亡，那些句柄反正
                     * 指不到东西了 ⇒ 先清零计数再释放，而不是把它们留在空闲槽里；
                     * 此后 `close` 会得到具名的 `BAD_REF`（句柄已不存在）。 */
                    if (t->refcount == 1u && t->handle_count > 0u) t->handle_count = 0u;
                    t->refcount -= 1u;
                    if (t->refcount == 0u) {
                        /*  与普通路径同一个 `ent_release`：类型分支若另写一份不完整的
                         * 副本，名字链键与 cid 键就会留在这条路径上，于是两种死亡方式
                         * 留下不同的表状态。 */
                        ent_release(p, t, ti);
                    }
                }
            }
        }
    }
    return LZ_OK;
}

lz2_err lz2_obj_set_payload(lz2_obj_pool *p, lz2_handle h, lz2_term payload)
{
    struct lz2_obj_ent *e = ent_get_mut(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    /*  `cid != 0` 的槽是常量绑定，它的 `payload` 是登记表的被登记值，只能由
     *  `lz2_obj_bind_const` 写。
     *
     *  放行会造成什么：`bind_const` 自己拒绝 `LZ2_TERM_NONE`，但一个通用的项载荷
     *  写入函数可以把它写进去，于是 `resolve_const` 从此返回 0——两项操作都返回
     *  成功，而绑定已被静默抹掉。同理，信封映射也能被静默改写。
     *
     *  ⇒ 通用的项载荷写入函数绕过了登记表的不变量（`ind != NONE`），因此在常量
     *    绑定槽上必须拒绝，而不是尽力而为。
     *
     *  若将来需要"一个对象既是常量又有项载荷"，正确方向是拆成两个字段，而不是让
     *  写入函数覆盖登记值。 */
    if (e->cid != 0u) return LZ_E_OBJ_READONLY;
    e->payload = (uint32_t)payload;
    return LZ_OK;
}

lz2_err lz2_obj_payload(const lz2_obj_pool *p, lz2_handle h, lz2_term *out)
{
    const struct lz2_obj_ent *e;
    /*  `out == NULL` 是调用者的用法错 ⇒ `INTERNAL`，与 `create` / `bind_const` /
     *  `resolve_const` 一致；"句柄坏了"才是 `BAD_REF`。
     *
     *  两者必须给不同的码：把用法错报成 `BAD_REF`，会让调用者以为手里那个句柄有问题，
     *  于是去查一个并不存在的对象生命周期缺陷。 */
    if (out == NULL) return LZ_E_INTERNAL;
    e = ent_get(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    *out = (lz2_term)e->payload;
    return LZ_OK;
}

/*  `Const(id) ↔ Ind` 登记表。
 *
 * 参数校验与边界见 `obj.h` 的契约。 */
lz2_err lz2_obj_bind_const(const lz2_arena *a, lz2_obj_pool *p,
                           uint32_t const_id, lz2_term ind, lz2_handle *out)
{
    uint32_t i;
    lz2_err rc;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    /*  cid 不得等于墓碑哨兵 0xFFFFFFFF。
     * 实测：cap=8 时 `cid=0xFFFFFFFF` 与 `cid=31` 同桶；后者的插入把前者的键当作
     * 空墓碑覆盖 ⇒ 活对象对 `find` / `undeclare` 永久不可见，而同一个 cid 还能再次
     * 声明（于是池里有两个同号的活对象）。 */
    if (const_id == 0u || const_id == LZ2_IDX_TOMB) return LZ_E_BAD_REF;
    if (ind == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    if (a == NULL) return LZ_E_INTERNAL;
    if (lz2_get(a, ind) == NULL) return LZ_E_BAD_REF;

    /* 重复绑定 ⇒ 拒绝，不静默覆盖。检查走索引，不是全扫。 */

    {
        /*  重复绑定的检查走 cid 索引（O(1)），不全扫 `p->used`（O(N)）。
         * cid 在池内唯一（索引保证），所以"存在同 cid 的活对象"与"存在重复绑定"
         * 是同一件事。全扫在 1M 对象下每次绑定 5.18 ms，整批即 O(N²)。 */
        lz2_handle dup = LZ2_HANDLE_NONE;

        if (lz2_obj_find(p, const_id, &dup) == LZ_OK) return LZ_E_BAD_REF;
    }

    /*  与 `create_impl` 同一个分配器 ⇒ 回收、世代、计数全部一致。 */
    rc = alloc_slot(p, &i);
    if (rc != LZ_OK) return rc;

    p->ents[i].type_id = LZ2_OBJ_TYPE_BIND;
    p->ents[i].refcount = 1u;
    p->ents[i].payload = (uint32_t)ind;
    p->ents[i].ty = 0u;
    p->ents[i].height = 0u;
    p->ents[i].level_arity = 0u;
    p->ents[i].meta = 0u;
    p->ents[i].epoch = 0u;
    p->ents[i].name_hash = 0u;   /*  与 `create_impl` 同一纪律 —— 新建记录不得继承槽里的旧名字哈希 */
    p->ents[i].arena_id = 0u;
    /*  `kind_pin` 同样不得继承。
     *
     *  脏缓冲上这个字段可能是 `0xFFFF`：不清它，这个常量绑定对象的 `unref`
     *  会撞上 `refcount == 1 && kind_pin > 0` 而返回假的 `LZ_E_OM_KIND_CONSTRAINT`，
     *  对象永不释放，池再也无法 `init` 复用。 */
    p->ents[i].kind_pin = 0u;
    p->ents[i].flags = 0u;
    {
        uint32_t bi;
        for (bi = 0u; bi < 6u; bi += 1u) p->ents[i].info_scalar[bi] = 0u;
        for (bi = 0u; bi < 2u; bi += 1u) p->ents[i].info_termv[bi] = 0u;
    }
    p->ents[i].cid = const_id;
    p->ents[i].info_mask = 0u;
    p->ents[i].handle_count = 0u;
    idx_insert_cid(p, const_id, i + 1u);
    p->live += 1u;
    *out = h_make((uint32_t)p->ents[i].gen, i + 1u);
    return LZ_OK;
}

lz2_err lz2_obj_resolve_const(const lz2_obj_pool *p, uint32_t const_id,
                               lz2_term *out_ind)
{

    if (p == NULL || out_ind == NULL) return LZ_E_INTERNAL;
    /*  失败时必须写下明显错值，不得保留上一次的旧值。
     * 调用者若只关心"有没有拿到 ind"而不逐字检查错误码，一个陈旧的值会被当成
     * 本次的答案参与后续判定。 */
    *out_ind = LZ2_TERM_NONE;
    /*  与 `bind_const` 同一条限制：cid 不得等于墓碑哨兵（理由见该函数的注释）。 */
    if (const_id == 0u || const_id == LZ2_IDX_TOMB) return LZ_E_BAD_REF;
    {
        /*  与 `bind_const` 相同，走索引。只认 BIND 这条规则不变 —— cid 唯一 ⇒
         * 命中后看 `type_id` 就够，不必扫。 */
        lz2_handle h = LZ2_HANDLE_NONE;

        if (lz2_obj_find(p, const_id, &h) == LZ_OK) {
            const struct lz2_obj_ent *e = ent_get(p, h);

            if (e != NULL && e->type_id == (uint32_t)LZ2_OBJ_TYPE_BIND) {
                *out_ind = (lz2_term)e->payload;
                return LZ_OK;
            }
        }
    }
    /* **不是** `BAD_REF`："没登记"与"句柄坏了"是两件事，
     * 前者在判定层的正确反应是"回退到结构比较"（如同 `INC`）。 */
    return LZ_E_OBJ_NOT_FOUND;
}

/*  空闲槽的判据只有一份，`invariant` 与 `survey` 共用。
 *
 * 两处各写一份时，一份要求全字段为空（含 cid/payload/ty/height/meta/flags/info_*），
 * 另一份只看四个字段 ⇒ 带残留的槽被一方当作垃圾、被另一方当作活对象：带陈旧
 * `type_id=99` 的槽让 `survey` 虚增 live，带陈旧 `cid` 的槽被静默吞掉。
 * 一个"整表转储面"必须与不变量用同一条判据，否则它报的不是同一个世界。 */
static int slot_is_free(const struct lz2_obj_ent *e)
{
    uint32_t bi;

    if (e == NULL) return 0;
    /*  不查 `gen` 与 `next_free`：它们属于槽的生命周期与链表，不是对象内容。
     * 一个已释放的槽 `gen > 0`，且通常仍在 free-list 上（`next_free != 0`）；
     * 查它们会把正常的空闲槽判成"非空闲"。 */
    if (e->type_id != 0u || e->info_mask != 0u || e->handle_count != 0u ||
        e->refcount != 0u || e->cid != 0u || e->payload != 0u || e->ty != 0u ||
        e->height != 0u || e->meta != 0u || e->flags != 0u || e->epoch != 0u ||
        e->arena_id != 0u || e->name_hash != 0u ||
        /*  `kind_pin` 也曾漏在这一列里。
         *
         *  它是三处清理点之一：`pool_init` 的清槽清单、`bind_const` 的手写初始化、
         *  以及这里。三处都漏时，一块脏缓冲上的槽可以带着 `kind_pin = 0xFFFF`
         *  而其余字段全 0 —— 本函数会判它"空闲"，于是它被分给一个新对象，
         *  而那个对象的 `unref` 返回假的 `LZ_E_OM_KIND_CONSTRAINT`。
         *
         *  补这一处必须同时补另外两处：只补这里会让 `test_obj_zeroinit` 立刻报红，
         *  因为那条判据测的是"池干净"这个结果，而旧代码下它被本函数的漏检掩盖着。 */
        e->kind_pin != 0u) {
        return 0;
    }
    for (bi = 0u; bi < 6u; bi += 1u) {
        if (e->info_scalar[bi] != 0u) return 0;
    }
    for (bi = 0u; bi < 2u; bi += 1u) {
        if (e->info_termv[bi] != 0u) return 0;
    }
    return 1;
}

lz2_err lz2_obj_invariant(const lz2_obj_pool *p)
{
    uint32_t i;
    uint32_t live = 0u;

    if (p == NULL || p->ents == NULL) return LZ_E_INTERNAL;
    /*  先确认这是一个初始化过的池：若直接读 `p->cap` / `p->ents`，一块被踩坏的
     * 内存会让自检本身崩掉——那就不再是自检，而是第二次故障。 */
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (p->used > p->cap) return LZ_E_INTERNAL;
    if (p->live > p->used) return LZ_E_INTERNAL;

    for (i = 0u; i < p->cap; i += 1u) {
        const struct lz2_obj_ent *e = &p->ents[i];
        if (e->refcount != 0u) {
            live += 1u;
            /* 活动槽必须有一个合法的对象类型（层下界，见 `lz2_obj_layer_ok`）。 */
            if (!lz2_obj_layer_ok(e->type_id)) return LZ_E_INTERNAL;
            /* 实例的 `meta` 必须指向一个活着的类型对象，且类型对象自身不得带 `meta`。 */
            if (e->meta != 0u) {
                const struct lz2_obj_ent *tm;

                if (h_idx((lz2_handle)e->meta) == 0u ||
        h_idx((lz2_handle)e->meta) > p->used) return LZ_E_INTERNAL;
                if (p->ents[h_idx((lz2_handle)e->meta) - 1u].gen !=
                (uint16_t)h_gen((lz2_handle)e->meta)) return LZ_E_INTERNAL;
            tm = &p->ents[h_idx((lz2_handle)e->meta) - 1u];
                if (tm->refcount == 0u) return LZ_E_INTERNAL;
                if (tm->type_id != LZ2_OBJ_TYPE_META) return LZ_E_INTERNAL;
                if (e->type_id == LZ2_OBJ_TYPE_META) return LZ_E_INTERNAL;
            }
            /* 活动槽的掩码必须在封闭集合内。 */
            if ((e->info_mask & (uint8_t)(~LZ2_OBJ_INFO_ALL)) != 0u) {
                return LZ_E_INTERNAL;
            }
            /*  值不得在掩码之外存在。
             * 一个非零的 `info_*` 而没有对应的头，是凭空出现的值：写入方绕过了
             * `set_info_*`，而读方按掩码判断"头在不在"，会读到它。
             * 值为 0 是合法的——"头在，但值尚未设置"。 */
            {
                uint32_t bi;

                for (bi = 0u; bi < 6u; bi += 1u) {
                    if ((e->info_mask & g_scalar_bits[bi]) != 0u) continue;
                    if (e->info_scalar[bi] != 0u) return LZ_E_INTERNAL;
                }
                for (bi = 0u; bi < 2u; bi += 1u) {
                    if ((e->info_mask & g_term_bits[bi]) != 0u) continue;
                    if (e->info_termv[bi] != 0u) return LZ_E_INTERNAL;
                }
            }
            /*  带 `cid` 的活动槽只有三种合法形状；此外的形状都意味着有人绕过 API
             * 直接写了 `cid`。
             *
             * 这条检查不可省：若 `invariant` 对 `cid` / `payload` 零覆盖，一个被原始
             * 写入 `cid` 的活动槽就变出 `resolve_const` 能命中的"鬼绑定"——API 从未
             * 建过它，自检却报 OK，于是库里最权威的一致性判据对最危险的一类写入失明。
             *
             * → 合法形状：
             *     bind_const : cid + payload(=Ind)，ty == 0
             *     declare    : cid + ty(=声明的类型)，payload = body（不透明声明可为 0）
             *     kind       : cid = kind 号 + payload = 九个字段的打包，ty == 0
             *   其余一律 `INTERNAL`。`ty` 只由 `lz2_obj_declare` 写，因此原始写入
             *   不可能碰巧满足声明形状。 */
            if (e->cid != 0u) {
                /* 登记与声明记录不是实例，因此不得带 `meta`：
                 * 一个槽不能同时是"某类型的实例"与"一个登记项"。 */
                if (e->meta != 0u) return LZ_E_INTERNAL;
                /*  按 `type_id` 分形状，而不是按"有没有 `ty`"猜。 */
                if (e->type_id == LZ2_OBJ_TYPE_DECL) {
                    if (e->ty == 0u) return LZ_E_INTERNAL;      /* 声明必须有类型 */
                    /*  refcount == 0 ∧ handle_count > 0 是非法状态（`LZ_E_OM_ORPHAN_HANDLE`）。 */
                    if (e->refcount == 0u && e->handle_count > 0u) return LZ_E_INTERNAL;
                    /*  the kind bits must name a live KindType. With pin accounting this
                     * should be unreachable; the check is defence in depth. */
                    {
                        uint32_t kk = (((uint32_t)e->flags) & LZ2_KIND_MASK) >> LZ2_KIND_SHIFT;

                        if (kk != 0u) {
                            lz2_handle kh = LZ2_HANDLE_NONE;
                            const struct lz2_obj_ent *ke;

                            if (kk > (uint32_t)LZ2_KIND_LAST) return LZ_E_INTERNAL;
                            if (lz2_obj_find(p, kk, &kh) != LZ_OK) return LZ_E_INTERNAL;
                            ke = ent_get(p, kh);
                            if (ke == NULL || ke->type_id != (uint32_t)LZ2_OBJ_TYPE_KIND) {
                                return LZ_E_INTERNAL;
                            }
                        }
                    }
                } else if (e->type_id == LZ2_OBJ_TYPE_BIND) {
                    if (e->ty != 0u) return LZ_E_INTERNAL;      /* 绑定不得伪装声明 */
                    if (e->payload == 0u) return LZ_E_INTERNAL; /* 绑定必须有 Ind */
                } else if (e->type_id == LZ2_OBJ_TYPE_KIND) {
                    /*  kind 本身是对象，它的形状是"cid = kind 号 + payload = 九个字段的打包
                     * + ty == 0" ⇒ 它不是声明、也不是绑定，而是第三种合法形状。
                     * 把它拆成前两者之一会让"kind 有没有被注册"无处可查，而声明要指名
                     * 它就必须能查。 */
                    lz2_kind_type kt;

                    if (e->cid == 0u) return LZ_E_INTERNAL;      /* 必须带 kind 号 */
                    if (e->ty != 0u) return LZ_E_INTERNAL;       /* kind 不得伪装声明 */
                    if ((e->payload & LZ2_KT_RESERVED) != 0u) return LZ_E_INTERNAL;
                    kind_unpack(e->payload, (lz2_kind)e->cid, &kt);
                    if (kind_validate(&kt) != LZ_OK) return LZ_E_INTERNAL;
                } else {
                    return LZ_E_INTERNAL;
                }
            }
            /*  有 `ty` 而没有 `cid` ⇒ 一条丢了绑定的声明。若不查，它能伪装成绑定形状，
             * 于是"是不是声明"由两种互不相同的字段组合同时表达。 */
            if (e->cid == 0u && e->ty != 0u) return LZ_E_INTERNAL;
            /*  保留形状（BIND/DECL）必须带 cid，否则它们是无名的假记录：
             * 既不能被 `find` 找到，又占着一个"活对象"的位置。 */
            if (e->cid == 0u &&
                (e->type_id == LZ2_OBJ_TYPE_BIND ||
                 e->type_id == LZ2_OBJ_TYPE_DECL)) {
                return LZ_E_INTERNAL;
            }
            /*  名字与它的索引记账必须一致。
             *
             * 方向是单向的：`name_hash != 0` ⇒ 必须有 NAME 位且已存值。反方向（有值
             * 必须有哈希）需要重算，而本函数没有 arena；况且"不可哈希"的名字合法地
             * 带 0 哈希（退回扫描）。那一半由 `test_obj_theta_closed` 的行为判据守。 */
            if (e->name_hash != 0u &&
                ((e->info_mask & (uint8_t)LZ2_OBJ_INFO_NAME) == 0u ||
                 e->info_termv[0] == 0u)) {   /* NAME is the FIRST term bit => slot 0 */
                return LZ_E_INTERNAL;
            }

            /*  `flags` 是闭合位集：0..6 已用，7 必须为 0。 */
            /* bits 0..6 are transparent/mod/kind.  Bit 7 is the recursor
             * metadata marker: only a bodyless, non-transparent declaration
             * with a non-empty EXTENDED term header may carry it.  The
             * metadata term is validated by the setter and the I/O loader
             * (both have an arena; this invariant does not). */
            if ((e->flags & (uint8_t)LZ2_OBJ_FLAG_RECURSOR) != 0u) {
                if (e->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
                    e->cid == 0u || e->ty == 0u || e->payload != 0u ||
                    (e->flags & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) != 0u ||
                    (e->info_mask & (uint8_t)LZ2_OBJ_INFO_EXTENDED) == 0u ||
                    e->info_termv[1] == 0u) {
                    return LZ_E_INTERNAL;
                }
            }
        } else if (!slot_is_free(e)) {
            /*  这里必须用与 `survey` 同一个 `slot_is_free`。若此处置入手写副本，而
             * 副本少查 `epoch` / `arena_id` / `name_hash`，那么新增字段只在清槽一处
             * 被清时，副本会静默通过：重新 init 之后 `survey` 报 live=1 而 `count`
             * 报 0，两个转储面描述的不是同一个池。 */
            return LZ_E_INTERNAL;
        }
    }
    if (live != p->live) return LZ_E_INTERNAL;
    return LZ_OK;
}

/* ==================================================================== */
/* 常量声明：把 `lz2_env` 四个回调所需的事实存进池       */
/* ==================================================================== */

/*  按 `cid` 查找活动槽：先走索引；未命中且负载允许时直接判"不存在"，否则回退
 * 线性扫描（条目数组始终权威）。声明期设施，不在判定热路径上。 */
static struct lz2_obj_ent *find_cid(lz2_obj_pool *p, uint32_t const_id)
{
    uint32_t i;

    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC || const_id == 0u) return NULL;

    /*  写路径也走索引。
     * 若每次 `declare` 都线性扫 `used` 项，声明 N 个对象就是 O(N²)：20000 次
     * declare 实测 252 ms（12.6 µs/次）。现在先查索引，并在负载 ≤ 0.5 时把
     * "探到空槽"当作权威的不存在（此时每个 cid 都能装进索引）。条目数组仍然
     * 权威：命中仍要校验 `refcount != 0` 且 `cid` 匹配。 */
    {
        uint32_t ic = obj_idx_cap(p->cap);
        uint32_t mask = ic - 1u;
        const uint32_t *keys = obj_idx_key(p);
        const uint32_t *slots = obj_idx_slot(p);
        uint32_t at = cid_home(const_id, mask);
        uint32_t step;

        for (step = 0u; step < ic; step += 1u) {
            uint32_t key = keys[at];

            if (key == 0u) {
                if (p->used * 2u <= ic) return NULL;   /* 负载 ≤ 0.5 ⇒ 权威地不存在 */
                break;
            }
            if (key == const_id) {
                uint32_t idx = slots[at];

                if (idx != 0u && idx <= p->used) {
                    struct lz2_obj_ent *e = &p->ents[idx - 1u];

                    if (e->refcount != 0u && e->cid == const_id) return e;
                }
                if (p->used * 2u <= ic) return NULL;
                break;                                  /* 陈旧 ⇒ 回退扫描 */
            }
            at = (at + 1u) & mask;
        }
    }

    for (i = 0u; i < p->used; i += 1u) {
        if (p->ents[i].refcount != 0u && p->ents[i].cid == const_id) {
            return &p->ents[i];
        }
    }
    return NULL;
}

static const struct lz2_obj_ent *find_cid_c(const lz2_obj_pool *p,
                                            uint32_t const_id)
{
    uint32_t i;
    uint32_t slot;

    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC || const_id == 0u) return NULL;

#ifdef LZ2_DBG_NAME
    {
        static uint32_t dbg_calls = 0u;

        dbg_calls += 1u;
        if ((dbg_calls % 5000u) == 0u) {
            printf("[dbg find] calls=%u used=%u ic=%u\n", (unsigned)dbg_calls,
                   (unsigned)p->used, (unsigned)obj_idx_cap(p->cap));
            fflush(stdout);
        }
    }
#endif
    /*  open addressing over the index; the ENTRY ARRAY stays authoritative. */
    {
        uint32_t ic = obj_idx_cap(p->cap);
        uint32_t mask = ic - 1u;
        uint32_t *keys = obj_idx_key(p);
        uint32_t *slots = obj_idx_slot(p);
        uint32_t home;
        uint32_t step;

        slot = cid_home(const_id, mask);
        home = slot;
        for (step = 0u; step < ic; step += 1u) {
            uint32_t key = keys[slot];

            if (key == 0u) break;                      /* 空：不在索引里 */
            if (key == const_id) {
                uint32_t idx = slots[slot];

                if (idx != 0u && idx <= p->used) {
                    const struct lz2_obj_ent *e = &p->ents[idx - 1u];

                    if (e->refcount != 0u && e->cid == const_id) return e;
                }
                if (p->used * 2u <= ic) return NULL;
                break;                                 /* 陈旧：回退扫描 */
            }
            slot = (slot + 1u) & mask;
        }
        slot = home;
#ifdef LZ2_DBG_NAME
        printf("[dbg find] probe break at step=%u (cid=%u)\n", (unsigned)step,
               (unsigned)const_id);
        fflush(stdout);
#endif
    }

    /*  "权威不存在"的提前返回不是优化，而是复杂度前提：缺了它，每一次 miss 都要
     * 扫 Θ(used)，重声明 N 个已释放的 cid 就是 Θ(N²)（2 万次重声明 19.6 µs/次，
     * 新声明 0.05 µs/次；20 万次时 55 s 跑不完）。
     *
     * 它依据的不变量：每个活声明都有一个键（declare / load / bind_const /
     * kind_register 都插入，且键在条目死亡时被摘除）⇒ 探测断开即可证明不存在。
     * 该前提由 `test_obj_cid_unique` 判定；负载守卫保留了高载时的回退扫描。 */
    if (p->used * 2u <= obj_idx_cap(p->cap)) return NULL;

    for (i = 0u; i < p->used; i += 1u) {
        if (p->ents[i].refcount != 0u && p->ents[i].cid == const_id) {
            /* insert into the first free probe slot (linear probing) */
            uint32_t ic = obj_idx_cap(p->cap);
            uint32_t mask = ic - 1u;
            uint32_t *keys = obj_idx_key(p);
            uint32_t *slots = obj_idx_slot(p);
            uint32_t at = cid_home(const_id, mask);
            uint32_t step;

            for (step = 0u; step < ic; step += 1u) {
                if (keys[at] == 0u) {
                    keys[at] = const_id;
                    slots[at] = i + 1u;
                    break;
                }
                if (keys[at] == const_id) {
                    /*  键已存在但它指向的条目已死（undeclare 之后又 declare 同一个
                     * cid）。这里必须刷新而不是直接 `break`：不刷新则下一次查询仍
                     * 命中旧 slot、仍回退线性扫描，于是永不自行恢复。实测两个 used
                     * 相同的池（4000）：被毒化后 5150 ns/次，对照 50 ns/次。 */
                    slots[at] = i + 1u;
                    break;
                }
                at = (at + 1u) & mask;
            }
            return &p->ents[i];
        }
    }
    return NULL;
}

/*  `declare` 与 `declare_check` 共用同一份校验。
 * 分两份写法就是"预检说可以、真实声明却拒绝"的来源，而那种不一致比没有预检更坏：
 * 前端会基于一份错的预检结论放弃回滚手段。 */
static lz2_err decl_validate(const lz2_arena *a, lz2_obj_pool *p,
                             uint32_t const_id, lz2_term type, lz2_term body,
                             int transparent)
{
    /*  cid 的墓碑哨兵禁令与 `bind_const` 相同（理由见该函数的注释）。 */
    if (const_id == 0u || const_id == LZ2_IDX_TOMB) return LZ_E_BAD_REF;
    if (type == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    /*  类型句柄必须真的存在（`lz2_get` 是 arena 的权威查询）。没有 arena 就无法
     * 验证 ⇒ 宁拒绝（`INTERNAL`），也不声明一个可能悬空的类型。 */
    if (a == NULL) return LZ_E_INTERNAL;
    if (lz2_get(a, type) == NULL) return LZ_E_BAD_REF;
    if (body != LZ2_TERM_NONE && lz2_get(a, body) == NULL) return LZ_E_BAD_REF;
    /* 自相矛盾的声明：无体却声称可展开 */
    if (body == LZ2_TERM_NONE && transparent != 0) return LZ_E_BAD_REF;
    /* 不得与已有声明重名（不静默覆盖） */
    if (find_cid(p, const_id) != NULL) return LZ_E_BAD_REF;
    return LZ_OK;
}

/*  只校验、不分配。前端可以先把整批声明过一遍预检，再逐条 `declare`（单条本就
 * 原子）⇒ 得到"要么全成、要么全不成"，而不需要回滚槽位——`used` 只增不回退。 */
lz2_err lz2_obj_declare_check(const lz2_arena *a, const lz2_obj_pool *p,
                              uint32_t const_id, lz2_term type, lz2_term body,
                              int transparent)
{
    lz2_err e;

    if (p == NULL) return LZ_E_INTERNAL;
    e = decl_validate(a, (lz2_obj_pool *)(uintptr_t)p, const_id, type, body,
                      transparent);
    if (e != LZ_OK) return e;

    /*  容量条款必须在预检里。
     * "预检说可以、真实声明却拒绝"比没有预检更坏，而容量拒绝原本发生在后一步
     * `create_impl` 里：池满时 check 返 OK、declare 返 `ARENA_FULL`。补在这里，
     * "预检 OK ⇒ 单条 declare OK"才成立。
     *
     * 不放进 `decl_validate`：那会改变 `declare` 的错误优先级（先报容量，而不是
     * 先报重名）。 */
    if (lz2_obj_room(p) == 0u) return LZ_E_ARENA_FULL;
    return LZ_OK;
}

/*  `count` 回答的是活对象数，而调用者真正要知道的是"还能放多少"：`used == cap`
 * 之后 `count() == 0` 仍会拿到 `ARENA_FULL`。⇒ 把 `used` 与 `cap` 显式化（只读）。
 * `used` 是历史总数（只增），不是并发数。 */
/*  cid → 句柄的三件套。句柄只在 `declare` 时出现一次，之后无法由 cid 取回，
 * 于是每个前端都得外挂一张"不可从内核重建"的表；而前端的稳定主键是 CIC 的 cid，
 * 不是句柄。
 *
 *   find(p, cid, &h)     cid → 活句柄；不存在 ⇒ `OBJ_NOT_FOUND`
 *   undeclare(p, cid)    "删一条声明" = find + unref。不退容量，已在文档写明
 *   next(p, from, &h)    按句柄升序遍历活对象；`from = LZ2_HANDLE_NONE` 从头开始
 *
 *  `undeclare` 不是"强制删"：它就是 `unref`。若前端额外 `ref` 过，它只减一。
 *  这一点必须写明，因为"删了却还在"是难以排查的错觉。 */
/*  写名字之前先问 `locate`。
 *
 * `lz2_obj_set_info_term` 是裸写者：它不查重名，因此前端可以把同一个名字写到
 * 若干个对象上而始终不知道。名字的唯一性只能在写入点检查一次——事后再查，已经
 * 分不清谁先谁后。
 *
 * 语义：
 *   · `locate(name, self=h)` 报冲突 ⇒ 返回 `LZ_E_OBJ_BAD_NAME`，不写入（不部分生效）
 *   · `locate` 本身的错（`a == NULL` / `name == NONE`）原样透传
 *   · `p == NULL`：`locate` 对空对象层返 `LZ_OK` 无冲突 ⇒ 继续走 `set_info_term`，
 *     由它报 `INTERNAL`（单一出口）
 *
 *  它不强制"旧名字必须先清掉"：改名是 `set_info_term` 的覆盖语义。
 *  它也不保证并发下的原子性（池由调用者拥有，在单线程使用下成立）。 */
lz2_err lz2_obj_set_name(const lz2_arena *a, lz2_obj_pool *p, lz2_handle h,
                         lz2_term name)
{
    lz2_handle other = LZ2_HANDLE_NONE;
    lz2_err e;

    if (p == NULL) return LZ_E_INTERNAL;
    if (name == LZ2_TERM_NONE) return LZ_E_BAD_REF;

    e = lz2_obj_locate(a, p, name, h, &other);
    if (e != LZ_OK) return e;
    if (other != LZ2_HANDLE_NONE) return LZ_E_OBJ_BAD_NAME;   /* 冲突：不写入 */

    return lz2_obj_set_info_term(a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, name);
}

lz2_err lz2_obj_find(const lz2_obj_pool *p, uint32_t const_id, lz2_handle *out)
{
    const struct lz2_obj_ent *ent;

    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    if (p == NULL) return LZ_E_INTERNAL;

    ent = find_cid_c(p, const_id);
    if (ent == NULL) return LZ_E_OBJ_NOT_FOUND;
    *out = h_make((uint32_t)ent->gen, (uint32_t)(ent - p->ents) + 1u);
    return LZ_OK;
}

lz2_err lz2_obj_undeclare(lz2_obj_pool *p, uint32_t const_id)
{
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err e = lz2_obj_find(p, const_id, &h);

    if (e != LZ_OK) return e;
    {
        /*  only a DECLARATION can be undeclared -- a kind or a binding that
         * happens to own this cid must not be removable through this door. */
        const struct lz2_obj_ent *de = ent_get(p, h);

        if (de == NULL || de->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL) return LZ_E_BAD_REF;
    }
    return lz2_obj_unref(p, h);
}

lz2_err lz2_obj_next(const lz2_obj_pool *p, lz2_handle from, lz2_handle *out)
{
    uint32_t i;

    if (out == NULL || p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    for (i = h_idx(from); i < p->used; i += 1u) {
        if (p->ents[i].refcount != 0u) {
            *out = h_make((uint32_t)p->ents[i].gen, i + 1u);
            return LZ_OK;
        }
    }
    return LZ_E_OBJ_NOT_FOUND;
}

/*  `used == cap` 不再等于"满"：`room = (cap - used) + free_count`。
 * 这是"预检与真实声明同答案"那条契约在 free-list 下的正确形式。 */
uint32_t lz2_obj_room(const lz2_obj_pool *p)
{
    uint32_t spare;

    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return 0u;
    spare = (p->cap > p->used) ? (p->cap - p->used) : 0u;
    return spare + p->free_count;
}

uint32_t lz2_obj_capacity(const lz2_obj_pool *p)
{
    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return 0u;
    return p->cap;
}

uint32_t lz2_obj_used(const lz2_obj_pool *p)
{
    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return 0u;
    return p->used;
}

lz2_err lz2_obj_declare(const lz2_arena *a, lz2_obj_pool *p,
                        uint32_t const_id, lz2_term type, lz2_term body,
                        int transparent, uint32_t height,
                        uint8_t info_mask, lz2_handle *out)
{
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err e;
    struct lz2_obj_ent *ent;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    /*  被作废的池（加载失败后 magic == 0）必须报 `INTERNAL`，而不是靠 `room` 读 0
     * 去报 `ARENA_FULL`——后者会把"池已作废"误导成"池满了"。 */
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;

    e = decl_validate(a, p, const_id, type, body, transparent);
    if (e != LZ_OK) return e;
    (void)level_names_set(p, const_id, 0u);   /* clear stale name metadata */

    e = create_impl(p, LZ2_OBJ_TYPE_DECL, info_mask, 1, &h);
    if (e != LZ_OK) return e;

    ent = &p->ents[h_idx(h) - 1u];   /*  句柄带世代 */
    ent->cid = const_id;
    ent->ty = (uint32_t)type;
    ent->payload = (uint32_t)body;
    ent->height = height;
    ent->flags = (transparent != 0) ? (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT : 0u;
    /*  record the arena's OWN identity, not a caller-supplied number. */
    ent->epoch = lz2_arena_gen(a);
    ent->arena_id = (uintptr_t)a;

    /*  索引必须在声明时写入；否则索引里的 miss 永远不可信（写路径只能一直扫描）。
     *
     * 四个 cid 写者（declare / load / kind_register / bind_const）共用
     * `idx_insert_cid` 一份实现：各写一遍会各自演化，而它们的差异不会在编译期暴露，
     * 只会在"同一个池按不同路径构造"时表现为不同的查找结果。 */
    idx_insert_cid(p, const_id, h_idx(h));

    *out = h;
    return LZ_OK;
}

lz2_err lz2_obj_decl_type(const lz2_obj_pool *p, uint32_t const_id, lz2_term *out)
{
    const struct lz2_obj_ent *ent = find_cid_c(p, const_id);

    if (out == NULL) return LZ_E_INTERNAL;
    if (ent == NULL || ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    *out = (lz2_term)ent->ty;
    return LZ_OK;
}

lz2_err lz2_obj_decl_body(const lz2_obj_pool *p, uint32_t const_id, lz2_term *out,
                          int *has_body)
{
    const struct lz2_obj_ent *ent = find_cid_c(p, const_id);

    if (out == NULL || has_body == NULL) return LZ_E_INTERNAL;
    if (ent == NULL || ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    *out = (lz2_term)ent->payload;
    *has_body = (ent->payload != 0u) ? 1 : 0;
    return LZ_OK;
}

lz2_err lz2_obj_decl_origin(const lz2_obj_pool *p, uint32_t const_id,
                            const lz2_arena **out_arena, uint32_t *out_gen)
{
    const struct lz2_obj_ent *ent = find_cid_c(p, const_id);

    if (out_arena == NULL || out_gen == NULL) return LZ_E_INTERNAL;
    *out_arena = NULL;
    *out_gen = 0u;
    if (ent == NULL || ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    *out_arena = (const lz2_arena *)ent->arena_id;
    *out_gen = ent->epoch;
    return LZ_OK;
}


int lz2_obj_decl_transparent(const lz2_obj_pool *p, uint32_t const_id)
{
    const struct lz2_obj_ent *ent = find_cid_c(p, const_id);

    if (ent == NULL) return 0;
    return (ent->flags & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) != 0u ? 1 : 0;
}

uint32_t lz2_obj_decl_height(const lz2_obj_pool *p, uint32_t const_id)
{
    const struct lz2_obj_ent *ent = find_cid_c(p, const_id);

    return ent == NULL ? 0u : ent->height;
}

lz2_err lz2_obj_set_decl_level_arity(lz2_obj_pool *p, uint32_t const_id,
                                     uint32_t arity)
{
    struct lz2_obj_ent *ent;
    if (p == NULL) return LZ_E_INTERNAL;
    ent = find_cid((p), const_id);
    if (ent == NULL || ent->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
        ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    ent->level_arity = arity;
    return LZ_OK;
}

lz2_err lz2_obj_decl_level_arity(const lz2_obj_pool *p, uint32_t const_id,
                                 uint32_t *out_arity)
{
    const struct lz2_obj_ent *ent;
    if (out_arity == NULL) return LZ_E_INTERNAL;
    *out_arity = 0u;
    ent = find_cid_c(p, const_id);
    if (ent == NULL || ent->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
        ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    *out_arity = ent->level_arity;
    return LZ_OK;
}

static struct lz2_obj_level_name *level_names_find(struct lz2_obj_pool *p,
                                                   uint32_t cid)
{
    uint32_t i;
    if (p == NULL) return NULL;
    for (i = 0u; i < (uint32_t)LZ2_OBJ_LEVEL_NAMES_CAP; i += 1u) {
        if (p->level_names[i].cid == cid && cid != 0u) {
            return &p->level_names[i];
        }
    }
    return NULL;
}

static lz2_err level_names_set(struct lz2_obj_pool *p, uint32_t cid,
                               uint32_t names)
{
    struct lz2_obj_level_name *m;
    uint32_t i;
    if (p == NULL) return LZ_E_INTERNAL;
    m = level_names_find(p, cid);
    if (names == 0u) {
        if (m != NULL) { m->cid = 0u; m->names = 0u; }
        return LZ_OK;
    }
    if (m != NULL) { m->names = names; return LZ_OK; }
    for (i = 0u; i < (uint32_t)LZ2_OBJ_LEVEL_NAMES_CAP; i += 1u) {
        if (p->level_names[i].cid == 0u) {
            p->level_names[i].cid = cid;
            p->level_names[i].names = names;
            return LZ_OK;
        }
    }
    return LZ_E_ARENA_FULL;
}

lz2_err lz2_obj_set_decl_level_names(lz2_obj_pool *p, uint32_t const_id,
                                     lz2_term names)
{
    struct lz2_obj_ent *ent;
    if (p == NULL) return LZ_E_INTERNAL;
    ent = find_cid((p), const_id);
    if (ent == NULL || ent->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
        ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    return level_names_set(p, const_id, (uint32_t)names);
}

lz2_err lz2_obj_decl_level_names(const lz2_obj_pool *p, uint32_t const_id,
                                 lz2_term *out_names)
{
    const struct lz2_obj_ent *ent;
    const struct lz2_obj_level_name *m;
    if (out_names == NULL) return LZ_E_INTERNAL;
    *out_names = LZ2_TERM_NONE;
    ent = find_cid_c(p, const_id);
    if (ent == NULL || ent->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
        ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    m = level_names_find((struct lz2_obj_pool *)p, const_id);
    if (m == NULL || m->names == 0u) return LZ_E_OBJ_NOT_FOUND;
    *out_names = (lz2_term)m->names;
    return LZ_OK;
}

lz2_err lz2_obj_decl_level_name(const lz2_obj_pool *p, uint32_t const_id,
                                lz2_term *out_name)
{
    return lz2_obj_decl_level_names(p, const_id, out_name);
}

/* ==================================================================== */
/* Recursor metadata                                                   */
/* ==================================================================== */
/*
 * The metadata is an arena term stored in the declaration's EXTENDED term
 * header and marked by LZ2_OBJ_FLAG_RECURSOR.  Encoding it as a term is the
 * compatibility choice: the entry size, the control-block size and the
 * per-entry scale criterion stay unchanged; real CIC term handles inside the
 * metadata are carried by the existing term-id I/O mapping and by an arena
 * clone, exactly like every other term payload.
 *
 *   number n       := Var(n)                     (n is a uint32)
 *   nil            := Const(NIL_TAG)
 *   rule           := Const(RULE_TAG) ci nf rhs rest   (four applications)
 *   metadata       := Const(META_TAG) nparams nmotives nminors nindices
 *                                  nctors n_rules k rules
 *
 * The metadata term is never handed to infer/whnf: it is data, not a type.
 */
#define LZ2_REC_META_TAG 0x5245434Du  /* "RECM" */
#define LZ2_REC_RULE_TAG 0x52554C45u  /* "RULE" */
#define LZ2_REC_NIL_TAG  0x4E494C00u  /* "NIL\0" */

static lz2_err rec_meta_get_num(const lz2_arena *a, lz2_term t, uint32_t *out)
{
    const struct lz2_tnode *n = lz2_get(a, t);
    if (n == NULL || n->tag != (uint8_t)LZ2_T_VAR) return LZ_E_BAD_REF;
    *out = n->a;
    return LZ_OK;
}

/* Parse an application spine whose head is Const(magic) and which has exactly
 * expect arguments.  The arguments are written to argv in application order. */
static lz2_err rec_meta_app(const lz2_arena *a, lz2_term t, lz2_term *argv,
                            uint32_t expect, uint32_t magic)
{
    lz2_term fn = LZ2_TERM_NONE;
    const struct lz2_tnode *fnn;
    int ovf = 0;
    uint32_t n;

    n = lz2_get_app_args(a, t, &fn, argv, expect, &ovf);
    if (ovf || n == LZ2_APP_ARGS_OVERFLOW || n != expect) return LZ_E_BAD_REF;
    fnn = lz2_get(a, fn);
    if (fnn == NULL || fnn->tag != (uint8_t)LZ2_T_CONST || fnn->a != magic)
        return LZ_E_BAD_REF;
    return LZ_OK;
}

static int rec_meta_is_nil(const lz2_arena *a, lz2_term t)
{
    const struct lz2_tnode *n = lz2_get(a, t);
    return n != NULL && n->tag == (uint8_t)LZ2_T_CONST &&
           n->a == (uint32_t)LZ2_REC_NIL_TAG;
}

static lz2_err rec_meta_decode(const lz2_arena *a, lz2_term meta,
                               lz2_recursor_shape *shape, lz2_term *list_out)
{
    lz2_term argv[8];
    uint32_t v[7];
    uint32_t i;
    lz2_err e = rec_meta_app(a, meta, argv, 8u, LZ2_REC_META_TAG);

    if (e != LZ_OK) return e;
    for (i = 0u; i < 7u; i += 1u) {
        e = rec_meta_get_num(a, argv[i], &v[i]);
        if (e != LZ_OK) return e;
    }
    if (v[6] > 1u) return LZ_E_BAD_REF;
    shape->nparams = v[0];
    shape->nmotives = v[1];
    shape->nminors = v[2];
    shape->nindices = v[3];
    shape->nctors = v[4];
    shape->n_rules = v[5];
    shape->k = (uint8_t)v[6];
    *list_out = argv[7];
    return LZ_OK;
}

static lz2_err rec_meta_validate(const lz2_arena *a, lz2_term meta)
{
    lz2_recursor_shape sh;
    lz2_term list = LZ2_TERM_NONE;
    uint32_t seen = 0u, prev = 0u;
    int has_prev = 0;
    lz2_err e = rec_meta_decode(a, meta, &sh, &list);

    if (e != LZ_OK) return e;
    if (sh.n_rules > sh.nctors) return LZ_E_BAD_REF;
    for (;;) {
        lz2_term argv[4];
        uint32_t ci = 0u, nf = 0u;
        lz2_term rhs;

        if (rec_meta_is_nil(a, list)) break;
        if (seen >= sh.n_rules) return LZ_E_BAD_REF;
        e = rec_meta_app(a, list, argv, 4u, LZ2_REC_RULE_TAG);
        if (e != LZ_OK) return e;
        e = rec_meta_get_num(a, argv[0], &ci);
        if (e == LZ_OK) e = rec_meta_get_num(a, argv[1], &nf);
        if (e != LZ_OK) return e;
        (void)nf;
        rhs = argv[2];
        if (rhs == LZ2_TERM_NONE || lz2_get(a, rhs) == NULL) return LZ_E_BAD_REF;
        if (ci >= sh.nctors) return LZ_E_BAD_REF;
        if (has_prev != 0 && ci <= prev) return LZ_E_BAD_REF;
        prev = ci;
        has_prev = 1;
        seen += 1u;
        list = argv[3];
    }
    if (seen != sh.n_rules) return LZ_E_BAD_REF;
    return LZ_OK;
}

static lz2_err rec_meta_app_num(lz2_arena *a, lz2_term t, uint32_t v,
                                lz2_term *out)
{
    lz2_term n = LZ2_TERM_NONE;
    lz2_err e = lz2_var(a, v, &n);
    if (e != LZ_OK) return e;
    return lz2_app(a, t, n, out);
}

static lz2_err rec_meta_build(lz2_arena *a, const lz2_recursor_shape *shape,
                              const lz2_recursor_rule *rules, uint32_t n_rules,
                              lz2_term *out_meta)
{
    lz2_term list = LZ2_TERM_NONE;
    lz2_term t = LZ2_TERM_NONE;
    uint32_t i;
    lz2_err e;

    e = lz2_const(a, LZ2_REC_NIL_TAG, &list);
    if (e != LZ_OK) return e;
    for (i = n_rules; i > 0u; i -= 1u) {
        const lz2_recursor_rule *r = &rules[i - 1u];
        e = lz2_const(a, LZ2_REC_RULE_TAG, &t);
        if (e == LZ_OK) e = rec_meta_app_num(a, t, r->ctor_index, &t);
        if (e == LZ_OK) e = rec_meta_app_num(a, t, r->nfields, &t);
        if (e == LZ_OK) e = lz2_app(a, t, r->rhs, &t);
        if (e == LZ_OK) e = lz2_app(a, t, list, &t);
        if (e != LZ_OK) return e;
        list = t;
    }
    e = lz2_const(a, LZ2_REC_META_TAG, &t);
    if (e == LZ_OK) e = rec_meta_app_num(a, t, shape->nparams, &t);
    if (e == LZ_OK) e = rec_meta_app_num(a, t, shape->nmotives, &t);
    if (e == LZ_OK) e = rec_meta_app_num(a, t, shape->nminors, &t);
    if (e == LZ_OK) e = rec_meta_app_num(a, t, shape->nindices, &t);
    if (e == LZ_OK) e = rec_meta_app_num(a, t, shape->nctors, &t);
    if (e == LZ_OK) e = rec_meta_app_num(a, t, shape->n_rules, &t);
    if (e == LZ_OK) e = rec_meta_app_num(a, t, (uint32_t)shape->k, &t);
    if (e == LZ_OK) e = lz2_app(a, t, list, &t);
    if (e != LZ_OK) return e;
    *out_meta = t;
    return LZ_OK;
}

lz2_err lz2_obj_set_recursor(const lz2_arena *a, lz2_obj_pool *p,
                             uint32_t const_id,
                             const lz2_recursor_shape *shape,
                             const lz2_recursor_rule *rules, uint32_t n_rules)
{
    struct lz2_obj_ent *ent;
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_term meta = LZ2_TERM_NONE;
    uint8_t old_mask;
    uint32_t i;
    lz2_err e;

    if (a == NULL || p == NULL || shape == NULL) return LZ_E_INTERNAL;
    if (n_rules > 0u && rules == NULL) return LZ_E_BAD_REF;
    if (shape->n_rules != n_rules) return LZ_E_BAD_REF;
    if (shape->n_rules > shape->nctors) return LZ_E_BAD_REF;
    if (shape->k > 1u) return LZ_E_BAD_REF;
    for (i = 0u; i < n_rules; i += 1u) {
        if (rules[i].ctor_index >= shape->nctors) return LZ_E_BAD_REF;
        if (i > 0u && rules[i].ctor_index <= rules[i - 1u].ctor_index)
            return LZ_E_BAD_REF;
        if (rules[i].rhs == LZ2_TERM_NONE || lz2_get(a, rules[i].rhs) == NULL)
            return LZ_E_BAD_REF;
    }

    ent = find_cid(p, const_id);
    if (ent == NULL || ent->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
        ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    if (ent->payload != 0u ||
        (ent->flags & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) != 0u)
        return LZ_E_BAD_REF;
    if ((ent->flags & (uint8_t)LZ2_OBJ_FLAG_RECURSOR) != 0u)
        return LZ_E_BAD_REF;            /* install at most once */
    if ((ent->info_mask & (uint8_t)LZ2_OBJ_INFO_EXTENDED) != 0u &&
        ent->info_termv[1] != 0u)
        return LZ_E_BAD_REF;            /* EXTENDED already occupied */

    e = rec_meta_build((lz2_arena *)a, shape, rules, n_rules, &meta);
    if (e != LZ_OK) return e;
    e = lz2_obj_find(p, const_id, &h);
    if (e != LZ_OK) return LZ_E_OBJ_NOT_FOUND;

    old_mask = ent->info_mask;
    ent->info_mask = (uint8_t)(old_mask | (uint8_t)LZ2_OBJ_INFO_EXTENDED);
    e = lz2_obj_set_info_term(a, p, h, (uint8_t)LZ2_OBJ_INFO_EXTENDED, meta);
    if (e != LZ_OK) {
        ent->info_mask = old_mask;
        return e;
    }
    ent = find_cid(p, const_id);
    if (ent == NULL) return LZ_E_INTERNAL;
    ent->flags = (uint8_t)(ent->flags | (uint8_t)LZ2_OBJ_FLAG_RECURSOR);
    return LZ_OK;
}

/* Common locator for the two readers.  Returns the declaration entry's
 * metadata term; the caller validates it. */
static lz2_err rec_meta_locate(const lz2_arena *a, const lz2_obj_pool *p,
                               uint32_t const_id, lz2_term *out_meta)
{
    const struct lz2_obj_ent *ent;

    if (a == NULL || p == NULL || out_meta == NULL) return LZ_E_INTERNAL;
    ent = find_cid_c(p, const_id);
    if (ent == NULL || ent->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
        ent->ty == 0u) return LZ_E_OBJ_NOT_FOUND;
    if ((ent->flags & (uint8_t)LZ2_OBJ_FLAG_RECURSOR) == 0u)
        return LZ_E_OBJ_NOT_FOUND;
    if (ent->payload != 0u ||
        (ent->flags & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) != 0u ||
        (ent->info_mask & (uint8_t)LZ2_OBJ_INFO_EXTENDED) == 0u ||
        ent->info_termv[1] == 0u)
        return LZ_E_BAD_REF;
    *out_meta = (lz2_term)ent->info_termv[1];
    return LZ_OK;
}

lz2_err lz2_obj_decl_recursor(const lz2_arena *a, const lz2_obj_pool *p,
                              uint32_t const_id, lz2_recursor_shape *out_shape)
{
    lz2_term meta = LZ2_TERM_NONE;
    lz2_recursor_shape sh;
    lz2_term list = LZ2_TERM_NONE;
    lz2_err e;

    if (out_shape == NULL) return LZ_E_INTERNAL;
    e = rec_meta_locate(a, p, const_id, &meta);
    if (e != LZ_OK) return e;
    e = rec_meta_validate(a, meta);
    if (e != LZ_OK) return e;
    e = rec_meta_decode(a, meta, &sh, &list);
    if (e != LZ_OK) return e;
    (void)list;
    *out_shape = sh;
    return LZ_OK;
}

lz2_err lz2_obj_decl_recursor_rule(const lz2_arena *a, const lz2_obj_pool *p,
                                   uint32_t const_id, uint32_t ctor_index,
                                   uint32_t *nfields_out, lz2_term *rhs_out)
{
    lz2_term meta = LZ2_TERM_NONE;
    lz2_recursor_shape sh;
    lz2_term list = LZ2_TERM_NONE;
    lz2_err e;

    if (nfields_out == NULL || rhs_out == NULL) return LZ_E_INTERNAL;
    e = rec_meta_locate(a, p, const_id, &meta);
    if (e != LZ_OK) return e;
    e = rec_meta_validate(a, meta);
    if (e != LZ_OK) return e;
    e = rec_meta_decode(a, meta, &sh, &list);
    if (e != LZ_OK) return e;
    if (ctor_index >= sh.nctors) return LZ_E_OBJ_NOT_FOUND;

    for (;;) {
        lz2_term argv[4];
        uint32_t ci = 0u, nf = 0u;

        if (rec_meta_is_nil(a, list)) return LZ_E_OBJ_NOT_FOUND;
        e = rec_meta_app(a, list, argv, 4u, LZ2_REC_RULE_TAG);
        if (e != LZ_OK) return e;
        e = rec_meta_get_num(a, argv[0], &ci);
        if (e == LZ_OK) e = rec_meta_get_num(a, argv[1], &nf);
        if (e != LZ_OK) return e;
        if (ci == ctor_index) {
            *nfields_out = nf;
            *rhs_out = argv[2];
            return LZ_OK;
        }
        list = argv[3];
    }
}

/* ==================================================================== */
/* 可选头的值；名字的定位（`locate`）                                   */
/* ==================================================================== */


/*  密集下标：位位置映射到紧凑的位置。
 * 若直接按位位置（0..7）索引一张 8 槽数组，每个条目都会为从未用到的槽付出存储；
 * 而可选头只有 8 个，其中 6 个是标量、2 个是项；密集排布让条目只付这 8 个槽的钱，
 * 同时不影响"一个头一个槽"这条不变式。 */
static uint32_t scalar_pos(uint8_t bit)
{
    switch (bit) {
    case (uint8_t)LZ2_OBJ_INFO_CREATOR: return 0u;
    case (uint8_t)LZ2_OBJ_INFO_HANDLE:  return 1u;
    case (uint8_t)LZ2_OBJ_INFO_QUOTA:   return 2u;
    case (uint8_t)LZ2_OBJ_INFO_PROCESS: return 3u;
    case (uint8_t)LZ2_OBJ_INFO_AUDIT:   return 4u;
    case (uint8_t)LZ2_OBJ_INFO_PADDING: return 5u;
    default: break;
    }
    return 5u;
}

static uint32_t term_pos(uint8_t bit)
{
    return (bit == (uint8_t)LZ2_OBJ_INFO_NAME) ? 0u : 1u;
}


static int is_term_bit(uint8_t bit)
{
    return bit == (uint8_t)LZ2_OBJ_INFO_NAME ||
           bit == (uint8_t)LZ2_OBJ_INFO_EXTENDED;
}

static int is_single_bit(uint8_t bit)
{
    if (bit == 0u) return 0;
    if ((bit & (uint8_t)(bit - 1u)) != 0u) return 0;
    return (bit & (uint8_t)LZ2_OBJ_INFO_ALL) != 0u;
}

static struct lz2_obj_ent *live_ent(lz2_obj_pool *p, lz2_handle h)
{
    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return NULL;
    if (h == LZ2_HANDLE_NONE || h_idx(h) == 0u || h_idx(h) > p->used) return NULL;
    if (p->ents[h_idx(h) - 1u].gen != (uint16_t)h_gen(h)) return NULL;
    if (p->ents[h_idx(h) - 1u].refcount == 0u) return NULL;
    return &p->ents[h_idx(h) - 1u];
}

static const struct lz2_obj_ent *live_ent_c(const lz2_obj_pool *p, lz2_handle h)
{
    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return NULL;
    if (h == LZ2_HANDLE_NONE || h_idx(h) == 0u || h_idx(h) > p->used) return NULL;
    if (p->ents[h_idx(h) - 1u].gen != (uint16_t)h_gen(h)) return NULL;
    if (p->ents[h_idx(h) - 1u].refcount == 0u) return NULL;
    return &p->ents[h_idx(h) - 1u];
}

lz2_err lz2_obj_set_info_scalar(lz2_obj_pool *p, lz2_handle h, uint8_t bit,
                                uint64_t v)
{
    struct lz2_obj_ent *e;

    if (!is_single_bit(bit)) return LZ_E_BAD_REF;
    if (is_term_bit(bit)) return LZ_E_BAD_REF;
    e = live_ent(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    if ((e->info_mask & bit) == 0u) return LZ_E_OBJ_NOT_FOUND;
    /*  a value above 0xFFFFFFFF is REFUSED (never truncated). */
    if (v > 0xFFFFFFFFull) return LZ_E_BAD_REF;
    e->info_scalar[scalar_pos(bit)] = (uint32_t)v;
    return LZ_OK;
}

lz2_err lz2_obj_get_info_scalar(const lz2_obj_pool *p, lz2_handle h, uint8_t bit,
                                uint64_t *out)
{
    const struct lz2_obj_ent *e;

    if (out == NULL) return LZ_E_INTERNAL;
    if (!is_single_bit(bit)) return LZ_E_BAD_REF;
    if (is_term_bit(bit)) return LZ_E_BAD_REF;
    e = live_ent_c(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    if ((e->info_mask & bit) == 0u) return LZ_E_OBJ_NOT_FOUND;
    *out = (uint64_t)e->info_scalar[scalar_pos(bit)];   /*  zero-extended */
    return LZ_OK;
}

lz2_err lz2_obj_set_info_term(const lz2_arena *a, lz2_obj_pool *p,
                              lz2_handle h, uint8_t bit, lz2_term t)
{
    struct lz2_obj_ent *e;

    if (!is_single_bit(bit)) return LZ_E_BAD_REF;
    if (!is_term_bit(bit)) return LZ_E_BAD_REF;
    if (t == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    /* 项句柄必须存在：`lz2_get` 是 arena 的权威查询。 */
    if (a == NULL) return LZ_E_INTERNAL;
    if (lz2_get(a, t) == NULL) return LZ_E_BAD_REF;
    e = live_ent(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    if ((e->info_mask & bit) == 0u) return LZ_E_OBJ_NOT_FOUND;
    /*  存进条目的项必须来自当前这个 arena 的这个世代。
     * 否则一次 `lz2_arena_init` 会让已存的句柄静默指向另一个项——编号在同一
     * arena 里被重新使用，持有者无法察觉；在那一步之后，`set_name` 的判决随之
     * 翻转，名字的唯一性静默失效。
     *
     * "纯 `create` 的条目可以豁免"是错的。`create(p, NAME, ...)` 造出对象后，
     * `set_info_term(a, p, h, NAME, Sort(5))` 已经把来自 arena `a` 的项写进条目，
     * 从那一刻起这个条目就有 arena 可比了："从来没记录过"与"从来没存过项"是两件事。
     * 若整条跳过守卫，re-init 之后 `get_info_term` 会返 OK 并给出一个已不属于该
     * 世代的句柄（实测 out=1，指向 re-init 之后的另一个项）；同一场景走 `declare`
     * 则正确返回 `LZ_E_BAD_REF`。
     *
     * ⇒ 写入项的同时记录 `(arena_id, epoch)`（下面的两行），使本函数、
     * `get_info_term` 与 `locate` 三个读取点共用同一条守卫，而不必各自维护判断。
     *
     *  后果（有意）：已存了 A 世代名字的对象，若再用 B 世代或别的 arena 去 set，
     * 会被这条守卫拒成 `LZ_E_BAD_REF`。项句柄是 arena 相对的，这里没有别的正确答案。 */
    if (e->arena_id != 0u &&
        (e->arena_id != (uintptr_t)a || e->epoch != lz2_arena_gen(a))) {
        return LZ_E_BAD_REF;
    }
    if (bit == (uint8_t)LZ2_OBJ_INFO_NAME) {
        uint32_t nh = 0u;

        if (e->name_hash != 0u) {
            obj_name_remove(p, e->name_hash, (uint32_t)(e - p->ents) + 1u);
        }
        e->name_hash = obj_name_hash(a, t, &nh) ? nh : 0u;
        obj_name_insert(p, e->name_hash, (uint32_t)(e - p->ents) + 1u);
    }
    /*  把项的 arena 身份与项一起记下：否则 `create` 出来的对象在 `lz2_arena_init`
     * 之后会静默指向另一个项——上面那条守卫对 `arena_id == 0` 的条目是跳过的。 */
    e->arena_id = (uintptr_t)a;
    e->epoch = lz2_arena_gen(a);
    e->info_termv[term_pos(bit)] = (uint32_t)t;
    return LZ_OK;
}

lz2_err lz2_obj_get_info_term(const lz2_arena *a, const lz2_obj_pool *p,
                              lz2_handle h, uint8_t bit, lz2_term *out)
{
    const struct lz2_obj_ent *e;

    if (out == NULL) return LZ_E_INTERNAL;
    if (a == NULL) return LZ_E_INTERNAL;   /* 不能验 ⇒ 不回答 */
    if (!is_single_bit(bit)) return LZ_E_BAD_REF;
    if (!is_term_bit(bit)) return LZ_E_BAD_REF;
    e = live_ent_c(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    if ((e->info_mask & bit) == 0u) return LZ_E_OBJ_NOT_FOUND;
    if (e->info_termv[term_pos(bit)] == 0u) return LZ_E_OBJ_NOT_FOUND;
    /*  世代不对 ⇒ 存着的那个句柄不是当年写进去的项：在另一个世代里它可能指向
     * 完全无关的东西。宁报错，不给错。 */
    if (e->arena_id != 0u &&
        (e->arena_id != (uintptr_t)a || e->epoch != lz2_arena_gen(a))) {
        return LZ_E_BAD_REF;
    }
    /*  存储的句柄已不存在 ⇒ 报错，不当作没有这个头：`OBJ_NOT_FOUND` 会让调用者
     * 以为头未设置，而真正的问题是它指向的项已经不在了。 */
    if (lz2_get(a, (lz2_term)e->info_termv[term_pos(bit)]) == NULL) {
        return LZ_E_BAD_REF;
    }
    *out = (lz2_term)e->info_termv[term_pos(bit)];
    return LZ_OK;
}

/*  名字定位的代价判定用 `term.c` 的 `lz2_struct_size_bounded`：有界节点计数，
 * 预算耗尽即返 0（"不可靠"）。
 *
 * 它必须与 `struct_eq` 共用同一份实现，因为两种偏离都会让"名字唯一"静默失效：
 *
 *   1. 若计数只加表长而不递归表元素，计出的数就不是 `struct_eq` 工作量的上界：
 *      2048 元的一张表计作 2050，而 `struct_eq` 已在槽栈上放弃并返 0 ⇒
 *      "小到可以信"的判断失效 ⇒ 重名被放行。
 *   2. 若改用递归实现，1024 个节点需要约 160 KB 的 C 栈；一个自指的 `Fix` 别名
 *      只有 5 个节点，却足以把深度打满 ⇒ 在 64 KB 的工作线程栈上直接栈溢出。
 *      "主栈够大"是契约，不是保证。
 *
 * 共享实现用显式栈，容量即预算（预算本身就是"不可信"的阈值）：栈溢出 ⇒ 返 0
 * （不可靠 ⇒ 按冲突处理），而死循环不可能——每一轮必定弹出一个栈元素并计入一个节点。 */


/*  单个候选的判定。每个分支对应一种必须忽略的状态：
 * 死条目 / 自己 / 无 NAME 位 / NAME 值为 0 ⇒ 不是候选；
 * 世代不符 ⇒ 名字不属于当前 arena；
 * 已存 NAME 悬空 ⇒ `BAD_REF`——那是库自身的不一致，不能当作"无冲突"；
 * 结构相等 ⇒ 冲突；
 * 两侧都不可计数 ⇒ 保守当作冲突，此时 `struct_eq` 也无法可靠地判定不相等。
 * 方向是刻意选的：把"算不出"当成"不冲突"，重名就会被静默接受，而此后的定位结果
 * 将取决于遍历顺序。 */
static lz2_err locate_cand(const lz2_arena *a, uint32_t idx,
                           const struct lz2_obj_ent *e, lz2_term name, int name_counted,
                           lz2_handle self, int *hit, lz2_handle *out_conflict)
{
    lz2_handle h = h_make((uint32_t)e->gen, idx + 1u);
    uint32_t n_other = 0u;

    if (e->refcount == 0u) return LZ_OK;
    if (self != LZ2_HANDLE_NONE && self == h) return LZ_OK;
    if ((e->info_mask & (uint8_t)LZ2_OBJ_INFO_NAME) == 0u) return LZ_OK;
    if (e->info_termv[term_pos((uint8_t)LZ2_OBJ_INFO_NAME)] == 0u) return LZ_OK;
    if (e->arena_id != 0u &&
        (e->arena_id != (uintptr_t)a || e->epoch != lz2_arena_gen(a))) {
        return LZ_OK;
    }
    if (lz2_get(a, (lz2_term)e->info_termv[term_pos((uint8_t)LZ2_OBJ_INFO_NAME)]) == NULL) {
        return LZ_E_BAD_REF;
    }
    if (lz2_struct_eq(a, (lz2_term)e->info_termv[term_pos((uint8_t)LZ2_OBJ_INFO_NAME)], name) != 0) {
        *out_conflict = h;
        *hit = 1;
        return LZ_OK;
    }
    if (!name_counted) {
        if (!lz2_struct_size_bounded(a,
                                (lz2_term)e->info_termv[term_pos((uint8_t)LZ2_OBJ_INFO_NAME)],
                                LZ2_OBJ_LOCATE_NODES, &n_other)) {
            *out_conflict = h;
            *hit = 1;
            return LZ_OK;
        }
        return LZ_OK;
    }
    if (!lz2_struct_size_bounded(a,
                            (lz2_term)e->info_termv[term_pos((uint8_t)LZ2_OBJ_INFO_NAME)],
                            LZ2_OBJ_LOCATE_NODES, &n_other)) {
        return LZ_OK;
    }
    (void)n_other;
    return LZ_OK;
}

lz2_err lz2_obj_locate(const lz2_arena *a, const lz2_obj_pool *p, lz2_term name,
                       lz2_handle self, lz2_handle *out_conflict)
{
    uint32_t i;
    uint32_t n_name = 0u;
    int name_counted;
    int hit = 0;

    if (out_conflict == NULL) return LZ_E_INTERNAL;
    *out_conflict = LZ2_HANDLE_NONE;
    if (name == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    /* 空对象层 ⇒ 无冲突，且不需要 arena。 */
    if (p == NULL) return LZ_OK;
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (a == NULL) return LZ_E_INTERNAL;

    name_counted = lz2_struct_size_bounded(a, name, LZ2_OBJ_LOCATE_NODES, &n_name);

    /*  沿哈希链走。结构相等的名字必定同哈希 ⇒ 不同哈希的条目不可能冲突。
     * 代价从"每次调用扫 O(活条目)"降为"只走该哈希的链"。不可哈希的名字
     * （它不在表里）回退全扫：此时哈希给不出任何可用信息，而"不可哈希"本身
     * 是合法状态。 */
    {
        uint32_t nh = 0u;

        if (obj_name_hash(a, name, &nh) && nh != 0u) {
            uint32_t ic = obj_idx_cap(p->cap);
            uint32_t mask = ic - 1u;
            uint32_t at = nh & mask;
            uint32_t step;

            for (step = 0u; step < ic; step += 1u) {
                uint32_t *k = obj_name_key(p);

                if (k[at] == 0u) return LZ_OK;
                if (k[at] == nh) {
                    uint32_t cur = obj_name_slot(p)[at];

                    while (cur != 0u && cur <= p->used) {
                        lz2_err le = locate_cand(a, cur - 1u, &p->ents[cur - 1u], name,
                                                 name_counted, self, &hit, out_conflict);

                        if (le != LZ_OK) return le;
                        if (hit) return LZ_OK;
                        cur = p->ents[cur - 1u].name_next;
                    }
                    return LZ_OK;
                }
                at = (at + 1u) & mask;
            }
            return LZ_OK;
        }
    }

    for (i = 0u; i < p->used; i += 1u) {
        lz2_err le = locate_cand(a, i, &p->ents[i], name, name_counted, self, &hit,
                                 out_conflict);

        if (le != LZ_OK) return le;
        if (hit) return LZ_OK;
    }
    return LZ_OK;
}

/* ==================================================================== */
/* 类型与实例的二分                                                     */
/* ==================================================================== */

lz2_err lz2_obj_create_type(lz2_obj_pool *p, uint8_t info_mask, lz2_handle *out)
{
    return lz2_obj_create(p, LZ2_OBJ_TYPE_META, info_mask, out);
}

/* 公开入口：不允许保留值（`allow_reserved = 0`）。 */
lz2_err lz2_obj_create(lz2_obj_pool *p, uint32_t type_id, uint8_t info_mask,
                       lz2_handle *out)
{
    return create_impl(p, type_id, info_mask, 0, out);
}

int lz2_obj_is_type(const lz2_obj_pool *p, lz2_handle h)
{
    const struct lz2_obj_ent *e = live_ent_c(p, h);

    if (e == NULL) return 0;
    return e->type_id == LZ2_OBJ_TYPE_META ? 1 : 0;
}

/*  `is_record` 这个名字会被读成"CIC 的 record 类型"，而它问的是"登记记录"
 * （`cid != 0` 的那一类，BIND 也算）。误读的代价是前端会去找并不存在的
 * "记录字段读写"API——记录的内容就在 `cid` 与 `payload` 里，没有别的字段层。
 *
 * ⇒ 另给一个名字正确的别名（纯加性：旧名保留，契约不变）。 */
int lz2_obj_is_registry_record(const lz2_obj_pool *p, lz2_handle h)
{
    return lz2_obj_is_record(p, h);
}

int lz2_obj_is_record(const lz2_obj_pool *p, lz2_handle h)
{
    const struct lz2_obj_ent *e = live_ent_c(p, h);

    if (e == NULL) return 0;
    /*  a registry/declaration record is exactly "has a cid". */
    return e->cid != 0u ? 1 : 0;
}

int lz2_obj_is_instance(const lz2_obj_pool *p, lz2_handle h)
{
    const struct lz2_obj_ent *e = live_ent_c(p, h);

    if (e == NULL) return 0;
    /*  二分是"`type_id == META` ⇒ 类型，否则 ⇒ 实例"（`obj.h` 的表述）。若改用
     * `meta != 0` 代表"已绑定"，普通对象就既非类型也非实例——一个第三态，二分
     * 本身随之失效。
     *
     * 活对象有三种：类型（META）、实例（普通对象）、登记/声明记录（`cid != 0`）。
     * 只有普通对象才是实例——否则登记记录会被当成可绑定的实例，于是同一槽同时
     * 承载"被登记"与"被当作某种类型的实例"两件事。 */
    if (e->type_id == LZ2_OBJ_TYPE_META) return 0;
    return e->cid == 0u ? 1 : 0;
}

lz2_err lz2_obj_instance_type(const lz2_obj_pool *p, lz2_handle h,
                              lz2_handle *out)
{
    const struct lz2_obj_ent *e = live_ent_c(p, h);

    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    if (e == NULL) return LZ_E_BAD_REF;
    if (e->meta == 0u) return LZ_E_OBJ_NOT_FOUND;
    /*  不得把一个已死的类型句柄当答案返回：`unref` 分不清"创建者的引用"与"实例的
     * 引用"，一次越权的 `unref` 能把类型弄死而实例仍在 ⇒ 必须当场验。 */
    if (h_idx((lz2_handle)e->meta) == 0u ||
        h_idx((lz2_handle)e->meta) > p->used) return LZ_E_BAD_REF;
    if (p->ents[h_idx((lz2_handle)e->meta) - 1u].gen !=
        (uint16_t)h_gen((lz2_handle)e->meta)) return LZ_E_BAD_REF;
    if (p->ents[h_idx((lz2_handle)e->meta) - 1u].refcount == 0u) return LZ_E_BAD_REF;
    if (p->ents[h_idx((lz2_handle)e->meta) - 1u].type_id != LZ2_OBJ_TYPE_META) {
        return LZ_E_BAD_REF;
    }
    *out = (lz2_handle)e->meta;
    return LZ_OK;
}

lz2_err lz2_obj_bind_instance(lz2_obj_pool *p, lz2_handle inst,
                              lz2_handle type_obj)
{
    struct lz2_obj_ent *ei;
    struct lz2_obj_ent *et;

    if (p == NULL) return LZ_E_INTERNAL;
    ei = live_ent(p, inst);
    if (ei == NULL) return LZ_E_BAD_REF;
    et = live_ent(p, type_obj);
    if (et == NULL) return LZ_E_BAD_REF;

    /*  自指检查放在最前。它的结果与下面两个类型检查重复——非类型自指会被
     * "target 不是类型"拒，类型自指会被"`inst` 是类型"拒——所以它不是一条独立
     * 规则，也没有判据能区分"有没有它"。前移只是让它成为第一位判据（可读性、
     * 早退），不声称它修掉了某个缺陷。 */
    if (inst == type_obj) return LZ_E_BAD_REF;
    /*  实例必须是普通对象。DECL/BIND 是保留形状，它们不能又变成某个对象类型的
     * 实例：那会把"被登记"和"是某类型的实例"叠在同一个槽上。 */
    if (ei->cid != 0u) return LZ_E_BAD_REF;
    if (ei->type_id == LZ2_OBJ_TYPE_BIND ||
        ei->type_id == LZ2_OBJ_TYPE_DECL) {
        return LZ_E_BAD_REF;
    }
    if (et->type_id != LZ2_OBJ_TYPE_META) return LZ_E_BAD_REF;
    if (ei->type_id == LZ2_OBJ_TYPE_META) return LZ_E_BAD_REF;
    if (ei->meta != 0u) return LZ_E_BAD_REF;
    if (et->refcount >= UINT32_MAX) return LZ_E_ARENA_FULL;

    et->refcount += 1u;
    ei->meta = (uint32_t)type_obj;
    return LZ_OK;
}

/* ==================================================================== */
/* 序列化：只序列化对象表，项的身份由调用者提供                          */
/* ==================================================================== */
/*
 * ## 为什么分层成这样
 *
 * 对象表（cid → type / body / height / name）是可搬运的；而项住在 arena 里，不属于
 * 本模块。⇒ 本模块只序列化表，项的身份由调用者提供（`term_id` / `term_of`）。
 * 这与已有分层一致，也避开了"把 arena 的布局也写进文件"那个更大的工程；代价是
 * 表不能脱离 arena 单独复原——读回时必须有一个能把这些 id 译回项的 arena。
 *
 * ## 字节流（版本化，全小端，每字段 4 字节）
 *
 *     magic "LZ2O" | version | cap | used | live | n_entries | retired_mask
 *     per entry: cid | type_id | ty(term id) | payload(term id 或 0) | height
 *                | flags_and_mask | epoch | meta | 6 x scalar | 2 x term id
 *
 * ## 外部不可信
 *
 * 加载器对每一个字段取证：魔数、版本、`n_entries <= used <= cap`、条目计数与
 * `live` 一致、cid 非 0 且不重复、term id 必须能译回真项、退役位只在合法域内。
 * 缺少其中任何一条，一条被篡改的流就能造出要到 `invariant` 才发现的形状。
 * 读失败 ⇒ 返回具名错误；池在半途失败后作废，需重新 `pool_init`。
 */

#define LZ2_OBJ_IO_MAGIC 0x4F325A4Cu   /* "LZ2O"，小端 */
/*  版本号随字节流的每一次不兼容改动递增：多一个字段、换一种字段编码，都要抬它。
 * `retired_mask` 加入时必须变版本——退役集是表状态，旧流里没有它，读入后同号
 * 可以重新注册，那是一次静默的语义强化，而不是取一个缺省值就能补上的东西。
 * 旧版本的流由版本比对具名拒绝（`LZ_E_BAD_REF`），而不是被误读。 */
#define LZ2_OBJ_IO_VERSION 5u
#define LZ2_OBJ_IO_VERSION_V6 6u

static int io_put(const lz2_obj_io *io, uint32_t v)
{
    unsigned char b[4];

    if (io == NULL || io->write == NULL) return 0;
    b[0] = (unsigned char)(v & 0xFFFu);
    b[1] = (unsigned char)((v >> 8) & 0xFFFu);
    b[2] = (unsigned char)((v >> 16) & 0xFFFu);
    b[3] = (unsigned char)((v >> 24) & 0xFFFu);
    return io->write(io->ctx, b, 4u) == 4;
}

static int io_get(const lz2_obj_io *io, uint32_t *out)
{
    unsigned char b[4];

    if (io == NULL || io->read == NULL || out == NULL) return 0;
    if (io->read(io->ctx, b, 4u) != 4) return 0;
    *out = (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) |
           ((uint32_t)b[3] << 24);
    return 1;
}

/*  只读转储。只度量、不修改 —— 池是 `const`，回调不能反向改它。 */
lz2_err lz2_obj_survey(const lz2_obj_pool *p, lz2_obj_survey_cb cb, void *ctx,
                       uint32_t *out_live, uint32_t *out_anomalies)
{
    uint32_t i, live = 0u, anomalies = 0u;

    if (p == NULL) return LZ_E_INTERNAL;
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (out_live != NULL) *out_live = 0u;
    if (out_anomalies != NULL) *out_anomalies = 0u;

    for (i = 0u; i < p->cap; i += 1u) {
        const struct lz2_obj_ent *e = &p->ents[i];
        lz2_obj_survey_rec rec;

        if (slot_is_free(e)) {
            continue;                    /*  the invariant's own definition, shared */
        }
        rec.slot = i + 1u;
        rec.cid = e->cid;
        rec.type_id = e->type_id;
        rec.refcount = e->refcount;
        rec.handle_count = (uint32_t)e->handle_count;
        rec.meta = e->meta;
        rec.info_mask = e->info_mask;
        rec.flags = e->flags;
        rec.anomalous = (e->refcount == 0u && e->handle_count > 0u) ? 1 : 0;
        live += 1u;
        if (rec.anomalous != 0) anomalies += 1u;
        if (cb != NULL) cb(ctx, &rec);
    }
    if (out_live != NULL) *out_live = live;
    if (out_anomalies != NULL) *out_anomalies = anomalies;
    return LZ_OK;
}

lz2_err lz2_obj_save(const lz2_obj_pool *p, const lz2_obj_io *io)
{
    uint32_t i;
    uint32_t n_live = 0u;
    int need_v5 = 0;
    int need_v6 = 0;

    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (io == NULL || io->write == NULL || io->term_id == NULL) return LZ_E_INTERNAL;

    for (i = 0u; i < p->used; i += 1u) {
        if (p->ents[i].refcount == 0u) continue;
        n_live += 1u;
        /*  流只承载声明。
         * 类型对象（`cid == 0`）与常量绑定无法用这个格式表达——它们靠 `meta` / `payload`
         * 相互引用，而流里没有"对象之间的引用"这一概念。静默丢弃它们会让读回的表
         * 少几个活对象，而调用者无从得知。宁报错不给错：直接拒绝保存。 */
        if (p->ents[i].type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
            p->ents[i].cid == 0u) {
            return LZ_E_BAD_REF;
        }
        if ((p->ents[i].flags & (uint8_t)LZ2_OBJ_FLAG_RECURSOR) != 0u)
            need_v6 = 1;
        {
            const struct lz2_obj_level_name *lm =
                level_names_find((struct lz2_obj_pool *)(uintptr_t)p,
                                 p->ents[i].cid);
            if (p->ents[i].level_arity != 0u ||
                (lm != NULL && lm->names != 0u)) {
                need_v5 = 1;
            }
        }
    }
    /* Version 6 has the same layout as version 5; it is the marker that makes
     * the recursor flag (bit 7) legal in the flags word.  Level metadata is
     * still appended per entry, so any v6 stream uses the v5 encoding too. */
    if (need_v6) need_v5 = 1;
    if (!io_put(io, LZ2_OBJ_IO_MAGIC)) return LZ_E_INTERNAL;
    if (!io_put(io, need_v6 ? LZ2_OBJ_IO_VERSION_V6
                            : (need_v5 ? LZ2_OBJ_IO_VERSION : 4u)))
        return LZ_E_INTERNAL;
    if (!io_put(io, p->cap)) return LZ_E_INTERNAL;
    if (!io_put(io, p->used)) return LZ_E_INTERNAL;
    if (!io_put(io, p->live)) return LZ_E_INTERNAL;
    if (!io_put(io, n_live)) return LZ_E_INTERNAL;
    if (!io_put(io, p->retired_mask)) return LZ_E_INTERNAL;

    for (i = 0u; i < p->used; i += 1u) {
        const struct lz2_obj_ent *e = &p->ents[i];
        uint32_t tid = 0u;
        uint32_t xid = 0u;
        uint32_t k;

        if (e->refcount == 0u) continue;
        if (!io_put(io, e->cid)) return LZ_E_INTERNAL;
        if (!io_put(io, e->type_id)) return LZ_E_INTERNAL;
        /*  ty 与 payload 以 term id 出流，与下面的 info_termv 同一种编码。
         * 若写成原始 arena 句柄，载入到另一个 arena 时就会静默绑错项——实测声明的
         * `Sort 1` 读回成了 `Sort 7`，而 `load` 返 OK。 */
        if (io->term_id(io->ctx, (lz2_term)e->ty, &tid) != 0 || tid == 0u) return LZ_E_BAD_REF;
        if (!io_put(io, tid)) return LZ_E_INTERNAL;
        if (e->payload == 0u) {
            if (!io_put(io, 0u)) return LZ_E_INTERNAL;
        } else {
            if (io->term_id(io->ctx, (lz2_term)e->payload, &xid) != 0 || xid == 0u) {
                return LZ_E_BAD_REF;
            }
            if (!io_put(io, xid)) return LZ_E_INTERNAL;
        }
        if (!io_put(io, e->height)) return LZ_E_INTERNAL;
        if (!io_put(io, ((uint32_t)e->info_mask << 8) | (uint32_t)e->flags)) {
            return LZ_E_INTERNAL;
        }
        if (!io_put(io, e->epoch)) return LZ_E_INTERNAL;
        if (!io_put(io, e->meta)) return LZ_E_INTERNAL;
        for (k = 0u; k < 6u; k += 1u) {
            if (!io_put(io, e->info_scalar[k])) return LZ_E_INTERNAL;
        }
        for (k = 0u; k < 2u; k += 1u) {
            if (e->info_termv[k] == 0u) {
                if (!io_put(io, 0u)) return LZ_E_INTERNAL;
            } else {
                if (io->term_id(io->ctx, (lz2_term)e->info_termv[k], &tid) != 0 ||
                    tid == 0u) {
                    return LZ_E_BAD_REF;
                }
                if (!io_put(io, tid)) return LZ_E_INTERNAL;
            }
        }
        /* P4 metadata, appended only in the version-5 encoding. */
        if (need_v5) {
            const struct lz2_obj_level_name *lm =
                level_names_find((struct lz2_obj_pool *)(uintptr_t)p, e->cid);
            if (!io_put(io, e->level_arity)) return LZ_E_INTERNAL;
            if (lm == NULL || lm->names == 0u) {
                if (!io_put(io, 0u)) return LZ_E_INTERNAL;
            } else {
                if (io->term_id(io->ctx, (lz2_term)lm->names, &tid) != 0 ||
                    tid == 0u) return LZ_E_BAD_REF;
                if (!io_put(io, tid)) return LZ_E_INTERNAL;
            }
        }
    }
    return LZ_OK;
}

static lz2_err load_body(lz2_obj_pool *p, const lz2_obj_io *io)
{
    uint32_t magic = 0u;
    uint32_t version = 0u;
    uint32_t cap = 0u;
    uint32_t used = 0u;
    uint32_t live = 0u;
    uint32_t n_entries = 0u;
    uint32_t i;
    uint32_t gen_now;

    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (io == NULL || io->read == NULL || io->term_of == NULL || io->arena == NULL) {
        return LZ_E_INTERNAL;
    }
    /*  合并从未被建模 ⇒ 只允许载入空池。 */
    if (p->live != 0u || p->used != 0u) return LZ_E_BAD_REF;

    if (!io_get(io, &magic) || magic != LZ2_OBJ_IO_MAGIC) return LZ_E_BAD_REF;
    if (!io_get(io, &version) ||
        (version != 4u && version != LZ2_OBJ_IO_VERSION &&
         version != LZ2_OBJ_IO_VERSION_V6)) {
        return LZ_E_BAD_REF;
    }
    if (!io_get(io, &cap) || !io_get(io, &used) || !io_get(io, &live)) return LZ_E_BAD_REF;
    if (!io_get(io, &n_entries)) return LZ_E_BAD_REF;
    if (cap != p->cap || used > p->cap || n_entries > used || live > n_entries) {
        return LZ_E_BAD_REF;
    }
    if (n_entries != live) return LZ_E_BAD_REF;
    {
        /*  退役集必须被读回并**取证**：
         * 只允许位在 `[0, LZ2_KIND_LAST]` 范围内（越界位是损坏的流）。 */
        uint32_t retired = 0u;
        uint32_t legal = (1u << ((uint32_t)LZ2_KIND_LAST + 1u)) - 1u;

        if (!io_get(io, &retired)) return LZ_E_BAD_REF;
        if ((retired & ~legal) != 0u) return LZ_E_BAD_REF;
        p->retired_mask = retired;
    }

    gen_now = lz2_arena_gen(io->arena);

    for (i = 0u; i < n_entries; i += 1u) {
        uint32_t cid = 0u, type_id = 0u, ty = 0u, payload = 0u, height = 0u;
        uint32_t flags_and_mask = 0u, epoch = 0u, meta = 0u;
        uint8_t mask;
        uint8_t fl;
        struct lz2_obj_ent *e;
        lz2_handle h = LZ2_HANDLE_NONE;
        uint32_t k;
        uint32_t ty_id = 0u;      /*  term ids, not handles */
        uint32_t payload_id = 0u;
        lz2_err rc;

        if (!io_get(io, &cid) || !io_get(io, &type_id) || !io_get(io, &ty_id) ||
            !io_get(io, &payload_id) || !io_get(io, &height) ||
            !io_get(io, &flags_and_mask) || !io_get(io, &epoch) || !io_get(io, &meta)) {
            return LZ_E_BAD_REF;
        }
        mask = (uint8_t)(flags_and_mask >> 8);
        fl = (uint8_t)(flags_and_mask & 0xFFFu);

        /* ----  与 `decl_validate` 同强度的取证 ---- */
        /*  流里的 cid 不得是索引的墓碑哨兵。
         * 写路径（`declare` / `bind_const`）拒绝它；若加载器只查 `cid == 0`，一条
         * 带 cid = 0xFFFFFFFF 的流就会造出一条 `find` 永远找不到的活声明，而这个
         * 中毒状态还能再被存出去。读写两侧必须是同一条规则。 */
        if (cid == 0u || cid == LZ2_IDX_TOMB) return LZ_E_BAD_REF;
        if (type_id != (uint32_t)LZ2_OBJ_TYPE_DECL) return LZ_E_BAD_REF;  /* 表里只存声明 */
        /*  这两个字段以 term id 出流 ⇒ 必须翻译，并且对**翻译之后**的项做存在性
         * 检查：那才是调用者 arena 里真正持有的东西。对 id 本身检查证明不了任何事。 */
        if (ty_id == 0u) return LZ_E_BAD_REF;
        {
            lz2_term t_ty = LZ2_TERM_NONE;
            lz2_term t_pl = LZ2_TERM_NONE;

            if (io->term_of(io->ctx, ty_id, &t_ty) != 0 || t_ty == LZ2_TERM_NONE) return LZ_E_BAD_REF;
            if (lz2_get(io->arena, t_ty) == NULL) return LZ_E_BAD_REF;
            if (payload_id != 0u) {
                if (io->term_of(io->ctx, payload_id, &t_pl) != 0 || t_pl == LZ2_TERM_NONE) {
                    return LZ_E_BAD_REF;
                }
                if (lz2_get(io->arena, t_pl) == NULL) return LZ_E_BAD_REF;
            }
            ty = (uint32_t)t_ty;
            payload = (uint32_t)t_pl;
        }
        if (payload == 0u && (fl & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) != 0u) {
            return LZ_E_BAD_REF;                      /* 无体却声称可展开 */
        }
        if (meta != 0u) return LZ_E_BAD_REF;           /* 声明不得带 meta */
        /* bit 7 (recursor metadata) is legal only in version 6. */
        if ((fl & (uint8_t)LZ2_OBJ_FLAG_RECURSOR) != 0u &&
            version < LZ2_OBJ_IO_VERSION_V6) {
            return LZ_E_BAD_REF;
        }
        /*  流里的 `mod` / `kind` 也要做域检查。只查 bit 7 是不够的：`mod=3`、
         * `kind=15` 会被原样装进来，而写路径会拒绝它们——于是同一个池按"直接构造"
         * 与"从流读入"两条路径可以到达不同的状态集合。 */
        if ((((uint32_t)fl & 0x06u) >> 1) > 2u) return LZ_E_BAD_REF;
        if ((((uint32_t)fl & 0x78u) >> 3) > (uint32_t)LZ2_KIND_LAST) return LZ_E_BAD_REF;
        /*  流里的 `epoch` 是信息，不是可搬运性的闸门。
         *
         * 它记的是**源** arena 在声明时的世代。若要求 `epoch == gen_now`，一个被
         * 复用过的源 arena（gen=2）产出的流就永远装不进任何新进程（新 arena 一律
         * gen=1）⇒ "编译一次、多次加载"在那种情形下永久失败（实测 17 条 `BAD_REF`）。
         *
         * 而且这条检查已经保护不了任何东西：`ty` / `payload` / `info_termv` 都以
         * term id 传输，由调用者的 `term_of` 解析进载入侧的 arena——源世代与那些项
         * 无关。因此载入条目属于载入侧 arena 的当前世代，盖章 `gen_now` 才是对的
         * （读者用 `arena_id` + `epoch` 做陈旧检查，章盖错了会把刚载入的条目判成陈旧）。
         * 流里的 `epoch` 保留作诊断信息。 */
        (void)epoch;
        if (find_cid(p, cid) != NULL) return LZ_E_BAD_REF;   /* 重复 cid */

        /*  `create_impl` 让每个条目从 refcount = 1 开始，而句柄与引用计数都不入流：
         * 载入得到的是一张新表，其中每条声明各持一个引用。于是源侧 refcount 为 3 的
         * 条目读回来是 1。这一点写在 `obj.h` 里，而不是留作隐含行为——实测 768 条
         * 声明中有 256 条恰好在这里不同。 */
        rc = create_impl(p, LZ2_OBJ_TYPE_DECL, mask, 1, &h);
        if (rc != LZ_OK) return rc;
        e = &p->ents[h_idx(h) - 1u];
        e->cid = cid;
        e->type_id = type_id;
        e->ty = ty;
        e->payload = payload;
        e->height = height;
        e->flags = fl;
        e->info_mask = mask;
        e->epoch = gen_now;            /*  the entry belongs to the LOADING arena's generation */
        e->arena_id = (uintptr_t)io->arena;           /* 条目属于载入侧的 arena */
        /*  流里的 `kind` 位不能只是一个数字。
         * 若直接 `e->flags = fl`，`load` 刚返回 `invariant` 就报 255（未注册的 kind）；
         * 而且删一条声明就能把那个 KindType 杀掉，重注册之后投影静默换行。
         * ⇒ 与 `set_decl_kind` 同规则：必须已注册、必须是 KIND，并且为它增加一次引用。
         *
         * 注意本路径加的是 `refcount`，而 `set_decl_kind` 加的是 `kind_pin`：两处记账
         * 不同，改动其中一处时必须同时检查另一处。 */
        {
            uint32_t kk = (((uint32_t)fl) & 0x78u) >> 3;

            if (kk != 0u) {
                lz2_handle kh = LZ2_HANDLE_NONE;
                const struct lz2_obj_ent *ke;

                if (lz2_obj_find(p, kk, &kh) != LZ_OK) return LZ_E_OBJ_NOT_FOUND;
                ke = ent_get(p, kh);
                if (ke == NULL || ke->type_id != (uint32_t)LZ2_OBJ_TYPE_KIND) {
                    return LZ_E_OBJ_NOT_FOUND;
                }
                if (lz2_obj_ref(p, kh) != LZ_OK) return LZ_E_BAD_REF;
            }
        }
        e->meta = 0u;
        for (k = 0u; k < 6u; k += 1u) {
            uint32_t sv = 0u;

            if (!io_get(io, &sv)) return LZ_E_BAD_REF;
            /*  与项通道同一条规则——掩码位不在时值必须为 0，否则 `load` 成功而
             * `invariant` 报 `INTERNAL`（实测 scalar[0]=99 而 mask=0）。 */
            if ((mask & g_scalar_bits[k]) == 0u && sv != 0u) return LZ_E_BAD_REF;
            e->info_scalar[k] = sv;
        }
        for (k = 0u; k < 2u; k += 1u) {
            uint32_t tid = 0u;
            lz2_term t = LZ2_TERM_NONE;
            uint8_t bit = (k == 0u) ? (uint8_t)LZ2_OBJ_INFO_NAME
                                    : (uint8_t)LZ2_OBJ_INFO_EXTENDED;

            if (!io_get(io, &tid)) return LZ_E_BAD_REF;
            if (tid == 0u) {
                /*  掩码在而值为 0 是合法的。
                 *
                 * `invariant` 明文允许这种形状："值不得在掩码之外存在；值为 0 是合法的
                 * ——头在，但值尚未设置"。若 `load` 在这里把那种形状当作损坏流拒掉，
                 * 就成了 save 接受、load 拒绝：同一份"可持久化声明形状"的判据在两处
                 * 不同步（实测：`declare(info_mask=0x02|0x40，值 0)` ⇒ invariant=OK /
                 * save=OK / load=`BAD_REF`）。
                 *
                 * 修法取宽松方向，与 `invariant` 一致——它是库内唯一声明"什么形状
                 * 合法"的地方。 */
                e->info_termv[k] = 0u;
                continue;
            }
            if ((mask & bit) == 0u) return LZ_E_BAD_REF;       /* 有值但无掩码 */
            if (io->term_of(io->ctx, tid, &t) != 0 || t == LZ2_TERM_NONE) return LZ_E_BAD_REF;
            if (lz2_get(io->arena, t) == NULL) return LZ_E_BAD_REF;
            e->info_termv[k] = (uint32_t)t;
            /*  `load` 是名字的第四个写者。缺了这一步，载入的名字对 `locate` 不可见
             * ⇒ 重名可以被建出来，而表的其余部分看上去完全正常：名字的唯一性同时
             * 依赖"条目里存了名字"与"名字下标里有这个条目"，两者缺一不会报错。 */
            if (bit == (uint8_t)LZ2_OBJ_INFO_NAME) {
                uint32_t nh_load = 0u;

                e->name_hash = obj_name_hash(io->arena, t, &nh_load) ? nh_load : 0u;
                obj_name_insert(p, e->name_hash, (uint32_t)(e - p->ents) + 1u);
            }
        }
        if (version >= 5u) {
            uint32_t la = 0u, ln_id = 0u;
            lz2_term t_ln = LZ2_TERM_NONE;
            if (!io_get(io, &la) || !io_get(io, &ln_id)) return LZ_E_BAD_REF;
            e->level_arity = la;
            if (ln_id != 0u) {
                if (io->term_of(io->ctx, ln_id, &t_ln) != 0 ||
                    t_ln == LZ2_TERM_NONE) return LZ_E_BAD_REF;
                if (lz2_get(io->arena, t_ln) == NULL) return LZ_E_BAD_REF;
                if (level_names_set(p, cid, (uint32_t)t_ln) != LZ_OK) {
                    return LZ_E_ARENA_FULL;
                }
            } else {
                (void)level_names_set(p, cid, 0u);
            }
        } else {
            e->level_arity = 0u;
            (void)level_names_set(p, cid, 0u);
        }
        if ((fl & (uint8_t)LZ2_OBJ_FLAG_RECURSOR) != 0u) {
            lz2_err mv;
            if (payload != 0u ||
                (fl & (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT) != 0u ||
                (mask & (uint8_t)LZ2_OBJ_INFO_EXTENDED) == 0u ||
                e->info_termv[1] == 0u) {
                return LZ_E_BAD_REF;
            }
            mv = rec_meta_validate(io->arena, (lz2_term)e->info_termv[1]);
            if (mv != LZ_OK) return LZ_E_BAD_REF;
        }
        /*  每条记录都要进 cid 索引：否则后续 `declare` 会以为这个 cid 未被占用而
         * 重复通过。四个 cid 写者（declare / load / kind_register / bind_const）
         * 共用 `idx_insert_cid` 一份实现——两种写法会让同一个池按构造路径不同而
         * 给出不同的查找结果，而那种差异只在"先 load 再 declare"时才显形。 */
        idx_insert_cid(p, cid, h_idx(h));
    }
    return LZ_OK;
}


lz2_err lz2_obj_load(lz2_obj_pool *p, const lz2_obj_io *io)
{
    lz2_err rc;

    if (p == NULL) return LZ_E_INTERNAL;
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    /*  这三条前提在读任何字节之前判断。 */
    if (io == NULL || io->read == NULL || io->term_of == NULL || io->arena == NULL) {
        return LZ_E_INTERNAL;
    }
    if (p->live != 0u || p->used != 0u) return LZ_E_BAD_REF;
    /*  零字节被消费的拒绝不得作废池。
     *
     * 对 `load(p, NULL)`、"池非空"这类参数与前提性拒绝也把 `magic` 清零，后果比
     * 看起来严重：`pool_init` 用 `magic` 兼作"同一个池"的标志，于是复活会走全新池
     * 的分支——`used` 归零、旧句柄被重新发出（实测新旧句柄同为 1，用旧句柄可以
     * 杀死新对象）。
     *
     * 现在这三条前提在读第一个字节之前判，不碰池；只有真的半途失败才作废
     * （那时 `used` 本来就是 0，作废不会丢掉"同一个池"这个身份）。 */
    rc = load_body(p, io);
    if (rc != LZ_OK) p->magic = 0u;
    return rc;
}

/* ==================================================================== */
/* KIND：kind 本身就是对象                                              */
/* ==================================================================== */
/*
 * ## 为什么放在 obj.c 而不是新模块
 *
 * 一个 kind 就是 `type_id = LZ2_OBJ_TYPE_KIND`、`cid = k` 的条目，因此它直接获得
 * 回收、世代、命名与 `invariant` 的全部规则；"增加一个 kind"于是只是一次注册，
 * 而不是一次内核改动。
 *
 *  但不包括序列化：`lz2_obj_save` 会拒绝一个含 kind 的池。kind 借用的是条目的
 *  生命周期与自检，不是那套字节流——流只承载声明（理由见序列化一节的注释）。
 *
 * ## 位布局（在 obj.h 中对外声明）
 *
 *     bit 0 has_body | bit 1 sig_visible | bit 2-3 delta_vis | bit 4-5 conv
 *     bit 6-7 prop   | bit 8-9 down      | bit 10 trust      | bit 11 elim
 *     bits 12-31 reserved, MUST be 0
 *
 * 保留位必须为 0：`invariant` 用 `LZ2_KT_RESERVED` 检查它，于是"多存了一点东西"
 * 不会被静默忽略，而是当场报 `INTERNAL`。
 */

#define LZ2_KT_HAS_BODY  0x00000001u
#define LZ2_KT_SIG_VIS   0x00000002u
#define LZ2_KT_DVIS      0x0000000Cu
#define LZ2_KT_CONV      0x00000030u
#define LZ2_KT_PROP      0x000000C0u
#define LZ2_KT_DOWN      0x00000300u
#define LZ2_KT_TRUST     0x00000400u
#define LZ2_KT_ELIM      0x00000800u

static uint32_t kind_pack(const lz2_kind_type *kt)
{
    uint32_t v = 0u;

    if (kt->has_body) v |= LZ2_KT_HAS_BODY;
    if (kt->sig_visible) v |= LZ2_KT_SIG_VIS;
    v |= ((uint32_t)kt->delta_vis & 3u) << 2;
    v |= ((uint32_t)kt->conv & 3u) << 4;
    v |= ((uint32_t)kt->prop & 3u) << 6;
    v |= ((uint32_t)kt->down & 3u) << 8;
    if (kt->trust == LZ2_TRUST_EVIDENCE) v |= LZ2_KT_TRUST;
    if (kt->elim == LZ2_ELIM_PRESENT) v |= LZ2_KT_ELIM;
    return v;
}

static void kind_unpack(uint32_t v, lz2_kind k, lz2_kind_type *kt)
{
    kt->k = k;
    kt->has_body = ((v & LZ2_KT_HAS_BODY) != 0u) ? 1 : 0;
    kt->sig_visible = ((v & LZ2_KT_SIG_VIS) != 0u) ? 1 : 0;
    kt->delta_vis = (lz2_kind_delta_vis)((v & LZ2_KT_DVIS) >> 2);
    kt->conv = (lz2_kind_conv)((v & LZ2_KT_CONV) >> 4);
    kt->prop = (lz2_kind_prop)((v & LZ2_KT_PROP) >> 6);
    kt->down = (lz2_kind_down)((v & LZ2_KT_DOWN) >> 8);
    kt->trust = ((v & LZ2_KT_TRUST) != 0u) ? LZ2_TRUST_EVIDENCE : LZ2_TRUST_NONE;
    kt->elim = ((v & LZ2_KT_ELIM) != 0u) ? LZ2_ELIM_PRESENT : LZ2_ELIM_NA;
}

/*  kind 记录的两层校验：先确认每个字段在自己的域内，再确认五条跨字段约束。
 * 分两层而不是一次判完，是因为域外的字段会让跨字段约束失去意义（比较两个域外
 * 枚举值不产生判断，只产生更多可疑状态）。 */
static lz2_err kind_validate(const lz2_kind_type *kt)
{
    if (kt == NULL) return LZ_E_INTERNAL;

    /* ---- 第一层：每个字段都在自己的域内（`LZ_E_OM_KIND_FIELD`） ---- */
    if ((uint32_t)kt->k < 1u || (uint32_t)kt->k > (uint32_t)LZ2_KIND_LAST) {
        return LZ_E_OM_KIND_FIELD;
    }
    if (kt->has_body != 0 && kt->has_body != 1) return LZ_E_OM_KIND_FIELD;
    if (kt->sig_visible != 0 && kt->sig_visible != 1) return LZ_E_OM_KIND_FIELD;
    if ((uint32_t)kt->delta_vis > 3u) return LZ_E_OM_KIND_FIELD;
    if ((uint32_t)kt->conv > 2u) return LZ_E_OM_KIND_FIELD;
    if ((uint32_t)kt->prop > 2u) return LZ_E_OM_KIND_FIELD;
    if ((uint32_t)kt->down > 2u) return LZ_E_OM_KIND_FIELD;
    if ((uint32_t)kt->trust > 1u) return LZ_E_OM_KIND_FIELD;
    if ((uint32_t)kt->elim > 1u) return LZ_E_OM_KIND_FIELD;

    /* ---- 第二层：五条跨字段约束（`LZ_E_OM_KIND_CONSTRAINT`）----
     * 每条都排除了一种"字段各自合法、组合起来没有意义"的记录：一个既无体又不可见
     * 的 kind 什么都不能做（C-a）；有体而 `prop` 为 NA 会让体的可替换性无从判断（C-b），
     * 无体而 `prop` 不是 NA 则相反；以证据为信任基础的 kind 必须允许全部下推（C-c）；
     * 完全不可见的 kind 不得声称可转换（C-d）；elim 只对归纳类型有意义（C-e）。 */
    if (!kt->has_body && !kt->sig_visible) return LZ_E_OM_KIND_CONSTRAINT;   /* C-a */
    if ((kt->prop == LZ2_PROP_NA) != (kt->has_body == 0)) {
        return LZ_E_OM_KIND_CONSTRAINT;                                       /* C-b */
    }
    if (kt->trust == LZ2_TRUST_EVIDENCE && kt->down != LZ2_DOWN_NO_ALL) {
        return LZ_E_OM_KIND_CONSTRAINT;                                       /* C-c */
    }
    if (kt->delta_vis == LZ2_DVIS_NONE && kt->conv == LZ2_KCONV_YES) {
        return LZ_E_OM_KIND_CONSTRAINT;                                       /* C-d */
    }
    if (kt->elim == LZ2_ELIM_PRESENT && kt->k != LZ2_KIND_INDUCTIVE) {
        return LZ_E_OM_KIND_CONSTRAINT;                                       /* C-e */
    }
    return LZ_OK;
}

lz2_err lz2_obj_kind_register(lz2_obj_pool *p, const lz2_kind_type *kt, lz2_handle *out)
{
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err rc;
    struct lz2_obj_ent *e;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    rc = kind_validate(kt);
    if (rc != LZ_OK) return rc;

    /*  已退役的号永不回收。
     *
     *  若回收：先用一个号注册一套字段，释放，再用**同一个号**注册另一套字段，
     *  注册会成功，而之后读回的记录已是新的一套。任何在此之前取得的、
     *  声称描述旧记录的信息都会在无提示的情况下指向新记录。
     *
     *  ⇒ 退役号在此处被拒绝（`LZ_E_OM_KIND_RETIRED`），而不是被允许重新占用。 */
    if ((uint32_t)kt->k < 32u &&
        (p->retired_mask & (1u << (uint32_t)kt->k)) != 0u) {
        return LZ_E_OM_KIND_RETIRED;
    }

    /*  一个 kind 只有一条记录：`find` 命中即"已注册"。
     * 若允许同号再注册，第二次注册会覆盖投影所依据的那条记录，而此前读到的投影
     * 已经发给了调用者。 */
    if (find_cid(p, (uint32_t)kt->k) != NULL) return LZ_E_OM_KIND_FIELD;  /* 同号已有记录 */

    rc = create_impl(p, LZ2_OBJ_TYPE_KIND, 0u, 1, &h);
    if (rc != LZ_OK) return rc;
    e = &p->ents[h_idx(h) - 1u];
    e->cid = (uint32_t)kt->k;
    e->payload = kind_pack(kt);
    idx_insert_cid(p, e->cid, h_idx(h));
    *out = h;
    return LZ_OK;
}

static lz2_err kind_read(const lz2_obj_pool *p, lz2_handle h, lz2_kind_type *out)
{
    const struct lz2_obj_ent *e = ent_get(p, h);

    if (e == NULL) return LZ_E_BAD_REF;
    if (e->type_id != (uint32_t)LZ2_OBJ_TYPE_KIND) return LZ_E_BAD_REF;
    if ((e->payload & LZ2_KT_RESERVED) != 0u) return LZ_E_INTERNAL;
    kind_unpack(e->payload, (lz2_kind)e->cid, out);
    return LZ_OK;
}

lz2_err lz2_obj_kind_get(const lz2_obj_pool *p, lz2_kind k, lz2_kind_type *out)
{
    lz2_handle h = LZ2_HANDLE_NONE;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    if (lz2_obj_find(p, (uint32_t)k, &h) != LZ_OK) return LZ_E_OBJ_NOT_FOUND;
    {
        /*  声明或绑定也可能占着这个 cid；只有 KIND 才在这里回答。 */
        const struct lz2_obj_ent *e = ent_get(p, h);

        if (e == NULL || e->type_id != (uint32_t)LZ2_OBJ_TYPE_KIND) return LZ_E_OBJ_NOT_FOUND;
    }
    return kind_read(p, h, out);
}

lz2_err lz2_obj_kind_at(const lz2_obj_pool *p, lz2_handle h, lz2_kind_type *out)
{
    if (out == NULL) return LZ_E_INTERNAL;
    return kind_read(p, h, out);
}

/* ---- 三个投影。它们由 `KindType` 派生，从不存储：存一份就等于允许它与来源
 * 不一致，而那份不一致没有任何判据能发现。 ---- */

void lz2_obj_kind_view_341(const lz2_kind_type *kt, lz2_kind_mod mod,
                           lz2_kind_row_341 *out)
{
    if (kt == NULL || out == NULL) return;
    out->delta_vis = kt->delta_vis;
    out->conv = kt->conv;
    out->prop = kt->prop;
    out->down = kt->down;
    out->trust = kt->trust;
    /*  列是 `(KindType, mod)` 的函数。`mod` 只削弱可见性：`opaque` 或 `mod` 声明
     * 保留它的 conv/prop/trust，但内核读不到它的体，因此可视层级降到 `none`。 */
    if (mod != LZ2_MOD_NONE) {
        out->delta_vis = LZ2_DVIS_NONE;
        if (out->conv == LZ2_KCONV_YES) out->conv = LZ2_KCONV_SIG_ONLY;
    }
}

void lz2_obj_kind_view_sig(const lz2_kind_type *kt, lz2_kind_mod mod,
                           lz2_kind_row_sig *out)
{
    if (kt == NULL || out == NULL) return;
    /*  `sig_change` 就是 `sig_visible`（它只影响 sig-hash 的输入集）；`body_change`
     * 就是 `prop`，定义即如此，因此不另做派生——另做一份只是多了一个可能与 `prop`
     * 不同步的地方。 */
    out->sig_change = (mod == LZ2_MOD_NONE) ? kt->sig_visible : 0;
    out->body_change = kt->prop;
}

void lz2_obj_kind_view_trust(const lz2_kind_type *kt, lz2_kind_mod mod,
                             lz2_kind_row_trust *out)
{
    (void)mod;   /* trust is a property of the declaration, not of its modifier */
    if (kt == NULL || out == NULL) return;
    out->trusted_base = (kt->trust == LZ2_TRUST_EVIDENCE) ? 1 : 0;
    out->assume_like = (kt->trust == LZ2_TRUST_NONE) ? 1 : 0;
    out->opaque_like = (kt->down != LZ2_DOWN_YES) ? 1 : 0;
}

/* ==================================================================== */
/* 两个独立计数：`refcount` 与 `handle_count`                            */
/* ==================================================================== */
/*
 * `refcount`     有多少根需要这个对象（它因为被需要而存在）
 * `handle_count` 有多少次 open 尚未结束（它此刻正被寻址），取值 0..65535
 *
 * 合法：ref>0 且 handle=0（审查期）、ref>0 且 handle>0（常态）、两者皆 0（可回收）
 * 非法：ref=0 且 handle>0 —— `LZ_E_OM_ORPHAN_HANDLE`
 *
 * 为什么必须是两个量：一个回答"还需不需要它"，一个回答"此刻能不能按句柄访问它"。
 * 合成一个量时，要么"被需要但没有打开的句柄"这种完全正常的状态无处安放，要么
 * 一次关闭就会回收掉还需要它的人。
 *
 * `lz2_obj_unref` 在仍有 open 时拒绝走到 ref=0，因此该非法状态经 API 不可达；
 * `invariant` 仍然检查它——那道检查防的是"有人绕过 API 直接改表"，不是冗余。
 */

lz2_err lz2_obj_open(lz2_obj_pool *p, lz2_handle h)
{
    struct lz2_obj_ent *e = ent_get_mut(p, h);

    if (e == NULL) return LZ_E_BAD_REF;
    if (e->handle_count == 0xFFFFu) return LZ_E_INTERNAL;   /* cannot count further */
    e->handle_count = (uint16_t)(e->handle_count + 1u);
    return LZ_OK;
}

lz2_err lz2_obj_close(lz2_obj_pool *p, lz2_handle h)
{
    struct lz2_obj_ent *e = ent_get_mut(p, h);

    if (e == NULL) return LZ_E_BAD_REF;
    if (e->handle_count == 0u) return LZ_E_BAD_REF;         /* nothing to close */
    e->handle_count = (uint16_t)(e->handle_count - 1u);
    return LZ_OK;
}

uint32_t lz2_obj_handle_count(const lz2_obj_pool *p, lz2_handle h)
{
    const struct lz2_obj_ent *e = ent_get(p, h);

    return (e == NULL) ? 0u : (uint32_t)e->handle_count;
}

/* ==================================================================== */
/* 声明上的 kind 与 mod                                                 */
/* ==================================================================== */
/*
 *     flags bit 0     TRANSPARENT
 *     flags bit 1-2   mod   {none, opaque, mod}
 *     flags bit 3-6   kind  0 = none，否则 1..15
 *     flags bit 7     必须为 0
 *
 * `mod` 刻意不是 `KindType` 的字段：投影是 `(KindType, mod)` 的函数，而 `mod` 是
 * 声明的属性——同一种 kind 的两个声明可以有不同的 mod，把它放进 `KindType` 会让
 * 那个区别无处安放。
 */

static lz2_err decl_ent(lz2_obj_pool *p, uint32_t cid, struct lz2_obj_ent **out)
{
    lz2_handle h = LZ2_HANDLE_NONE;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    if (lz2_obj_find(p, cid, &h) != LZ_OK) return LZ_E_OBJ_NOT_FOUND;
    *out = ent_get_mut(p, h);
    return (*out == NULL) ? LZ_E_BAD_REF : LZ_OK;
}

lz2_err lz2_obj_set_decl_mod(lz2_obj_pool *p, uint32_t cid, lz2_kind_mod mod)
{
    struct lz2_obj_ent *e = NULL;
    lz2_err rc;

    if ((uint32_t)mod > 2u) return LZ_E_BAD_REF;
    rc = decl_ent(p, cid, &e);
    if (rc != LZ_OK) return rc;
    if (e->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL) return LZ_E_BAD_REF;
    e->flags = (uint8_t)((e->flags & (uint8_t)~LZ2_MOD_MASK) |
                         (uint8_t)(((uint32_t)mod << LZ2_MOD_SHIFT) & LZ2_MOD_MASK));
    return LZ_OK;
}

lz2_err lz2_obj_decl_mod(const lz2_obj_pool *p, uint32_t cid, lz2_kind_mod *out)
{
    lz2_handle h = LZ2_HANDLE_NONE;
    const struct lz2_obj_ent *e;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    if (lz2_obj_find(p, cid, &h) != LZ_OK) return LZ_E_OBJ_NOT_FOUND;
    e = ent_get(p, h);
    if (e == NULL || e->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL) return LZ_E_BAD_REF;
    *out = (lz2_kind_mod)(((uint32_t)e->flags & LZ2_MOD_MASK) >> LZ2_MOD_SHIFT);
    return LZ_OK;
}

/* 声明指名的 kind 必须是**已注册**的 KindType 对象：kind 是对象，一条声明不能
 * 指名一个不存在的 kind。否则投影会在读的时候才发现没有来源，而那时已经无法
 * 区分"未注册"与"注册记录被删"。 */
lz2_err lz2_obj_set_decl_kind(lz2_obj_pool *p, uint32_t cid, lz2_kind k)
{
    struct lz2_obj_ent *e = NULL;
    lz2_err rc;
    lz2_kind_type kt;

    if ((uint32_t)k > 15u) return LZ_E_OM_KIND_FIELD;      /* 只存 4 位 */
    if ((uint32_t)k != 0u && lz2_obj_kind_get(p, k, &kt) != LZ_OK) {
        return LZ_E_OBJ_NOT_FOUND;                          /* 该 kind 未注册 */
    }
    rc = decl_ent(p, cid, &e);
    if (rc != LZ_OK) return rc;
    if (e->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL) return LZ_E_BAD_REF;
    {
        uint32_t old_k = ((uint32_t)e->flags & LZ2_KIND_MASK) >> LZ2_KIND_SHIFT;
        lz2_handle kh = LZ2_HANDLE_NONE;

        if ((uint32_t)k != 0u) {
            const struct lz2_obj_ent *ke;

            if (lz2_obj_find(p, (uint32_t)k, &kh) != LZ_OK) return LZ_E_OBJ_NOT_FOUND;
            ke = ent_get(p, kh);
            if (ke == NULL || ke->type_id != (uint32_t)LZ2_OBJ_TYPE_KIND) {
                return LZ_E_OBJ_NOT_FOUND;
            }
            /* 用 pin，不用 `lz2_obj_ref` —— 后者与调用者的引用不可区分。 */
            if (ke->kind_pin == 0xFFFFu) return LZ_E_OM_KIND_CONSTRAINT;
            ((struct lz2_obj_ent *)ke)->kind_pin = (uint16_t)(ke->kind_pin + 1u);
        }
        /*  释放旧 kind 的 pin：它仍存在才可能成功，而失败必须上报而不是丢弃——
         * 丢弃会把一次不一致转成一次静默的计数漂移。 */
        {
            lz2_err rr = decl_release_kind(p, old_k);

            if (rr != LZ_OK) return rr;
        }
        e->flags = (uint8_t)((e->flags & (uint8_t)~LZ2_KIND_MASK) |
                             (uint8_t)(((uint32_t)k << LZ2_KIND_SHIFT) & LZ2_KIND_MASK));
    }
    return LZ_OK;
}

lz2_err lz2_obj_decl_kind(const lz2_obj_pool *p, uint32_t cid, lz2_kind *out)
{
    lz2_handle h = LZ2_HANDLE_NONE;
    const struct lz2_obj_ent *e;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    if (lz2_obj_find(p, cid, &h) != LZ_OK) return LZ_E_OBJ_NOT_FOUND;
    e = ent_get(p, h);
    if (e == NULL || e->type_id != (uint32_t)LZ2_OBJ_TYPE_DECL) return LZ_E_BAD_REF;
    *out = (lz2_kind)(((uint32_t)e->flags & LZ2_KIND_MASK) >> LZ2_KIND_SHIFT);
    return LZ_OK;
}

/* 三个视图，对一条声明而言：输入是它的 KindType 与它的 mod。
 * 二者的来源不同（一个是注册记录，一个是声明的 flags），所以这条路径要先分别取出
 * 再合成；任何一半缺失都报 `NOT_FOUND`，而不是拿默认值凑一个视图出来。 */
lz2_err lz2_obj_decl_view_341(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_341 *out)
{
    lz2_kind k = LZ2_KIND_NONE;
    lz2_kind_mod mod = LZ2_MOD_NONE;
    lz2_kind_type kt;
    lz2_err rc;

    rc = lz2_obj_decl_kind(p, cid, &k);
    if (rc != LZ_OK) return rc;
    if (k == LZ2_KIND_NONE) return LZ_E_OBJ_NOT_FOUND;     /* no kind => no projection */
    rc = lz2_obj_decl_mod(p, cid, &mod);
    if (rc != LZ_OK) return rc;
    rc = lz2_obj_kind_get(p, k, &kt);
    if (rc != LZ_OK) return rc;
    lz2_obj_kind_view_341(&kt, mod, out);
    return LZ_OK;
}

lz2_err lz2_obj_decl_view_sig(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_sig *out)
{
    lz2_kind k = LZ2_KIND_NONE;
    lz2_kind_mod mod = LZ2_MOD_NONE;
    lz2_kind_type kt;
    lz2_err rc;

    rc = lz2_obj_decl_kind(p, cid, &k);
    if (rc != LZ_OK) return rc;
    if (k == LZ2_KIND_NONE) return LZ_E_OBJ_NOT_FOUND;
    rc = lz2_obj_decl_mod(p, cid, &mod);
    if (rc != LZ_OK) return rc;
    rc = lz2_obj_kind_get(p, k, &kt);
    if (rc != LZ_OK) return rc;
    lz2_obj_kind_view_sig(&kt, mod, out);
    return LZ_OK;
}

lz2_err lz2_obj_decl_view_trust(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_trust *out)
{
    lz2_kind k = LZ2_KIND_NONE;
    lz2_kind_mod mod = LZ2_MOD_NONE;
    lz2_kind_type kt;
    lz2_err rc;

    rc = lz2_obj_decl_kind(p, cid, &k);
    if (rc != LZ_OK) return rc;
    if (k == LZ2_KIND_NONE) return LZ_E_OBJ_NOT_FOUND;
    rc = lz2_obj_decl_mod(p, cid, &mod);
    if (rc != LZ_OK) return rc;
    rc = lz2_obj_kind_get(p, k, &kt);
    if (rc != LZ_OK) return rc;
    lz2_obj_kind_view_trust(&kt, mod, out);
    return LZ_OK;
}

/* ==================================================================== */
/* 内核自带的 kind 表                                                   */
/* ==================================================================== */
/*
 * 设计的说法是三张"表"都是同一份记录集的投影，从不手写。那要求记录集确实存在于
 * 某处：下面这个数组就是它。
 *
 * 它按位置初始化，因此字段顺序就是这个数组的对外契约：k, has_body, sig_visible,
 * delta_vis, conv, prop, down, trust, elim——与 `obj.h` 中的声明顺序一致。任何读取
 * 它的工具都只能按这个顺序理解，调换顺序等于改数据。
 *
 * 为什么必须集中在一处：三个投影若各自手写一份，同一种 kind 在不同视图里可以有
 * 不同的 conv/prop，而没有任何判据能发现——投影的定义就是"它们来自同一条记录"。
 */
static const lz2_kind_type LZ2_KIND_DEFAULTS[13] = {
    /* k                     body sig dvis              conv              prop              down              trust              elim */
    { LZ2_KIND_THEOREM,        1, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,       LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_DEF,            1, 0, LZ2_DVIS_FULL, LZ2_KCONV_YES,      LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_ABBREV,         1, 1, LZ2_DVIS_SIGV, LZ2_KCONV_SIG_ONLY, LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_INDUCTIVE,      1, 0, LZ2_DVIS_FULL, LZ2_KCONV_YES,      LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_PRESENT },
    { LZ2_KIND_CTOR,           0, 1, LZ2_DVIS_FULL, LZ2_KCONV_SIG_ONLY, LZ2_PROP_NA,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_REC,            0, 1, LZ2_DVIS_FULL, LZ2_KCONV_SIG_ONLY, LZ2_PROP_NA,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_ASSUME,         0, 1, LZ2_DVIS_NONE, LZ2_KCONV_NO,       LZ2_PROP_NA,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_PROB_MODEL,     1, 0, LZ2_DVIS_FULL, LZ2_KCONV_YES,      LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_EXTERN,         0, 1, LZ2_DVIS_NONE, LZ2_KCONV_NO,       LZ2_PROP_NA,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_PROC,           1, 0, LZ2_DVIS_SIG,  LZ2_KCONV_YES,      LZ2_PROP_NO,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_EFFECT,         1, 0, LZ2_DVIS_SIG,  LZ2_KCONV_YES,      LZ2_PROP_NO,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_COEFFECT,       1, 0, LZ2_DVIS_SIG,  LZ2_KCONV_YES,      LZ2_PROP_NO,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA },
    { LZ2_KIND_COMPONENT,      1, 0, LZ2_DVIS_FULL, LZ2_KCONV_YES,      LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA }
};

lz2_err lz2_obj_kind_register_defaults(lz2_obj_pool *p)
{
    const uint32_t n = (uint32_t)(sizeof LZ2_KIND_DEFAULTS / sizeof LZ2_KIND_DEFAULTS[0]);
    uint32_t i;

    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;

#ifdef LZ2_OM_NO_KIND_DEFAULTS
    /*  删除实验的开关。
     *
     * 强判据是"加或删一个 kind 不改内核"。打开本宏后默认表完全不安装：对同一组
     * 判定断言，模型里没有任何 kind，结果序列必须逐位相同。它不改任何语义，
     * 只改"默认表装不装"——因此它的用途是验证判定层对 kind 零消费，而不是提供
     * 一种可配置行为。 */
    (void)n;
    (void)i;
    return LZ_OK;
#endif

    /*  先全量预检，再安装。
     *
     * 逐行安装、首个失败即返回会在 cid 撞车时留下半张表（实测 13 行只装进 4 行），
     * 而那个池此后无法补装：重跑会在已装的那几行上再次撞车。所以"要么全成、要么
     * 全不成"不是风格问题，而是补装是否可行的前提。 */
    if (lz2_obj_room(p) < n) return LZ_E_ARENA_FULL;
    for (i = 0u; i < n; i += 1u) {
        uint32_t dk = (uint32_t)LZ2_KIND_DEFAULTS[i].k;

        if (find_cid(p, dk) != NULL) {
            return LZ_E_OM_KIND_FIELD;      /* cid 撞车：一行都不装 */
        }
        /*  预检也必须查退役位：否则逐行安装时才会在退役号上返回 75，同样留下半张表
         * （实测：先报 255、实际装进 4 个、重试永远得到 73）。 */
        if (dk < 32u && (p->retired_mask & (1u << dk)) != 0u) {
            return LZ_E_OM_KIND_FIELD;      /* 退役号：一行都不装 */
        }
    }
    for (i = 0u; i < n; i += 1u) {
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_err rc = lz2_obj_kind_register(p, &LZ2_KIND_DEFAULTS[i], &h);

        if (rc != LZ_OK) {
            /*  预检之后不可能发生（这些行早已通过 `kind_validate`）；若真的发生，
             * 池处于半安装状态 ⇒ 报 `INTERNAL`，而不是返回一张悄悄少了几行的表。 */
            return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

uint32_t lz2_obj_kind_default_count(void)
{
    return (uint32_t)(sizeof LZ2_KIND_DEFAULTS / sizeof LZ2_KIND_DEFAULTS[0]);
}
