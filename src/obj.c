/* LevelZero 内核 v2 · 对象系统实现（L0–L2 的业务切片）
 *
 * 契约见 `obj.h`。本文件只有**业务逻辑**（布局 / 池 / 操作），没有流程文件。
 *
 * ============================================================================
 * 三个设计决定，以及它们的判据
 * ============================================================================
 *
 * ① **句柄是 1-based 槽下标，0 是哨兵**
 *    ⇒ 与 `lz2_term` 同形。`HANDLE_NONE` 与 `TERM_NONE` 是同一个约定，
 *      读者不用记第二套。
 *
 * ② **槽位单调分配**（O(1)），**永不复用**
 *    `[判断]` 第一版是"线性扫描找空槽"（O(cap)，且**会复用**）。审核实测
 *    那个版本有两个问题，而且第二个是**已登记**的旧缺陷：
 *      · 建满一个池是 O(n²)（实测 cap=16384 时 257.7 ms）
 *      · **S-24 的 ABA**：复用的槽让旧句柄的 `unref` 杀掉新对象
 *        （`REVIEW-IR-01.md` 的 S-24；与 `obj.h` 的"失效句柄 ⇒ BAD_REF"矛盾）
 *    ⇒ 改成单调分配：`create` 只从 `p->used` 取槽，`used` 只增。
 *      一个槽释放后**永远**是死的 ⇒ 句柄唯一 ⇒ ABA 按构造消失。
 *    **代价**：`cap` 的语义从"存活对象数"变成"**历史对象总数**"。
 *    `[判据]` `test_obj.c` 的"S-24 段"钉住"释放的槽不被复用"。
 *
 * ③ **不 include 任何判定头**
 *    ⇒ K-7.7（对象层错误不改判定）在结构上成立，而不是靠纪律。
 *      `obj.h` 只 include `term.h`（为了 `lz2_err` 与 `lz2_term` 的命名族）；
 *      `check_modules.py` 把本模块登记为 `deps = {M0}`。
 */
#include <stdio.h>
#include "obj.h"
#include "obj_limits.h"   /* R739：位宽与容量的唯一权威 */

/* ------------------------------------------------------------------ */
/* L0：对象头的位布局                                                   */
/* ------------------------------------------------------------------ */
/* 统一头 = `type_id` + `refcount` + `info_mask`。
 *
 * `refcount == 0` 就是**空闲槽**的标记 —— 不另设 `used` 位：
 *   两个量表达同一件事（"这个槽有没有对象"）时，它们会不同步（P-51.4）。
 *   一个量就够 ⇒ 只留 `refcount`。 */
struct lz2_obj_ent {
    uint32_t type_id;
    uint32_t refcount;      /* 0 ⇒ 空闲槽 */
    /* ★ term 载荷（2026-11）：`env_adapter` 要用它给内核提供 `Const` 的类型/体。
     * 0 = 无载荷。**本模块不管它的生命周期**（arena 一次性释放，池可复用）
     * ⇒ 调用者必须保证"载荷指向的项还活着"。见 `obj.h` 的契约。 */
    uint32_t payload;
    /* `Const` 绑定的对象编号（0 = 不是常量绑定）。见 `lz2_obj_bind_const`。 */
    uint32_t cid;
    uint8_t  info_mask;
    uint8_t  flags;         /* LZ2_OBJ_FLAG_* */
    uint16_t handle_count;   /* R267: open handles (D-10 / INV-OM-4); 0xFFFF = full */
    uint32_t name_hash;      /* R292: hash of the stored NAME (0 = none/unhashed) */
    /* ★ **R715（性能）**：名字下标里的**链下一节点**（槽下标，0 = 链尾）。
     *
     * 旧结构用**线性探测**存同哈希的多个条目：`[实测]` 8000 个同名对象的
     * `set_info_term` 要 **75 µs/次**（第 k 次插入要走 k 步 ⇒ 簇内 Θ(n²)）。
     * 现在每个哈希只占**一个**键槽（它存链头），重复者挂在这条链上 ⇒ 插入 O(1)。
     * 代价：**+4 B/条目**（实测基线 138.33 → 约 142.3 B/obj）。 */
    uint32_t name_next;
    /* ★ 内核级声明（R180）：`lz2_env` 四个回调所需的**数据**。
     * 存在池里 ⇒ 适配器只读不猜 ⇒ 对象系统在内核内完整。 */
    uint32_t ty;            /* 声明的**类型**项（0 = 未声明） */
    uint32_t height;        /* 声明的高度（良基序） */
    /* ★ K-7.1/K-7.2 可选头的**值**（R181）。
     *   `info_val`  标量类头（CREATOR/HANDLE/QUOTA/PROCESS/AUDIT/PADDING）
     *   `info_term` 项类头（NAME/EXTENDED）
     * 头**是否存在**仍由 `info_mask` 表达 —— 一个量只表达一件事。 */
    /* ★ **每个头一个槽**（R181 修）。
     * `[R181 实测]` 先写一个共享槽的版本，立刻败在一个很常见的形态上：
     *
     *     set NAME = nm1 ; set EXTENDED = nm3   ⇒ **nm1 被覆盖**
     *
     * ⇒ 一个槽只表达一件事（P-51.4 的反面课）；八个头互不覆盖才是契约。
     * 索引用**位的位置**（0..7），而不是位掩码本身 ⇒ 直接下标。 */
    uint32_t info_scalar[6];   /* 标量类头：CREATOR/HANDLE/QUOTA/PROCESS/AUDIT/PADDING */
    uint32_t info_termv[2];    /* 项类头：NAME/EXTENDED */
    /* ★ K-7.3（R182）：实例指向它的**类型对象**的句柄（0 = 不是实例）。
     * 二分本身由 `type_id` 决定（K-7.3）；本字段只是"实例属于哪个类型"。 */
    uint32_t meta;
    /* D8 (R194)：声明时 arena 的**世代号**。不符 ⇒ 声明不可用。 */
    uint32_t epoch;          /* = arena->gen at declare time (R197) */
    uintptr_t arena_id;      /* = the arena pointer at declare time */
    /* ★ **R380（审核 #376 的 D-1）**：有多少个活声明指名本 kind。旧版用普通引用计数
     * 表示"声明持有"，与调用者的引用**不可区分** ⇒ 两次 `unref` 就能杀死一个活声明
     * 仍指名的 kind（实测 `invariant=255`）。 */
    uint16_t kind_pin;
    /* R739：世代语义是 `LZ2_OBJ_GEN_BITS`(=8) 位 ⇒ 字段就用 `uint8_t`。
     * 旧写是 `uint16_t` 而只用低 12 位（注释还写 `0..255`）——
     * "字段宽于语义"是三套约定里最容易出错的一种：读代码的人会以为能到 65535。
     * 现在字段宽度、语义宽度、句柄里的位宽**三处一致**，且由 `obj_limits.h` 一处定义。 */
    uint8_t  gen;
    uint8_t  _gen_pad;       /* 显式补齐，避免依赖编译器的结构体对齐规则 */
    uint32_t next_free;      /* R252: free-list next slot (idx+1; 0 = end) */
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


/* **K-7.2 的封闭性契约**（替代一条恒假的运行时检查，见 create）。
 *
 * `info_mask` 是 1 字节，而 `LZ2_OBJ_INFO_ALL == 0xFF` ⇒ **没有越界输入**。
 * 若将来把字段加宽（比如为了第 9 个可选头），**这个断言会红** ⇒
 * 那时必须补回显式检查并改 K-7.2 的条文。 */
_Static_assert(sizeof(((struct lz2_obj_ent *)0)->info_mask) == 1,
               "info_mask 必须恰好 1 字节：K-7.2 的封闭性由类型保证。"
               "加宽它 = 需要显式越界检查 = 需要改 K-7.2");

/* 控制块的**魔法值**：让 `lz2_obj_invariant` 能区分
 * "一个初始化过的池" 与 "一块刚被踩坏的内存"。
 *
 * ⚠ 它**不**保护 `cap` 本身（审核用 guard page 实测：把 `cap` 改大 ⇒ 越界读）。
 *   理由见 `obj.h` 里 `lz2_obj_invariant` 的注释 —— 一个自检函数不能假装
 *   自己能把"自己脚下的地基"也验了。 */
#define LZ2_OBJ_POOL_MAGIC 0x4C5A4F42u   /* "LZOB" */

/* ★ **OBJ-LOOKUP-CACHE（R230）**：`find_cid_c` 是线性扫描，而 `env_adapter` 在
 * **每一步 `Const` whnf** 都要问 `decl_type`/`decl_body`。
 * `[实测]` 2000 个声明下，同一个常量查 20 万次 = **170 ms**（~850 ns/次）。
 *
 * 缓存放在**槽区前部**（控制块不能撑大：`pool_init` 用
 * `sizeof(struct lz2_obj_pool)` 判"控制块与槽区是否重叠"），并由
 * `lz2_obj_pool_bytes(cap)` 自动变大。**16 槽 = 128 字节**：本仓的静态缓冲
 * （1024 / 2048 / 4096）因此**全部仍然够大** —— 不需要改任何测试。
 *
 * 命中必须校验（`refcount != 0 && cid 匹配`）⇒ 陈旧条目不会返回错对象
 * ⇒ **不需要删除记账**。未命中回退线性扫描并回填。 */
/* ★ **OBJ-LOOKUP-INDEX（R234）**：开放寻址索引，cap 比例大小（负载因子 ≤ 0.5）。
 *
 * 旧版是 16 槽直接映射缓存：同一个常量的热路径解了（`170 ms -> 1 ms`），
 * 但"2000 个不同常量各查一次"仍是 O(N)。按 cap 配索引后两者都是 O(1)。 */
#define LZ2_OBJ_IDX_MIN     8u
/* ★ **R241**：上限从 4096 提到 1<<20。旧上限使 `idx_cap >= 2*cap` 在 cap>2048 时
 * **不成立** ⇒ 负载因子 > 0.5 ⇒ 有 cid 永远装不进索引
 * ⇒ 未命中不能被当成「不存在」，所以写路径只能回退 O(N) 扫描。
 * 现在 8 字节/槽 × ≤ 2 cap ⇒ cap=20000 时索引 ~320 KB（条目区 2.8 MB）。 */
/* ★ **R287（实测 100 万对象）**：索引表大小必须能装下 `2 * cap` 才能保持设计的
 * 负载因子 0.5。
 *
 * ⚠ **R739 改名**：旧名 `LZ2_OBJ_IDX_MAX` 与 `obj_limits.h` 里"句柄下标上限"撞名——
 *   两者是**两件不同的事**：本宏是**索引表**的槽数（与 cap 相关），
 *   而 `LZ2_OBJ_IDX_MAX` 是**句柄里 idx 字段**的最大值（与位宽相关）。
 *   撞名的后果是编译期 `redefined`，但若两者恰好同值就会**静默串味**——所以改名，不改值。 */
#define LZ2_OBJ_IDXTBL_MAX  (1u << 21)

/* ★ **R297**：墓碑。空槽是 0（唯一的链尾），摘除写墓碑，探测跨过墓碑。 */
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

struct lz2_obj_pool {
    uint32_t magic;
    struct lz2_obj_ent *ents;
    uint32_t cap;
    uint32_t used;          /* 已分配过的槽数（只增；诊断用） */
    uint32_t live;          /* 活动对象数 */
    uint32_t free_head;     /* R252: free-list head (idx+1; 0 = empty) */
    uint32_t free_count;    /* R252: slots on the free list */
    /* ★ **R332（U-2 / OM-17 S-5）**：已退役的 kind 编号位图。一个 kind 记录被释放后，
     * 它的编号**不再被分配** —— 否则同一个号可以换一套字段重新注册，读回来的记录
     * 与先前那个**同号不同义**。本仓已对 cid 采用同一纪律（墓碑，IDX_TOMB）。 */
    uint32_t retired_mask;
};

/* ★ **R416（审核 #415 的缺陷 4）**：**cid 的 home 桶 = 一个函数**。
 *
 * 旧表达式 `cid_home(cid, mask)` 在本文件里出现了 **5 处**（改一处就会不一致），
 * 且它在 **2 的幂掩码上是双射** ⇒ 同余的 cid（如 `1 + j*ic`）**全落同一个 home 桶**，
 * 线性探测退化成链：审核实测 cap=20000 时 `find` 最坏 **20000 步 / 16 µs = 250 ns 的 64×**，
 * `declare` 整批 **O(m²)**（466 ms）。对正常输入零成本；对对抗输入是 DoS 面。
 *
 * → splitmix64 的**终混**：低位不再与 cid 同余。 */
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
/* ★★ **R739（现代化第 3 步）**：位宽**派生自** `obj_limits.h`，不再硬编码。
 * 旧写 `0x000FFFFFu` / `20u` 与 `gen & 0xFFFu` 是三个互相独立的魔数，而 `obj.h` 里又有一个
 * `LZ2_OBJ_MAX_CAP 0xFFFFFu` —— 四个地方必须一致却没有任何东西检查它们。
 * 现在只有一个来源：`obj_limits.h`。改那个文件就改了全部。 */
#define LZ2_H_IDX_BITS  (LZ2_OBJ_IDX_BITS)
/* ⚠ **位移 = 下标位宽**，不是世代位宽。`[实测，R739]` 第一版把它写成 `LZ2_OBJ_GEN_BITS`（8），
 * 于是 `h >> 8` 与 `gen << 8` 对不上 24 位的下标掩码 ⇒ 解码出的世代是垃圾值
 * ⇒ **每槽只复用 1–2 次就判定退役**（判据 `test_obj_churn_exhaustion` 立刻红了：
 * cap=1 只成功 2 次而不是 256 次）。这正是"派生"不等于"可以直接换个名字"的例子。 */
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
    /* 缓冲里只放 `cap` 个槽 + 64 字节对齐余量。
     * 控制块**不**在这里 —— 它走 `lz2_obj_pool_sizeof()`。
     *
     * ★ **OBJ-OVF（2026-11 修）**：`cap * sizeof(ent) + 64` 在 **32 位 `size_t`**
     *   下会回绕。`[实测]`（审核 agent-8，`-m32 -S` 的汇编 + 算术复算）：
     *
     *       cap = 0x15555556 (357913942) ⇒ 真实需要 4,294,967,304 字节
     *       而 32 位下 `bytes()` 返回 **72**
     *   ⇒ 调用者按契约分配 72 字节 ⇒ `init` 的 `len < bytes(cap)` **通过**
     *     ⇒ 随后按 `cap` 写满 4 GB ⇒ 越界写。
     *
     *   ⇒ 饱和到 `SIZE_MAX`：`init` 的 `len < bytes(cap)` 必然成立
     *     ⇒ 报 `ARENA_FULL`，**不可能**放行一个会越界的调用。
     *   （64 位下这个分支不可达：`bytes(UINT32_MAX) ≈ 5.15e10 < SIZE_MAX`。
     *     所以它用 `#if` 限定在 32 位 —— 否则 `-Wtype-limits` 会说
     *     "比较恒假"，而那句诊断是**对的**；把它 `(void)` 掉才是说谎。） */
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

    /* R198 (audit #11, same class as D1): the caller's buffer may be DIRTY --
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
    /* ★ **R350（审核 #45 的 D2）**：这个字段此前**从未被初始化** —— 脏控制块会让新池
     * 开局就认为某些 kind 已退役（审核实测：`memset(0xFF)` 后 `register(THEOREM)` 返 **75**，
     * 而新池没有任何退役历史）。 */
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
    /* ★ **R261（审核 #19 的 D1）**：句柄的 idx 只有 **20 位**。
     *
     * 没有这个上界时，`cap = 0x100001` 会让 `(idx+1) & 0xFFFFF` 静默截断：
     *   · 两个**不同的活对象**拿到同一句柄（`unref` 一个会杀错）；
     *   · `slot 0xFFFFF` 的句柄截断成 **0** = `LZ2_HANDLE_NONE`（create 返 OK 但句柄不存在）；
     *   · 之后 `declare` 在那个槽上计算 `h_idx(h)-1u = 0xFFFFFFFF` ⇒ **0xC0000005**。
     * `invariant` 对 104.8 万个活槽返 OK（它不查句柄唯一性）。
     * ⇒ 在入口拒绝，而不是让截断发生。 */
    if (cap > LZ2_OBJ_MAX_CAP) return LZ_E_BAD_REF;
    if (len < lz2_obj_pool_bytes(cap)) return LZ_E_ARENA_FULL;

    /* OBJ-ALIAS: p and buf must not overlap. */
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
    /* ★ **R254**："耗尽"的正确形式是 **room == 0**（有回收后 `used == cap` 不再等于满）。
     * 在**清空之前**判定，否则清完就没信号了。 */
    if (reuse != 0) {
        uint32_t spare = (cap > p->used) ? (cap - p->used) : 0u;

        if (spare + p->free_count == 0u) return LZ_E_ARENA_FULL;
    }

    /* ★ **R254（审核 #18 的 D3）**：`p->cap` 必须在**算表地址之前**写入。
     *
     * 旧版在零表之后才写 `p->cap`，而 `obj_idx_key(p)`/`obj_name_key(p)` 都用
     * `p->cap` 推地址 ⇒ 复用降容（cap 32→8）时把新的 `ents` 当基址、用**旧的**
     * cap 算偏移 ⇒ 向**调用者缓冲区之前**写了 128 字节（审核用 canary 实测）。 */
    /* ★ **R299（审核 #24 的 D4）**：几何检查必须在**提交之前**。旧版先写 cap/magic、后检查，
     * 于是被拒的池仍自称已初始化，而 `ents` 是 NULL ⇒ 随后按 cid 读**直接崩溃**（0xC0000005）。 */
    if (obj_idx_cap(cap) < 2u * cap) return LZ_E_INTERNAL;
    p->cap = cap;
    p->magic = LZ2_OBJ_POOL_MAGIC;
    /* ★ **R288（1M 实测的坑）**：索引必须装得下 `2 * cap`（此处保留为同一条断言的第二道，
     * 因为上面的检查已经保证它；写成显式检查是为了让"收紧钳位"仍然响亮）。 */
    if (obj_idx_cap(cap) < 2u * cap) {
        p->magic = 0u;
        p->cap = 0u;
        p->ents = NULL;
        return LZ_E_INTERNAL;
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
        /* ★ **R350（D2）**：**非复用**的池没有退役历史 ⇒ 必须清零。复用的池**保留**它
         * （退役是表状态，与 `used` 同一纪律）。 */
        p->retired_mask = 0u;
    }
    p->live = 0u;

    /* ★ **R254（审核 #18 的 D5）**：全部槽清零后**重建 free-list**。
     * 旧版把 `free_head/free_count` 置 0 而不重建 ⇒ 复用后 `room = cap - used`
     * 永久丢掉那些空闲槽（审格 F4：cap=8、used=3 的池只能再建 5 个）。 */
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
        p->ents[i].meta = 0u;
        p->ents[i].epoch = 0u;
        p->ents[i].arena_id = 0u;   /* R257: 回收槽不得把上一任的 arena 带给新对象 */
        p->ents[i].arena_id = 0u;   /* R254: 回收槽不得把上一任的 arena 带给新对象 */
        /* ★ **R261（审核 #19 的 D3）**：**复用时不再加世代**。
         *
         * 复用的前提是 `live == 0`，而每个 `refcount == 0` 的槽在**释放时**
         * 已经 `gen+1`（主槽与类型分支都是）；退役槽（`gen>=0xFFF`）反正不进链。
         * 所以这里再 `+1` 对句柄安全**零贡献**，只会把每槽的 4096 代预算
         * 按"每次 init 一代"烧掉（实测：1 个对象 + 4094 次 init 就 `room==0`；
         * create/delete/init 交替 ⇒ **2048** 轮就撞墙）。 */
        /* ★ **R356（审核 #46 的 D1）**：清槽循环漏了 `name_hash` ⇒ 重新 init 后会留下
         * "幽灵活槽"（`survey` 虚增 live；活记录带着垃圾哈希时 `invariant` 看不到）。 */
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
    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return 0u;   /* R261: 作废的池不报陈旧计数 */
    return (p == NULL) ? 0u : p->live;
}

/* ------------------------------------------------------------------ */
/* L2：操作                                                            */
/* ★ **R258（审核 #18 的 D6）**：**唯一分配器**。`create_impl` 与 `bind_const` 曾各自
 * 手写一份分配逻辑：后者不走 free-list、不初始化 `gen` ⇒ 常量绑定**永不回收**，
 * 而在脏缓冲上句柄一出就是死的。现在只有这一处负责"取一个槽"。 */
/* R266: KIND records are validated by `invariant`, which runs earlier in the file. */
#define LZ2_KT_RESERVED  0xFFFFF000u
static void kind_unpack(uint32_t v, lz2_kind k, lz2_kind_type *kt);
static lz2_err kind_validate(const lz2_kind_type *kt);



/* ★ **R295（1M 规模账本的第三项）**：释放时必须**摘掉 cid 的键**，否则重新声明同一个 cid 时
 * `find_cid` 命中一个已死条目、不能信任"不存在"、退回**全扫** ⇒ 重声明 N 个对象是 Θ(N²)
 * （实测：200k 重声明 50 s 未完）。
 *
 * 仅清零是不够的 —— 线性探测下清空一个槽会**截断**冲突链。所以用**回移删除**：清空后，
 * 反复把下一个非空条目搬进空位，条件是它的 home 桶落在被清空的环形区间内。 */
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
/* The name bucket table (R292, with an in-module diagnostic) */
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
        case LZ2_T_SORT:                       /* a = level, b/c unused */
        case LZ2_T_VAR:                        /* a = de Bruijn index */
        case LZ2_T_CONST:                      /* a = const id */
            h += (uint32_t)n->a * 0x85EBCA77u;
            break;
        case LZ2_T_PI:
        case LZ2_T_LAM:
        case LZ2_T_APP:
            /* ★ **R434（审核 #433 的 D1）**：**不能把 `c` 算进去**。
             *
             * `Pi`/`Lam` 的 `c` 是 **binder 名**（一个句柄），而 `struct_eq` **不比较它**（P-04）。
             * 把它哈希进去 ⇒ 两个**结构相等**的名字得到**不同的键** ⇒ `obj_name_absent`
             * 的短路（"**键不存在 ⇒ 结构不存在**"）失效 ⇒ `locate` 报 conflict=0 ⇒
             * **重名被静默接受**（审核实测：`set_name(h2, n2)` → OK，而同样重名的 Sort 被拒）。 */
            goto two_children;
        case LZ2_T_CASE:                       /* c = result table */
            if (n->c != 0u) {
                /* R734：表的**内容**入栈哈希，长度也入哈希 —— 与 struct_eq 的递归一致 */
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
            /* R734：a = param table, b = index table, c = ctor table */
            lz2_table tabs[3];
            uint32_t ti;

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
        case LZ2_T_FIX:
        case LZ2_T_CONSTRUCT: {
            /* R734：Construct 的 c = ctor index、b = type、a = args table；Fix 的 a = 5 元表 */
            lz2_table tb;
            uint32_t tl = 0u, ti;

            h += (uint32_t)n->c * 0x27D4EB2Fu;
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
            goto two_children;
        }
        case LZ2_TAG_COUNT:
            return 0;
        }
        continue;
    two_children:
        /* ★ R434（D1）：**不能把 `b`（子项句柄）算进去**。子项的**内容**已由下面的入栈递归哈希，
         * 而句柄本身不是结构 ⇒ 两个结构相等但分别构造的项会得到不同的键。 */
        if (sp + 2u > LZ2_OBJ_NAME_HASH_NODES) return 0;
        if (n->b != LZ2_TERM_NONE) { stack[sp] = (lz2_term)n->b; sp += 1u; }
        if (n->a != LZ2_TERM_NONE) { stack[sp] = (lz2_term)n->a; sp += 1u; }
    }
    *out = h | 1u;
    /* ★ **R299（审核 #24 的 D2）**：键空间是任意 32 位，而删除标记偷了其中一个值。
     * 实测：level = 0xCCF4AD79 的 SORT 算出 0xFFFFFFFF ⇒ `absent` 把它当墓碑跳过 ⇒
     * `locate` 假否定 ⇒ 重名被接受。一处归一（仍为奇数、非 0）。 */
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

        /* ★ **R715**：**一个哈希只占一个键槽**（它存链头），重复者挂链 ⇒ 插入 O(1)。
         * 旧写对每个重复都继续线性探测下一个空槽 ⇒ 簇内第 k 次插入要走 k 步。
         * 同时修正：复用**第一个碱碑位**（旧写只看空槽，碱碑只能被跳过）。 */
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
            /* R715：在链上找 `slot1` 并摘除；链空 ⇒ 整个键槽变碱碑 */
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

/* R715：`obj_name_absent` 已删 —— `locate` 现在直接走链，**哈希槽空就提前返回**，
 * 那个函数没了调用者。留着它就是死代码（本仓不允许）。 */


/* ★ **R274（审核 #21 的 D1）**：**所有 cid 写者都必须入索引**。
 *
 * 写路径的 `find_cid` 在 `used*2 <= ic` 时把"探到空槽"当**权威不存在** ⇒ 一个建了 `cid`
 * 却没入索引的条目对写路径**永远不存在**，而读路径扫描时会顺手补写
 * ⇒ **同一输入按读历史得到不同判决**。 */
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

/* ★ **R275（审核 #21 的 D2）**：声明对它的 kind **持有一个引用**。释放时按
 * `cid = kind 号` 找回那个 KindType 并 `unref`。 */
static struct lz2_obj_ent *ent_get_mut(lz2_obj_pool *p, lz2_handle h);   /* R380 (D-1) */

static lz2_err decl_release_kind(lz2_obj_pool *p, uint32_t kind_no)
{
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_err rc;

    if (kind_no == 0u) return LZ_OK;
    /* ★ **R278（审核 #22 的 D9）**：旧版 `(void)lz2_obj_unref(...)` 丢掉被拒的释放
     * ⇒ 不可见的漏引用。现在把结果交回调用者：我们持有该 kind 的引用，
     * 所以释放失败本身就是不一致（除非有人绕过了 `set_decl_kind`）。 */
    rc = lz2_obj_find(p, kind_no, &h);
    if (rc != LZ_OK) return LZ_E_OBJ_NOT_FOUND;
    /* ★ **R282（审核 #23 的 D7）**：若这个 kind 还有打开的句柄，`unref` 会报
     * E-OM-ORPHAN-HANDLE（实测：同一组调用只差一个打开的句柄 ⇒ 计数 12 vs 13）。
     * 待死的对象已经指不到东西了 ⇒ 先用公开 API 把句柄排空（与 tmeta 分支同一政策），
     * 使"释放失败"变成**不可达**，而不是被 `(void)` 吞掉。 */
    /* R380（D-1）：声明持有的是 **pin** ⇒ 只减 pin。 */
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
    /* K-7.5：CIC 的 11 个构造子所在的语义区间不是对象类型。
     *
     * `[为什么是 11 而不是 6]` 本仓的 `lz2_tag` 有 11 个（阶段 A 加了 5 个），
     * 而 `LZ2_OBJ_TYPE_MIN` 取 16 ⇒ 11 < 16 ⇒ 11 个构造子**全部**落在
     * 不可对象化的区间内，留 5 个编号的余量给"将来再加构造子"。
     * ⚠ 若将来构造子加到 16 个以上，这个常量**必须**跟着抬 ——
     *   判据在 `test_obj.c`：断言 `LZ2_TAG_COUNT < LZ2_OBJ_TYPE_MIN`。
     *   那是**编译期就能发现**的漂移（两个常量之间的序关系），不靠记忆。 */
    return (type_id >= LZ2_OBJ_TYPE_MIN) ? 1 : 0;
}

static lz2_err create_impl(lz2_obj_pool *p, uint32_t type_id, uint8_t info_mask,
                        int allow_reserved, lz2_handle *out)
{
    uint32_t i;
    lz2_err rc;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    /* ★ **R716（审核 #708 的 D5）**：**先验池魔数**。
     * `declare` / `kind_register_defaults` 对"从未成功 init 的池"返 `INTERNAL`，而 `create`/`bind_const`
     * 原来**直接往下走**（`[实测]` 同一个坏池上 `create` 返 1、`bind_const` 返 1，
     * 而 `declare` 返 255）。同一种坏输入在几个入口上报不同的码，读代码的人无法相信其中任何一个。 */
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (!lz2_obj_layer_ok(type_id)) return LZ_E_OBJ_WRONG_LAYER;
    /* ★ **R268 注**：不加 `type_id > KIND ⇒ 拒绝`。对象层的契约是
     * "`type_id >= LZ2_OBJ_TYPE_MIN` 的都是**用户定义的对象类型**"（现有测试用 20/41/77）。
     * OBJECT-MODEL §9 的 `E-OM-TYPEKEY-UNKNOWN` 指的是 NT 式的**头类型**（D-9 的六种），
     * 在本模型里**没有对应物** ⇒ 不加这个码（未被发射的码是装饰）。 */
    /* ★ **R716（审核 #708 的 D4）**：`KIND` 也是保留值。
     *
     * 旧写只拒 `DECL` / `BIND`，于是 `create(p, KIND, 0, &h)` **成功**，造出一个**没有 kind 号的 kind**：
     * `kind_at` 返 `NONE`、又能 `bind_instance`。 kind 号只能由 `kind_register` 分配（它走
     * `allow_reserved`）—— 公开的 `create` 拿不到号，就不应该能造出这个形状。 */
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
    /* ★ **R308（实测）**：`name_hash` 必须清零。R292 新增该字段时漏了这里 ⇒
     * **复用槽带着上一任的哈希**，于是一个全新对象继承了它。
     * `invariant` 的新检查（name_hash 非 0 必须有 NAME 值）把它抓了出来。 */
    p->ents[i].name_hash = 0u;
    p->ents[i].kind_pin = 0u;    /* R380（D-1）：R308 同一纪律 —— 新 entry 不得继承陈旧的 pin */
    /* R716：R715 新增的 `name_next` 也必须在这里清零 —— 与 R308 对 `name_hash` 同一条纪律：
     * 复用槽不得继承上一任的链指针。我在 R715 加字段时漏了这一步，而它**不会被
     * `invariant` 抓到** —— 正好又是"新字段 + 旧清理清单"这个形状。 */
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
    /* 只问**单个**位：调用者传一个组合掩码是用法错误，不在这里"顺手支持"—— */
    /* 那是把两件事塞进一个接口（DUP-AUDIT 的终审一）。 */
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

/* ★★ **R711（审核 #708 的 D3 结构性修法）**：**条目的"死亡清理"只能有一份**。
 *
 * 旧实现有**两份**：普通释放（完整）与"类型降到 0 引用"的释放（漏了名字桶键、cid 键、
 * `arena_id`/`kind_pin`、KIND 退役位—— `[R710]` 先按最小修法补齐）。同一语义两处实现是本仓反复治理的对象：
 * 它会让"漏清一个字段"这类缺陷**在结构上可能再发生**。
 *
 * 调用者保留自己的语义（普通释放还要 `decl_release_kind` 与"类型可能随之死亡"）。
 *
 * 顺序纪律（两个顺序错误都真实发生过）：
 *   · `dead_cid` / `dead_kind` 必须在**清零之前**取出（R299 / R350）
 *   · 两个索引键必须在**清零之前摘**（否则实参恒为 0，`[R295]`） */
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
    /* ★ **R267（OBJECT-MODEL §4.4 / INV-OM-4）**：`ref_count == 0 ∧ handle_count > 0` 是
     * **非法**状态（E-OM-ORPHAN-HANDLE）。本实现在 `refcount → 0` 时回收，所以
     * 若还有未结束的 open，**拒绝这次 unref**（宁报错不给错状态）。 */
    if (e->refcount == 1u && e->handle_count > 0u) return LZ_E_OM_ORPHAN_HANDLE;
    /* ★ R380（D-1）：被 pin 住的 kind 不能因调用者的释放而死。 */
    if (e->refcount == 1u && e->kind_pin > 0u) return LZ_E_OM_KIND_CONSTRAINT;
    e->refcount -= 1u;
    if (e->refcount == 0u) {
        uint32_t tmeta = e->meta;
        uint32_t slot = (uint32_t)(e - p->ents) + 1u;
        /* R275 (D2): capture the kind BEFORE the clearing below zeroes `flags`. */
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
                    /* ★ **R278（审核 #22 的 D3）**：若这一次会把类型降到 0 而它**还有
                     * 打开的句柄**，那就是 INV-OM-4 的非法状态。对象即将死亡，那些句柄
                     * 反正也指不到东西了 ⇒ 清零计数后再释放，而不是把它们留在空闲槽里。
                     * 之后再 `close` 会得到具名的 BAD_REF（句柄已不存在）。 */
                    if (t->refcount == 1u && t->handle_count > 0u) t->handle_count = 0u;
                    t->refcount -= 1u;
                    if (t->refcount == 0u) {
                        /* R711：与普通路径**同一个** `ent_release`。这里曾经是一份**不完整的副本**（审核 #708 的 D3）。 */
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
    /* ★ **OBJ-RO-BIND（2026-11）**：`cid != 0` 的槽是**常量绑定**，
     * 它的 `payload` 是登记表的**被登记值** —— 只能由
     * `lz2_obj_bind_const` 写。
     *
     * `[实测，对抗性审核 agent-12]` 修前可以：
     *
     *     bind_const(p, 901, 0x5678, &hb);   // OK
     *     set_payload(p, hb, LZ2_TERM_NONE); // OK —— 但 bind_const 自己拒绝 NONE
     *     resolve_const(p, 901, &out);       // OK + out == 0  ← 静默抦开绑定！
     *     set_payload(p, hb, 0x9999);        // OK
     *     resolve_const(p, 901, &out);       // OK + out == 0x9999  ← 映射被静默重写！
     *
     * ⇒ 通用的 term 载荷 setter 绕过了登记表的不变量
     *   （`ind != NONE`）。用现成的 `LZ_E_OBJ_READONLY`（65，之前无人用）。
     *
     * ⚠ 若将来要"一个对象既是 Const 又有 term 载荷"，
     *   正确方向是**拆成两个字段**，不是让 setter 任意覆盖登记值。 */
    if (e->cid != 0u) return LZ_E_OBJ_READONLY;
    e->payload = (uint32_t)payload;
    return LZ_OK;
}

lz2_err lz2_obj_payload(const lz2_obj_pool *p, lz2_handle h, lz2_term *out)
{
    const struct lz2_obj_ent *e;
    /* ★ **OBJ-BOUNDARY**：`out == NULL` 是**调用者的用法错** ⇒ `INTERNAL`，
     * 与 `create` / `bind_const` / `resolve_const` 一致；
     * 而"句柄坏了"才是 `BAD_REF`。修前两者合并成 `BAD_REF`。 */
    if (out == NULL) return LZ_E_INTERNAL;
    e = ent_get(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    *out = (lz2_term)e->payload;
    return LZ_OK;
}

/* ★ **OBJ-INDREG**（2026-11）：`Const(id) ↔ Ind` 登记表。
 *
 * 参数校验与边界见 `obj.h` 的契约（本片没有消费者）。 */
lz2_err lz2_obj_bind_const(const lz2_arena *a, lz2_obj_pool *p,
                           uint32_t const_id, lz2_term ind, lz2_handle *out)
{
    uint32_t i;
    lz2_err rc;

    if (p == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_HANDLE_NONE;
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;   /* R716 (audit #708 D5) */
    /* ★ **R307（审核 #26 的 D1）**：cid 不得等于墓碑哨兵 0xFFFFFFFF。
     * 实测：cap=8 时 `cid=0xFFFFFFFF` 与 `cid=31` 同桶；后者的插入把前者的键当空墓碑覆盖 ⇒
     * 活对象对 `find/undeclare` 永久不可见，而**同一个 cid 还能再次声明**（重复活 cid）。 */
    if (const_id == 0u || const_id == LZ2_IDX_TOMB) return LZ_E_BAD_REF;
    if (ind == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    if (a == NULL) return LZ_E_INTERNAL;
    if (lz2_get(a, ind) == NULL) return LZ_E_BAD_REF;

    /* 重复绑定 ⇒ 拒绝（不静默覆盖）。走索引，不是全扫。 */

    {
        /* ★ **R417（审核 #415 的缺陷 2）**：重复绑定的检查走 **cid 索引**（O(1)），
         * 不再全扫 `p->used`（O(n)）。cid 在池内**唯一**（索引保证），所以
         * "存在同 cid 的活对象" 与"存在重复绑定"是同一件事。
         * 审核实测：旧全扫在 1M 对象下单次绑定 **5.18 ms**；整批 O(N²)。 */
        lz2_handle dup = LZ2_HANDLE_NONE;

        if (lz2_obj_find(p, const_id, &dup) == LZ_OK) return LZ_E_BAD_REF;
    }

    /* ★ **R258**：与 `create_impl` 同一个分配器 ⇒ 回收、世代、计数全部一致。 */
    rc = alloc_slot(p, &i);
    if (rc != LZ_OK) return rc;

    p->ents[i].type_id = LZ2_OBJ_TYPE_BIND;
    p->ents[i].refcount = 1u;
    p->ents[i].payload = (uint32_t)ind;
    p->ents[i].ty = 0u;
    p->ents[i].height = 0u;
    p->ents[i].meta = 0u;
    p->ents[i].epoch = 0u;
    p->ents[i].name_hash = 0u;   /* ★ **R356（D1）**：与 `create_impl` 同一纪律 —— 新建记录不得继承槽里的旧名字哈希 */
    p->ents[i].arena_id = 0u;
    p->ents[i].flags = 0u;
    {
        uint32_t bi;
        for (bi = 0u; bi < 6u; bi += 1u) p->ents[i].info_scalar[bi] = 0u;
        for (bi = 0u; bi < 2u; bi += 1u) p->ents[i].info_termv[bi] = 0u;
    }
    p->ents[i].cid = const_id;
    p->ents[i].info_mask = 0u;
    p->ents[i].handle_count = 0u;
    idx_insert_cid(p, const_id, i + 1u);   /* R274 (D1) */
    p->live += 1u;
    *out = h_make((uint32_t)p->ents[i].gen, i + 1u);
    return LZ_OK;
}

lz2_err lz2_obj_resolve_const(const lz2_obj_pool *p, uint32_t const_id,
                               lz2_term *out_ind)
{

    if (p == NULL || out_ind == NULL) return LZ_E_INTERNAL;
    /* ★ **X-19**：失败时写**明显错值**（不留上一次的旧值）。
     * `[实测]` 修前未命中时 `*out_ind` 保持哨兵（调用者若只看
     * kind/忽略 err，会拿到上一次的旧 ind）。 */
    *out_ind = LZ2_TERM_NONE;
    /* ★ **R307（审核 #26 的 D1）**：cid 不得等于墓碑哨兵 0xFFFFFFFF。
     * 实测：cap=8 时 `cid=0xFFFFFFFF` 与 `cid=31` 同桶；后者的插入把前者的键当空墓碑覆盖 ⇒
     * 活对象对 `find/undeclare` 永久不可见，而**同一个 cid 还能再次声明**（重复活 cid）。 */
    if (const_id == 0u || const_id == LZ2_IDX_TOMB) return LZ_E_BAD_REF;
    {
        /* ★ **R417（审核 #415 的缺陷 3）**：同上，走索引。D3 (R184) 的"只认 BIND"仍然成立 ——
         * cid 唯一 ⇒ 命中后看 `type_id` 就够，不需要扫。 */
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

/* ★ **R354（审核 #45 的 D4）**：**一条**空闲槽判据，`invariant` 与 `survey` 共用。
 *
 * 旧版两处各写一份：`invariant` 要求**全字段**为空（含 cid/payload/ty/height/meta/flags/info_*），
 * 而 `survey` 只看四个字段 ⇒ 带残留的槽被一方当"垃圾"、另一方当"活对象"
 * （审核实测：带 stale `type_id=99` 的槽让 survey 虚增 live；带 stale `cid` 的槽被静默吞掉）。
 * 一个"整表转储面"必须与不变量用**同一条**判据，否则它报的不是同一个世界。 */
static int slot_is_free(const struct lz2_obj_ent *e)
{
    uint32_t bi;

    if (e == NULL) return 0;
    /* ⚠ **不查 `gen` 与 `next_free`**：它们是**槽的生命周期/链表**，不是对象内容；
     * 一个已释放的槽 `gen > 0` 且常在 free-list 上（`next_free != 0`），查它们会把
     * **正常的空闲槽**判成"非空闲"。 */
    if (e->type_id != 0u || e->info_mask != 0u || e->handle_count != 0u ||
        e->refcount != 0u || e->cid != 0u || e->payload != 0u || e->ty != 0u ||
        e->height != 0u || e->meta != 0u || e->flags != 0u || e->epoch != 0u ||
        e->arena_id != 0u || e->name_hash != 0u) {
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
    /* ★ **OBJ-MAGIC（2026-11）**：先确认这是**一个初始化过的池**。
     * 修前直接读 `p->cap`/`p->ents` ⇒ 一块被踩坏的内存会让自检本身崩掉。 */
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (p->used > p->cap) return LZ_E_INTERNAL;
    if (p->live > p->used) return LZ_E_INTERNAL;

    for (i = 0u; i < p->cap; i += 1u) {
        const struct lz2_obj_ent *e = &p->ents[i];
        if (e->refcount != 0u) {
            live += 1u;
            /* 活动槽必须有一个**合法**的对象类型（K-7.5 的下界）。 */
            if (!lz2_obj_layer_ok(e->type_id)) return LZ_E_INTERNAL;
            /* K-7.3（R182）：实例的 `meta` 必须指向一个**活着的类型对象**。 */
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
            /* D9 (R193)：**值不得在掩码之外存在**。
             * 一个非零的 `info_*` 而没有对应的头 ⇒ 凭空出现的值。
             * （值为 0 是合法的："头在但值尚未设置"。） */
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
            /* ★ **OBJ-INV-CID（2026-11）**：常量绑定的两个不变量。
             *
             * `[实测，对抗性审核 agent-12]` 修前 `invariant` 对
             * `cid`/`payload` **零覆盖** ⇒ 被原始写入 `cid` 的活动槽
             * 会变出一个 `resolve_const` 能命中的**鬼绑定**，而本函数报 OK：
             *
             *     create(21) -> hc;  raw_slot(hc).cid = 4242; raw_slot(hc).payload = 0x7777;
             *     invariant()  => OK            // ⇐ 应该 INTERNAL
             *     resolve_const(4242) => OK 0x7777  // ⇐ API 从未建过这个绑定
             *
             * → 要么是一个合法绑定（`type_id == LZ2_OBJ_TYPE_MIN` 且 `payload != 0`），
             *   要么 `cid == 0`（普通对象）。 */
            if (e->cid != 0u) {
                /* D6 (R193)：登记/声明记录**不是实例**（不得带 meta）。 */
                if (e->meta != 0u) return LZ_E_INTERNAL;
                /* Two LEGAL shapes (R180):
                 *   bind_const  : cid + payload(=Ind), ty == 0
                 *   declare     : cid + ty(=declared type), payload = body (may be 0
                 *                 for an opaque declaration)
                 * Anything else is a hand-written `cid` => ghost binding => INTERNAL.
                 * The `ty` field is only ever written by `lz2_obj_declare`, so a raw
                 * write cannot satisfy the second shape by accident. */
                /* D3 (R184)：按 `type_id` 分形状，而不是按"有没有 ty"猜。 */
                if (e->type_id == LZ2_OBJ_TYPE_DECL) {
                    if (e->ty == 0u) return LZ_E_INTERNAL;      /* 声明必须有类型 */
                    /* R267 / INV-OM-4: ref_count == 0 ∧ handle_count > 0 是非法状态。 */
                    if (e->refcount == 0u && e->handle_count > 0u) return LZ_E_INTERNAL;
                    /* R275 (D2): the kind bits must name a **live KindType**. With reference
                     * counting this should be unreachable; the check is defence in depth. */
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
                    /* ★ **R266**：kind 是对象（OBJECT-MODEL §16），它的形状是
                     * "cid = kind 号 + payload = 九个字段的打包 + ty == 0"。
                     * ⇒ 它不是声明、也不是绑定，而是第三种合法形状。 */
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
            /* D3/D4 (R184)：有 `ty` 但**没有** `cid` ⇒ 一条丢了绑定的声明
             * （从前它能伪装成绑定形状）。 */
            if (e->cid == 0u && e->ty != 0u) return LZ_E_INTERNAL;
            /* D6 (R193)：保留形状（BIND/DECL）**必须带 cid**，
             * 否则它们是无名的假记录。 */
            if (e->cid == 0u &&
                (e->type_id == LZ2_OBJ_TYPE_BIND ||
                 e->type_id == LZ2_OBJ_TYPE_DECL)) {
                return LZ_E_INTERNAL;
            }
            /* ★ **R308（审核 #26 的账）**：名字与它的索引记账必须一致。
             *
             * 方向是**单向**的：`name_hash != 0` ⇒ 必须有 NAME 位且已存值。反方向
             * （有值必须有哈希）需要 arena 重算，而本函数没有 arena；而且
             * "不可哈希"的名字合法地带 0 哈希（退回扫描）。那一半由
             * `test_obj_theta_closed` 的行为判据守。 */
            if (e->name_hash != 0u &&
                ((e->info_mask & (uint8_t)LZ2_OBJ_INFO_NAME) == 0u ||
                 e->info_termv[0] == 0u)) {   /* NAME is the FIRST term bit => slot 0 */
                return LZ_E_INTERNAL;
            }

            /* D9 (R193)：`flags` 是**闭合位集**。 */
            if ((e->flags & (uint8_t)0x80u) != 0u) {   /* R269: bits 0..6 are used, 7 is closed */
                return LZ_E_INTERNAL;
            }
        } else if (!slot_is_free(e)) {
            /* ★ **R357（审核 #46 的 D1 后半）**：这里原本是 `slot_is_free` 的**手写副本**；
             * R354 的注释却已声称"两处共用" —— 实际上 `survey` 是它唯一的调用点。
             * 副本比共用判据**少查** `epoch`/`arena_id`/`name_hash` ⇒ 新增字段只在一处清时它静默通过
             * （审核实测：重新 init 后 `survey` live=1 而 `count`=0）。现在**真的**共用。 */
            return LZ_E_INTERNAL;
        }
    }
    if (live != p->live) return LZ_E_INTERNAL;
    return LZ_OK;
}

/* ==================================================================== */
/* 常量声明（R180）：把 `lz2_env` 四个回调所需的事实存进池       */
/* ==================================================================== */

/* 按 `cid` 线性查找活动槽。声明期设施，不在判定热路径上（K-7.6/K-7.7）。 */
static struct lz2_obj_ent *find_cid(lz2_obj_pool *p, uint32_t const_id)
{
    uint32_t i;

    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC || const_id == 0u) return NULL;

    /* ★ **R241（尺度）**：写路径也走索引。
"
     * 旧版每次 `declare` 都线性扫 `used` 项 ⇒ 声明 N 个对象是 **O(N²)**。
     * `[实测]` 20000 次 declare = 252 ms（12.6 µs/次）。现在：先查索引，并在**负载 ≤ 0.5**
     * 时把"空槽"当作**权威的不存在**（因为此时每个 cid 都能装进索引）。
     * 条目数组仍然权威：命中仍要校验 `refcount != 0 && cid 匹配`。 */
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
    /* R234: open addressing over the index; the ENTRY ARRAY stays authoritative. */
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

    /* ★ **R296（实测到的第三个悬崖）**：这里一直缺一条“**权威不存在**”的提前返回，于是每一次
     * miss 都要扫 Θ(used)；重声明 N 个已释放的 cid 就是 Θ(N²)（实测：2 万重声明 19.6 us/次，
     * 新声明 0.05；20 万时 55 s 跑不完）。
     *
     * 依据的不变量：**每个活声明都有一个键**（declare/load/bind_const/kind_register 都插入；
     * R295 已使键在条目死亡时被摘除）⇒ 探测断开就能证明不存在。该前提的判据是
     * `test_obj_cid_unique`。负载因子守卫保留了高载时的回退扫描。 */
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
                    /* ★ **R237（审核 #16 的 F1）**：键已存在但它指向的条目已死
                     * （undeclare → declare 同一个 cid）。旧版这里直接 `break` 而**不刷新** ⇒
                     * 下一次查询又命中旧 slot、又回退线性扫描 ⇒ **永不自愈**。
                     * 实测：两个池 used 相同（4000），毒化后 5150 ns/次 vs 对照 50 ns/次。 */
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

/* ★ **OBJ-DECL-VALIDATE**（R231）：`declare` 与 `declare_check` 共用**同一份**校验。
 * 分两份写法就是"预检说可以、真实声明却拒绝"的来源，而那种不一致比没有预检更坏。 */
static lz2_err decl_validate(const lz2_arena *a, lz2_obj_pool *p,
                             uint32_t const_id, lz2_term type, lz2_term body,
                             int transparent)
{
    /* ★ **R307（审核 #26 的 D1）**：cid 不得等于墓碑哨兵 0xFFFFFFFF。
     * 实测：cap=8 时 `cid=0xFFFFFFFF` 与 `cid=31` 同桶；后者的插入把前者的键当空墓碑覆盖 ⇒
     * 活对象对 `find/undeclare` 永久不可见，而**同一个 cid 还能再次声明**（重复活 cid）。 */
    if (const_id == 0u || const_id == LZ2_IDX_TOMB) return LZ_E_BAD_REF;
    if (type == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    /* D2 (R186)：句柄必须**真的存在**。`lz2_get` 是 arena 的权威查询。
     * 没有 arena 就不能验 ⇒ 宁拒绝（INTERNAL）也不声明一个可能悬空的类型。 */
    if (a == NULL) return LZ_E_INTERNAL;
    if (lz2_get(a, type) == NULL) return LZ_E_BAD_REF;
    if (body != LZ2_TERM_NONE && lz2_get(a, body) == NULL) return LZ_E_BAD_REF;
    /* 自相矛盾的声明：无体却声称可展开 */
    if (body == LZ2_TERM_NONE && transparent != 0) return LZ_E_BAD_REF;
    /* 不得与已有声明重名（不静默覆盖） */
    if (find_cid(p, const_id) != NULL) return LZ_E_BAD_REF;
    return LZ_OK;
}

/* ★ **OBJ-PRECHECK（R231）**：只校验、不分配。前端可以先把**整批**声明过一遍
 * 预检，再逐条 `declare`（单条本就原子）⇒ 得到"要么全成、要么全不成"，
 * 而不需要回滚槽位（不违 S-24/R191 的`used` 只增）。 */
lz2_err lz2_obj_declare_check(const lz2_arena *a, const lz2_obj_pool *p,
                              uint32_t const_id, lz2_term type, lz2_term body,
                              int transparent)
{
    lz2_err e;

    if (p == NULL) return LZ_E_INTERNAL;
    e = decl_validate(a, (lz2_obj_pool *)(uintptr_t)p, const_id, type, body,
                      transparent);
    if (e != LZ_OK) return e;

    /* ★ **R237（审核 #16 的 F4）**：容量条款必须在**预检**里。
     * `[R231 文档]` 自己写着"预检说可以、真实声明却拒绝"比没有预检更坏，
     * 而实测正是那个形状：池满时 check=0、declare=ARENA_FULL。原因是容量拒绝发生在
     * 后一步 `create_impl`。⇒ 在这里补上，使"预检 OK ⇒ 单条 declare OK"成立。
     * ⚠ 不放进 `decl_validate`：那会改变 `declare` 的**错误优先级**（先报容量而不是先报重名）。 */
    if (lz2_obj_room(p) == 0u) return LZ_E_ARENA_FULL;
    return LZ_OK;
}

/* ★ **OBJ-CAPACITY（R231）**：`count` 回答的是**活对象数**，而用户真正要知道的是
 * "还能放多少"。实测：`used == cap` 后 `count() == 0` 依然会拿到 ARENA_FULL。
 * ⇒ 把 `used` / `cap` 显式化（只读）。`used` 是**历史总数**，不是并发数（S-24）。 */
/* ★ **OBJ-CID-ADDRESSING（R232）**：句柄只在 `declare` 时出现**一次**，之后无法
 * 从 cid 取回 ⇒ 每个前端都得外挂一张"不可从内核重建"的表。而前端的
 * 稳定主键是 CIC 的 cid，不是句柄。
 *
 * 三件套（全部只读/已有原语的组合，不改现有契约）：
 *
 *   find(p, cid, &h)         cid → 活句柄；不存在 ⇒ OBJ_NOT_FOUND
 *   undeclare(p, cid)        "删一条声明"＝find + unref。不退容量（S-24），已在文档写明
 *   next(p, from, &h)        按句柄升序遍历活对象；from = LZ2_HANDLE_NONE 从头开始
 *
 * ⚠ `undeclare` **不是**"强制删"：它就是 `unref`。若前端额外 `ref` 过，它只减一。
 *   这一点写在注释里，因为"删了却还在"是难排查的错觉。 */
/* ★ **OBJ-SET-NAME（R233，审核 #15 的 D）**：写名字之前**先问 `locate`**。
 *
 * `lz2_obj_set_info_term` 是裸写者：它不查重名，所以前端可以把同一个名字
 * 写到若干个对象上而永远不知道；而为此存在的 `LZ_E_OBJ_BAD_NAME`(66)
 * 在全 `src/` **没有任何发射者**。
 *
 * 语义：
 *   · `locate(name, self=h)` 报冲突 ⇒ 返回 `LZ_E_OBJ_BAD_NAME`，**不写入**（不部分生效）
 *   · `locate` 本身的错（`a == NULL` / `name == NONE`）原样透传
 *   · `p == NULL`：`locate` 对空对象层返 `LZ_OK` 无冲突 ⇒ 继续走 `set_info_term`，
 *     由它报 `INTERNAL`（单一出口）
 *
 * ⚠ 它**不**强制"旧名字必须先清掉"：改名是 `set_info_term` 的覆盖语义。
 * 它也**不**保证并发下的原子性（池由调用者拥有，单线程下成立）。 */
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
        /* R275 (D2): only a DECLARATION can be undeclared -- a kind or a binding that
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

/* ★ **R252**：`used == cap` 不再等于"满"。room = (cap - used) + free_count。
 * 这是 R231 那条契约（预检与真实声明同答案）在 free-list 下的正确形式。 */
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
    /* R259：一个被作废的池（加载失败后 magic=0）必须报 INTERNAL，
     * 而不是靠 room 读 0 去报 ARENA_FULL（那会误导成“池满了”）。 */
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;

    e = decl_validate(a, p, const_id, type, body, transparent);
    if (e != LZ_OK) return e;

    e = create_impl(p, LZ2_OBJ_TYPE_DECL, info_mask, 1, &h);
    if (e != LZ_OK) return e;

    ent = &p->ents[h_idx(h) - 1u];   /* R252: 句柄带世代 */
    ent->cid = const_id;
    ent->ty = (uint32_t)type;
    ent->payload = (uint32_t)body;
    ent->height = height;
    ent->flags = (transparent != 0) ? (uint8_t)LZ2_OBJ_FLAG_TRANSPARENT : 0u;
    /* R197: record the arena's OWN identity, not a caller-supplied number. */
    ent->epoch = lz2_arena_gen(a);
    ent->arena_id = (uintptr_t)a;

    /* R241: the index must be filled at DECLARATION time, otherwise a miss in it could
     * never be trusted (the write path would have to keep scanning).
     *
     * ★ **R282（审核 #23 的 D6）**：这里曾是**第四份**手写的插入循环（与 `idx_insert_cid`
     * 同事不同写法）。R280 的注释说"四个写者共用一个函数"，在它还在时不成立。
     * 现在四个写者（declare / load / kind_register / bind_const）真的只用一个实现。 */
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

/* ==================================================================== */
/* K-7.1/K-7.2 可选头的值（R181） + K-7.4 locate                        */
/* ==================================================================== */


/* ★ **R242：密集下标**。位位置直接下标会让每个条目都带 96 B 存储；
 * 而只有 6 个标量位、2 个项位 ⇒ 56 B。「一个头一个槽」不变。 */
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
    /* R263: a value above 0xFFFFFFFF is REFUSED (never truncated). */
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
    *out = (uint64_t)e->info_scalar[scalar_pos(bit)];   /* R263: zero-extended */
    return LZ_OK;
}

lz2_err lz2_obj_set_info_term(const lz2_arena *a, lz2_obj_pool *p,
                              lz2_handle h, uint8_t bit, lz2_term t)
{
    struct lz2_obj_ent *e;

    if (!is_single_bit(bit)) return LZ_E_BAD_REF;
    if (!is_term_bit(bit)) return LZ_E_BAD_REF;
    if (t == LZ2_TERM_NONE) return LZ_E_BAD_REF;
    /* D7 (R192)：句柄必须存在。 */
    if (a == NULL) return LZ_E_INTERNAL;
    if (lz2_get(a, t) == NULL) return LZ_E_BAD_REF;
    e = live_ent(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    if ((e->info_mask & bit) == 0u) return LZ_E_OBJ_NOT_FOUND;
    /* ★ **R240（审核 #16 的 F6）**：这个对象的项必须来自**它被声明时的那个
     * arena 与那个世代**（R197 对 type 已经这样了）。否则一次 `lz2_arena_init` 会让
     * 已存的句柄静默指向**另一个项** —— 审核实测：`set_name` 的判决随之翻转，而唯一性
     * 静默失效。
     *
     * ★★ **R730（对抗审核 H-1，高严重度）**：上面那条"纯 `create` 的条目**豁免**"是**错的**。
     *
     * `[实测]` `create(p, NAME, ...)` 造一个对象、`set_info_term(a, p, h, NAME, Sort(5))`、
     * 然后 `lz2_arena_init` 重新初始化同一个 arena（gen 1→2）：
     * 旧写因为 `e->arena_id == 0` 整条跳过守卫 ⇒ `get_info_term` 返回 **OK** 且给出
     * 那个**已经不属于这个世代**的句柄（实测 out=1，指向 re-init 之后另一个项）。
     * 同一场景若走 `declare` 则正确返回 `LZ_E_BAD_REF`。
     *
     * 为什么"豁免"站不住：`set_info_term` 已经把**来自 arena `a`**的项写进条目，
     * 从那一刻起这个条目就**有** arena 可比了。"从来没记录过"和"从来没存过项"是两件事。
     *
     * ⇒ 修法：**写入项的同时记录 `(arena_id, epoch)`**（下面的 `e->arena_id` / `e->epoch`）。
     * 这样三个读取点（本函数、`get_info_term`、`locate`）用的是同一条守卫，不必改守卫本身。
     *
     * ⚠ 后果（有意）：一个已经存了 A 世代名字的对象，若再用 B 世代/别的 arena 去 set，
     * 会被上面的守卫拒成 `LZ_E_BAD_REF`。那是对的——项句柄是 arena 相对的。 */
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
    /* R730\uff1a\u628a**\u8fd9\u4e2a\u9879\u7684 arena \u8eab\u4efd**\u4e0e\u9879\u4e00\u8d77\u8bb0\u4e0b\u3002\u5426\u5219 `create` \u51fa\u6765\u7684\u5bf9\u8c61
     * \u5728 `lz2_arena_init` \u4e4b\u540e\u9759\u9ed8\u6307\u5411\u53e6\u4e00\u4e2a\u9879\uff08H-1\uff09\u2014\u2014 \u4e0a\u9762\u90a3\u6761\u5b88\u536b\u5bf9
     * `arena_id == 0` \u7684\u6761\u76ee\u662f**\u8df3\u8fc7**\u7684\u3002 */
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
    if (a == NULL) return LZ_E_INTERNAL;   /* R192：不能验 ⇒ 不回答 */
    if (!is_single_bit(bit)) return LZ_E_BAD_REF;
    if (!is_term_bit(bit)) return LZ_E_BAD_REF;
    e = live_ent_c(p, h);
    if (e == NULL) return LZ_E_BAD_REF;
    if ((e->info_mask & bit) == 0u) return LZ_E_OBJ_NOT_FOUND;
    if (e->info_termv[term_pos(bit)] == 0u) return LZ_E_OBJ_NOT_FOUND;
    /* ★ **R240（F6）**：世代不对 ⇒ 存着的那个句柄**不是**当年写进去的项（另一个世代里
     * 它可能指向完全无关的东西）。宁报错不给错。 */
    if (e->arena_id != 0u &&
        (e->arena_id != (uintptr_t)a || e->epoch != lz2_arena_gen(a))) {
        return LZ_E_BAD_REF;
    }
    /* D7 (R192)：存储的句柄已不存在 ⇒ **报错**，不当没有这个头。 */
    if (lz2_get(a, (lz2_term)e->info_termv[term_pos(bit)]) == NULL) {
        return LZ_E_BAD_REF;
    }
    *out = (lz2_term)e->info_termv[term_pos(bit)];
    return LZ_OK;
}

/* 有界节点计数（R184）。`budget` 耗尽 ⇒ 返 0（不可靠）。
 *
 * 为什么不进表元：本函数只需要**必要条件**（结构相等 ⇒ 数相等）；
 * 表长计入但不递归元素，仍然是确定性的。 */
/* 有界节点计数（R184，**R190 修**）。`budget` 耗尽 ⇒ 返 0（不可靠）。
 *
 * `[R189 审核 D1]` 旧版对 Ind/Case 的**表元素只加表长、不递归**
 * ⇒ "节点数" 不是 `struct_eq` 工作量的上界，于是 2048 元的一张表
 * 计数 2050、而 `struct_eq` 已经在槽栈上爆掉并返 0
 * ⇒ “小到可以信” 的判断失效 ⇒ **静默放行重名**。
 *
 * 现在：**表元素也递归** ⇒ 计数是真实节点数的上界。 */
/* 有界节点计数（R184，**R198 改为迭代**）。
 *
 * `[R195 审核 D6]` 旧版是**递归 C 函数**，帧长 128 B ⇒ 1024 节点需 ~160 KB
 * C 栈；而一个**自指的 `Fix` 别名**（5 个节点）就能把深度打满 ⇒ 64 KB
 * 工作线程上直接 `0xC00000FD`。"主栈够大"是**契约**，不是保证。
 *
 * 现在：**显式栈**，容量 = 预算（本身就是"不可信"的阈值）。
 * 栈溢出 ⇒ 返 0（不可靠 ⇒ 按冲突报）；**死循环不可能**：每一轮
 * 必定消耗一个栈元素并计入一个节点。 */


/* 压入一张表的全部元素（表头本身不是项）。 */


/* 入口：`limit` 既是**节点上界**也是**栈容量**。成功 ⇒ 1 并写 `*n`。 */
/* ★ **R717（审核 #708 的 D6）**：**私有副本已删**。这里曾经有一份 `node_count_bounded`，
 * 与 `term.c` 的 `lz2_struct_size_bounded` **逐字对应**（同样的表元处理、同样的 `cnt > limit`、同样的栈上界）。
 *
 * `term.h` 一直声称它是"一份实现、对象层与 `whnf` 共用"—— 那句话**现在才是真的**。
 * 两份实现的危害不是一次性的：它们会**各自演化**（R708 刚把共享那份的
 * `limit` 前置条件改成钳制，而这份副本仍在"超限 ⇒ 返 0"），而它们瘦得一模一样。 */




/* ★ **R715**：**单个候选**的判定（从 `lz2_obj_locate` 的循环体抽出，逻辑一字未改）。
 *
 * 每一个分支都是一次历史修复：死条目 / 自己 / 无 NAME 位 / NAME 值为 0 ⇒ 跳过；
 * 世代不对 ⇒ 跳过（R240 F6）；悬空的已存 NAME ⇒ `BAD_REF`（D7/R192）；
 * `struct_eq` 相等 ⇒ 冲突；两侧不可数 ⇒ 保守当冲突（R237）。 */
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
    /* 空对象层 ⇒ 无冲突，**不需要 arena**（R184） */
    if (p == NULL) return LZ_OK;
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (a == NULL) return LZ_E_INTERNAL;

    name_counted = lz2_struct_size_bounded(a, name, LZ2_OBJ_LOCATE_NODES, &n_name);

    /* ★ **R715**：沿**哈希链**走。结构相等的名字必定同哈希 ⇒ 不同哈希的条目**不可能**是冲突。
     * 旧写扫 `p->used`（每次调用 O(活条目)）。不可哈希的名字（它不在表里）回退全扫。 */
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
/* K-7.3（R182）：类型 / 实例二分                                        */
/* ==================================================================== */

lz2_err lz2_obj_create_type(lz2_obj_pool *p, uint8_t info_mask, lz2_handle *out)
{
    return lz2_obj_create(p, LZ2_OBJ_TYPE_META, info_mask, out);
}

/* 公开入口：**不**允许保留值（R190 D4）。 */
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

/* ★ **OBJ-IS-RECORD-NAME（R236）**：`is_record` 的名字会被读成**"CIC 的 record 类型"**，
 * 而它实际上问的是**"登记记录"**（`cid != 0` 的那一类，BIND 也算）。
 * `[审核 #15 的 G]` 这个误读会让前端去寻找不存在的"记录字段读写"API。
 *
 * ⇒ 加一个名字正确的别名（**纯加性**；旧名保留，契约不变）。 */
int lz2_obj_is_registry_record(const lz2_obj_pool *p, lz2_handle h)
{
    return lz2_obj_is_record(p, h);
}

int lz2_obj_is_record(const lz2_obj_pool *p, lz2_handle h)
{
    const struct lz2_obj_ent *e = live_ent_c(p, h);

    if (e == NULL) return 0;
    /* R196: a registry/declaration record is exactly "has a cid". */
    return e->cid != 0u ? 1 : 0;
}

int lz2_obj_is_instance(const lz2_obj_pool *p, lz2_handle h)
{
    const struct lz2_obj_ent *e = live_ent_c(p, h);

    if (e == NULL) return 0;
    /* D5 (R190，审核 #10)：二分是"`type_id == META` ⇒ 类型，
     * 否则 ⇒ 实例"（`obj.h` 自己的字）。旧版用 `meta != 0`
     * 扌充"已绑定"，于是普通对象"既非类型也非实例"——
     * 第三态，直接破坏 K-7.3。 */
    /* 三种活对象：类型（META）、实例（**普通对象**）、登记/声明记录（cid!=0）。
     * 只有普通对象才是"实例"—— 否则登记记录会被当成可绑定的实例。 */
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
    /* D6 (R183)：不得把一个**已死的**类型句柄当答案返回。
     * `unref` 分不清"创建者的引用"与"实例的引用"，超权的 `unref`
     * 能把类型弄死而实例仍在 ⇒ 这里必须当场验。 */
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

    /* R184：**自指检查前移**。注意诚实的定性：
     * 本条与下面两个类型检查**结果重复** —— 非类型自指会被"target 不是类型"拒，
     * 类型自指会被"inst 是类型"拒。所以它**不是**一条独立规则，也没有判据能
     * 区分"有没有它"。前移只是让它成为第一位判据（可读性 + 早退），
     * **不声称修了缺陷**。 */
    if (inst == type_obj) return LZ_E_BAD_REF;
    /* D4 (R190)：实例必须是**普通对象**。DECL/BIND 是保留形状，
     * 它们不能变成某个对象类型的实例（那会把两件事叠在一个槽上）。 */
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
/* Stage E \u2014 \u5e8f\u5217\u5316\uff08R248\uff09\uff1a**\u53ea**\u5e8f\u5217\u5316\u5bf9\u8c61\u8868\uff0c\u9879\u7531\u8c03\u7528\u8005\u7ed9\u7a33\u5b9a id */
/* ==================================================================== */
/*
 * ## \u4e3a\u4ec0\u4e48\u5206\u5c42\u6210\u8fd9\u6837
 *
 * \u5bf9\u8c61\u8868\uff08cid \u2192 type/body/height/name\uff09\u662f**\u53ef\u642c\u8fd0**\u7684\uff1b\u800c\u9879\u4f4f\u5728 arena \u91cc\uff0c\u4e0d\u5c5e\u672c\u6a21\u5757\u3002
 * \u21d2 \u672c\u6a21\u5757\u5e8f\u5217\u5316\u8868\uff0c**\u9879\u7684\u8eab\u4efd\u7531\u8c03\u7528\u8005\u63d0\u4f9b**\uff08`term_id` / `term_of`\uff09\u3002
 * \u8fd9\u4e0e\u5df2\u6709\u5206\u5c42\u4e00\u81f4\uff0c\u4e5f\u907f\u5f00\u4e86"\u628a arena \u7684\u5e03\u5c40\u4e5f\u5199\u8fdb\u6587\u4ef6"\u90a3\u4e2a\u66f4\u5927\u7684\u5de5\u7a0b\u3002
 *
 * ## \u5b57\u8282\u6d41\uff08\u7248\u672c\u5316\uff0c\u5168\u5c0f\u7aef u32\uff09
 *
 *     magic "LZ2O" | version=1 | cap | used | live | n_entries
 *     per entry: cid | type_id | ty | payload | height | flags_and_mask | epoch | meta
 *                | 6 x scalar(u64 \u62c6\u4e24\u4e2a u32) | 2 x term-id(u32)
 *
 * ## \u5916\u90e8\u4e0d\u53ef\u4fe1\uff08R2\uff09
 *
 * \u52a0\u8f7d\u5668\u5bf9**\u6bcf\u4e00\u4e2a**\u5b57\u6bb5\u53d6\u8bc1\uff1a\u9b54\u6570/\u7248\u672c\u3001`n_entries <= cap`\u3001\u6761\u76ee\u8ba1\u6570\u4e0e `used`,
 * cid \u975e 0 \u4e14**\u4e0d\u91cd\u590d**\u3001term id \u5fc5\u987b\u80fd\u8bd1\u56de\u771f\u9879\u3001\u4e14\u6bcf\u6761\u8bfb\u5165\u540e\u8d1f\u8f7d\u4e0d\u8d85\u8fc7\u6c60\u7684 `cap`\u3002
 * \u8bfb\u5931\u8d25 \u21d2 \u8fd4\u56de\u5177\u540d\u9519\u8bef\uff1b**\u6c60\u5728\u9519\u8bef\u540e\u5904\u4e8e\u672a\u5b9a\u4e49\u72b6\u6001**\uff08\u6587\u6863\u5199\u660e\uff1a\u9700\u91cd\u65b0 `pool_init`\uff09\u3002
 */

#define LZ2_OBJ_IO_MAGIC 0x4F325A4Cu   /* "LZ2O" \u5c0f\u7aef */
/* ★ **R352（审核 #45 的 D3）**：**3** —— 多了一个 `retired_mask`。退役集是**表状态**：
 * 它不存在就意味着"裁入后同号可以重新使用"，那是一个静默的语义强化。
 * v2 流由版本比对**具名拒绝**（`LZ_E_BAD_REF`），而不是误读。 */
#define LZ2_OBJ_IO_VERSION 4u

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

/* ★ **R337（U-9）**：只读转储。只度量、不修改 —— 池是 `const`，回调不能反向改它。 */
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
            continue;                    /* R354: the invariant's own definition, shared */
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

    if (p == NULL || p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    if (io == NULL || io->write == NULL || io->term_id == NULL) return LZ_E_INTERNAL;

    for (i = 0u; i < p->used; i += 1u) {
        if (p->ents[i].refcount == 0u) continue;
        n_live += 1u;
        /* ★ **R259（审核 #18 的 D13）**：流**只承载声明**。
         * 类型对象（`cid == 0`）与常量绑定无法用这个格式表达
         * （它们靠 `meta`/`payload` 相互引用）。旧版会把它们**静默丢弄**。
         * 宁报错不给错：直接拒绝保存。 */
        if (p->ents[i].type_id != (uint32_t)LZ2_OBJ_TYPE_DECL ||
            p->ents[i].cid == 0u) {
            return LZ_E_BAD_REF;
        }
    }
    if (!io_put(io, LZ2_OBJ_IO_MAGIC)) return LZ_E_INTERNAL;
    if (!io_put(io, LZ2_OBJ_IO_VERSION)) return LZ_E_INTERNAL;
    if (!io_put(io, p->cap)) return LZ_E_INTERNAL;
    if (!io_put(io, p->used)) return LZ_E_INTERNAL;
    if (!io_put(io, p->live)) return LZ_E_INTERNAL;
    if (!io_put(io, n_live)) return LZ_E_INTERNAL;
    if (!io_put(io, p->retired_mask)) return LZ_E_INTERNAL;   /* R352（D3） */

    for (i = 0u; i < p->used; i += 1u) {
        const struct lz2_obj_ent *e = &p->ents[i];
        uint32_t tid = 0u;
        uint32_t xid = 0u;
        uint32_t k;

        if (e->refcount == 0u) continue;
        if (!io_put(io, e->cid)) return LZ_E_INTERNAL;
        if (!io_put(io, e->type_id)) return LZ_E_INTERNAL;
        /* R684 (audit #680 D1): ty/payload go out as TERM IDS, exactly like info_termv below.
         * They used to be raw arena handles, so a load into a different arena silently bound the
         * wrong terms (measured: declared Sort1 came back as Sort7 with load=OK). */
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
    /* R256: 合并从未被建模 ⇒ 只允许载入空池。 */
    if (p->live != 0u || p->used != 0u) return LZ_E_BAD_REF;

    if (!io_get(io, &magic) || magic != LZ2_OBJ_IO_MAGIC) return LZ_E_BAD_REF;
    if (!io_get(io, &version) || version != LZ2_OBJ_IO_VERSION) return LZ_E_BAD_REF;
    if (!io_get(io, &cap) || !io_get(io, &used) || !io_get(io, &live)) return LZ_E_BAD_REF;
    if (!io_get(io, &n_entries)) return LZ_E_BAD_REF;
    if (cap != p->cap || used > p->cap || n_entries > used || live > n_entries) {
        return LZ_E_BAD_REF;
    }
    if (n_entries != live) return LZ_E_BAD_REF;
    {
        /* ★ **R352（D3）**：退役集必须被读回并**取证**：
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
        uint32_t ty_id = 0u;      /* R684: term ids, not handles */
        uint32_t payload_id = 0u;
        lz2_err rc;

        if (!io_get(io, &cid) || !io_get(io, &type_id) || !io_get(io, &ty_id) ||
            !io_get(io, &payload_id) || !io_get(io, &height) ||
            !io_get(io, &flags_and_mask) || !io_get(io, &epoch) || !io_get(io, &meta)) {
            return LZ_E_BAD_REF;
        }
        mask = (uint8_t)(flags_and_mask >> 8);
        fl = (uint8_t)(flags_and_mask & 0xFFFu);

        /* ---- R256: 与 `decl_validate` 同强度的取证 ---- */
        /* R682 (audit #680 D2): cid must not be the index-tombstone sentinel.
         * `declare` rejects it since R307; `load` only checked `cid == 0`, so a stream with
         * cid = 0xFFFFFFFF produced a LIVE declaration that `find` cannot find -- and the
         * poison state could be saved out again. Same rule as the write path. */
        if (cid == 0u || cid == LZ2_IDX_TOMB) return LZ_E_BAD_REF;
        if (type_id != (uint32_t)LZ2_OBJ_TYPE_DECL) return LZ_E_BAD_REF;  /* 表里只存声明 */
        /* R684 (audit #680 D1): the two fields are TERM IDS now -- translate them, and take the
         * existence check on the TRANSLATED term (that is what the caller's arena actually holds). */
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
        if ((fl & (uint8_t)0x80u) != 0u) return LZ_E_BAD_REF;   /* R269: bit 7 closed */
        /* ★ **R274（审核 #21 的 D3）**：流里的 `mod`/`kind` 也要受域检查。旧版只查 bit7，
         * 于是 `mod=3`、`kind=15` 被原样装进来 —— 而写路径会拒绝它们。 */
        if ((((uint32_t)fl & 0x06u) >> 1) > 2u) return LZ_E_BAD_REF;
        if ((((uint32_t)fl & 0x78u) >> 3) > (uint32_t)LZ2_KIND_LAST) return LZ_E_BAD_REF;
        /* ★★ **R687（审核 #680 的 D1 剩余半）**：`epoch` 是**信息**，**不是可搬运性的闸门**。
         *
         * 旧写要求 `epoch == gen_now`，而 `epoch` 是**源 arena**在声明时的世代。于是：一个
         * **被复用过**的源 arena（gen=2）产的流，**永远**装不进任何新进程（新 arena 一律 gen=1）
         * ⇒ "编译一次、多次加载"在那种情形下**永久失败**（审核实测：`17 BAD_REF`）。
         *
         * 而这条检查**已经不能保护任何东西**：自 R684（流 v4）起 `ty`/`payload`/`info_termv` 都以
         * **term id** 传输，由调用者的 `term_of` 解析进**载入侧** arena —— 源的世代与那些项无关。
         * ⇒ 载入条目属于**载入侧 arena 的当前世代**，因此盖章 `gen_now`（读者用 `arena_id`+`epoch`
         * 做陈旧检查，盖章错了就会把刚载入的条目当陈旧）。流里的 `epoch` 保留作诊断信息。 */
        (void)epoch;
        if (find_cid(p, cid) != NULL) return LZ_E_BAD_REF;   /* 重复 cid */

        /* R687: `create_impl` starts every entry at refcount = 1. Handles and refcounts are NOT
         * serialized (a loaded table is a fresh table whose declarations each hold one reference), so a
         * source entry at refcount 3 comes back at 1. That is now stated in `obj.h` instead of being
         * silent -- the audit (#680) measured 256 of 768 declarations differing exactly here. */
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
        e->epoch = gen_now;            /* R687: the entry belongs to the LOADING arena's generation */
        e->arena_id = (uintptr_t)io->arena;           /* R256：D8 */
        /* ★ **R278（审核 #22 的 D1）**：流里的 `kind` 位不能只是一个数字。
         * 旧版直接 `e->flags = fl` ⇒ `load` 刚完成 `invariant` 就是 255（未注册的 kind），
         * 而且删一条声明就能把那个 KindType 杀掉，重注册后投影静默换行。
         * ⇒ 与 `set_decl_kind` 同规则：必须已注册、是 KIND、并**加一个引用**。 */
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
            /* ★ **R278（审核 #22 的 D6）**：与 term 通道同规则 —— 掩码位不在时值必须为 0，
             * 否则 `load` 成功而 `invariant` 报 INTERNAL（实测：scalar[0]=99 & mask=0）。 */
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
                /* ★ **R399（审核 #398 的缺陷 1）**：**掩码在而值为 0 是合法的**。
                 *
                 * `invariant` 明文写着（本文件 `:1090-1092`）："值不得在掩码之外存在；
                 * **（值为 0 是合法的：头在但值尚未设置）**"。旧版 `load` 却在这里
                 * 把那种形状当成**损坏流**拒掉 ⇒ save 接受、load 拒绝，两份
                 * "可持久化声明形状"判据不同步（违反 P-47.1）。实测：
                 * `declare(info_mask=0x02\|0x40，值 0)` ⇒ invariant=OK / save=OK / **load=BAD_REF**。
                 *
                 * 修法取**宽松方向**：与 invariant 一致（它是库内唯一声明"什么形状合法"的地方）。 */
                e->info_termv[k] = 0u;
                continue;
            }
            if ((mask & bit) == 0u) return LZ_E_BAD_REF;       /* 有值但无掩码 */
            if (io->term_of(io->ctx, tid, &t) != 0 || t == LZ2_TERM_NONE) return LZ_E_BAD_REF;
            if (lz2_get(io->arena, t) == NULL) return LZ_E_BAD_REF;
            e->info_termv[k] = (uint32_t)t;
            /* ★ **R307（审核 #26 的 D2）**：`load` 是名字的**第四个写者**。R299 实际上**没有**
             * 落地这一段（我当时的自检命中了 `set_info_term` 里的同名调用 ⇒ 假阳性）。
             * 后果：载入的名字对 `locate` 不可见 ⇒ **重名可以被建出来**（审核实测）。 */
            if (bit == (uint8_t)LZ2_OBJ_INFO_NAME) {
                uint32_t nh_load = 0u;

                e->name_hash = obj_name_hash(io->arena, t, &nh_load) ? nh_load : 0u;
                obj_name_insert(p, e->name_hash, (uint32_t)(e - p->ents) + 1u);
            }
        }
        /* R256：D2 -- 每条记录都要进 cid 索引，否则后续 declare 会重复通过 */
        /* ★ **R280（审核 #22 的 D8）**：这里曾有一份**手写的**索引插入副本
         * （与 `idx_insert_cid` 同事但不同写法）。"同一语义两处实现"是下一个 bug 的床。
         * 现在四个 cid 写者（declare / load / kind_register / bind_const）共用**一个**函数。 */
        idx_insert_cid(p, cid, h_idx(h));
    }
    return LZ_OK;
}


lz2_err lz2_obj_load(lz2_obj_pool *p, const lz2_obj_io *io)
{
    lz2_err rc;

    if (p == NULL) return LZ_E_INTERNAL;
    if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;
    /* ★ 这三条在**消费任何字节之前**判（审核 #19 的 D2）。 */
    if (io == NULL || io->read == NULL || io->term_of == NULL || io->arena == NULL) {
        return LZ_E_INTERNAL;
    }
    if (p->live != 0u || p->used != 0u) return LZ_E_BAD_REF;
    /* ★ **R261（审核 #19 的 D2）**：**零字节被消费的拒绝不得作废池**。
     *
     * 旧版对 `load(p, NULL)`、"池非空"这类**参数/前提性**拒绝也把 `magic` 清零；
     * 而 `pool_init` 用 `magic` 兼作"同一身份"的标志 ⇒ 复活走 fresh 分支 ⇒ `used` 归零、
     * 旧句柄**重发**（审核实测：`hB == hA == 1`，用旧句柄可杀新对象）。
     * 现在这三条前提在**读第一个字节之前**判，不碰池；只有**真的半途失败**
     * 才作废（那时 `used` 本就是 0 ⇒ 作废不丢身份）。 */
    rc = load_body(p, io);
    if (rc != LZ_OK) p->magic = 0u;
    return rc;
}

/* ==================================================================== */
/* OBJ-KIND (R266): the twelve kinds ARE objects (OBJECT-MODEL.md section 16) */
/* ==================================================================== */
/*
 * ## Why in obj.c and not in a new module
 *
 * A kind is an entry with `type_id = LZ2_OBJ_TYPE_KIND` and `cid = k`, so it inherits
 * recycling, generations, naming and `invariant` for free -- and adding a kind is a
 * **registration**, not a kernel change (D-12.1 Q-b).
 *
 * ⚠ **不包括序列化**（审核 #22 的 D8）：`lz2_obj_save` 会**拒绝**一个含 kind 的池。
 * 本文件早先写成"inherits … serialization … for free"，而实现从 R259 起就拒绝非声明记录。
 *
 * ## The bit layout (documented in obj.h)
 *
 *     bit 0 has_body | bit 1 sig_visible | bit 2-3 delta_vis | bit 4-5 conv
 *     bit 6-7 prop   | bit 8-9 down      | bit 10 trust      | bit 11 elim
 *     bits 12-31 reserved, MUST be 0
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

/* S-1: every field in its domain; S-4: the five cross constraints. */
static lz2_err kind_validate(const lz2_kind_type *kt)
{
    if (kt == NULL) return LZ_E_INTERNAL;

    /* ---- S-1: fields inside their domains (E-OM-KIND-FIELD) ---- */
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

    /* ---- S-4: the five cross constraints (E-OM-KIND-CONSTRAINT) ---- */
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

    /* ★ **R332（U-2）**：已退役的号永不回收。审核实测（修前）：
     * register(ctor) → unref → 同号注册**另一套字段** ⇒ `LZ_OK`，且读回的记录已变。 */
    if ((uint32_t)kt->k < 32u &&
        (p->retired_mask & (1u << (uint32_t)kt->k)) != 0u) {
        return LZ_E_OM_KIND_RETIRED;
    }

    /* S-5 / S-1: one record per kind. A `find` hit means "already registered". */
    if (find_cid(p, (uint32_t)kt->k) != NULL) return LZ_E_OM_KIND_FIELD;  /* S-5 */

    rc = create_impl(p, LZ2_OBJ_TYPE_KIND, 0u, 1, &h);
    if (rc != LZ_OK) return rc;
    e = &p->ents[h_idx(h) - 1u];
    e->cid = (uint32_t)kt->k;
    e->payload = kind_pack(kt);
    idx_insert_cid(p, e->cid, h_idx(h));   /* R274 (D1) */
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
        /* R274 (D1): a declaration or binding may own this cid; only a KIND answers here. */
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

/* ---- OM-18: the three projections. They are DERIVED, never stored (OM-17.1). ---- */

void lz2_obj_kind_view_341(const lz2_kind_type *kt, lz2_kind_mod mod,
                           lz2_kind_row_341 *out)
{
    if (kt == NULL || out == NULL) return;
    out->delta_vis = kt->delta_vis;
    out->conv = kt->conv;
    out->prop = kt->prop;
    out->down = kt->down;
    out->trust = kt->trust;
    /* D-13.2: the columns are a function of (KindType, mod). `mod` weakens VISIBILITY
     * only: an `opaque`/`mod` declaration keeps its conv/prop/trust, but its body is not
     * readable by the kernel, so delta-visibility drops to `none`. */
    if (mod != LZ2_MOD_NONE) {
        out->delta_vis = LZ2_DVIS_NONE;
        if (out->conv == LZ2_KCONV_YES) out->conv = LZ2_KCONV_SIG_ONLY;
    }
}

void lz2_obj_kind_view_sig(const lz2_kind_type *kt, lz2_kind_mod mod,
                           lz2_kind_row_sig *out)
{
    if (kt == NULL || out == NULL) return;
    /* R347（OM-18）：`sig_change` 就是 `sig_visible`（D-14 已裁定它只影响 sig-hash 的输入集）；
     * `body_change` 就是 `prop` —— OM-18 写的是 `body_change := prop`，所以**不另做派生**。 */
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
/* Two counters (R267): ref_count and handle_count are independent (INV-OM-4) */
/* ==================================================================== */
/*
 * `ref_count`    how many roots need the object (it lives because it is needed)
 * `handle_count` how many opens are unfinished (it is addressed right now); 0..65535
 *
 * Legal:   ref>0 & handle=0 (audit task), ref>0 & handle>0 (normal), both 0 (recyclable)
 * Illegal: ref=0 & handle>0 -- `E-OM-ORPHAN-HANDLE`. `lz2_obj_unref` refuses to reach
 *          ref=0 while a handle is open, so the illegal state is unreachable through the
 *          API; `invariant` still checks it (defence in depth).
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
/* kind + mod on the DECLARATION (R269, OBJECT-MODEL D-13.2 / OM-18) */
/* ==================================================================== */
/*
 *     flags bit 0     TRANSPARENT
 *     flags bit 1-2   mod   {none, opaque, mod}
 *     flags bit 3-6   kind  0 = none, else 1..15
 *     flags bit 7     must be 0
 *
 * `mod` is deliberately NOT a field of `KindType` (D-13.2): the projections are functions
 * of `(KindType, mod)`, and `mod` is an attribute of the declaration.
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

/* The kind of a declaration must be a **registered** KindType object: kinds are objects,
 * and a declaration may not name a kind that does not exist. */
lz2_err lz2_obj_set_decl_kind(lz2_obj_pool *p, uint32_t cid, lz2_kind k)
{
    struct lz2_obj_ent *e = NULL;
    lz2_err rc;
    lz2_kind_type kt;

    if ((uint32_t)k > 15u) return LZ_E_OM_KIND_FIELD;      /* 4 bits of storage */
    if ((uint32_t)k != 0u && lz2_obj_kind_get(p, k, &kt) != LZ_OK) {
        return LZ_E_OBJ_NOT_FOUND;                          /* that kind is not registered */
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
            /* R380（D-1）：用 **pin**，不用 `lz2_obj_ref` —— 后者与调用者的引用不可区分。 */
            if (ke->kind_pin == 0xFFFFu) return LZ_E_OM_KIND_CONSTRAINT;
            ((struct lz2_obj_ent *)ke)->kind_pin = (uint16_t)(ke->kind_pin + 1u);
        }
        /* the caller keeps the old kind's reference only if it still exists; if the
         * release fails we report it rather than dropping the reference silently. */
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

/* OM-18's three views, FOR A DECLARATION: (its KindType, its mod). */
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
/* The kind table SHIPPED BY THE KERNEL (R276, OBJECT-MODEL OM-17.1) */
/* ==================================================================== */
/*
 * The design says the three "tables" are PROJECTIONS of one record set, generated and never
 * hand-written. That requires the record set to live somewhere: this array is it.
 *
 * `tools/gen_kind_views.py` parses THIS literal (one line per field, fixed order) and emits
 * `design/kernel/generated/KIND-VIEWS.md`; the tool's `--check` mode regenerates and compares
 * byte-for-byte, which is OM-17.1's criterion ("delete, regenerate, restore byte-for-byte").
 *
 * Field order (must match the generator): k, has_body, sig_visible, delta_vis, conv, prop,
 * down, trust, elim.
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
    /* ★ **R341（U-8 / OM-21.1 / ACC-OM-10）**：**删除实验的开关**。
     *
     * 设计的强判据是"加/删一个 kind **不改内核**"。审核实测说现状**支持**它（判定层
     * 对 kind 零消费），但那一点**没有可跑的实验**。打开本宏后，默认表
     * 完全不安装 ⇒ 对同一组判定断言模型无 kind，结果序列必须**逐位相同**。
     * 它不改任何语义，只改"默认表装不装"。 */
    (void)n;
    (void)i;
    return LZ_OK;
#endif

    /* ★ **R278（审核 #22 的 D2）**：**先全量预检，再安装**。
     *
     * 旧版逐行安装、首个失败即返回 ⇒ cid 撞车时留下**半张表**（实测 4/13），
     * 而那个池此后**无法补装**（重跑会在已装的那几行上再次撞车）。
     * 本仓 R231 已为 `declare` 立过同一条判据："要么全成、要么全不成"。 */
    if (lz2_obj_room(p) < n) return LZ_E_ARENA_FULL;
    for (i = 0u; i < n; i += 1u) {
        uint32_t dk = (uint32_t)LZ2_KIND_DEFAULTS[i].k;

        if (find_cid(p, dk) != NULL) {
            return LZ_E_OM_KIND_FIELD;      /* a cid collision: install NOTHING */
        }
        /* ★ **R357（审核 #46 的 D3）**：预检也必须查**退役位** —— 否则 `kind_register` 逐行安装时
         * 才在退役号上返回 75，留下**半张表**（审核实测：255 / 装了 4 个 / 重试永远 73）。
         * 这条路径因 R352（退役集跨 save/load）才可达。 */
        if (dk < 32u && (p->retired_mask & (1u << dk)) != 0u) {
            return LZ_E_OM_KIND_FIELD;      /* a retired number: install NOTHING */
        }
    }
    for (i = 0u; i < n; i += 1u) {
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_err rc = lz2_obj_kind_register(p, &LZ2_KIND_DEFAULTS[i], &h);

        if (rc != LZ_OK) {
            /* Cannot happen after the pre-check (kind_validate already passed for these
             * rows); if it ever does, the pool is half-installed -- report INTERNAL rather
             * than a quiet partial table. */
            return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

uint32_t lz2_obj_kind_default_count(void)
{
    return (uint32_t)(sizeof LZ2_KIND_DEFAULTS / sizeof LZ2_KIND_DEFAULTS[0]);
}
