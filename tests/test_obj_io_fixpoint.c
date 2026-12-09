/* test_obj_io_fixpoint.c - `load` must be a FIXPOINT: from the second save on, streams are byte-identical
 *
 * ## 为什么有这个文件（的第 4 项 + R687）
 *
 * 审核实测：**紧凑源**（used == live）`save -> load -> save` **逐字节相同**；而**有回收槽的源**
 * （count=7、used=10）两次流只差一个字段 `header.used`（10 vs 7）—— 因为 `load` 把条目**重排到紧凑槽位**，
 * `used` 归为 `n_entries`，而 `save` 写的是**源的** `used`。
 *
 * R687 又把 `epoch` 改成"载入条目盖载入侧世代" ⇒ **首次**往返在两种情况下都会变：
 *
 *     · 回收过的源：`header.used`（源 6 -> 载入后 4）
 *     · 跨世代的源：每条记录的 `epoch`（源世代 -> 载入侧世代）
 *
 * ⇒ "任意两次往返逐字节相同"是一个**不可能**的性质；把它写成判据只会变成假红。
 *    真正该钉住、也真正有用的性质是**固定点**：
 *
 *         S0 --load--> P1 --save--> S1 --load--> P2 --save--> S2
 *         断言 S1 与 S2 **逐字节相同**，且 P1 与 P2 的**可见表**完全相同
 *
 * 这个性质有实际用途：内容寻址的构建缓存、"载入两次得到同一个内核"这条语义承诺。
 * S0 与 S1 的差异**被打印并逐字段核对**（而不是被断言抹掉）—— 已知且可解释的差异应当可见。
 *
 * ## 判据
 *
 *   1  源池**有回收槽**（used > live），这是审核发现差异的那个形状
 *   2  S0 与 S1 **必然不同**（否则下面的固定点断言是空洞的）—— 差异只许落在 `header.used`
 *      与各记录的 `epoch` 上（逐个 u32 核对）
 *   3  S1 与 S2 **逐字节相同**（固定点）
 *   4  P1 与 P2 的可见表相同：cid 集合、类型、体、名字、height
 *   5  P1 / P2 的 `invariant` 都是 `LZ_OK`
 *
 * 记录布局（流版本 4，28 字节头 + 每条 64 字节）：
 *     header: magic(0) version(4) cap(8) used(12) live(16) n_entries(20) retired(24)
 *     entry : cid(0) type_id(4) ty(8) payload(12) height(16) flags|mask(20) epoch(24) meta(28)
 *             info_scalar[6](32..55) info_termv[2](56..63)
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   ↯ `bad_header_used`   `load` 不把 `header.used` 归为载入条目数、把源的 used 原样带回
 *                         ⇒ 有回收槽的源上 S0 与 S1 逐字节相同，判据 2 的 "S0 与 S1 必然不同" 红。
 *   ↯ `bad_loaded_live`   `load` 把 `live` 读成源的 `used`（读错字段）
 *                         ⇒ S1 的偏移 16 落在 "不许变" 的字节上，判据 2 的 unexpected==0 红。
 *   ↯ `bad_fixpoint_single_trip` 固定点只看一遍往返（把 S0/S1 相同当成固定点）
 *                         ⇒ 把本题必然不同的 S0/S1 判成 "没有固定点"，判据 3 的 S1==S2 抓它。
 *
 *   ↯ 反向变异实测：`src/obj.c:save` 把 `io_put(io, p->used)` 改成 `io_put(io, p->live)`
 *     （save 侧也做归一化）⇒ S0 与 S1 相同 ⇒ 判据 2 的 differs==1 变红，退出码 1。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define FCAP 32u
#define NENT 64u
#define HDR 28u
#define OFF_USED 12u
#define OFF_EPOCH 24u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots0[1 << 16];
static _Alignas(8) unsigned char g_slots1[1 << 16];
static _Alignas(8) unsigned char g_slots2[1 << 16];
static _Alignas(8) unsigned char g_ctl0[4096];
static _Alignas(8) unsigned char g_ctl1[4096];
static _Alignas(8) unsigned char g_ctl2[4096];

static unsigned char g_s0[1 << 16];
static unsigned char g_s1[1 << 16];
static unsigned char g_s2[1 << 16];
static size_t g_pos = 0u;
static size_t g_len = 0u;
static unsigned char *g_dst = g_s0;

static lz2_term g_ida[8];
static uint32_t g_nt = 0u;

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

static int w_mem(void *c, const void *b, size_t n)
{
    (void)c;
    if (g_pos + n > (size_t)(1u << 16)) return 0;
    memcpy(g_dst + g_pos, b, n);
    g_pos += n;
    if (g_pos > g_len) g_len = g_pos;
    return (int)n;
}

static int r_mem(void *c, void *b, size_t n)
{
    (void)c;
    if (g_pos + n > g_len) return 0;
    memcpy(b, g_dst + g_pos, n);
    g_pos += n;
    return (int)n;
}

static int t_id(void *c, lz2_term t, uint32_t *out)
{
    uint32_t i;

    (void)c;
    for (i = 0u; i < g_nt; i += 1u) {
        if (g_ida[i] == t) {
            *out = i + 1u;
            return 0;
        }
    }
    return 1;
}

static int t_of(void *c, uint32_t id, lz2_term *out)
{
    (void)c;
    if (id == 0u || id > g_nt) return 1;
    *out = g_ida[id - 1u];
    return 0;
}

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;

    (void)lz2_sort(&g_a, l, &t);
    return t;
}

/* is offset `off` a byte of one of the fields whose value is ALLOWED to change on the first roundtrip? */
static int known_first_trip_field(size_t off, size_t len)
{
    size_t e;

    if (off < HDR) return off == OFF_USED;          /* header.used */
    if (off >= len) return 0;
    e = off - HDR;
    if ((e % NENT) == OFF_EPOCH) return 1;          /* per-entry epoch */
    return 0;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

static uint32_t rd32(const unsigned char *b)
{
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) |
           ((uint32_t)b[3] << 24);
}

/*  错误 A：`load` 没有把 `header.used` 归为**载入条目数**，而是把流里的 used
 *  原样带回。紧凑源上 used == live，看不出差别；本题的源有回收槽（used > live）
 *  ⇒ S1 的 used 会仍是源的值，S0 与 S1 于是逐字节相同 —— 判据 2 的
 *  "S0 与 S1 必然不同" 正是用来抓它的。 */
static uint32_t bad_header_used(uint32_t stream_used, uint32_t n_entries)
{
    (void)n_entries;
    return stream_used;
}

/*  错误 B：`load` 把 `live` 读成源的 `used`（读错字段）。载入后的表会声称
 *  比实际条目多出回收槽数；`header.live` 不在一张"首次往返允许变化"的名单里
 *  ⇒ 它会落在判据 2 的 unexpected 计数里。 */
static uint32_t bad_loaded_live(uint32_t stream_used, uint32_t n_entries)
{
    (void)n_entries;
    return stream_used;
}

/*  错误 C：固定点判定只看**一遍**往返（把 "S0 与 S1 逐字节相同" 当成固定点）。
 *  本题的首次往返必然不同（源 used 被归一化）⇒ 它会把一个正确的流格式
 *  判成 "没有固定点"，而判据 3 比的是 S1 与 S2。 */
static int bad_fixpoint_single_trip(int first_trip_differs)
{
    return (first_trip_differs != 0) ? 0 : 1;
}

int main(void)
{
    lz2_obj_pool *p0;
    lz2_obj_pool *p1;
    lz2_obj_pool *p2;
    lz2_obj_io io;
    size_t need = lz2_obj_pool_bytes(FCAP);
    lz2_term ty, nm;
    lz2_handle h;
    uint32_t i;
    size_t len0 = 0u, len1 = 0u, len2 = 0u, off;
    int unexpected = 0, differs = 0;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;
    ty = srt(1u);
    nm = srt(3u);
    g_ida[0] = ty;
    g_ida[1] = nm;
    g_nt = 2u;

    io.write = w_mem;
    io.read = r_mem;
    io.term_id = t_id;
    io.term_of = t_of;
    io.arena = &g_a;
    io.ctx = NULL;

    /* ---- source: 6 declarations, 2 killed => used > live (the audited shape) ---- */
    p0 = lz2_obj_pool_placement_new(g_ctl0);
    ck(p0 != NULL && lz2_obj_pool_init(p0, g_slots0, need, FCAP) == LZ_OK, "setup: source pool");
    if (p0 == NULL) return 1;
    for (i = 1u; i <= 6u; i += 1u) {
        if (lz2_obj_declare(&g_a, p0, i, ty, LZ2_TERM_NONE, 0, i,
                            (uint8_t)LZ2_OBJ_INFO_NAME, &h) != LZ_OK) {
            printf("  FAIL  declare %u\n", (unsigned)i);
            return 1;
        }
        if (lz2_obj_set_info_term(&g_a, p0, h, (uint8_t)LZ2_OBJ_INFO_NAME, nm) != LZ_OK) {
            printf("  FAIL  set name %u\n", (unsigned)i);
            return 1;
        }
    }
    ck(lz2_obj_undeclare(p0, 3u) == LZ_OK, "setup: kill cid 3");
    ck(lz2_obj_undeclare(p0, 5u) == LZ_OK, "setup: kill cid 5");
    ck(lz2_obj_used(p0) > lz2_obj_count(p0), "1: the source has holes (used > live)");

    g_dst = g_s0;
    g_pos = 0u;
    g_len = 0u;
    ck(lz2_obj_save(p0, &io) == LZ_OK, "1: S0 = save(source)");
    len0 = g_len;
    printf("  S0 = %zu bytes (used=%u live=%u)\n", len0, (unsigned)lz2_obj_used(p0),
           (unsigned)lz2_obj_count(p0));

    /* ---- S0 -> P1 -> S1 ---- */
    p1 = lz2_obj_pool_placement_new(g_ctl1);
    ck(p1 != NULL && lz2_obj_pool_init(p1, g_slots1, need, FCAP) == LZ_OK, "2: pool P1");
    if (p1 == NULL) return 1;
    g_dst = g_s0;
    g_pos = 0u;
    g_len = len0;
    ck(lz2_obj_load(p1, &io) == LZ_OK, "2: load S0 into P1");
    ck(lz2_obj_invariant(p1) == LZ_OK, "5: P1 invariant holds");

    g_dst = g_s1;
    g_pos = 0u;
    g_len = 0u;
    ck(lz2_obj_save(p1, &io) == LZ_OK, "2: S1 = save(P1)");
    len1 = g_len;
    printf("  S1 = %zu bytes (used=%u live=%u)\n", len1, (unsigned)lz2_obj_used(p1),
           (unsigned)lz2_obj_count(p1));

    /* ---- S1 -> P2 -> S2 ---- */
    p2 = lz2_obj_pool_placement_new(g_ctl2);
    ck(p2 != NULL && lz2_obj_pool_init(p2, g_slots2, need, FCAP) == LZ_OK, "3: pool P2");
    if (p2 == NULL) return 1;
    g_dst = g_s1;
    g_pos = 0u;
    g_len = len1;
    ck(lz2_obj_load(p2, &io) == LZ_OK, "3: load S1 into P2");
    ck(lz2_obj_invariant(p2) == LZ_OK, "5: P2 invariant holds");

    g_dst = g_s2;
    g_pos = 0u;
    g_len = 0u;
    ck(lz2_obj_save(p2, &io) == LZ_OK, "3: S2 = save(P2)");
    len2 = g_len;
    printf("  S2 = %zu bytes\n", len2);

    /* ---- the fixpoint property ---- */
    ck(len1 == len2, "3: S1 and S2 have the same length");
    ck(len1 == len2 && memcmp(g_s1, g_s2, len1) == 0,
       "3: **fixpoint -- S1 and S2 are byte-identical**");

    /* ---- the first roundtrip MUST differ, and only in the documented fields ---- */
    ck(len0 == len1, "2: S0 and S1 have the same length (the entry count is unchanged)");
    for (off = 0u; off < len0 && off < len1; off += 1u) {
        if (g_s0[off] != g_s1[off]) {
            differs = 1;
            if (!known_first_trip_field(off, len0)) {
                if (unexpected == 0) {
                    printf("  first UNEXPECTED difference at offset %zu\n", off);
                }
                unexpected += 1;
            }
        }
    }
    printf("  S0 vs S1: differs=%d, unexpected bytes=%d (allowed: header.used @12, entry epoch @28+64i+24)\n",
           differs, unexpected);
    ck(differs == 1, "2: **S0 and S1 DO differ** (or the fixpoint assertion below would be vacuous)");
    ck(unexpected == 0, "2: every difference is on a field that is documented to be canonicalised");

    /* ---- the visible tables agree ---- */
    {
        int same = 1;

        for (i = 1u; i <= 6u; i += 1u) {
            lz2_handle f1 = LZ2_HANDLE_NONE;
            lz2_handle f2 = LZ2_HANDLE_NONE;
            lz2_term t1 = LZ2_TERM_NONE;
            lz2_term t2 = LZ2_TERM_NONE;
            lz2_term g1 = LZ2_TERM_NONE;
            lz2_term g2 = LZ2_TERM_NONE;
            int has1 = 0;
            int has2 = 0;

            if (i == 3u || i == 5u) {
                /* the killed ones must be gone in BOTH */
                same = same && (lz2_obj_find(p1, i, &f1) != LZ_OK) && (lz2_obj_find(p2, i, &f2) != LZ_OK);
                continue;
            }
            same = same && (lz2_obj_find(p1, i, &f1) == LZ_OK) && (lz2_obj_find(p2, i, &f2) == LZ_OK);
            same = same && (lz2_obj_decl_type(p1, i, &t1) == LZ_OK) &&
                   (lz2_obj_decl_type(p2, i, &t2) == LZ_OK) && (t1 == t2);
            same = same && (lz2_obj_decl_body(p1, i, &g1, &has1) == LZ_OK) &&
                   (lz2_obj_decl_body(p2, i, &g2, &has2) == LZ_OK) &&
                   (g1 == g2) && (has1 == has2);
            same = same && (lz2_obj_decl_height(p1, i) == lz2_obj_decl_height(p2, i));
            {
                lz2_term n1 = LZ2_TERM_NONE;
                lz2_term n2 = LZ2_TERM_NONE;

                same = same && (lz2_obj_get_info_term(&g_a, p1, f1, (uint8_t)LZ2_OBJ_INFO_NAME, &n1) == LZ_OK) &&
                       (lz2_obj_get_info_term(&g_a, p2, f2, (uint8_t)LZ2_OBJ_INFO_NAME, &n2) == LZ_OK) &&
                       (n1 == n2);
            }
        }
        ck(same, "4: **P1 and P2 expose the same table** (cid / type / body / height / name)");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        uint32_t u0 = lz2_obj_used(p0);
        uint32_t c1 = lz2_obj_count(p1);
        uint32_t s0_used = rd32(g_s0 + OFF_USED);
        uint32_t s1_used = rd32(g_s1 + OFF_USED);

        printf("  违规样例 A：S0.used=%u（源的 used=%u），载入条目数=%u；不归一化的实现会答 %u\n",
               (unsigned)s0_used, (unsigned)u0, (unsigned)s1_used,
               (unsigned)bad_header_used(s0_used, c1));

        /* A 对应判据 2：源有回收槽时，load 必须把 used 归为条目数。 */
        ck(bad_header_used(s0_used, c1) == u0 && s0_used == u0,
           "**违规样例 A：不把 used 归为条目数的 load 把源 used 原样带回**"
           "（正确实现应写载入条目数）");
        ck(bad_header_used(s0_used, c1) != s1_used,
           "违规样例 A：即与实测的 S1.used（已归为条目数）不同 ⇒ 判据 2 的 differs==1 会红");
        ck(bad_header_used(s1_used, s1_used) == s1_used,
           "违规样例 A 非恒真：紧凑源（used == 条目数）上它恰好正确 —— 判据 1 的 used>live 前提才有区分力");

        /* B 对应判据 2 的第二半：不许变的字节上出现了差异。 */
        ck(bad_loaded_live(s0_used, c1) == u0,
           "**违规样例 B：把 live 读成源 used 的 load 声称的活条目数比实际多**");
        ck(bad_loaded_live(s0_used, c1) != rd32(g_s1 + 16u) &&
           known_first_trip_field(16u, len0) == 0,
           "违规样例 B：与实测 S1.live 不同，且偏移 16 不在一张可解释差异的名单里"
           " ⇒ 判据 2 的 unexpected==0 会红");

        /* C 对应判据 3：固定点是 S1/S2 而不是 S0/S1。 */
        {
            int first_trip_differs = (len0 == len1 && memcmp(g_s0, g_s1, len0) == 0) ? 0 : 1;
            int fixed_point = (len1 == len2 && memcmp(g_s1, g_s2, len1) == 0) ? 1 : 0;

            ck(first_trip_differs == 1 && fixed_point == 1,
               "实测锚点：首次往返必然不同、S1==S2 才是固定点（判据 2 与判据 3 各钉一半）");
            ck(bad_fixpoint_single_trip(first_trip_differs) == 0,
               "**违规样例 C：固定点只看一遍往返的实现把本题的流判成 \"没有固定点\"（答 0）**");
            ck(bad_fixpoint_single_trip(first_trip_differs) != fixed_point,
               "违规样例 C：它与实测 S1==S2（答 1）相反 ⇒ 判据 3 用第二遍往返比较才抓得出它");
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}