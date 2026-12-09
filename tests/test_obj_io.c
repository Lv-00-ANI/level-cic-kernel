/* test_obj_io.c - save/load of the object table, and paranoia about the stream
 *
 * ## 为什么需要*
 * 大项目的核心诉求是"编译一次、多次加载"。K-7A.2 曾明说不做序列化，理由是声明绑定
 * `(arena 指针, gen)` —— 那个理由针对"跨进程的悬空项"，而**表**是可搬运的：项的
 * 身份由调用者的 `term_id`/`term_of` 提供。
 *
 * ## 判据
 *
 *   1  往返：cid / 类型 / 高度 / 名字 逐项一致，且新池里 `find(cid)` 可用
 *   2  **外部不可信**：魔数错 / **版本错（5f）** / `n_entries > cap` / 计数自相矛盾 ⇒ 具名错误
*      （ 这一行早就写着"版本错"，而 5a..5e 里**从来没有那一条**；现已补上。）
 *   3  重复 cid 的流 ⇒ 拒绝（不许静默覆盖）
 *   4  term id 译不回来 ⇒ 拒绝
 *   5  载入后写入（新 declare / set_name）仍然工作
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   七个错误实现，覆盖本文件钉住的七类决定：魔数只比高 16 位、版本用 `<=`、计数用
 *   有符号比较、退役位不取证、term id 翻译失败当成功、save 静默跳过非声明、失败
 *   load 不作废池。每条都断言"它答什么（错误值）+ 该值与正解不同"。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define ICAP 16u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots_a[65536];
static _Alignas(8) unsigned char g_slots_b[65536];
static _Alignas(8) unsigned char g_ctl_a[4096];
static _Alignas(8) unsigned char g_ctl_b[4096];
static _Alignas(8) unsigned char g_stream[1 << 16];
static int g_pass = 0;
static int g_fail = 0;
/*  5b corrupts the header's n_entries; 5c must put it back, or its load
 * fails in the HEADER and 5c becomes a vacuous repetition of 5b. */
static unsigned char g_nent[4];

/* term <-> id: a tiny registration table */
static lz2_term g_terms[32];
static uint32_t g_nterms = 0u;

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

static uint32_t term_id_of(lz2_term t)
{
    uint32_t i;

    for (i = 0u; i < g_nterms; i += 1u) {
        if (g_terms[i] == t) return i + 1u;
    }
    if (g_nterms >= 32u) return 0u;
    g_terms[g_nterms] = t;
    g_nterms += 1u;
    return g_nterms;
}

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

/* memory-backed io */
static size_t g_pos = 0u;
static size_t g_len = 0u;

static int w_mem(void *ctx, const void *buf, size_t n)
{
    (void)ctx;
    if (g_pos + n > sizeof g_stream) return 0;
    memcpy(g_stream + g_pos, buf, n);
    g_pos += n;
    if (g_pos > g_len) g_len = g_pos;
    return (int)n;
}

static int r_mem(void *ctx, void *buf, size_t n)
{
    (void)ctx;
    if (g_pos + n > g_len) return 0;
    memcpy(buf, g_stream + g_pos, n);
    g_pos += n;
    return (int)n;
}

static int t_id(void *ctx, lz2_term t, uint32_t *out)
{
    (void)ctx;
    *out = term_id_of(t);
    return (*out == 0u) ? -1 : 0;
}

static int t_of(void *ctx, uint32_t id, lz2_term *out)
{
    (void)ctx;
    if (id == 0u || id > g_nterms) return -1;
    *out = g_terms[id - 1u];
    return 0;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：魔数只比高 16 位（"LZ2O" 的前两个字符）。5a 只把低字节改坏，
 * 高 16 位仍然对得上 ⇒ 这个实现会放行一条魔数已损坏的流。 */
static int bad_magic_ok(uint32_t magic)
{
    return ((magic >> 16) == 0x4F32u) ? 1 : 0;
}

/* 错误 B：版本检查用 `<=` 而不是 `==`：5f 的 version=1 旧流被当成可读。
 * `obj.h` 的契约是"旧版本由版本比对具名拒绝、不是被误读"。 */
static int bad_version_ok(uint32_t version)
{
    return (version <= 4u) ? 1 : 0;       /* 4 = LZ2_OBJ_IO_VERSION（obj.c 私有） */
}

/* 错误 C：计数守卫用有符号比较 ⇒ n_entries=0xFFFFFFFF 读成 -1，5b 的膨胀流被放行。 */
static int bad_count_ok(uint32_t cap, uint32_t n_entries)
{
    return ((int32_t)n_entries > (int32_t)cap) ? 0 : 1;
}

/* 错误 D：退役集完全不取证 ⇒ 5g 那条"越界位是损坏的流"被漏掉。
 * `good_retired_ok` 是同一决定的正确版本，用来把两边答案并排写出。 */
static int bad_retired_ok(uint32_t retired)
{
    (void)retired;
    return 1;
}

static int good_retired_ok(uint32_t retired)
{
    uint32_t legal = (1u << ((uint32_t)LZ2_KIND_LAST + 1u)) - 1u;

    return ((retired & ~legal) == 0u) ? 1 : 0;
}

/* 错误 E：term id 翻译失败（或译回 NONE）被当成成功 ⇒ 5e 的不可解析 id 被装进表。 */
static int bad_term_resolved(int term_of_rc, int term_is_none)
{
    (void)term_of_rc;
    (void)term_is_none;
    return 1;
}

/* 错误 F：save 把非声明"静默跳过"而不是拒绝整池 ⇒ 判据 6 的 BAD_REF 变成 OK。 */
static lz2_err bad_save_non_decl_result(void)
{
    return LZ_OK;
}

/* 错误 G：失败的 load 不作废池 ⇒ 判据 7 的 capacity==0 变成仍报原容量。 */
static uint32_t bad_capacity_after_failure(uint32_t cap)
{
    return cap;
}

int main(void)
{
    lz2_obj_pool *pa, *pb;
    lz2_obj_io io;
    lz2_term ty1, ty2, nm, got = LZ2_TERM_NONE;
    lz2_handle h = LZ2_HANDLE_NONE;
    uint32_t i;

    printf("object table save/load\n");
    printf("===========================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(ICAP) <= sizeof g_slots_a, "setup: slots big enough");
    ty1 = srt(1u);
    ty2 = srt(2u);
    nm = srt(2u);

    pa = lz2_obj_pool_placement_new(g_ctl_a);
    ck(pa != NULL && lz2_obj_pool_init(pa, g_slots_a, sizeof g_slots_a, ICAP) == LZ_OK,
       "setup: pool A");

    /* three declarations, one with a name and a height */
    ck(lz2_obj_declare(&g_a, pa, 1u, ty1, LZ2_TERM_NONE, 0, 3u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK, "setup: declare cid=1");
    ck(lz2_obj_set_name(&g_a, pa, h, nm) == LZ_OK, "setup: name cid=1");
    ck(lz2_obj_declare(&g_a, pa, 2u, ty2, LZ2_TERM_NONE, 0, 7u, 0u, &h) == LZ_OK,
       "setup: declare cid=2");
    ck(lz2_obj_declare(&g_a, pa, 3u, ty1, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
       "setup: declare cid=3");

    memset(&io, 0, sizeof io);
    io.write = w_mem;
    io.read = r_mem;
    io.term_id = t_id;
    io.term_of = t_of;
    io.arena = &g_a;
    io.ctx = NULL;

    /* ---- 1: save ---- */
    g_pos = 0u;
    g_len = 0u;
    ck(lz2_obj_save(pa, &io) == LZ_OK, "1: save => OK");
    ck(g_len > 0u, "1: bytes were written");

    /* ---- 2: load into a FRESH pool ---- */
    pb = lz2_obj_pool_placement_new(g_ctl_b);
    ck(pb != NULL && lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP) == LZ_OK,
       "2: pool B");
    g_pos = 0u;
    ck(lz2_obj_load(pb, &io) == LZ_OK, "2: load => OK");
    ck(lz2_obj_used(pb) == lz2_obj_used(pa), "2: used matches the saved pool");
    ck(lz2_obj_count(pb) == 3u, "2: three live objects");

    /* ---- 3: every field survived ---- */
    for (i = 1u; i <= 3u; i += 1u) {
        lz2_term t = LZ2_TERM_NONE;
        lz2_handle f = LZ2_HANDLE_NONE;

        ck(lz2_obj_find(pb, i, &f) == LZ_OK, "3: find(cid) after load");
        ck(lz2_obj_decl_type(pb, i, &t) == LZ_OK && t == ((i == 2u) ? ty2 : ty1),
           "3: the type survived");
    }
    ck(lz2_obj_decl_height(pb, 1u) == 3u, "3: height(cid 1) == 3");
    ck(lz2_obj_decl_height(pb, 2u) == 7u, "3: height(cid 2) == 7");
    ck(lz2_obj_find(pb, 1u, &h) == LZ_OK &&
       lz2_obj_get_info_term(&g_a, pb, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got) == LZ_OK &&
       got == nm, "3: the NAME survived");

    /* ---- 4: the loaded pool is writable ---- */
    ck(lz2_obj_declare(&g_a, pb, 4u, ty1, LZ2_TERM_NONE, 0, 0u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK,
       "4: declare into the loaded pool");
    ck(lz2_obj_set_name(&g_a, pb, h, srt(5u)) == LZ_OK,
       "4: and naming still works there");

    /* ---- 5: PARANOIA -- four malformed streams must be refused ---- */
    {
        /* a) bad magic */
        pb = lz2_obj_pool_placement_new(g_ctl_b);
        (void)lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP);
        g_stream[0] ^= 0xFFu;
        g_pos = 0u;
        ck(lz2_obj_load(pb, &io) == LZ_E_BAD_REF, "5a: bad magic => BAD_REF");
        g_stream[0] ^= 0xFFu;

        /* f)  **版本错**必须被拒。
         *
         *    `obj.h` 的契约明写"version-1 流由版本检查断言拒绝，而不是被误读"，本文件头部
         *    注释第 2 条也声称覆盖了"魔数错 / **版本错** / …" —— 但 5a..5e 里**从来没有这一条**。
         *    实测（`obj.c:2309`）：`version != LZ2_OBJ_IO_VERSION ⇒ BAD_REF`。
         *    ⇒ 没有判据看着它，把 `!=` 改成 `>=` 也没人会发现（旧流会被误读）。
         */
        pb = lz2_obj_pool_placement_new(g_ctl_b);
        (void)lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP);
        {
            unsigned char v3[4];

            memcpy(v3, g_stream + 4, 4u);
            g_stream[4] = 0x01u;
            g_stream[5] = 0x00u;
            g_stream[6] = 0x00u;
            g_stream[7] = 0x00u;            /* version = 1 */
            g_pos = 0u;
            ck(lz2_obj_load(pb, &io) == LZ_E_BAD_REF,
               "5f: **a version-1 stream => BAD_REF** (the version check, not a misread)");
            memcpy(g_stream + 4, v3, 4u);
        }

        /* g)  `retired_mask` 的**越界位**是损坏的流，必须被拒。
         *
         *    实现有 `(retired & ~legal) != 0u ⇒ BAD_REF`，`legal = (1 << (KIND_LAST+1)) - 1`；
         *    但没有任何判据看着它 ⇒ 把那条检查删掉，测试仍然全绿。
         */
        pb = lz2_obj_pool_placement_new(g_ctl_b);
        (void)lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP);
        {
            unsigned char rm[4];

            memcpy(rm, g_stream + 24, 4u);
            g_stream[24] = 0xFFu;
            g_stream[25] = 0xFFu;
            g_stream[26] = 0xFFu;
            g_stream[27] = 0xFFu;           /* every bit set: at least one is out of range */
            g_pos = 0u;
            ck(lz2_obj_load(pb, &io) == LZ_E_BAD_REF,
               "5g: **retired_mask with out-of-range bits => BAD_REF**");
            memcpy(g_stream + 24, rm, 4u);
        }

        /* h)  **cid 不得是墓碑哨兵 `0xFFFFFFFF`**。
         *
         *    写路径早就拒绝它（`decl_validate`，R307）；而 `load` 旧版只查 `cid == 0`
         *    ⇒ 一条带墓碑 cid 的流造出**活着但 `find` 找不到**的声明（同桶后续插入会覆盖它的键），
         *    而且该毒状态**能再次 `save` 出去**。审计实测：`load=0`、`invariant=0`，`find` 却说"不存在"。
         */
        pb = lz2_obj_pool_placement_new(g_ctl_b);
        (void)lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP);
        {
            unsigned char c0[4];

            memcpy(c0, g_stream + 28, 4u);
            g_stream[28] = 0xFFu;
            g_stream[29] = 0xFFu;
            g_stream[30] = 0xFFu;
            g_stream[31] = 0xFFu;           /* entry 0's cid = the tombstone sentinel */
            g_pos = 0u;
            ck(lz2_obj_load(pb, &io) == LZ_E_BAD_REF,
               "5h: **cid = 0xFFFFFFFF (tombstone) => BAD_REF** (same rule as declare)");
            memcpy(g_stream + 28, c0, 4u);
        }

        /* b) n_entries inflated */
        pb = lz2_obj_pool_placement_new(g_ctl_b);
        (void)lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP);
        g_pos = 0u;
        {
            /* header: magic, version, cap, used, live, n_entries */
            uint32_t v = 0u;
            size_t save = g_pos;

            (void)io.read(io.ctx, &v, 4u);   /* magic */
            (void)io.read(io.ctx, &v, 4u);   /* version */
            (void)io.read(io.ctx, &v, 4u);   /* cap */
            (void)io.read(io.ctx, &v, 4u);   /* used */
            (void)io.read(io.ctx, &v, 4u);   /* live */
            /* corrupt n_entries (bytes 20..23).  旧版从不恢复这四个
             * 字节，于是 5c 的 load 在**头部**就被拒 ⇒ 5c 对"n_entries 太大"反复断言，
             * 它想测的"重复 cid"从未被测。现在 5c 自己**重新 save** 一份干净流。 */
            g_nent[0] = g_stream[20];
            g_nent[1] = g_stream[21];
            g_nent[2] = g_stream[22];
            g_nent[3] = g_stream[23];
            g_stream[20] = 0xFFu;
            g_stream[21] = 0xFFu;
            g_stream[22] = 0xFFu;
            g_stream[23] = 0xFFu;
            g_pos = save;
        }
        ck(lz2_obj_load(pb, &io) == LZ_E_BAD_REF, "5b: n_entries > cap => BAD_REF");
    }

    /* ---- 5c: a duplicate cid in the stream must be refused ---- */
    {
        size_t save_len;

        /*  先把 5b 破坏的 `n_entries` **改回去**，否则 load 会在**头部**就失败，
         * 下面这条就变成对"n_entries 太大"的重复断言（它想测的"重复 cid"从未被测）。 */
        g_stream[20] = g_nent[0];
        g_stream[21] = g_nent[1];
        g_stream[22] = g_nent[2];
        g_stream[23] = g_nent[3];
        save_len = g_len;

        /* the first entry's cid sits right after the 28-byte header (v4 layout; unchanged since R352) */
        g_stream[28 + 0] = 0x02u;   /* cid = 2 (already present as the 2nd entry) */
        g_stream[28 + 1] = 0x00u;
        g_stream[28 + 2] = 0x00u;
        g_stream[28 + 3] = 0x00u;
        pb = lz2_obj_pool_placement_new(g_ctl_b);
        (void)lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP);
        g_pos = 0u;
        ck(lz2_obj_load(pb, &io) == LZ_E_BAD_REF,
           "5c: **a duplicate cid in the stream => BAD_REF**");
        g_len = save_len;
    }

    /* ---- 5d: a truncated stream must be refused ---- */
    {
        size_t save_len = g_len;

        g_len = 28u + 8u;   /* header (v3: 7 u32) + half an entry */
        pb = lz2_obj_pool_placement_new(g_ctl_b);
        (void)lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP);
        g_pos = 0u;
        ck(lz2_obj_load(pb, &io) == LZ_E_BAD_REF, "5d: a truncated stream => BAD_REF");
        g_len = save_len;
    }

    /* ---- 5e: a term id that cannot be resolved must be refused ---- */
    {
        size_t save_len = g_len;
        uint32_t huge = 9999u;

        /* the LAST u32 of the last entry is a term id; overwrite it with a bogus one */
        memcpy(g_stream + g_len - 4u, &huge, 4u);
        pb = lz2_obj_pool_placement_new(g_ctl_b);
        (void)lz2_obj_pool_init(pb, g_slots_b, sizeof g_slots_b, ICAP);
        g_pos = 0u;
        ck(lz2_obj_load(pb, &io) == LZ_E_BAD_REF,
           "5e: **an unresolvable term id => BAD_REF**");
        g_len = save_len;
    }

    /* ---- 6 (D13): a pool containing a TYPE OBJECT cannot be saved faithfully ---- */
    {
        lz2_obj_pool *pc = lz2_obj_pool_placement_new(g_ctl_b);
        lz2_handle th = LZ2_HANDLE_NONE;

        (void)lz2_obj_pool_init(pc, g_slots_b, sizeof g_slots_b, ICAP);
        ck(lz2_obj_create_type(pc, (uint8_t)LZ2_OBJ_INFO_ALL, &th) == LZ_OK,
           "6: a type object exists");
        g_pos = 0u;
        g_len = 0u;
        ck(lz2_obj_save(pc, &io) == LZ_E_BAD_REF,
           "6: **save REFUSES a pool it cannot represent** (a type object is not a declaration)");
    }

    /* ---- 7 (D14): a failed load makes the pool EXPLICITLY unusable ---- */
    {
        lz2_obj_pool *pd = lz2_obj_pool_placement_new(g_ctl_b);
        lz2_handle dh = LZ2_HANDLE_NONE;

        (void)lz2_obj_pool_init(pd, g_slots_b, sizeof g_slots_b, ICAP);
        g_stream[0] ^= 0xFFu;              /* corrupt the magic */
        g_pos = 0u;
        ck(lz2_obj_load(pd, &io) == LZ_E_BAD_REF, "7: the corrupted stream is refused");
        g_stream[0] ^= 0xFFu;
        ck(lz2_obj_capacity(pd) == 0u,
           "7: **the pool is invalidated** (capacity reads 0 => magically dead)");
        ck(lz2_obj_declare(&g_a, pd, 9u, ty1, LZ2_TERM_NONE, 0, 0u, 0u, &dh) == LZ_E_INTERNAL,
           "7: **and every later call reports LZ_E_INTERNAL, not a half-loaded table**");
    }

    printf("\n===========================================\n");
    /*  的缺陷 1 -- "mask present, value 0" must round-trip. */
    {
        lz2_obj_pool *pz = NULL;
        static _Alignas(8) unsigned char zs[4096];
        static _Alignas(8) unsigned char zc[2048];
        static _Alignas(8) unsigned char ls[4096];
        lz2_term zty = 0;
        lz2_handle zh = LZ2_HANDLE_NONE;
        lz2_err ze;

        (void)lz2_sort(&g_a, 0u, &zty);
        pz = lz2_obj_pool_placement_new(zc);
        ck(pz != NULL && lz2_obj_pool_init(pz, zs, sizeof zs, 8u) == LZ_OK, "R402 setup: a pool");
        ze = lz2_obj_declare(&g_a, pz, 900u, zty, LZ2_TERM_NONE, 0, 0u, 0x02u, &zh);
        ck(ze == LZ_OK && lz2_obj_invariant(pz) == LZ_OK,
           "**R402: declare(mask=NAME, value absent) is accepted and consistent**");
        g_pos = 0u;
        g_len = 0u;
        ck(lz2_obj_save(pz, &io) == LZ_OK, "R402: save accepts it");
        {
            lz2_obj_pool *pl = lz2_obj_pool_placement_new(g_ctl_b);

            ck(pl != NULL && lz2_obj_pool_init(pl, ls, sizeof ls, 8u) == LZ_OK,
               "R402 setup: the destination pool");
            g_pos = 0u;
            ck(lz2_obj_load(pl, &io) == LZ_OK,
               "**R402: load ALSO accepts it** (load and `invariant` now agree)");
            ck(lz2_obj_invariant(pl) == LZ_OK && lz2_obj_count(pl) == 1u,
               "R402: the loaded pool is consistent and holds the declaration");
        }
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：5a 把魔数的低字节改坏（0x4C ^ 0xFF = 0xB3），高 16 位不变。 */
        uint32_t corrupt_magic = 0x4F325A4Cu ^ 0xFFu;

        ck(bad_magic_ok(corrupt_magic) == 1,
           "**违规样例 A：只比高 16 位的魔数检查把 5a 的坏流答成\"接受\"**"
           "（判据 5a 要求 BAD_REF）");
        ck(bad_magic_ok(corrupt_magic) != 0,
           "违规样例 A：与正解的 0（拒绝）不同 ⇒ 5a 那条断言能抓出它");
        ck(bad_magic_ok(0x4F325A4Cu) == 1,
           "违规样例 A 非恒真：未损坏的魔数仍被接受（这一半是对的）");
        printf("  违规样例 A：magic=0x%08X ⇒ %d（正解 0）\n",
               (unsigned)corrupt_magic, bad_magic_ok(corrupt_magic));

        /* B：5f 把 version 改成 1，`<=` 的实现会接受它。 */
        ck(bad_version_ok(1u) == 1,
           "**违规样例 B：`<=` 的版本检查把 5f 的 version=1 旧流答成\"可读\"**"
           "（判据 5f 要求 BAD_REF）");
        ck(bad_version_ok(1u) != 0,
           "违规样例 B：与正解的 0（拒绝）不同 ⇒ 5f 能抓出它");
        ck(bad_version_ok(4u) == 1,
           "违规样例 B 非恒真：当前版本 4 仍被接受");

        /* C：5b 把 n_entries 写成 0xFFFFFFFF，有符号比较会把它读成 -1。 */
        ck(bad_count_ok(ICAP, 0xFFFFFFFFu) == 1,
           "**违规样例 C：有符号比较的计数守卫把 5b 的 n_entries=0xFFFFFFFF 答成"
           "\"未越界\"**（判据 5b 要求 BAD_REF）");
        ck(bad_count_ok(ICAP, 0xFFFFFFFFu) != 0,
           "违规样例 C：与正解的 0（拒绝）不同 ⇒ 5b 能抓出它");
        ck(bad_count_ok(ICAP, ICAP + 1u) == 0,
           "违规样例 C 非恒真：一个真越界的计数（17）仍被拒");

        /* D：5g 把 retired_mask 的每一位都置 1。 */
        ck(bad_retired_ok(0xFFFFFFFFu) == 1,
           "**违规样例 D：不取证的退役集把 5g 的全 1 位答成\"合法\"**"
           "（判据 5g 要求 BAD_REF）");
        ck(good_retired_ok(0xFFFFFFFFu) == 0,
           "违规样例 D：正确检查对同一输入答 0（拒绝）⇒ 5g 能抓出它");
        ck(good_retired_ok(0u) == 1 && bad_retired_ok(0u) == 1,
           "违规样例 D 非恒真：空退役集两边都答合法（这一半是对的）");

        /* E：5e 把最后一条记录的 term id 改成 9999（翻译必然失败）。 */
        ck(bad_term_resolved(-1, 1) == 1,
           "**违规样例 E：忽略 term_of 返回值的实现把 5e 的不可解析 term id 答成"
           "\"已翻译\"**（判据 5e 要求 BAD_REF）");
        ck(bad_term_resolved(-1, 1) != 0,
           "违规样例 E：与正解的 0（拒绝）不同 ⇒ 5e 能抓出它");

        /* F：判据 6 的池里有一个 type 对象，正确实现拒绝整池。 */
        ck(bad_save_non_decl_result() == LZ_OK,
           "**违规样例 F：save 静默跳过 type 对象 ⇒ 判据 6 的 BAD_REF 变成 OK**"
           "（读回的表少活对象而调用者无从得知）");
        ck(bad_save_non_decl_result() != LZ_E_BAD_REF,
           "违规样例 F：与判据 6 要求 / 实测的 LZ_E_BAD_REF 不同");

        /* G：判据 7 的坏流让 load 失败，正确实现把池作废。 */
        ck(bad_capacity_after_failure(ICAP) == ICAP,
           "**违规样例 G：失败的 load 不作废池 ⇒ 判据 7 的 capacity==0 变成仍报 16**，"
           "半载入的表继续被当作可用");
        ck(bad_capacity_after_failure(ICAP) != 0u,
           "违规样例 G：与判据 7 要求 / 实测的 0 不同");
    }

    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}