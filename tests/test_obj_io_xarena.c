/* test_obj_io_xarena.c - the stream must be PORTABLE: terms travel as ids, not as arena handles
 *
 * ## 为什么有这个文件（审核 #680 的 D1）
 *
 * `obj.h` 的契约写着："本接口**不**序列化指针与 gen：项由 `term_id`/`term_of` 在两侧映射"。
 * 而实现（流版本 3）把 `ty` / `payload` **按原始 arena 句柄**写进流，载入侧只按**新 arena**验存在
 * ⇒ 只要两侧的句柄分配顺序不同，声明的**类型与体就会被静默绑到别的项上**，且返回 `LZ_OK`。
 *
 * `[实测]` 审核 #680：arena A 的 `Sort1/Sort2/Sort3` 在 arena B 里是 handle 4/5/6，
 * 载入后 `decl_type` 得到 **A 的 handle 1**（在 B 里是 `Sort9`）—— 序列化的全部意义
 * （"编译一次、多次加载"）正好坏在这里，而且**没有任何错误码**。
 *
 * 修法（R684，流版本 3 → 4）：两个字段与 `info_termv`（NAME/EXTENDED）**走同一条 id 通道**。
 *
 * ## 判据
 *
 *   1  两个 arena 的句柄分配顺序**不同**（B 先造三个诱饵项，把 4/5/6 分给等价项）
 *   2  `load` 成功；`decl_type` / `decl_body` / `NAME` **各自等于 B 的等价项**（不是 A 的句柄值）
 *   3  流大小仍是 `28 + 64*n`（记录布局未变，只有字段语义变了）
 *   4  载入后 `find(cid)` 可用，且可以继续写入
 *
 * ⚠ 判据的关键是**两侧的句柄号必然不同**：若两边都是 1/2/3，那么"按句柄"和"按 id"两种实现
 *   会给出同样的结果 —— 那条测试就**什么都证明不了**（本会话反复记录的"判据必须能区分它声称的差异"）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define XCAP 16u
#define XMAXT 16u

static lz2_arena g_a;
static lz2_arena g_b;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_bbuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots_a[65536];
static _Alignas(8) unsigned char g_slots_b[65536];
static _Alignas(8) unsigned char g_ctl_a[4096];
static _Alignas(8) unsigned char g_ctl_b[4096];
static unsigned char g_stream[1 << 16];

static size_t g_pos = 0u;
static size_t g_len = 0u;

static lz2_term g_ida[XMAXT];    /* A-side terms, indexed by (id - 1) */
static lz2_term g_idb[XMAXT];    /* B-side equivalents, same index */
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
    if (g_pos + n > sizeof g_stream) return 0;
    memcpy(g_stream + g_pos, b, n);
    g_pos += n;
    if (g_pos > g_len) g_len = g_pos;
    return (int)n;
}

static int r_mem(void *c, void *b, size_t n)
{
    (void)c;
    if (g_pos + n > g_len) return 0;
    memcpy(b, g_stream + g_pos, n);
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
    *out = g_idb[id - 1u];
    return 0;
}

static lz2_term srt(lz2_arena *a, lz2_level l)
{
    lz2_term t = 0;

    (void)lz2_sort(a, l, &t);
    return t;
}

int main(void)
{
    lz2_obj_pool *pa;
    lz2_obj_pool *pb;
    lz2_obj_io io;
    size_t need = lz2_obj_pool_bytes(XCAP);
    lz2_handle h = LZ2_HANDLE_NONE;
    lz2_handle f = LZ2_HANDLE_NONE;
    lz2_term a_ty, a_bd, a_nm, b_ty, b_bd, b_nm, got;
    lz2_err er;
    int has = 0;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) {
        printf("  FAIL  arena A\n");
        return 1;
    }
    if (lz2_arena_init(&g_b, g_bbuf, sizeof g_bbuf, 40000u) != LZ_OK) {
        printf("  FAIL  arena B\n");
        return 1;
    }

    /* ★ **R687（审核 #680 D1 的剩余半）**：让 A 的**世代**与 B 不同。
     *
     * 对同一个 arena 对象再 `init` 一次会 bump 世代（1 → 2），这正是"一个长命进程里被复用过的
     * arena"。旧版 `load` 要求流里的 `epoch == 载入侧世代` ⇒ 这种流**永远**装不进新进程
     * （新 arena 一律 gen=1），"编译一次、多次加载"在那种情形下永久失败。
     * 现在 `epoch` 只是信息，载入条目一律盖 `载入侧` 世代。 */
    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK,
       "premise: arena A re-initialised (a reused arena, generation bumped)");
    ck(lz2_arena_gen(&g_a) != lz2_arena_gen(&g_b),
       "premise: A's and B's GENERATIONS also differ (or the epoch half proves nothing)");

    /* A: the three terms of the declaration */
    a_ty = srt(&g_a, 1u);
    a_bd = srt(&g_a, 2u);
    a_nm = srt(&g_a, 3u);

    /* B: DECOYS first, so B's equivalents get different handle numbers than A's */
    (void)srt(&g_b, 9u);
    (void)srt(&g_b, 8u);
    (void)srt(&g_b, 7u);
    b_ty = srt(&g_b, 1u);
    b_bd = srt(&g_b, 2u);
    b_nm = srt(&g_b, 3u);

    /* ★ 这条断言是**判据的前提**：两侧句柄号必须不同，否则这条测试区分不了"按句柄"和"按 id"。 */
    ck(a_ty != b_ty && a_bd != b_bd && a_nm != b_nm,
       "premise: A's and B's handles differ (or this test proves nothing)");

    g_ida[0] = a_ty;
    g_idb[0] = b_ty;
    g_ida[1] = a_bd;
    g_idb[1] = b_bd;
    g_ida[2] = a_nm;
    g_idb[2] = b_nm;
    g_nt = 3u;

    pa = lz2_obj_pool_placement_new(g_ctl_a);
    ck(pa != NULL && lz2_obj_pool_init(pa, g_slots_a, need, XCAP) == LZ_OK, "setup: pool A");
    if (pa == NULL) return 1;
    ck(lz2_obj_declare(&g_a, pa, 1u, a_ty, a_bd, 0, 0u,
                       (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK, "setup: declare cid=1 (type, body, NAME mask)");
    ck(lz2_obj_set_info_term(&g_a, pa, h, (uint8_t)LZ2_OBJ_INFO_NAME, a_nm) == LZ_OK, "setup: set NAME");

    io.write = w_mem;
    io.read = r_mem;
    io.term_id = t_id;
    io.term_of = t_of;
    io.arena = NULL;                 /* save never needs an arena -- the ids come from the caller */
    io.ctx = NULL;
    g_pos = 0u;
    g_len = 0u;
    ck(lz2_obj_save(pa, &io) == LZ_OK, "1: save => OK");
    ck(g_len == 28u + 64u * 1u, "1: the record layout is unchanged (28 + 64*n)");

    pb = lz2_obj_pool_placement_new(g_ctl_b);
    ck(pb != NULL && lz2_obj_pool_init(pb, g_slots_b, need, XCAP) == LZ_OK, "2: pool B");
    if (pb == NULL) return 1;
    io.arena = &g_b;
    g_pos = 0u;
    ck(lz2_obj_load(pb, &io) == LZ_OK, "2: load into the OTHER arena => OK");

    got = LZ2_TERM_NONE;
    er = lz2_obj_decl_type(pb, 1u, &got);
    ck(er == LZ_OK && got == b_ty,
       "3: **decl_type is B's equivalent, not A's handle value** (the whole point)");

    got = LZ2_TERM_NONE;
    er = lz2_obj_decl_body(pb, 1u, &got, &has);
    ck(er == LZ_OK && got == b_bd, "3: **decl_body is B's equivalent**");
    ck(has == 1, "3: and it reports a body");

    ck(lz2_obj_find(pb, 1u, &f) == LZ_OK, "4: find(cid) works in the loaded pool");
    got = LZ2_TERM_NONE;
    er = lz2_obj_get_info_term(&g_b, pb, f, (uint8_t)LZ2_OBJ_INFO_NAME, &got);
    ck(er == LZ_OK && got == b_nm, "4: NAME is B's equivalent");

    ck(lz2_obj_declare(&g_b, pb, 2u, b_ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
       "5: the loaded pool is still writable");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}