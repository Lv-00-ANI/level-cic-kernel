/* test_obj_theta_closed.c - three criteria from audit #26 (D1, D2, D4)
 *
 * D1  a cid may never be the tombstone sentinel (0xFFFFFFFF): it used to share a bucket with a
 *     normal cid and make a LIVE object invisible -- and let the same cid be declared twice.
 * D2  `load` must index the NAME it restores, otherwise a loaded name is invisible to `locate`
 *     and a duplicate can be built over it.
 * D4  `lz2_term_is_closed` must treat a closed APPLICATION as closed, and the Theta push must
 *     then store the domain **by identity**: for a CLOSED T, `lookup(0)` is T itself (no lift
 *     happened); for an OPEN T it is `lift(T,1)` (a different handle, structurally equal).
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   五个错误实现，全部对应"这一步读错了东西 / 弃权了"这一类缺陷：
 *     · `bad_cid_legal`     cid 合法只查"非 0" ⇒ 墓碑哨兵 0xFFFFFFFF 被放行（D1 红）；
 *     · `bad_locate_indexed` `locate` 不走名字下标 ⇒ 载入的名字报成"空闲"（D2 红）；
 *     · `bad_name_set_verdict` 冲突判据看"目标自己有没有 NAME 头" ⇒ 重名被写入（D2 红）；
 *     · `bad_is_closed_app`  闭应用一律"未证明闭" ⇒ `is_closed` 弃权（D4 红）；
 *     · `bad_theta_domain`   lift 的结果被丢掉 ⇒ 开域存成原句柄（D4 的 lift 半边红）。
 *
 *   ↯ 反向变异实测见报告：`src/obj.c` 的 cid 哨兵守卫与 `load` 的名字下标各删一处，
 *     本文件的 D1 / D2 断言即变红。
 */
#include "obj.h"
#include "subst.h"
#include "term.h"
#include "theta.h"

#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 18];
static _Alignas(8) unsigned char g_slots2[1 << 18];
static _Alignas(8) unsigned char g_ctl[4096];
static _Alignas(8) unsigned char g_ctl2[4096];
static _Alignas(8) unsigned char g_thbuf[LZ2_THETA_MAX_BYTES];
static lz2_term g_types[64];
static uint32_t g_names_tbl[64];
static unsigned char g_stream[1 << 16];
static size_t g_len = 0u, g_pos = 0u;
static int g_pass = 0, g_fail = 0;

static void ck(int c, const char *w)
{
    if (c) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", w);
        g_fail += 1;
    }
}

static lz2_term srt(lz2_level l) { lz2_term t = 0; (void)lz2_sort(&g_a, l, &t); return t; }
static lz2_term var_(uint32_t i) { lz2_term t = 0; (void)lz2_var(&g_a, i, &t); return t; }
static lz2_term app_(lz2_term f, lz2_term x) { lz2_term t = 0; (void)lz2_app(&g_a, f, x, &t); return t; }

static int sink(void *ctx, const void *buf, size_t n)
{
    (void)ctx;
    if (g_len + n > sizeof g_stream) return 0;
    memcpy(g_stream + g_len, buf, n);
    g_len += n;
    return (int)n;
}

static int read_(void *ctx, void *buf, size_t n)
{
    (void)ctx;
    if (g_pos + n > g_len) return 0;
    memcpy(buf, g_stream + g_pos, n);
    g_pos += n;
    return (int)n;
}

static lz2_term g_one[2];   /* [0] the type, [1] the name */

static int term_id(void *ctx, lz2_term t, uint32_t *out)
{
    (void)ctx;
    if (t == g_one[0]) { *out = 1u; return 0; }
    if (t == g_one[1]) { *out = 2u; return 0; }
    return 1;
}

static int term_of(void *ctx, uint32_t id, lz2_term *out)
{
    (void)ctx;
    if (id == 1u) { *out = g_one[0]; return 0; }
    if (id == 2u) { *out = g_one[1]; return 0; }
    return 1;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：cid 的合法性只查"非 0"，不查墓碑哨兵 0xFFFFFFFF。
 *
 * D1 点名的就是这一处：哨兵 cid 与 cap=8 的正常 cid 同桶，正常 cid 的插入把前者
 * 的键当作空墓碑覆盖 ⇒ 活对象对 `find` / `undeclare` 永久不可见，而同一个 cid
 * 还能再声明一次（池里于是有两个同号的活对象）。 */
static lz2_err bad_cid_legal(uint32_t cid)
{
    return (cid == 0u) ? LZ_E_BAD_REF : LZ_OK;   /* 缺陷：哨兵被当成普通 cid */
}

/* 错误 B：`locate` 不走名字下标（恢复出来的名字对它是空气）。
 * 载入的名字于是被报成"没人用" ⇒ 判据 D2 的可见性断言变假。 */
static int bad_locate_indexed(int name_in_index)
{
    (void)name_in_index;                         /* 缺陷：下标被忽略 */
    return 0;                                    /* "无冲突 / 没找到" */
}

/* 错误 C：`set_name` 的冲突判据看的是"目标自己有没有 NAME 头"，不是 `locate`
 * 报回来的冲突句柄 ⇒ 一个还没有名字的新对象在重名上被放行。 */
static lz2_err bad_name_set_verdict(int locate_conflict, int self_has_name)
{
    (void)locate_conflict;                       /* 缺陷：真正的冲突答案被丢掉 */
    return (self_has_name != 0) ? LZ_E_OBJ_BAD_NAME : LZ_OK;
}

/* 错误 D：闭应用被判成"未证明闭"（旧实现只认 Sort/Var/Lam，应用直接弃权）。 */
static int bad_is_closed_app(int is_app)
{
    return (is_app != 0) ? 0 : 1;                /* 缺陷：应用一律弃权 */
}

/* 错误 E：Theta 的域一律按"原句柄"存 —— `lift` 的结果被丢掉。
 * 闭项那一半碰巧是对的（同一性），开项那一半是错的（D4 要求不同句柄）。 */
static lz2_term bad_theta_domain(lz2_term dom, lz2_term lifted)
{
    (void)lifted;                                /* 缺陷：lift 的结果被丢弃 */
    return dom;
}

int main(void)
{
    lz2_term s0;

    printf("Theta + the two index edges (audit #26 criteria)\n");
    printf("====================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");
    s0 = srt(0u);

    /* ---- D1: the tombstone sentinel is not a legal cid ---- */
    {
        lz2_obj_pool *p;
        lz2_handle h = LZ2_HANDLE_NONE;

        p = lz2_obj_pool_placement_new(g_ctl);
        ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, 8u) == LZ_OK,
           "D1 setup: a pool of 8 slots");
        ck(lz2_obj_declare(&g_a, p, 0xFFFFFFFFu, s0, LZ2_TERM_NONE, 0, 0u, 0u, &h)
           == LZ_E_BAD_REF,
           "D1: **a cid equal to the tombstone sentinel is refused** (it used to hide a live object)");
        ck(lz2_obj_declare(&g_a, p, 31u, s0, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
           "D1: a normal cid in the same bucket still works");
        ck(lz2_obj_find(p, 31u, &h) == LZ_OK, "D1: and it is findable");
    }

    /* ---- D2: a loaded NAME is visible ---- */
    {
        lz2_obj_pool *src, *dst;
        lz2_obj_io io;
        lz2_term nm = 0;
        lz2_handle h = LZ2_HANDLE_NONE, conf = LZ2_HANDLE_NONE;

        g_one[0] = srt(1u);
        nm = srt(9u);
        g_one[1] = nm;
        src = lz2_obj_pool_placement_new(g_ctl);
        ck(src != NULL && lz2_obj_pool_init(src, g_slots, sizeof g_slots, 16u) == LZ_OK,
           "D2 setup: the source pool");
        ck(lz2_obj_declare(&g_a, src, 1u, g_one[0], LZ2_TERM_NONE, 0, 0u,
                           (uint8_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK, "D2: declare");
        ck(lz2_obj_set_name(&g_a, src, h, nm) == LZ_OK, "D2: name it");

        memset(&io, 0, sizeof io);
        io.write = sink;
        io.term_id = term_id;
        io.arena = &g_a;
        ck(lz2_obj_save(src, &io) == LZ_OK, "D2: save");

        dst = lz2_obj_pool_placement_new(g_ctl2);
        ck(dst != NULL && lz2_obj_pool_init(dst, g_slots2, sizeof g_slots2, 16u) == LZ_OK,
           "D2 setup: the destination pool");
        memset(&io, 0, sizeof io);
        io.read = read_;
        io.term_of = term_of;
        io.arena = &g_a;
        g_pos = 0u;
        ck(lz2_obj_load(dst, &io) == LZ_OK, "D2: load");

        ck(lz2_obj_locate(&g_a, dst, nm, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
           conf != LZ2_HANDLE_NONE,
           "D2: **the loaded name is VISIBLE to locate** (it used to be reported free)");

        {
            lz2_handle d2 = LZ2_HANDLE_NONE;

            ck(lz2_obj_declare(&g_a, dst, 5u, g_one[0], LZ2_TERM_NONE, 0, 0u,
                               (uint8_t)LZ2_OBJ_INFO_NAME, &d2) == LZ_OK, "D2: a new object");
            ck(lz2_obj_set_name(&g_a, dst, d2, nm) == LZ_E_OBJ_BAD_NAME,
               "D2: **a duplicate over a loaded name is REFUSED**");
        }
    }

    /* ---- D4: Theta stores a CLOSED application by identity ---- */
    {
        lz2_theta *th = lz2_theta_placement_new(g_thbuf);
        lz2_term closed_app = app_(s0, s0);
        lz2_term open_t = var_(0u);
        lz2_term got = LZ2_TERM_NONE, lifted = LZ2_TERM_NONE;
        uint32_t depth = 0u;

        ck(th != NULL && lz2_theta_init(th, g_types, g_names_tbl, 8u) == LZ_OK,
           "D4 setup: theta");
        ck(lz2_term_is_closed(&g_a, closed_app, 0u, &(uint32_t){ 4096u }) == 1,
           "D4: **a closed application IS closed** (it used to be 'not proven')");

        ck(lz2_theta_push_ex(&g_a, th, closed_app, 0u, &depth) == LZ_OK, "D4: push the closed app");
        ck(lz2_theta_lookup_ex(&g_a, th, 0u, &got) == LZ_OK, "D4: lookup(0)");
        ck(got == closed_app, "D4: **the closed domain is stored by IDENTITY** (no lift, no copy)");

        ck(lz2_theta_push_ex(&g_a, th, open_t, 1u, &depth) == LZ_OK, "D4: push the open Var");
        ck(lz2_theta_lookup_ex(&g_a, th, 0u, &got) == LZ_OK, "D4: lookup(0) again");
        ck(got != open_t, "D4: **the open domain is lifted** (a different handle)");
        /* lift allocates a fresh node per call, so compare STRUCTURE, not the handle. */
        ck(lz2_lift(&g_a, open_t, 1u, &lifted) == LZ_OK && lz2_struct_eq(&g_a, got, lifted),
           "D4: and it is STRUCTURALLY lift(T,1) (the Theta invariant)");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_term s0v = srt(0u);
        lz2_term capp = app_(s0v, s0v);
        lz2_term ov = var_(0u);
        lz2_term liftv = LZ2_TERM_NONE;

        ck(lz2_lift(&g_a, ov, 1u, &liftv) == LZ_OK && liftv != ov,
           "违规样例 setup: lift(开项,1) 是一个不同的句柄");

        /* A：D1 —— 墓碑哨兵不是合法 cid。 */
        ck(bad_cid_legal(0xFFFFFFFFu) == LZ_OK,
           "**违规样例 A：只查\"非 0\"的合法性放行墓碑哨兵 cid**（D1 要求 BAD_REF）");
        ck(bad_cid_legal(0xFFFFFFFFu) != LZ_E_BAD_REF,
           "违规样例 A：即与 D1 的拒绝不同 ⇒ 同桶的活对象会被它藏起来");
        ck(bad_cid_legal(31u) == LZ_OK,
           "违规样例 A 非恒真：普通 cid 仍然合法（这一半是对的）");

        /* B：D2 —— 载入的名字必须对 locate 可见。 */
        ck(bad_locate_indexed(1) == 0,
           "**违规样例 B：不看名字下标的 locate 把载入的名字报成空闲**（D2 要求找到）");
        ck(bad_locate_indexed(1) != 1,
           "违规样例 B：即与 D2 的\"可见\"不同 ⇒ 重名可以在它上面建出来");

        /* C：D2 —— 重名必须被拒。 */
        ck(bad_name_set_verdict(1, 0) == LZ_OK,
           "**违规样例 C：冲突句柄被忽略 ⇒ 重名被写入**（D2 要求 OBJ_BAD_NAME）");
        ck(bad_name_set_verdict(1, 0) != LZ_E_OBJ_BAD_NAME,
           "违规样例 C：即与 D2 的拒绝不同");
        ck(bad_name_set_verdict(1, 1) == LZ_E_OBJ_BAD_NAME,
           "违规样例 C 非恒真：目标自带 NAME 头时它也拒绝（这一半碰巧对）");

        /* D：D4 —— 闭应用是闭的。 */
        ck(bad_is_closed_app(1) == 0,
           "**违规样例 D：闭应用被判成\"未证明闭\"**（D4 要求 is_closed == 1）");
        ck(bad_is_closed_app(1) != 1,
           "违规样例 D：即与 D4 的 1 不同 ⇒ Theta 会按开项去 lift 它");

        /* E：D4 —— 闭域按同一性存、开域存 lift 后的句柄。 */
        ck(bad_theta_domain(capp, liftv) == capp,
           "违规样例 E：闭域按同一性存 —— 这一半是对的（D4 的同一性判据用它）");
        ck(bad_theta_domain(ov, liftv) == ov,
           "**违规样例 E：开域也被存成原句柄（lift 的结果被丢掉）** ⇒ D4 的\"不同句柄\"变假");
        ck(bad_theta_domain(ov, liftv) != liftv,
           "违规样例 E：即与 D4 要求的 lift(开项,1) 句柄不同");
    }

    printf("\n====================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}