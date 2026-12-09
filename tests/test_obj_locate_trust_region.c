/* test_obj_locate_trust_region.c - audit #708 D1/D2: the "trusted region" must be derived, and the
 *                                   conflict handle must be a LIVE, usable handle
 *
 * ## D1\uff08\u9ad8\uff09\u2014\u2014 **\u9759\u9ed8\u653e\u884c\u91cd\u540d**
 *
 * `LZ2_OBJ_LOCATE_NODES` \u65e7\u5199\u786c\u7f16\u7801 **1024**\uff0c\u7406\u7531\u5199\u7740"\u4e24\u4fa7\u90fd \u2264 1024 \u8282\u70b9 \u21d2 `struct_eq` \u4e0d\u53ef\u80fd\u8017\u5c3d\u9884\u7b97"\u3002
 * **\u90a3\u4e2a\u7406\u7531\u662f\u5047\u7684**\uff1a`struct_eq` \u7684\u5f85\u5b9a\u5bf9\u6808\u662f `LZ2_MAX_TERM_STR_CAP`\uff08= 2\u00d7\u5f53\u524d\u6df1\u5ea6\u4e0a\u9650 = **256**\uff09\u3002
 * `[\u5b9e\u6d4b]` depth=256\uff08size=513\uff09\u7684\u540d\u5b57 \u21d2 `struct_eq` \u56de 0\uff08\u69fd\u6808\u8017\u5c3d\uff09\u21d2 `locate` \u5f53\u6210\u4e0d\u540c \u21d2 `set_name` = **0**\uff08**\u91cd\u540d\u88ab\u9759\u9ed8\u63a5\u53d7**\uff09\u3002
 *
 * R709\uff1a\u5e38\u91cf\u4ece\u69fd\u5bb9\u91cf**\u6d3e\u751f**\uff08`LZ2_MAX_TERM_STR_CAP - 1`\uff09\u5e76\u52a0 `_Static_assert`\u3002\u5b9a\u5c0f\u4e86\u7684\u65b9\u5411\u662f\u5b89\u5168\u7684\uff1a
 * \u4e0d\u53ef\u6570\u7684\u540d\u5b57\u8d70"\u4fdd\u5b88\u5f53\u51b2\u7a81"\u5206\u652f \u21d2 **\u62d2\u7edd**\uff0c\u800c\u4e0d\u662f\u9759\u9ed8\u63a5\u53d7\u3002
 *
 * ## D2\uff08\u4e2d\uff09\u2014\u2014 **\u51b2\u7a81\u53e5\u67c4\u662f\u6b7b\u53e5\u67c4**
 *
 * `locate` \u7684 `*out_conflict` \u65e7\u5199\u88f8 `i + 1u`\uff08\u4e22\u4e16\u4ee3\u53f7\uff09\u21d2 \u8fd4\u56de\u7684\u53e5\u67c4\u5728\u56de\u6536\u69fd\u4e0a\u6307\u5411**\u4e0a\u4e00\u4efb**\uff1a
 * `[\u5b9e\u6d4b]` `type(conf)`=0\u3001`ref(conf)`=17(BAD_REF)\u3002\u73b0\u5728\u7528 `h_make(gen, idx)`\u3002
 *
 * ## \u5224\u636e
 *
 *   1  \u6d45\uff083 \u8282\u70b9\uff09\u540d\u5b57\u7684\u91cd\u540d \u21d2 `set_name` \u62d2\u7edd\uff08\u5bf9\u7167\uff09
 *   2  **\u6df1\uff08513 \u8282\u70b9\uff09\u540d\u5b57\u7684\u91cd\u540d \u21d2 \u4ecd\u62d2\u7edd**\uff08\u4fee\u524d\uff1a\u9759\u9ed8\u63a5\u53d7\uff09
 *   3  **\u5bbd\uff08300 \u5b9e\u53c2 Construct\uff09\u540d\u5b57\u7684\u91cd\u540d \u21d2 \u4ecd\u62d2\u7edd**
 *   4  `locate` \u62a5\u51fa\u51b2\u7a81\u65f6\uff0c\u8be5\u53e5\u67c4 **\u662f\u6d3b\u7684\u3001\u53ef\u7528\u7684**\uff1a`type()` \u6210\u529f\u4e14\u7b49\u4e8e\u771f\u503c\uff0c`ref()` \u6210\u529f\uff08\u4fee\u524d\uff1a0 / BAD_REF\uff09
 *   5  \u4e0d\u91cd\u540d\u65f6 `locate` \u4e0d\u62a5\u51b2\u7a81\uff0c\u4e14 `set_name` \u6210\u529f
 *
 * ## 违规样例（末尾 `[违规样例]` 一节，文件作用域的 `bad_*`）
 *
 *   D1 的两半各有一个错误实现：可信区阈值硬编码 1024（而不是由 `struct_eq` 的槽
 *   容量派生）、把"不可数"当成"不冲突"；另有"只数表头不数表元素"的计数模型。
 *   D2 的错误实现是裸下标冲突句柄（丢世代）。每个错误实现都断言"错误答案是什么、
 *   它与实测答案不同、原判据哪一条抓它"；D1 用两个**分别构造**的 513 节点副本
 *   作真值锚（只用同一个句柄时，`struct_eq` 的 identity 短路会掩盖这条缺陷）。
 */
#include "obj.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

#define POOL_CAP 32u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(400000u)];
static _Alignas(8) unsigned char g_slots[1 << 16];
static _Alignas(8) unsigned char g_ctl[4096];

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

static lz2_term srt(const lz2_arena *a, uint32_t l)
{
    lz2_term t = 0;

    (void)lz2_sort((lz2_arena *)a, l, &t);
    return t;
}

static lz2_table tbl1(lz2_arena *a, lz2_term v)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(a, &t);
    (void)lz2_fill(a, &t, (uint32_t)v);
    return t;
}

/* a Pi chain of `depth` levels: 2*depth+1 nodes */
static lz2_term deep(lz2_arena *a, uint32_t depth)
{
    lz2_term s0 = srt(a, 0u);
    lz2_term t = s0;
    uint32_t i;

    for (i = 0u; i < depth; i += 1u) {
        lz2_term nx = 0;

        if (lz2_pi(a, s0, t, 0u, &nx) != LZ_OK) return 0;
        t = nx;
    }
    return t;
}

/* a Construct whose args table has `width` elements */
static lz2_term wide(lz2_arena *a, uint32_t width)
{
    lz2_term s0 = srt(a, 0u);
    lz2_term ctor = 0, ind = 0, c = 0;
    lz2_table args;
    uint32_t i;

    (void)lz2_pi(a, s0, s0, 0u, &ctor);
    if (lz2_ind(a, tbl1(a, s0), tbl1(a, s0), tbl1(a, ctor), &ind) != LZ_OK) return 0;
    memset(&args, 0, sizeof args);
    (void)lz2_table_new(a, &args);
    for (i = 0u; i < width; i += 1u) (void)lz2_fill(a, &args, (uint32_t)s0);
    if (lz2_construct(a, ind, 0u, args, &c) != LZ_OK) return 0;
    return c;
}

/* set up: two live objects of type 20, give the first ``name``, then try to give the second the same name */
static void probe_duplicate(lz2_obj_pool *p, lz2_term name, const char *label)
{
    lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE;
    lz2_handle conf = LZ2_HANDLE_NONE;
    lz2_err e;

    if (lz2_obj_create(p, 20u, (uint32_t)LZ2_OBJ_INFO_NAME, &h1) != LZ_OK ||
        lz2_obj_create(p, 20u, (uint32_t)LZ2_OBJ_INFO_NAME, &h2) != LZ_OK) {
        printf("  %-10s setup FAILED\n", label);
        g_fail += 1;
        return;
    }
    e = lz2_obj_set_info_term(&g_a, p, h1, (uint8_t)LZ2_OBJ_INFO_NAME, name);
    if (e != LZ_OK) {
        printf("  %-10s set_info_term FAILED err=%d\n", label, (int)e);
        g_fail += 1;
        return;
    }
    e = lz2_obj_set_name(&g_a, p, h2, name);
    printf("  %-10s set_name(dup)=%d(%s)  ", label, (int)e, lz2_err_name(e));
    ck(e == LZ_E_OBJ_BAD_NAME, "a duplicate name is REFUSED");

    conf = LZ2_HANDLE_NONE;
    e = lz2_obj_locate(&g_a, p, name, LZ2_HANDLE_NONE, &conf);
    printf("locate=%d conf=%u\n", (int)e, (unsigned)conf);
    ck(e == LZ_OK && conf != LZ2_HANDLE_NONE, "locate reports the duplicate");

    /* D2: the returned handle must be usable */
    {
        uint32_t ty = lz2_obj_type(p, conf);
        lz2_err re = lz2_obj_ref(p, conf);

        printf("  %-10s conflict: type()=%u ref()=%d\n", label, (unsigned)ty, (int)re);
        ck(ty == 20u, "**the conflict handle is LIVE: type() returns 20** (before R709 it returned 0)");
        ck(re == LZ_OK, "and ref() on it succeeds (before R709: BAD_REF -- it pointed at a previous occupant)");
    }

    (void)lz2_obj_unref(p, h1);
    (void)lz2_obj_unref(p, h2);
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A（D1 的原始形态）：可信区阈值硬编码 1024。
 * 1024 是 `struct_eq` **槽栈**的旧数字；真实容量是 `LZ2_OBJ_LOCATE_NODES`(255)，
 * 于是 513 节点的名字被误判为"小到可以信"。 */
static int bad_trusted_region_1024(uint32_t nodes)
{
    return (nodes <= 1024u) ? 1 : 0;   /* 缺陷：应为 <= LZ2_OBJ_LOCATE_NODES */
}

/* 正确实现：阈值由 `struct_eq` 的槽容量派生（同一个量只写一次）。 */
static int good_trusted_region(uint32_t nodes)
{
    return (nodes <= (uint32_t)LZ2_OBJ_LOCATE_NODES) ? 1 : 0;
}

/* 错误 B（D1 的另一半）：把 `struct_eq` 的 0 一律当成"不冲突"，
 * 不管它其实是"预算耗尽、没有比完"。 */
static int bad_conflict_decision(int eq_result, int counted)
{
    (void)counted;                     /* 缺陷：把"算不出"当成"不冲突" */
    return (eq_result != 0) ? 1 : 0;
}

/* 正确实现：不可数 ⇒ 保守当冲突（方向与 `obj.c:locate_cand` 的注释一致）。 */
static int good_conflict_decision(int eq_result, int counted)
{
    return (eq_result != 0 || counted == 0) ? 1 : 0;
}

/* 错误 C（D1 注释点名的第 1 类偏离）：只数表头，不递归表元素。
 * 2048 个实参的名字被数成 1 个节点，"小到可以信"的判断因此失效。 */
static uint32_t bad_count_table_head(uint32_t width)
{
    (void)width;
    return 1u;                         /* 缺陷：表元素没有计入 struct_eq 的工作量 */
}

/* 错误 D（D2 的原始形态）：冲突句柄用裸下标（i+1），丢掉世代位。
 * 槽被复用过之后，它指向上一任占用者（type()=0、ref()=BAD_REF）。 */
static lz2_handle bad_conflict_handle_raw(lz2_handle live)
{
    return (lz2_handle)((uint32_t)live & (uint32_t)LZ2_OBJ_IDX_MAX);
}

/* 错误 E：locate 不排除 `self` ⇒ 正在被命名的对象把自己报成冲突。 */
static int bad_locate_sees_self(void)
{
    return 1;                          /* 缺陷：self 应被排除 */
}

int main(void)
{
    lz2_obj_pool *p;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 400000u) != LZ_OK) return 2;
    p = lz2_obj_pool_placement_new(g_ctl);
    if (p == NULL || lz2_obj_pool_init(p, g_slots, sizeof g_slots, POOL_CAP) != LZ_OK) return 2;

    /* 1: shallow control */
    probe_duplicate(p, srt(&g_a, 1u), "shallow");

    /* 2: deep name -- 513 nodes, past struct_eq's slot cap (the D1 shape) */
    {
        lz2_term d = deep(&g_a, 256u);

        ck(d != 0, "setup: built a 513-node name");
        if (d != 0) probe_duplicate(p, d, "deep");
    }

    /* 3: wide name -- 300 args */
    {
        lz2_term w = wide(&g_a, 300u);

        ck(w != 0, "setup: built a 300-argument name");
        if (w != 0) probe_duplicate(p, w, "wide");
    }

    /* 5: no duplicate => no conflict, and the name is accepted */
    {
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_handle conf = LZ2_HANDLE_NONE;
        lz2_term nm = 0;

        (void)lz2_const(&g_a, 4242u, &nm);
        ck(lz2_obj_create(p, 20u, (uint32_t)LZ2_OBJ_INFO_NAME, &h) == LZ_OK, "setup: a fresh object");
        ck(lz2_obj_set_name(&g_a, p, h, nm) == LZ_OK, "5: a NON-duplicate name is accepted");
        /* `self` = 正在命名的那个句柄：否则 `locate` 会把**持有该名字的条目自身**报成冲突
         * （这是我第一版的夹具错误 —— 语义上 `self` 的作用正是"排除自己"）。 */
        ck(lz2_obj_locate(&g_a, p, nm, h, &conf) == LZ_OK && conf == LZ2_HANDLE_NONE,
           "5: and locate reports no conflict for it (with self = the handle being named)");
        (void)lz2_obj_unref(p, h);
    }

    ck(lz2_obj_invariant(p) == LZ_OK, "invariant holds after all of the above");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_term d1, d2;
        lz2_handle h1 = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE;
        lz2_handle conf = LZ2_HANDLE_NONE;
        uint32_t n = 0u, n_loc = 0u;
        int r;

        /* --- D1：可信区是派生的，且"不可数"必须按冲突处理 --- */
        d1 = deep(&g_a, 256u);
        d2 = deep(&g_a, 256u);
        r = lz2_struct_size_bounded(&g_a, d1, 1024u, &n);
        (void)lz2_struct_size_bounded(&g_a, d1, LZ2_OBJ_LOCATE_NODES, &n_loc);
        ck(d1 != 0 && d2 != 0 && d1 != d2 && r == 1 && n == 513u && n_loc == 0u,
           "违规样例 D1 setup：两个分别构造的 513 节点名字可数出 513 个节点，"
           "但在派生阈值下不可数（struct_eq 会放弃）");
        ck(bad_trusted_region_1024(513u) == 1 && good_trusted_region(513u) == 0 &&
           good_trusted_region(3u) == 1,
           "**违规样例 A：硬编码 1024 的可信区把 513 节点名字答成\"可信\"，"
           "派生阈值答\"不可信\"**；3 节点名字仍答\"可信\"（非恒真）⇒ 判据 2 依赖的"
           "可信区判断在这里分叉");
        ck(lz2_struct_eq(&g_a, d1, d2) == 0,
           "违规样例 D1 前提：两个副本 struct_eq 无法认证相等（它回了 0）");
        ck(bad_conflict_decision(0, bad_trusted_region_1024(513u)) == 0 &&
           good_conflict_decision(0, 0) == 1 && good_conflict_decision(1, 0) == 1,
           "**违规样例 B：把\"不可数\"当成\"不冲突\"的实现答 0（静默接受重名）**；"
           "正确侧在\"不可数\"和\"已证相等\"两侧都答冲突（非恒真）⇒ 判据 2 抓它");

        ck(lz2_obj_create(p, 20u, (uint32_t)LZ2_OBJ_INFO_NAME, &h1) == LZ_OK &&
           lz2_obj_create(p, 20u, (uint32_t)LZ2_OBJ_INFO_NAME, &h2) == LZ_OK &&
           lz2_obj_set_info_term(&g_a, p, h1, (uint8_t)LZ2_OBJ_INFO_NAME, d1) == LZ_OK &&
           lz2_obj_set_name(&g_a, p, h2, d2) == LZ_E_OBJ_BAD_NAME,
           "**违规样例 D1 对照：分别构造的 513 节点副本被 set_name 拒绝**"
           "（判据 2 的原断言；旧实现回 OK）");
        ck(lz2_obj_locate(&g_a, p, d2, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
           conf != LZ2_HANDLE_NONE && conf != h2 && lz2_obj_type(p, conf) == 20u,
           "违规样例 D1：locate 报出一个**活对象**作为冲突句柄（而不是 NONE、也不是"
           "正在命名的 h2）");

        /* --- D2：冲突句柄必须是活的、带世代的句柄 --- */
        ck((uint32_t)conf > (uint32_t)LZ2_OBJ_IDX_MAX &&
           bad_conflict_handle_raw(conf) != conf &&
           lz2_obj_type(p, bad_conflict_handle_raw(conf)) == 0u &&
           lz2_obj_ref(p, bad_conflict_handle_raw(conf)) == LZ_E_BAD_REF,
           "**违规样例 D（D2 的原始形态）：裸下标句柄答不出对象（丢世代 ⇒ type=0、"
           "ref=BAD_REF）** ⇒ 判据 4 的 type()==20 / ref()==LZ_OK 抓它");
        ck(lz2_obj_type(p, conf) == 20u && lz2_obj_ref(p, conf) == LZ_OK,
           "违规样例 D2 对照：真正的冲突句柄是活的、可用的（type=20、ref 成功）");
        (void)lz2_obj_unref(p, conf);  /* 归还上面 ref() 的那一次 */
        (void)lz2_obj_unref(p, h1);
        (void)lz2_obj_unref(p, h2);

        /* --- C：可信区计数必须递归表元素 --- */
        {
            lz2_term w = wide(&g_a, 2048u);
            uint32_t cnt = 0u;

            ck(w != 0 && bad_count_table_head(2048u) == 1u &&
               lz2_struct_size_bounded(&g_a, w, LZ2_OBJ_LOCATE_NODES, &cnt) == 0,
               "**违规样例 C：只数表头的计数把 2048 实参的名字答成\"1 个节点、可信\"，"
               "真实计数判它不可数**（D1 注释点名的第 1 类偏离：计数必须递归表元素）");
        }

        /* --- E：locate 必须排除 self --- */
        {
            lz2_handle hu = LZ2_HANDLE_NONE;
            lz2_handle cu = LZ2_HANDLE_NONE;
            lz2_term nm = 0;

            (void)lz2_const(&g_a, 4243u, &nm);
            ck(lz2_obj_create(p, 20u, (uint32_t)LZ2_OBJ_INFO_NAME, &hu) == LZ_OK &&
               lz2_obj_set_name(&g_a, p, hu, nm) == LZ_OK &&
               lz2_obj_locate(&g_a, p, nm, hu, &cu) == LZ_OK && cu == LZ2_HANDLE_NONE &&
               bad_locate_sees_self() == 1,
               "**违规样例 E：不排除 self 的 locate 把正在命名的对象自己报成冲突"
               "（答 1），实测无冲突** ⇒ 判据 5 抓它");
            (void)lz2_obj_unref(p, hu);
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}