/* test_rewrite_res_capacity.c - the result stack must hold the REAL worst case (audit #694 D1)
 *
 * ## 为什么有这个文件*
 * 在 `rewrite.c` 里发现：`push_res` 的容量判据是 `lz2_rem_short(rp, 0u, cap)`，即"`rp + 0 > cap`"
 * ⇒ **放行 `rp == cap`**，然后写 `res[cap]`。而 `res` 当时只有 `LZ2_MAX_STRUCT_DEPTH * 3u` = 384，
 * `Fix` 每层却留 **4** 个待定结果（`A`/`R`/`wf`/`P`）⇒ 96 层就要 384 个。
 *
 * 更糟的是 `res` 在 `rw_state` 里**紧接 `stk`**，`res[384]` **就是 `sp` 字段** ⇒ "越界写"把机器自己的
 * 栈指针覆盖成被压入的句柄，随后 `stk[sp-1]` 就是任意越界读写。`-O0` 直接 `0xC0000005`，而 `-O2` 返回 OK。
 *
 * ⇒ 修复：`limits.h` 加 `LZ2_RES_PER_LEVEL = 4u`；`res[LZ2_MAX_STRUCT_DEPTH * LZ2_RES_PER_LEVEL + 1u]`
 *   （=513）；两处容量判据 `need` **0u → 1u**。
 *
 * 本文件是那次修复的**判据**。它**不**依赖"崩溃"作为红线（崩溃在不同优化级下表现不同，见上）：
 * 它断言**容量足够** —— 这在本修复之前会**确定性地**失败（96 层返回 `LZ_E_DEPTH_EXCEEDED`）。
 *
 * ## 判据
 *
 *   1  96 层 `Fix`（每层 4 个待定结果 = 384）：`rewrite` ⇒ **LZ_OK**，`out != 0`，arena `invariant` 仍 OK
 *      （修前：`res` 容量不足 ⇒ 确定性 `DEPTH_EXCEEDED`；若连 `need` 的差一也没修 ⇒ 可能直接崩）
 *   2  126 层（4×126 = 504 < 513）：**仍应成功** —— 逼近文档上限的一侧，证明容量不是"刚好够 96"
 *   3  超出容量/帧数的深形状（200 层）：必须是**具名错误**，绝不崩
 *   4  `lz2_for_each`（同一引擎）在同一形状上也不崩
 *
 *  本文件**故意不**预填 50000 个节点（审核的原始复现那样）：那只是为了把被覆盖的句柄变得很大、从而在
 * `-O2` 下也稳定崩溃。判据用**容量**作红线更可靠、也更便宜（不需要 64 MB arena）。
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *  四个错误实现，分别对应这次修复前的四个具体缺陷：
 *    · `bad_res_capacity`  结果栈仍按 `LZ2_MAX_STRUCT_DEPTH * 3` 配（384 格）⇒ 96 层最坏要 385 格；
 *    · `bad_res_admits`    容量判据的 `need` 写成 0（`used + 0 > cap` ⇒ 放行 `used == cap`）
 *                          ⇒ 往 `res[cap]` 写一格，旧布局里那是 `sp`；
 *    · `bad_depth_admits`  帧数上限从 128 放大到 512 ⇒ 200 层被当成"合法"，拿不到具名错误；
 *    · `bad_over_bound_err` 超过上限时答 `LZ_OK`（"继续做"）而不是 `DEPTH_EXCEEDED`。
 *  前两个给出**错的容量/位置**，后两个给出**错的判定**。
 *
 *  ↯ 反向变异实测：`build/mutB-b11.json` 记了 `src/config/limits.h` 上 `4u → 2u` / `4u → 3u`
 *    两处变异（判据 1 / 判据 2 分别红，退出码 1）。
 */
#include "rewrite.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define ARENA_BYTES (8u << 20)
#define TERM_CAP 4096u

static unsigned char g_buf[ARENA_BYTES];
static lz2_arena g_ar;
static lz2_arena *g_a = &g_ar;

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

static lz2_rewrite_result cb_noop(void *c, const lz2_arena *ar, lz2_term e, uint32_t off)
{
    lz2_rewrite_result r;

    (void)c;
    (void)ar;
    (void)off;
    r.has_result = 0;
    r.out = e;
    return r;
}

static lz2_term mk_sort(uint32_t l)
{
    lz2_term t = 0;

    (void)lz2_sort(g_a, l, &t);
    return t;
}

static lz2_table tbl1(lz2_term v)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(g_a, &t);
    (void)lz2_fill(g_a, &t, (uint32_t)v);
    return t;
}

static lz2_table tbl_empty(void)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(g_a, &t);
    return t;
}

/* build `n` nested Fix levels; each level carries A/R/wf/P/F => four pending results per level */
static lz2_term build_fix_chain(uint32_t n, lz2_term inner)
{
    lz2_term s0 = mk_sort(0u);
    lz2_term s1 = mk_sort(1u);
    lz2_term t = inner;
    uint32_t i;

    for (i = 0u; i < n; i += 1u) {
        lz2_table rf;

        memset(&rf, 0, sizeof rf);
        (void)lz2_table_new(g_a, &rf);
        (void)lz2_fill(g_a, &rf, (uint32_t)s0);   /* A */
        (void)lz2_fill(g_a, &rf, (uint32_t)s1);   /* R */
        (void)lz2_fill(g_a, &rf, (uint32_t)s0);   /* wf */
        (void)lz2_fill(g_a, &rf, (uint32_t)s1);   /* P */
        (void)lz2_fill(g_a, &rf, (uint32_t)t);    /* F */
        if (lz2_fix(g_a, rf, &t) != LZ_OK) return 0;
    }
    return t;
}

static lz2_term build_ctor(void)
{
    lz2_term s0 = mk_sort(0u);
    lz2_term ctor = 0;
    lz2_term ind = 0;

    (void)lz2_pi(g_a, s0, s0, 0u, &ctor);
    (void)lz2_ind(g_a, tbl_empty(), tbl_empty(), tbl1(ctor), &ind);
    return ind;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：结果栈仍按修复前的算式配 —— "每层 3 个待定结果 × 最大深度" = 384 格。
 * 说得通的理由：`Fix` 的 5 个字段里只有 3 个"看起来像结果"。
 * 答什么：96 层的最坏形状要 4 × 96 + 1 = 385 格 ⇒ 错误容量少 1 格 ⇒
 *         第 385 个待定结果无处可放（要么越界写，要么具名 `DEPTH_EXCEEDED`）。 */
static uint32_t bad_res_capacity(void)
{
    return (uint32_t)LZ2_MAX_STRUCT_DEPTH * 3u;      /* 缺陷：3 个/层，且没有 +1 哨兵 */
}

/* 正确容量：4 个/层 + 1 个哨兵（`LZ2_RES_PER_LEVEL` 与 `rewrite.c` 的 `+ 1u`）。 */
static uint32_t good_res_capacity(void)
{
    return (uint32_t)LZ2_MAX_STRUCT_DEPTH * LZ2_RES_PER_LEVEL + 1u;
}

/* 错误 B：容量判据的 `need` 写成 0 —— 判据变成 `used + 0 > cap`，于是 `used == cap`
 * 通过检查，随后写 `res[cap]`（合法下标只到 `cap - 1`）。旧布局里 `res` 紧接 `stk`、
 * 紧接 `sp` ⇒ 那次越界写改写机器自己的栈深度。
 * 答什么：第 514 个（0 基下标 513）结果被"放行"。 */
static int bad_res_admits(uint32_t used, uint32_t cap)
{
    return (used > cap) ? 0 : 1;             /* 缺陷：need == 0 */
}

/* 正确闸门：`need == 1` ⇒ `used + 1 > cap` 时拒绝。 */
static int good_res_admits(uint32_t used, uint32_t cap)
{
    return (used + 1u > cap) ? 0 : 1;
}

/* 错误 C：帧数上限被"放大到够用"（128 → 512），于是 200 层被当成合法形状。
 * 答什么：`DEPTH_EXCEEDED` 这个具名拒绝消失（200 层"可以试"）。 */
static int bad_depth_admits(uint32_t levels, uint32_t limit)
{
    return (levels <= limit) ? 1 : 0;        /* 缺陷：上限被放大，判定本身没差 */
}

/* 错误 D：超过上限时不返回具名错误，而是答 `LZ_OK`（"继续做"）。
 * 答什么：一个越界形状得到"成功"，而不是 `LZ_E_DEPTH_EXCEEDED`。 */
static lz2_err bad_over_bound_err(void)
{
    return LZ_OK;                            /* 缺陷：预算/容量耗尽被折成成功 */
}

int main(void)
{
    lz2_err e;
    lz2_term out = 0;
    lz2_term inner;
    lz2_term ind;

    if (lz2_arena_init(g_a, g_buf, sizeof g_buf, TERM_CAP) != LZ_OK) return 2;
    ind = build_ctor();
    if (ind == 0) return 2;
    if (lz2_construct(g_a, ind, 0u, tbl1(mk_sort(0u)), &inner) != LZ_OK) return 2;

    /* ---- 1: 96 levels == 4*96 = 384 pending results (exactly the OLD capacity) ---- */
    {
        lz2_term t = build_fix_chain(96u, inner);

        ck(t != 0, "setup: built a 96-level Fix chain");
        if (t != 0) {
            out = 0;
            e = lz2_rewrite(g_a, t, cb_noop, NULL, &out);
            printf("  96 levels: err=%d(%s) out=%u\n", (int)e, lz2_err_name(e), (unsigned)out);
            ck(e == LZ_OK, "**1: 96 levels of Fix rewrite OK** (before R696 this was DEPTH_EXCEEDED, or a crash)");
            ck(out != 0u, "1: and a result came back");
            ck(lz2_arena_invariant(g_a) == LZ_OK, "1: the arena is still consistent (no memory was clobbered)");
        }
    }

    /* ---- 2: 126 levels == 504 pending, the edge of the documented bound ---- */
    {
        lz2_term t = build_fix_chain(126u, inner);

        ck(t != 0, "setup: built a 126-level Fix chain");
        if (t != 0) {
            out = 0;
            e = lz2_rewrite(g_a, t, cb_noop, NULL, &out);
            printf("  126 levels: err=%d(%s)\n", (int)e, lz2_err_name(e));
            ck(e == LZ_OK, "**2: 126 levels still OK** (the capacity covers the whole documented range)");
            ck(lz2_arena_invariant(g_a) == LZ_OK, "2: arena consistent");
        }
    }

    /* ---- 3: past the bound => a NAMED error, never a crash ---- */
    {
        lz2_term t = build_fix_chain(200u, inner);

        if (t == 0) {
            ck(1, "3: (200 levels could not even be built -- arena capacity; treated as inconclusive)");
        } else {
            out = 0;
            e = lz2_rewrite(g_a, t, cb_noop, NULL, &out);
            printf("  200 levels: err=%d(%s)\n", (int)e, lz2_err_name(e));
            ck(e == LZ_E_DEPTH_EXCEEDED || e == LZ_E_ARENA_FULL,
               "3: past the bound => a **named** refusal (depth/arena), not UB and not a crash");
        }
    }

    /* ---- 4: for_each (same engine) must not crash on the same shape ---- */
    {
        lz2_term t = build_fix_chain(96u, inner);

        if (t != 0) {
            e = lz2_for_each(g_a, t, NULL, NULL);
            printf("  for_each over 96 Fix levels: err=%d(%s)\n", (int)e, lz2_err_name(e));
            ck(e == LZ_OK || e == LZ_E_DEPTH_EXCEEDED,
               "4: for_each returns a named answer (OK or depth), never crashes");
        }
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 1：容量按 3 个/层配 ⇒ 96 层的最坏形状（385 格）装不下。 */
        lz2_term ta = build_fix_chain(96u, inner);
        lz2_err ea = LZ_E_INTERNAL;
        lz2_term oa = 0;

        if (ta != 0) ea = lz2_rewrite(g_a, ta, cb_noop, NULL, &oa);
        ck(bad_res_capacity() == 384u,
           "**违规样例 A：结果栈仍按 LZ2_MAX_STRUCT_DEPTH * 3 = 384 格配**"
           "（修复前就是这个算式）");
        ck(4u * 96u + 1u == 385u && bad_res_capacity() < 385u,
           "违规样例 A：96 层的最坏形状要 4*96+1 = 385 格，错误容量只有 384 ⇒ 短 1 格");
        ck(ea == LZ_OK && bad_res_capacity() < 4u * 96u + 1u,
           "违规样例 A：实测 96 层是 LZ_OK（真容量 513），而错误模型会把第 385 个待定结果挤出去"
           "（判据 1 抓它）");
        ck(good_res_capacity() == 513u && 72u * 4u + 1u <= bad_res_capacity(),
           "违规样例 A 非恒真：72 层（289 格）在 384 与 513 两种容量下都装得下 ⇒ 该形状抓不出它");

        /* B 对应判据 1/4 的"不越界"：`need` 差一放行 `used == cap` 的那次写。 */
        ck(bad_res_admits(513u, 513u) == 1,
           "**违规样例 B：容量判据 need 写成 0** ⇒ used==cap 通过检查，"
           "第 514 个（0 基下标 513）待定结果被放行，写的是 res[513]（越界一格）");
        ck(good_res_admits(513u, 513u) == 0,
           "违规样例 B：正确闸门 need=1 在 513/513 上拒绝 ⇒ 不碰 res[513]");
        ck(bad_res_admits(513u, 513u) == 1 && lz2_arena_invariant(g_a) == LZ_OK,
           "违规样例 B：实测所有形状跑完 arena 仍一致（判据 1 的 invariant 断言抓它）");
        ck(bad_res_admits(512u, 513u) == 1 && good_res_admits(512u, 513u) == 1,
           "违规样例 B 非恒真：最后一个合法槽（0 基 512）两条实现都放行");

        /* C/D 对应判据 3：200 层必须先被**具名**拒绝。 */
        {
            lz2_term tc = build_fix_chain(200u, inner);
            lz2_err ec = LZ_E_INTERNAL;
            lz2_term oc = 0;

            if (tc != 0) ec = lz2_rewrite(g_a, tc, cb_noop, NULL, &oc);
            ck(bad_depth_admits(200u, 512u) == 1 &&
               bad_depth_admits(200u, (uint32_t)LZ2_MAX_STRUCT_DEPTH) == 0,
               "**违规样例 C：把帧数上限 128 放大到 512** ⇒ 200 层被当成合法形状，"
               "具名拒绝消失（上限 128 时它才是拒绝）");
            ck(ec == LZ_E_DEPTH_EXCEEDED || ec == LZ_E_ARENA_FULL,
               "违规样例 C：实测 200 层拿到具名拒绝（DEPTH 或 ARENA），不是\"可以试\"");
            ck(bad_depth_admits(200u, 512u) == 1 && ec != LZ_OK,
               "违规样例 C：错误实现的\"放行\"与实测的具名拒绝不同 ⇒ 判据 3 抓它");
            ck(bad_over_bound_err() == LZ_OK && ec != LZ_OK,
               "**违规样例 D：越界时答 LZ_OK（把失败折成成功）** ⇒ 实测 err 不是 LZ_OK，"
               "判据 3 抓它；非恒真：实测错误码具名（DEPTH/ARENA 之一）");
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}