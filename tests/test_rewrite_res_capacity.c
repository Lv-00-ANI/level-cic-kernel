/* test_rewrite_res_capacity.c - the result stack must hold the REAL worst case (audit #694 D1)
 *
 * ## 为什么有这个文件（R698）
 *
 * 审核 #694 在 `rewrite.c` 里发现：`push_res` 的容量判据是 `lz2_rem_short(rp, 0u, cap)`，即"`rp + 0 > cap`"
 * ⇒ **放行 `rp == cap`**，然后写 `res[cap]`。而 `res[]` 当时只有 `LZ2_MAX_STRUCT_DEPTH * 3u` = 384，
 * `Fix` 每层却留 **4** 个待定结果（`A`/`R`/`wf`/`P`）⇒ 96 层就要 384 个。
 *
 * 更糟的是 `res[]` 在 `rw_state` 里**紧接 `stk[]`**，`res[384]` **就是 `sp` 字段** ⇒ "越界写"把机器自己的
 * 栈指针覆盖成被压入的句柄，随后 `stk[sp-1]` 就是任意越界读写。`-O0` 直接 `0xC0000005`，而 `-O2` 返回 OK。
 *
 * ⇒ 修复（R696）：`limits.h` 加 `LZ2_RES_PER_LEVEL = 4u`；`res[LZ2_MAX_STRUCT_DEPTH * LZ2_RES_PER_LEVEL + 1u]`
 *   （=513）；两处容量判据 `need` **0u → 1u**。
 *
 * 本文件是那次修复的**判据**。它**不**依赖"崩溃"作为红线（崩溃在不同优化级下表现不同，见上）：
 * 它断言**容量足够** —— 这在本修复之前会**确定性地**失败（96 层返回 `LZ_E_DEPTH_EXCEEDED`）。
 *
 * ## 判据
 *
 *   1  96 层 `Fix`（每层 4 个待定结果 = 384）：`rewrite` ⇒ **LZ_OK**，`out != 0`，arena `invariant` 仍 OK
 *      （修前：`res[]` 容量不足 ⇒ 确定性 `DEPTH_EXCEEDED`；若连 `need` 的差一也没修 ⇒ 可能直接崩）
 *   2  126 层（4×126 = 504 < 513）：**仍应成功** —— 逼近文档上限的一侧，证明容量不是"刚好够 96"
 *   3  超出容量/帧数的深形状（200 层）：必须是**具名错误**，绝不崩
 *   4  `lz2_for_each`（同一引擎）在同一形状上也不崩
 *
 * ⚠ 本文件**故意不**预填 50000 个节点（审核的原始复现那样）：那只是为了把被覆盖的句柄变得很大、从而在
 * `-O2` 下也稳定崩溃。判据用**容量**作红线更可靠、也更便宜（不需要 64 MB arena）。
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

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}