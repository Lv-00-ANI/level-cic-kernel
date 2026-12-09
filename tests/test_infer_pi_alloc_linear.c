/* test_infer_pi_alloc_linear.c - nested-Pi inference allocates LINEARLY (SPEC listed it as Theta(n^2))
 *
 * ## 为什么有这个文件*
 * `design/kernel/OBJ-V2.md` §11.4 与旧记着三条"仍开着"的判定层性能缺陷，其中一条是：
 *
 *     "infer \u5728\u5d4c\u5957 \u03a0 \u4e0a\u5206\u914d\u0398(n\u00b2) \u8282\u70b9"
 *
 * `` 用 4096 \u5bb9\u91cf\u7684\u03a8\uff0c\u5d4c\u5957 \u03a0 \u6df1\u5ea6 64/128/256/512/1024 \u7684\u5206\u914d\u5206\u522b\u662f
 * 129/257/513/1025/2049 \u2014\u2014 **\u6070\u597d 2.00 \u8282\u70b9/\u5c42**\uff0c\u5b8c\u5168\u7ebf\u6027\u3002\u4e5f\u5c31\u662f\u8bf4\u90a3\u6761\u7f3a\u9677**\u4eca\u5929\u4e0d\u518d\u5b58\u5728**
 * \uff08\u5f88\u53ef\u80fd\u88ab R482 \u7684 `infer(App)` \u4fee\u590d\u4e00\u5e76\u6d88\u6389\uff09\u3002
 *
 * \u6ca1\u6709\u5224\u636e\u7684\u60c5\u51b5\u4e0b\uff0c"\u5b83\u4eec\u5df2\u7ecf\u4fee\u597d\u4e86"\u4e0e"\u5b83\u4eec\u4ece\u6765\u6ca1\u6709\u4fee\u8fc7"\u662f\u65e0\u6cd5\u533a\u5206\u7684\u3002\u672c\u6587\u4ef6\u628a\u7ebf\u6027\u6027**\u53d8\u6210\u53ef\u5931\u8d25\u7684\u65ad\u8a00**\u3002
 *
 * ## \u5224\u636e\uff08**\u7ed3\u6784\u6027\u3001\u673a\u5668\u65e0\u5173\u3001\u4e0d\u6d4b\u65f6\u95f4**\uff09
 *
 *   \u5bf9 n \u2208 {32, 64, 128}\uff1a\u5efa `\u03a0(_:Sort0)^n. Sort0`\uff0c`infer` \u5b83\u5fc5\u987b YES\uff0c\u4e14
 *
 *       \u65b0\u589e\u8282\u70b9\u6570 <= 4 * n        \uff08\u5b9e\u6d4b 2.00 * n\uff1b\u4e0a\u754c\u53d6\u5b9e\u6d4b\u7684 2 \u500d\uff09
 *
 *   \u4e14 **\u6bcf\u5c42\u6210\u672c\u4e0d\u968f n \u589e\u957f**\uff1a`nodes(n) / n` \u5728\u4e09\u4e2a n \u4e0a\u6ce2\u52a8 <= 1.0
 *   \uff08\u0398(n\u00b2) \u4f1a\u8ba9\u5b83\u968f n \u7ebf\u6027\u589e\u957f\uff1b\u8fd9\u662f\u533a\u5206
 *    \u4e24\u8005\u7684\u90a3\u4e00\u6761\u65ad\u8a00\uff0c\u800c\u4e0d\u662f\u731c\u4e00\u4e2a\u6beb\u79d2\u6570\uff09
 *
 * \u03a8 \u5bb9\u91cf\u5fc5\u987b >= n\uff08\u5426\u5219 `infer` \u5728\u7b2c\u4e00\u4e2a\u8d85\u51fa\u7684 binder \u4e0a\u5c31 INC\uff0c\u90a3\u65f6\u8282\u70b9\u6570\u4f1a\u5403\u4e0d\u5230\u8fd9\u4e2a\u5224\u636e
 * \u2014\u2014 R693 \u7b2c\u4e00\u7248\u5939\u5177\u5c31\u662f\u5361\u5728\u8fd9\u91cc\uff1a\u03a8 cap=64 \u65f6\u6df1\u5ea6 128 \u5c31 INC\uff0c"\u7ebf\u6027"\u53d8\u6210\u4e86\u5047\u7ed3\u8bba\uff09\u3002
 *
 * ## \u8fdd\u89c4\u6837\u4f8b\uff08\u53cd\u5411\u5bf9\u7167\uff09
 *
 *   \u672b\u5c3e\u7684 `bad_pi_type_alloc` \u5c31\u662f OBJ-V2 \u00a711.4 \u8bb0\u5f55\u7684\u7f3a\u9677\u5f62\u6001\uff1a
 *   \u6bcf\u5f80\u4e0a\u642d\u4e00\u5c42\u90fd\u628a**\u5df2\u642d\u597d\u7684\u524d\u7f00\u91cd\u5efa\u4e00\u904d**\u3002
 *   \u5f62\u72b6\u4e0e\u6b63\u786e\u5b9e\u73b0\u76f8\u540c\uff0c\u4f46\u5206\u914d\u6570\u662f n(n+1)/2 \u800c\u4e0d\u662f n\u3002
 *   \u7528**\u540c\u4e00\u4e2a\u8ba1\u91cf\u5668**\uff08`g_a.nterms`\uff09\u5bf9 n \u2208 {16,32,64} \u91cd\u6d4b\uff1a
 *   \u5b83\u8d85\u8fc7 4*n\uff0c\u4e14 nodes/level \u968f n \u589e\u957f \u21d2 \u4e0a\u9762\u4e24\u6761\u8d44\u6e90\u65ad\u8a00\u90fd\u4f1a\u53d8\u7ea2\u3002
 *   \u21ef \u53cd\u5411\u53d8\u5f02\u5b9e\u6d4b\uff1a\u5728 `src/infer.c:inf_pi` \u91cc\u6bcf\u5c42\u91cd\u5efa\u4e00\u904d\u5269\u4f59\u7684 `cod` \u94fe
 *     \uff08\u5206\u914d\u4e00\u4e2a\u4e22\u5f03\u7684 `Pi`/\u5c42\uff09\u21d2 \u672c\u5224\u636e\u4ee5\u975e 0 \u9000\u51fa\u3002
 */
#include "infer.h"
#include "term.h"
#include "theta.h"

#include <stddef.h>
#include <stdio.h>
#include <string.h>

static lz2_arena g_a;
static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(60000u)];
static lz2_delta g_dl;
static uint32_t g_dbuf[32];
static _Alignas(16) unsigned char g_thbuf[LZ2_THETA_MAX_BYTES];
static lz2_term g_tt[256];
static uint32_t g_tn[256];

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

static lz2_term piram(uint32_t n)
{
    lz2_term cur = 0, s0 = 0;

    (void)lz2_sort(&g_a, 0u, &s0);
    cur = s0;
    while (n > 0u) {
        lz2_term nx = 0;

        if (lz2_pi(&g_a, s0, cur, 0u, &nx) != LZ_OK) return 0;
        cur = nx;
        n -= 1u;
    }
    return cur;
}

/* 违规样例：Θ(n²) 版的同一个构造。
 *
 * 每加一层，都把已搭好的前 k-1 层**从头重建**一遍，只保留最后一层：
 *   Σ_{k=1..n} k = n(n+1)/2 个 `Pi` 节点，终点的形状与线性版相同（深 n）。
 * 正确实现共 n 个节点（每层一次 `lz2_pi`）。 */
static lz2_term bad_pi_type_alloc(uint32_t n, uint32_t *allocated)
{
    lz2_term s0 = 0;
    lz2_term cur;
    uint32_t before;
    uint32_t k;

    if (lz2_sort(&g_a, 0u, &s0) != LZ_OK) return 0;
    before = g_a.nterms;
    cur = s0;
    for (k = 1u; k <= n; k += 1u) {
        uint32_t j;
        lz2_term acc = s0;

        for (j = 0u; j + 1u < k; j += 1u) {   /* 重建前 k-1 层，全部丢弃 */
            lz2_term nx = 0;

            if (lz2_pi(&g_a, s0, acc, 0u, &nx) != LZ_OK) return 0;
            acc = nx;
        }
        if (lz2_pi(&g_a, s0, acc, 0u, &cur) != LZ_OK) return 0;
    }
    *allocated = g_a.nterms - before;
    return cur;
}

int main(void)
{
    uint32_t depths[3];
    double per_level[3];
    unsigned d;

    /* 16/32/64: all well under the CURRENT depth limit (128). 128 was tried and hit the limit
     * itself, so infer answered INC and the linearity reading would have been vacuous -- the
     * fixture must stay inside the bound the build actually enforces. */
    depths[0] = 16u;
    depths[1] = 32u;
    depths[2] = 64u;

    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, 60000u) != LZ_OK) return 2;
    lz2_delta_init(&g_dl, g_dbuf, 32u);

    for (d = 0u; d < 3u; d += 1u) {
        uint32_t n = depths[d];
        lz2_term p, out = 0;
        lz2_theta *th;
        uint32_t before;
        uint32_t delta;
        lz2_verdict v;

        p = piram(n);
        ck(p != 0, "setup: built the nested-Pi term");
        th = lz2_theta_placement_new(g_thbuf);
        ck(th != NULL && lz2_theta_init(th, g_tt, g_tn, 256u) == LZ_OK,
           "setup: Theta with capacity 256 (>= n, or infer bails with INC -- see the file header)");
        if (th == NULL) return 1;

        before = g_a.nterms;
        v = lz2_infer(&g_a, NULL, th, &g_dl, lz2_fuel_default(), p, &out, NULL);
        delta = g_a.nterms - before;
        per_level[d] = (double)delta / (double)n;

        printf("  n=%-4u allocated=%-6u nodes/level=%.2f  verdict=%s\n", (unsigned)n, (unsigned)delta,
               per_level[d],
               lz2_v_is_yes(v) ? "YES" : (lz2_v_is_no(v) ? "NO" : "INC"));

        ck(lz2_v_is_yes(v), "infer accepts the nested Pi (there is a level for it)");
        ck(delta <= 4u * n, "**allocated nodes <= 4*n** (linear, not quadratic)");
    }

    /* the discriminating assertion: Theta(n^2) makes nodes/n grow with n; linear does not */
    ck(per_level[2] <= per_level[0] + 1.0,
       "**nodes/level does NOT grow with n** (the assertion that separates linear from Theta(n^2))");

    /* ================================================================== */
    /* 违规样例：Θ(n²) 的同一构造必须让上面两条资源断言变红              */
    /* ================================================================== */
    {
        uint32_t bd[3];
        uint32_t ba[3];
        double bp[3];
        unsigned i;
        int built = 1;

        bd[0] = 16u;
        bd[1] = 32u;
        bd[2] = 64u;
        for (i = 0u; i < 3u; i += 1u) {
            lz2_term t;

            ba[i] = 0u;
            t = bad_pi_type_alloc(bd[i], &ba[i]);
            if (t == 0) built = 0;
            bp[i] = (double)ba[i] / (double)bd[i];
            printf("  [M] n=%-4u bad allocated=%-6u nodes/level=%.2f\n",
                   (unsigned)bd[i], (unsigned)ba[i], bp[i]);
        }
        ck(built, "M-0 反向控制：错误实现在三个 n 上都构造出同一形状（Pi 链）");
        ck(ba[0] > 4u * bd[0] && ba[1] > 4u * bd[1] && ba[2] > 4u * bd[2],
           "M-1 ★ 错误实现在 n∈{16,32,64} 上都分配 > 4*n"
           " ⇒「allocated nodes <= 4*n」会红");
        ck(bp[2] > bp[0] + 1.0,
           "M-2 ★ 错误实现的 nodes/level 随 n 增长 ⇒「不随 n 增长」那条会红");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}