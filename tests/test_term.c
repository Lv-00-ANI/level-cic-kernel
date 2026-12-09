/* test_term.c -- term + rewrite 的测试
 *
 * 重点测 D-1（唯一遍历引擎）的语义：
 *   · offset 在绑定体里 +1
 *   · f 短路
 *   · 多层嵌套（若在这里崩过）
 *   · 快慢结构相等对拍（D-6）
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   五个错误实现，各自给出**文档化的错答案**：
 *     · `bad_bvar_idx_field` 读错字段（读绑定名 `c` 而不是索引 `a`）⇒ 基础节红；
 *     · `bad_app_args_cap`   漏掉容量边界（容量不足仍照抄）⇒ OVERFLOW 判据红；
 *     · `bad_bod_offset`     绑定体不 +1（offset 少推一次）⇒ 遍历引擎的 offset 判据红；
 *     · `bad_struct_eq_dom`  结构相等只看 tag、不比 dom ⇒ D-6 的"不同 dom 不等"红；
 *     · `bad_slow_cap`       慢版槽容量写死 256（CONST-01 修前的缺陷）⇒ 深链对拍红。
 */
#include "rewrite.h"

#include <stdio.h>

#define LZ2_TEST_BUILD 1

static unsigned char g_buf[1u << 20];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

/* ------------------------------------------------------------------ */
/* 回调 1：统计访问到的节点数，并记录见过的最大 offset                  */
/* ------------------------------------------------------------------ */
typedef struct {
    int      count;
    uint32_t max_offset;
} stat_ctx;

static lz2_rewrite_result stat_cb(void *c, const lz2_arena *a, lz2_term e,
                                  uint32_t offset) {
    stat_ctx *s = (stat_ctx *)c;
    lz2_rewrite_result r;
    (void)a; (void)e;
    s->count += 1;
    if (offset > s->max_offset) s->max_offset = offset;
    r.has_result = 0;
    r.out = e;
    return r;
}

/* ------------------------------------------------------------------ */
/* ------------------------------------------------------------------ */
/* 回调 3：真正的替换 —— Var(target) 换成 repl                         */
/* ------------------------------------------------------------------ */
typedef struct {
    uint32_t target;
    lz2_term repl;
} repl_ctx;

static lz2_rewrite_result repl_cb(void *c, const lz2_arena *a, lz2_term e,
                                  uint32_t offset) {
    repl_ctx *rc = (repl_ctx *)c;
    lz2_rewrite_result r;
    (void)offset;
    r.has_result = 0;
    r.out = e;
    if (lz2_is_var(a, e) && lz2_bvar_idx(a, e) == rc->target) {
        r.has_result = 1;
        r.out = rc->repl;
    }
    return r;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：`bvar_idx` 读错字段 —— 读的是 `c`（绑定名 / 未用槽）而不是
 * `a`（索引）。本文件的 Var 由 `lz2_var(a, 1u, ...)` 建出：索引在 `a`，`c` 是 0。 */
static uint32_t bad_bvar_idx_field(int tag_is_var, uint32_t a_field, uint32_t c_field)
{
    (void)a_field;                      /* 缺陷：正确的字段 a 被无视 */
    if (!tag_is_var) return 0u;
    return c_field;                     /* 缺陷：索引读成了名字 */
}

/* 错误 B：`get_app_args` 忘了容量闸 —— 容量不足也照抄，返回值不是 OVERFLOW。
 * 正确实现：`n >= cap` 时返回 `LZ2_APP_ARGS_OVERFLOW` 并置 overflow。 */
static uint32_t bad_app_args_cap(uint32_t n, uint32_t cap)
{
    (void)cap;
    return n;                           /* 缺陷：漏了 n >= cap 的边界 */
}

/* 错误 C：进入绑定体时 offset **不 +1**（`rewrite.c` 的 `fr.offset + 1u`
 * 被写成 `fr.offset`）。正确实现里 n 层 λ 链的最大 offset 是 n；
 * 错误实现给 n-1（最内层体）和 n-2（第 n 层 λ 的域）。 */
static uint32_t bad_bod_offset(uint32_t lam_depth)
{
    if (lam_depth == 0u) return 0u;
    return lam_depth - 1u;              /* 缺陷：体没有跨过 binder */
}

/* 错误 D：结构相等只看 tag，**不比 dom**（"比较被放宽"）。
 * 正确实现：`λx:S1. …` 与 `λx:S0. …` 不同；错误实现见 tag 都是 Lam 就答相等。 */
static int bad_struct_eq_dom(int tags_equal, int doms_equal)
{
    (void)doms_equal;
    return tags_equal ? 1 : 0;          /* 缺陷：dom 没参与比较 */
}

/* 错误 E：慢版结构相等的槽容量**写死 256**（CONST-01 修前的缺陷）。
 * 深度超过 256 时慢版"放弃 ⇒ 返回 0（不等）"，快版照样答 1
 * ⇒ 同一对输入两版给出相反答案。 */
static int bad_slow_cap(uint32_t depth, uint32_t cap)
{
    return (depth <= cap) ? 1 : 0;      /* 缺陷：容量不足时答"不等" */
}

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;
    lz2_term s0 = 0, s1 = 0, s7 = 0, v0 = 0, v1 = 0;

    printf("term + rewrite 测试\n");
    printf("========================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 40000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    lz2_sort(a, 0u, &s0);
    lz2_sort(a, 1u, &s1);
    lz2_sort(a, 7u, &s7);
    lz2_var(a, 0u, &v0);
    lz2_var(a, 1u, &v1);

    /* ---------------- 基础 ---------------- */
    printf("[基础]\n");
    ck(lz2_is_sort(a, s0), "is_sort");
    ck(lz2_sort_level(a, s0) == 0u, "sort_level(S0) == 0");
    ck(lz2_is_var(a, v0), "is_var");
    ck(lz2_bvar_idx(a, v1) == 1u, "bvar_idx(V1) == 1");
    ck(lz2_get(a, (lz2_term)99999) == NULL, "越界返回 NULL");
    ck(lz2_arena_invariant(a) == LZ_OK, "arena_invariant");

    /* ---------------- D-2：应用串 ---------------- */
    printf("\n[D-2 应用串]\n");
    {
        lz2_term lam = 0, app1 = 0, app2 = 0, fn = 0;
        lz2_term args[8];
        uint32_t n;
        int ovf = 0;

        lz2_lam(a, s1, v0, 100u, &lam);
        lz2_app(a, lam, s7, &app1);
        lz2_app(a, app1, s7, &app2);

        n = lz2_get_app_args(a, app2, &fn, args, 8u, &ovf);
        ck(n == 2u, "get_app_args 返回 2");
        ck(ovf == 0, "无溢出");
        ck(fn == lam, "头部是 lam");
        ck(args[0] == s7 && args[1] == s7, "参数正序");

        ck(lz2_get_app_fn(a, app2) == lam, "get_app_fn 剥到底");
        ck(lz2_get_app_num_args(a, app2) == 2u, "get_app_num_args == 2");

        /* 溢出检测 */
        n = lz2_get_app_args(a, app2, &fn, args, 1u, &ovf);
        ck(n == LZ2_APP_ARGS_OVERFLOW, "容量不足返回 OVERFLOW");
        ck(ovf == 1, "overflow 标记已置");

        /* 不是 App 的情况 */
        n = lz2_get_app_args(a, s0, &fn, args, 8u, &ovf);
        ck(n == 0u && fn == s0, "非 App 时返回 0 且 fn = e");
    }

    /* ---------------- D-1：遍历引擎 ---------------- */
    printf("\n[D-1 遍历引擎]\n");
    {
        lz2_term lam = 0, out = 0;
        stat_ctx sc;

        /* λx:Sort1. Var0  —— 应该访问 2 个节点，最大 offset 1 */
        lz2_lam(a, s1, v0, 200u, &lam);
        sc.count = 0; sc.max_offset = 0;
        e = lz2_rewrite(a, lam, stat_cb, &sc, &out);
        ck(e == LZ_OK, "rewrite 成功");
        /* **f 在父节点上也会被调用**（Lean replace_rec_fn 的语义）：
         *   ENTER(lam) -> f(lam,0) -> 再走子项
         * ⇒ λx.Var0 的 f 调用次数是 3（lam + dom + bod），不是 2。
         * 这一条曾经写错成 2 —— 是**测试的期望错**，不是引擎错。 */
        ck(sc.count == 3, "f 调用 3 次（父 + dom + bod）");
        ck(sc.max_offset == 1u, "体在 offset 1（不是 0）");

        /* 三层嵌套：λx:Sort1. λy:Sort1. λz:Sort1. Var0
         * ⇒ 访问 3 个 dom + 1 个 bod = 4 节点，最大 offset 2 */
        {
            lz2_term l1 = 0, l2 = 0, l3 = 0;
            lz2_lam(a, s1, v0, 301u, &l1);
            lz2_lam(a, s1, l1, 302u, &l2);
            lz2_lam(a, s1, l2, 303u, &l3);
            sc.count = 0; sc.max_offset = 0;
            e = lz2_rewrite(a, l3, stat_cb, &sc, &out);
            ck(e == LZ_OK, "三层 rewrite 成功");
            /* 3 个 lam + 3 个 dom + 1 个 var = 7 次 f 调用 */
            ck(sc.count == 7, "f 调用 7 次（3 lam + 3 dom + 1 var）");
            ck(sc.max_offset == 3u, "最深层 offset 3");
            ck(lz2_struct_eq(a, out, l3), "无改写时结果与原项结构相等（深比较）");
            ck(lz2_struct_eq_slow(a, out, l3), "慢版也相等（D-6 对拍）");
        }
    }

    /* ---------------- 替换：S-01 的形状 ---------------- */
    printf("\n[S-01 β 替换形状]\n");
    {
        lz2_term inner = 0, outer = 0, out = 0;
        repl_ctx rc;

        /* λx:Sort1. λy:Sort1. Var1   —— Var1 指的是 x（在 λy 外面） */
        lz2_lam(a, s1, v1, 400u, &inner);
        lz2_lam(a, s1, inner, 401u, &outer);

        rc.target = 1u;          /* 替换 Var1 → S7 */
        rc.repl = s7;
        e = lz2_rewrite(a, outer, repl_cb, &rc, &out);
        ck(e == LZ_OK, "替换遍历成功");
        {
            lz2_term body = lz2_binding_bod(a, lz2_binding_bod(a, out));
            ck(body == s7, "最内层 Var1 已被换成 S7");
        }

        /* 反向对照：替换一个**不存在**的索引，结构应不变 */
        rc.target = 99u;
        rc.repl = s7;
        e = lz2_rewrite(a, outer, repl_cb, &rc, &out);
        ck(e == LZ_OK, "无命中遍历成功");
        ck(lz2_struct_eq(a, out, outer), "无命中时结构不变（深比较）");
    }

    /* ---------------- D-6：快慢对拍 ---------------- */
    printf("\n[D-6 快慢对拍]\n");
    {
        lz2_term x = 0, y = 0, z = 0;
        lz2_lam(a, s1, v0, 500u, &x);
        lz2_lam(a, s1, v0, 501u, &y);   /* 同结构不同 name */
        lz2_lam(a, s0, v0, 502u, &z);   /* 不同 dom */

        ck(lz2_struct_eq(a, x, y) == 1, "快：同结构（name 不同）相等");
        ck(lz2_struct_eq_slow(a, x, y) == 1, "慢：同结构相等");
        ck(lz2_struct_eq(a, x, z) == 0, "快：不同 dom 不等");
        ck(lz2_struct_eq_slow(a, x, z) == 0, "慢：不同 dom 不等");

        /* 对拍一致性 */
        ck(lz2_struct_eq(a, x, y) == lz2_struct_eq_slow(a, x, y), "对拍 1 一致");
        ck(lz2_struct_eq(a, x, z) == lz2_struct_eq_slow(a, x, z), "对拍 2 一致");
        ck(lz2_struct_eq(a, x, x) == lz2_struct_eq_slow(a, x, x), "对拍 3 一致");
    }

    /* ---------------- CONST-01：**深**结构的快慢对拍 ----------------
     *
     * 上面 D-6 三条用例只有 3~4 层。而"快慢版槽上限不同"这件事
     * **只在深结构上才看得出来**：
     *
     *   修前 `lz2_struct_eq_slow` 写死 `CAP = 256`，快版是 `D * 2`
     *   ⇒ 结构深度调到 2048 后，256 槽以上的项慢版"放弃 ⇒ 返回 0（不等）"，
     *     快版照样给 1 ⇒ **两份实现对同一输入给出相反答案**，
     *     而 D-6 那三条**全绿**（它们太浅了）。
     *
     * ⇒ 本节用"深度会超过旧 CAP(256)"的项钉住这条：
     *     两条等价构造的链（形状相同、句柄不同）必须**两边都判相等**
     *     一条结构不同的链必须**两边都判不等**
     *
     *  为什么深度取 `min(旧 CAP + 64, 上限)`：
     *   · 要**刚好越过 256** 才能验到旧缺陷（256 及以下修前也是绿的）
     *   · 但不能超过 `LZ2_MAX_STRUCT_DEPTH`（那是对拍接口的合法域之外）
     *   ⇒ 若常数被调到 < 320，这一节**会红**，而且它是**对的红**：
     *     实测（CONST-01 矩阵，`LZ2_MAX_TERM_STR_CAP` 从 4 扫到 2048）
     *       320 → 红    321 → 绿
     *     即「槽数 >= 深度 + 1」是**快慢两版能给同一答案的必要条件**。
     *     ⇒ 这不是测试不自适应，而是**常数被改到了合法范围之外**。
     *     报告 `design/kernel/CONSTANT-INDEPENDENCE.md` §2 把这条写进了
     *     「为什么不能更小」列；矩阵里 `LZ2_MAX_TERM_STR_CAP = 4/8/16/32/64`
     *     的红**被登记为预期红**。 */
    printf("\n[CONST-01 深结构快慢对拍]\n");
    {
        const uint32_t want = 256u + 64u;
        uint32_t depth = (want < (uint32_t)LZ2_MAX_STRUCT_DEPTH)
                             ? want : (uint32_t)LZ2_MAX_STRUCT_DEPTH;
        lz2_term p = 0, q = 0, r = 0;
        uint32_t i;
        int built = 1;

        if (depth <= 256u) {
            printf("  ..   注意：上限 %u <= 257，本节能验的深度不足以越过旧 CAP(256)\n",
                   (unsigned)LZ2_MAX_STRUCT_DEPTH);
        }

        /* p, q：同形状不同句柄（每层用同一个 const ⇒ 结构相同） */
        if (lz2_const(a, 0u, &p) != LZ_OK) built = 0;
        for (i = 0u; built && i < depth; i += 1u) {
            lz2_term nd = 0;
            if (lz2_const(a, 7u, &nd) != LZ_OK) { built = 0; break; }
            if (lz2_lam(a, nd, p, 600u + i, &nd) != LZ_OK) { built = 0; break; }
            p = nd;
        }
        if (built) {
            if (lz2_const(a, 0u, &q) != LZ_OK) built = 0;
        }
        for (i = 0u; built && i < depth; i += 1u) {
            lz2_term nd = 0;
            if (lz2_const(a, 7u, &nd) != LZ_OK) { built = 0; break; }
            if (lz2_lam(a, nd, q, 1600u + i, &nd) != LZ_OK) { built = 0; break; }
            q = nd;
        }
        /* r：比 p 多一层 ⇒ 结构不同 */
        if (built) {
            lz2_term nd = 0;
            if (lz2_const(a, 7u, &nd) == LZ_OK &&
                lz2_lam(a, nd, p, 2600u, &nd) == LZ_OK) {
                r = nd;
            } else {
                built = 0;
            }
        }

        if (!built) {
            ck(0, "深结构链构造失败（arena 太小）");
        } else {
            char d[192];
            int feq = lz2_struct_eq(a, p, q);
            int seq = lz2_struct_eq_slow(a, p, q);
            int fne = lz2_struct_eq(a, p, r);
            int sne = lz2_struct_eq_slow(a, p, r);

            snprintf(d, sizeof d, "%u 层：快 %d / 慢 %d", (unsigned)depth, feq, seq);
            ck(feq == 1 && seq == 1, "深链（同结构）两版都判相等");
            if (feq != seq) {
                printf("  !!   快慢不一致 ⇒ 两版的槽上限不同源（CONST-01 的原始缺陷）\n");
            }
            snprintf(d, sizeof d, "%u 层：快 %d / 慢 %d", (unsigned)depth, fne, sne);
            ck(fne == 0 && sne == 0, "深链（不同结构）两版都判不等");
        }
    }

    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    /* ================================================================== */
    {
        /* 本文件里 v1 = Var 1：索引在节点的 a 字段，c 是绑定名（0）。 */
        ck(bad_bvar_idx_field(1, 1u, 0u) == 0u,
           "**违规样例 A（读错字段）**：读 c 而不是 a ⇒ bvar_idx(V1) 答 0"
           "（基础节要求 1）");
        ck(bad_bvar_idx_field(1, 1u, 0u) != 1u &&
           bad_bvar_idx_field(0, 1u, 0u) == 0u,
           "违规样例 A：与基础节的 1 **不同**；非恒真对照：非 Var 时答 0 本来是对的");

        /* 判据：容量 1 装 2 个实参 ⇒ 必须答 LZ2_APP_ARGS_OVERFLOW 并置 overflow。 */
        ck(bad_app_args_cap(2u, 1u) == 2u,
           "**违规样例 B（漏掉容量边界）**：容量 1 也照抄 2 个实参 ⇒ 答 2"
           "（判据要求 LZ2_APP_ARGS_OVERFLOW）");
        ck(bad_app_args_cap(2u, 1u) != LZ2_APP_ARGS_OVERFLOW &&
           bad_app_args_cap(2u, 8u) == 2u,
           "违规样例 B：与 OVERFLOW **不同**；非恒真对照：容量 8 时答 2 本来是对的");

        /* 判据：λx.Var0 ⇒ 最大 offset 1；三层 λ 链 ⇒ 3。 */
        ck(bad_bod_offset(3u) == 2u,
           "**违规样例 C（体不 +1，offset 少推一次）**：三层 λ 链的最深 offset 答 2"
           "（判据要求 3）");
        ck(bad_bod_offset(3u) != 3u && bad_bod_offset(1u) == 0u &&
           bad_bod_offset(1u) != 1u,
           "违规样例 C：与判据的 3 **不同**；单层 λ 也答 0，而判据要求体在 offset 1"
           " ⇒ 两条都抓它");

        /* 判据：λx:S1.… 与 λx:S0.… 结构**不等**（dom 参与比较）。 */
        ck(bad_struct_eq_dom(1, 0) == 1,
           "**违规样例 D（比较被放宽，不看 dom）**：同 tag、不同 dom 的两个 λ 答相等"
           "（D-6 要求不等）");
        ck(bad_struct_eq_dom(1, 0) != 0 && bad_struct_eq_dom(1, 1) == 1,
           "违规样例 D：与\"不同 dom 不等\"**相反**；非恒真对照：dom 相同时答相等是对的");

        /* 判据（CONST-01）：320 层深链，快慢两版必须**都**答相等。 */
        ck(bad_slow_cap(320u, 256u) == 0,
           "**违规样例 E（慢版槽容量写死 256）**：320 层深链答\"不等\""
           "（快慢对拍要求两版都答 1）");
        ck(bad_slow_cap(320u, 256u) != 1 && bad_slow_cap(200u, 256u) == 1,
           "违规样例 E：与 CONST-01 要求的 1 **相反**；非恒真对照：200 层未越界时答 1 是对的");
    }

    printf("\n========================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
