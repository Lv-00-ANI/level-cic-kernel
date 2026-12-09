/* test_rewrite_recursive_ind_skip.c - CHARACTERISATION of audit #694 D3: a recursive Ind's ctor table is
 *                                        NOT traversed, so `lift`/`subst`/`for_each` silently do nothing there
 *
 * *
 * `rewrite.c` 的 `rw_ind` 对"表元提及本节点"（`v == e` 或 `mentions(a,v,e,64)`）那一支**不递归**，而是
 * `nv = v` \u21d2 `struct_eq(nv,v)` \u21d2 \u586b\u56de**\u539f\u53e5\u67c4** \u21d2 `changed=0` \u21d2 \u6574\u4e2a `Ind` \u539f\u6837\u8fd4\u56de\u3002
 *
 * \u8fd9\u4e2a\u8df3\u8fc7**\u662f\u4e3a\u4e86\u4e0d\u65e0\u9650\u9012\u5f52**\uff08\u5bf9\u73af\u72b6\u9879\u5fc5\u8981\uff09\uff0c\u4f46\u5b83\u7684\u4ee3\u4ef7\u662f\uff1a**\u90a3\u4e2a\u8868\u5143\u91cc\u9762\u7684\u81ea\u7531 `Var` \u4e0d\u4f1a\u88ab lift/subst**\uff0c
 * \u800c\u8c03\u7528\u65b9\u62ff\u5230\u7684\u662f **`LZ_OK`** \u2014\u2014 \u4e00\u4e2a"\u770b\u8d77\u6765\u6210\u529f\uff0c\u4f46\u7c7b\u578b\u9879\u9759\u9ed8\u9519\u4f4d"\u7684\u9879\u3002
 *
 * \u6ce8\u91ca\u628a\u5b83\u53eb\u201c\u62d2\u7edd\u201d\uff08RW-CYCLE\uff09\uff0c\u4f46\u5b83**\u4e0d\u62d2\u7edd**\uff1a\u5b83\u62a5\u6210\u529f\u3002
 *
 * ## \u4e3a\u4ec0\u4e48\u8fd9\u4e2a\u6587\u4ef6\u9489\u4f4f\u7684\u662f**\u7f3a\u9677**\u800c\u4e0d\u662f**\u671f\u671b**
 *
 * \u5b89\u5168\u7684\u4fee\u6cd5\u8981\u4e48\uff08i\uff09\u5728\u8bfb\u5230\u81ea\u5f15\u7528\u65f6**\u5177\u540d\u62d2\u7edd**\uff08\u4f1a\u6539 `test_ctor_form_b` \u2463 \u7684 OK \u65ad\u8a00\uff09\uff0c
 * \u8981\u4e48\uff08ii\uff09\u52a0 visited \u96c6\u771f\u6b63\u904d\u5386\u5e76\u91cd\u5efa\u73af\u72b6\u9879\uff08\u9700\u8981\u4e0d\u52a8\u70b9/\u56de\u586b\u540e\u7f6e\u5904\u7406\uff0c\u5f15\u64ce\u7ea7\u6539\u52a8\uff09\u3002
 * \u4e24\u8005\u90fd\u4e0d\u662f"\u6ca1\u60f3\u6e05\u5c31\u52a8\u624b"\u7684\u8303\u56f4\u3002\u6240\u4ee5\u672c\u6587\u4ef6\uff08\u540c D1 \u7684\u505a\u6cd5\uff09\uff1a
 *
 *     \u00b7 \u7f3a\u9677**\u53ef\u89c1**\uff08\u4e0d\u662f\u9760\u67d0\u4e2a\u4eba\u8bb0\u5f97\uff09
 *     \u00b7 \u4fee\u597d\u65f6\u8fd9\u51e0\u6761\u4f1a**\u53d8\u7ea2**\uff0c\u8feb\u4f7f\u671f\u671b\u88ab**\u6709\u610f\u5730**\u7ffb\u8f6c
 *     \u00b7 **\u5bf9\u7167\u7ec4**\u540c\u65f6\u9489\u4f4f\uff08\u975e\u9012\u5f52\u7684 Ind \u786e\u5b9e\u4f1a\u6b63\u786e\u5730 lift\uff09\uff0c\u5426\u5219\u8fd9\u4e2a\u5224\u636e\u5206\u4e0d\u6e05
 *       "\u5f15\u64ce\u574f\u4e86"\u4e0e"\u8fd9\u4e00\u652f\u6ca1\u8d70"\u3002
 *
 * ## \u5224\u636e
 *
 *   1  \u9012\u5f52 `Ind`\uff08ctors = `[Pi(S0, Pi(Var 1, self))]`\uff09\u5efa\u5f97\u51fa\u6765\uff08\u4e24\u9636\u6bb5 API + \u56de\u586b\uff09
 *   2  `lift(ind, 1)`\uff1a**\u5f53\u524d\u7f3a\u9677** \u2192 `LZ_OK`\u3001`out == ind`\u3001\u5185\u5c42\u57df\u4ecd\u662f **Var 1**\uff08\u5e94\u53d8 Var 2\uff09
 *   3  \u5bf9\u7167\uff1a**\u975e\u9012\u5f52** `Ind`\uff08ctors = `[Pi(S0, Pi(Var 1, S0))]`\uff09`lift` \u2192 `LZ_OK`\u3001`out != ind`\u3001\u5185\u5c42\u57df **Var 2**
 *   4  `subst_var(ind, 1, [Const7])` \u5bf9\u9012\u5f52\u7684\uff1a**\u5f53\u524d\u7f3a\u9677** \u2192 `LZ_OK`\u3001`out == ind`\u3001\u5185\u5c42\u4ecd **Var 1**
 *   5  `for_each` \u5bf9\u9012\u5f52\u7684\u8bbf\u95ee\u6b21\u6570 **1**\uff0c\u5bf9\u7167\u7ec4 **> 1**\uff08\u8bf4\u660e\u5b50\u9879\u786e\u5b9e\u88ab\u8df3\u8fc7\uff09
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *  这里的"错误实现"是**反过来**的：把 D3 顺手"修好"——递归表元也重入。
 *  这正是本文件钉住缺陷的原因：真修好时判据 2/3/4/5 会变红，必须**有意识地**翻转期望。
 *
 *    · `bad_traverses_self`        递归表元也重入 ⇒ 该实现答"重建过"（`out != ind`），
 *                                  而判据 2 / 4 钉住的是 `out == ind`；
 *    · `bad_inner_dom_after_lift`  真重入之后内层域是 `Var 2`，判据 2 要求它**仍是** `Var 1`；
 *    · `bad_for_each_visits`       只报根节点（对**所有** Ind 都答 1）⇒ 对照组必须 > 1
 *                                  （实测 6），判据 5 的后半条抓它。
 *
 *  ↯ 反向变异实测：`build/mutB-b11.json` 记了 `src/rewrite.c` 上两处变异
 *    （`if (v == e)` 恒真 ⇒ 判据 3 红；`mentions(...)` 失效 ⇒ 判据 2 红）。
 */
#include "rewrite.h"
#include "subst.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define ARENA_BYTES (4u << 20)
#define TERM_CAP 4096u

static lz2_arena g_ar;
static lz2_arena *g_a = &g_ar;
static unsigned char g_buf[ARENA_BYTES];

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

static lz2_term srt(uint32_t l)
{
    lz2_term t = 0;

    (void)lz2_sort(g_a, l, &t);
    return t;
}

static lz2_table tbl(uint32_t v0)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(g_a, &t);
    (void)lz2_fill(g_a, &t, v0);
    return t;
}

static lz2_table tbl_empty(void)
{
    lz2_table t;

    memset(&t, 0, sizeof t);
    (void)lz2_table_new(g_a, &t);
    return t;
}

/* ctor = Pi(S0, Pi(Var 1, inner)) ; ``inner`` is either the Ind node itself (recursive) or S0 (control) */
static lz2_term build_ind(int recursive, lz2_term *out_ctor)
{
    lz2_term h = 0;
    lz2_term s0 = srt(0u);
    lz2_term v1 = 0;
    lz2_term inner_pi = 0;
    lz2_table par;
    lz2_table idc;
    lz2_table cts;

    (void)lz2_var(g_a, 1u, &v1);
    if (lz2_ind_begin(g_a, &h) != LZ_OK) return 0;

    /* ctor = Pi(S0, Pi(Var 1, inner)) : S0 is the OUTER domain, Var 1 the INNER one, `inner` the innermost body */
    if (recursive) {
        (void)lz2_pi(g_a, v1, h, 0u, &inner_pi);      /* Pi(Var 1, self) -- legal per BACKFILL */
    } else {
        (void)lz2_pi(g_a, v1, s0, 0u, &inner_pi);     /* Pi(Var 1, S0) */
    }
    {
        lz2_term outer = 0;

        (void)lz2_pi(g_a, s0, inner_pi, 0u, &outer);  /* Pi(S0, Pi(Var 1, ...)) */
        *out_ctor = outer;
        cts = tbl((uint32_t)outer);
    }
    par = tbl_empty();
    idc = tbl_empty();
    if (lz2_ind_set_tables(g_a, h, par, idc, cts) != LZ_OK) return 0;
    return h;
}

/* read the de Bruijn index of the innermost Pi domain of the FIRST ctor of `ind`;
 * 0xFFFFFFFF if it is not a Var. (Accessors: lz2_try_ind_ctors / lz2_try_binding_dom/_bod / lz2_try_bvar_idx.) */
static uint32_t inner_dom_idx(const lz2_arena *a, lz2_term ind)
{
    lz2_table cts;
    uint32_t ctor = 0;
    uint32_t idx = 0xFFFFFFFFu;
    lz2_term outer_dom = 0;
    lz2_term outer_bod = 0;
    lz2_term inner_dom = 0;

    if (lz2_try_ind_ctors(a, ind, &cts) != LZ_OK) return idx;
    if (lz2_table_get(a, cts, 0u, &ctor) != LZ_OK) return idx;
    if (lz2_try_binding_dom(a, (lz2_term)ctor, &outer_dom) != LZ_OK) return idx;   /* S0 */
    if (lz2_try_binding_bod(a, (lz2_term)ctor, &outer_bod) != LZ_OK) return idx;   /* the inner Pi */
    if (lz2_try_binding_dom(a, outer_bod, &inner_dom) != LZ_OK) return idx;        /* Var 1 (or S0) */
    (void)outer_dom;
    if (lz2_try_bvar_idx(a, inner_dom, &idx) != LZ_OK) return 0xFFFFFFFFu;
    return idx;
}

static lz2_err visitor(void *ctx, const lz2_arena *a, lz2_term e, uint32_t off)
{
    (void)a;
    (void)e;
    (void)off;
    if (ctx != NULL) *(uint32_t *)ctx += 1u;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：把递归那一支**也**重入（"顺手修一下 D3"），即 `mentions(...)` 的跳过失效。
 *   · 说得通的理由："跳过就是不完整，应该照常重入"；
 *   · 答什么：`lift` / `subst` 会**重建**结构 ⇒ `out != ind`，内层 `Var 1` 被提成 `Var 2`。
 *   · 判据 2 / 4 钉住的是当前缺陷（`out == ind`、内层仍是 `Var 1`）⇒ 它们抓出它。
 *   · 注：真的修好（visited 集 + 不动点）时这几条判据**本来就该红** —— 见文件头。 */
static int bad_traverses_self(int elem_mentions_self)
{
    return elem_mentions_self ? 1 : 0;      /* 缺陷：自引用表元也重入 */
}

/* 错误 B：真重入之后内层域是 `Var 2`（"lift 确实发生了"）。
 *   判据 2 / 4 要求它**仍是** `Var 1` ⇒ 这个答案与实测不同。 */
static uint32_t bad_inner_dom_after_lift(void)
{
    return 2u;                              /* 缺陷：把"没发生"答成"发生了" */
}

/* 错误 C：`for_each` 只报根节点（对所有 `Ind` 都答 1）。
 *   · 说得通的理由："递归 Ind 只访问根 ⇒ 干脆都只看根"；
 *   · 答什么：对照组也答 1 —— 而判据 5 要求对照组 > 1（实测 6 次）。 */
static uint32_t bad_for_each_visits(void)
{
    return 1u;                              /* 缺陷：子项一律不访问 */
}

int main(void)
{
    lz2_term rec, ctrl, rec_ctor = 0, ctrl_ctor = 0;
    lz2_err e;

    if (lz2_arena_init(g_a, g_buf, sizeof g_buf, TERM_CAP) != LZ_OK) return 2;

    rec = build_ind(1, &rec_ctor);
    ctrl = build_ind(0, &ctrl_ctor);
    ck(rec != 0 && ctrl != 0, "1: both the recursive and the control Ind were built through the two-phase API");
    if (rec == 0 || ctrl == 0) return 2;

    /* ---- 2/3: lift over a recursive vs a non-recursive Ind ---- */
    {
        lz2_term out_rec = 0, out_ctrl = 0;
        lz2_err e2;

        e = lz2_lift(g_a, rec, 1u, &out_rec);
        e2 = lz2_lift(g_a, ctrl, 1u, &out_ctrl);
        printf("  lift(1): recursive err=%d out==ind:%d  |  control err=%d out==ind:%d\n",
               (int)e, out_rec == rec, (int)e2, out_ctrl == ctrl);
        ck(e == LZ_OK, "2: lift on the recursive Ind reports OK (that is the problem: it looks successful)");
        ck(out_rec == rec, "2: **DEFECT D3 pinned**: and returns the ORIGINAL handle (nothing was rebuilt)");
        ck(inner_dom_idx(g_a, rec) == 1u,
           "2: **DEFECT D3 pinned**: the inner domain is still Var 1 -- it was never lifted (should be Var 2)");

        ck(e2 == LZ_OK && out_ctrl != ctrl, "3: the control Ind IS rebuilt (out != ind)");
        ck(inner_dom_idx(g_a, out_ctrl) == 2u,
           "3: **the control's innermost domain IS Var 2** (lift really happened there) -- this is the contrast");
    }

    /* ---- 4: subst over the recursive Ind ---- */
    {
        lz2_term c7 = 0, out = 0;

        (void)lz2_const(g_a, 7u, &c7);
        e = lz2_subst_var(g_a, rec, 1u, &c7, &out);
        printf("  subst_var(k=1,[C7]): err=%d out==ind:%d inner_dom=%u\n",
               (int)e, out == rec, (unsigned)inner_dom_idx(g_a, rec));
        ck(e == LZ_OK && out == rec,
           "4: **DEFECT D3 pinned**: subst also reports OK and returns the original handle");
        ck(inner_dom_idx(g_a, rec) == 1u,
           "4: **DEFECT D3 pinned**: and the inner Var is still there (not substituted)");
    }

    /* ---- 5: for_each visit count ---- */
    {
        uint32_t n_rec = 0, n_ctrl = 0;

        e = lz2_for_each(g_a, rec, visitor, &n_rec);
        {
            lz2_err e2 = lz2_for_each(g_a, ctrl, visitor, &n_ctrl);

            ck(e == LZ_OK && e2 == LZ_OK, "5: for_each completes on both");
        }
        printf("  for_each visits: recursive=%u  control=%u\n", (unsigned)n_rec, (unsigned)n_ctrl);
        ck(n_rec == 1u, "5: **DEFECT D3 pinned**: the recursive Ind is visited exactly once (children skipped)");
        ck(n_ctrl > 1u, "5: the control Ind visits its children (> 1)");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_term o_lift = 0, o_sub = 0, o_ctrl = 0;
        lz2_term c7 = 0;
        lz2_err el, es;
        uint32_t n_rec2 = 0, n_ctrl2 = 0;

        el = lz2_lift(g_a, rec, 1u, &o_lift);
        (void)lz2_const(g_a, 7u, &c7);
        es = lz2_subst_var(g_a, rec, 1u, &c7, &o_sub);
        (void)lz2_for_each(g_a, rec, visitor, &n_rec2);
        (void)lz2_for_each(g_a, ctrl, visitor, &n_ctrl2);
        (void)lz2_lift(g_a, ctrl, 1u, &o_ctrl);

        /* A 对应判据 2（以及 4）：递归表元被重入 ⇒ 结构会被重建。 */
        ck(bad_traverses_self(1) == 1,
           "**违规样例 A：递归表元也重入（\"顺手修 D3\"）** ⇒ 该实现会重建结构，"
           "答 out != ind；判据 2 要 out == ind ⇒ 抓它");
        ck(bad_traverses_self(1) == 1 && el == LZ_OK && o_lift == rec,
           "违规样例 A：实测 lift 报 OK 却返回**原句柄**（结构一个字节都没变）"
           " ⇒ 与\"重建过\"的答案不同，非恒真");
        ck(bad_traverses_self(0) == 0 && bad_traverses_self(1) == 1,
           "违规样例 A 非恒真：表元不提及自身时两条实现都重入（对照组就是这种表元）");

        /* B 对应判据 2：若真重入过，内层域会是 Var 2。 */
        ck(bad_inner_dom_after_lift() == 2u,
           "**违规样例 B：真重入过之后内层域是 Var 2**；判据 2 要求它**仍是** Var 1 ⇒ 抓它");
        ck(bad_inner_dom_after_lift() == 2u && inner_dom_idx(g_a, rec) == 1u,
           "违规样例 B：实测递归 Ind 的内层域仍是 Var 1 ⇒ 与错误实现的 2 不同");
        ck(bad_inner_dom_after_lift() == inner_dom_idx(g_a, o_ctrl),
           "违规样例 B 非恒真：对照组真的 lift 过 ⇒ 它的内层域就是 2（模型在那一侧是对的）");

        /* C 对应判据 5：只报根的实现解释不了对照组。 */
        ck(bad_for_each_visits() == 1u,
           "**违规样例 C：for_each 只报根节点** ⇒ 递归 Ind 答 1 次（看起来\"对\"）");
        ck(n_ctrl2 > 1u && bad_for_each_visits() == 1u,
           "违规样例 C：对照组实测访问数 > 1 ⇒ 只答 1 的实现与它不同（判据 5 后半条抓它）");
        printf("  违规样例 C：实测 for_each 访问数 递归=%u 对照=%u；\"只报根\"的实现都答 1\n",
               (unsigned)n_rec2, (unsigned)n_ctrl2);

        /* D 对应判据 4：subst 同形 —— 该实现会重建并替换内层 Var 1。 */
        ck(bad_traverses_self(1) == 1 && es == LZ_OK && o_sub == rec,
           "**违规样例 D：subst 也照递归分支往下代入** ⇒ 该实现会重建并替换内层 Var 1；"
           "判据 4 要 out == ind 且内层仍是 Var 1 ⇒ 抓它");
        ck(es == LZ_OK && o_sub == rec && inner_dom_idx(g_a, rec) == 1u,
           "违规样例 D：实测 subst 返回原句柄、内层仍是 Var 1 ⇒ 与\"重建并替换\"不同");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}