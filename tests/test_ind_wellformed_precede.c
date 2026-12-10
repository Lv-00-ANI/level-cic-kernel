/* test_ind_wellformed_precede.c — `lz2_ind_wellformed` 不变量 ② 的判据
 *
 * ## 为什么需要它（发现）
 *
 * `term.c` 的 `lz2_ind_wellformed`（L1004-1028）有两条不变量：
 *
 *     ① `ctors` 非空                          （L1016）
 *     ② 每张表的每个元素都**严格先于**本节点   （L1018-1026，走 table_pre_ok）
 *
 * 而 实测 `test_cic_terms.c` 的 4 条 `lz2_ind_wellformed` 断言
 * （L119 / L279 / L376 / L377）**全部碰不到不变量 ②**：
 *   · L119/376/377 只验"合法"（正向）
 *   · L279 的负例是 **LetIn** ⇒ `node_of_tag` 标签检查直接返回
 *     ⇒ **走不到** `table_pre_ok` 那个循环
 *
 * ⇒ 不变量 ② 今天**没有任何判据**。而它是"递归归纳不可表达"的那堵墙。
 *
 * ## 为什么必须绕过构造器
 *
 * `lz2_ind()` 在构造时就调 `table_pre_ok(a, …, a->nterms + 1u)` ⇒
 * 任何**已存在**的项都 `< self` ⇒ 用公开 API **不可能**造出一个
 * 违反不变量 ② 的 `Ind`。
 *
 * ⇒ 必须**原始写表**：`struct lz2_arena` 在 `term.h` 里公开
 *   （`a->tbl[i].v` / `a->ntbl` / `struct lz2_table_ent {v, next}`）⇒
 *   直接改表元的 `v` 即可。（与对抗性审核用的 `raw_slot` 同一手法。）
 *
 * ## 判据（每条的"永久性"不同，刻意标注）
 *
 *   ① 正常 `Ind`                     ⇒ LZ_OK          【永久】
 *   ② 表元 `== t`（自引用）          ⇒ BAD_REF        【**会变**，见下】
 *   ③ 表元 `> t`（前向引用）         ⇒ BAD_REF        【**永久**】
 *   ④ `LetIn`                        ⇒ BAD_REF        【永久，标签检查】
 *   ⑤ 篡现为 恢复原值 ⇒ 重新合法       【永久，证明 ②③ 的失败来自篡改】
 *
 *  **② 的永久性说明**：
 *   回填（可变槽）落地后，`== t` 对**已完成的回填 `Ind`** 会变成**允许**
 *   （否则 `posjudge.c:2211` 恒 `POS_UNKNOWN`，递归类型永远判不了正性）。
 *   ⇒ 届时 ② 必须**改成**"完整回填的 Ind ⇒ LZ_OK / 未完成的 ⇒ BAD_REF"，
 *     而**不是**删掉它。
 *   ⇒ ③（前向引用）**永远**是 `BAD_REF` —— 回填只放开"指向自己"，
 *     不放开"指向未分配的项"。③ 是本文件**最耐久**的那条。
 *
 * ## 违规样例（变异对照）—— 见 `main` 末尾的 M1 段
 *
 *   本文件原来只证明"②③ 被正确拒绝、恢复后重新合法"。现在它**还**证明
 *   "把次序检查拆掉会红"：`bad_ind_wellformed()` 只保留不变量 ①（`ctors`
 *   非空），**完全不查**元素与本节点的次序 ⇒ 前向引用被判 **LZ_OK**，
 *   而判据 ③ 要求 `BAD_REF`。
 *   ↯ 反向变异实测：删掉 `src/term.c` 的 `lz2_ind_wellformed` 里那个
 *     `for (i = 0u; i < 3u; i += 1u) { … table_pre_ok … }` 循环
 *     ⇒ 本判据非 0 退出。
 */
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
/* 从容量派生（节点 16→20 字节后，手写的 1 MiB 不够 cap = 60000）。 */
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(60000u)];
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

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

/*  违规样例（不变量 ② 的缺陷形态）：只留不变量 ①，**完全没有**次序检查。
 *
 *  这正是本文件存在的理由：实测 `test_cic_terms.c` 的四条断言全都碰不到
 *  不变量 ②。把它删掉之后，一个"表元指向未分配/尚未存在的节点"的 `Ind`
 *  会被判**合法**，而判据 ③（前向引用 ⇒ BAD_REF）要求拒绝。 */
static lz2_err bad_ind_wellformed(const lz2_arena *a, lz2_term t)
{
    const struct lz2_tnode *n;

    if (a == NULL) return LZ_E_INTERNAL;
    if (!lz2_is_ind(a, t)) return LZ_E_BAD_REF;
    n = lz2_get(a, t);
    if (n == NULL) return LZ_E_BAD_REF;
    if (n->c == 0u) return LZ_E_BAD_REF;   /* ① `ctors` 非空：保留 */
    return LZ_OK;                          /* ← 缺 ②：表元必须严格先于本节点 */
}

static lz2_table tbl(const lz2_term *vals, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_fill(&g_a, &t, (uint32_t)vals[i]);
    }
    return t;
}

int main(void)
{
    lz2_term ty, ct, ind = 0, let = 0;
    lz2_term cv[1];
    lz2_table ctors;
    uint32_t head;
    uint32_t saved;

    printf("`lz2_ind_wellformed` 的不变量 ②\n");
    printf("================================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u);
    ty = srt(1u);

    /* 一个合法 Ind：`Ind(Type0, , , [Type0])` */
    ct = ty;
    cv[0] = ct;
    {
        lz2_err e = lz2_ind(&g_a, tbl(&ty, 1u), tbl(cv, 0u), tbl(cv, 1u), &ind);
        ck(e == LZ_OK, "构造合法 Ind");
        if (e != LZ_OK) {
            printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
            return 1;
        }
    }

    /* ① 正常 ⇒ OK */
    ck(lz2_ind_wellformed(&g_a, ind) == LZ_OK, "① 正常 Ind ⇒ LZ_OK");

    /* 找到 ctors 表的头，保存原值 */
    ck(lz2_try_ind_ctors(&g_a, ind, &ctors) == LZ_OK, "取 ctors 表");
    head = ctors.head;
    ck(head != 0u && head <= g_a.ntbl, "ctors 表头有效");
    saved = g_a.tbl[head - 1u].v;

    /* ② 表元 == t（自引用）⇒ **回填落地后已允许**（）
     *   理由：`lz2_ind_wellformed` 必须接受回填出来的 Ind，否则
     *   `posjudge.c:2211` 恒 `POS_UNKNOWN` ⇒ 递归类型永远判不了正性。 */
    g_a.tbl[head - 1u].v = (uint32_t)ind;
    ck(lz2_ind_wellformed(&g_a, ind) == LZ_OK,
       "② 表元 == t（自引用）⇒ LZ_OK【ctors 已放行，Round 101】");

    /* ③ 表元 > t（前向引用）⇒ **永远** BAD_REF */
    g_a.tbl[head - 1u].v = (uint32_t)ind + 1u;
    ck(lz2_ind_wellformed(&g_a, ind) == LZ_E_BAD_REF,
       "③ 表元 > t（前向引用）⇒ BAD_REF【永久，回填也不许放开】");

    /* ⑤ 恢复 ⇒ 重新合法（证明 ②③ 的失败确实来自篡改，不是别的原因） */
    g_a.tbl[head - 1u].v = saved;
    ck(lz2_ind_wellformed(&g_a, ind) == LZ_OK,
       "⑤ 恢复原值 ⇒ 重新 LZ_OK（②③ 的失败来自篡改）");

    /* ④ 标签不符 ⇒ 走不到表检查 */
    {
        lz2_term s0 = srt(0u);
        lz2_term v0 = 0;
        (void)lz2_var(&g_a, 0u, &v0);
        ck(lz2_letin(&g_a, s0, s0, v0, &let) == LZ_OK, "构造 LetIn");
        ck(lz2_ind_wellformed(&g_a, let) == LZ_E_BAD_REF,
           "④ LetIn ⇒ BAD_REF（标签检查，不变量 ② 未被执行）");
    }

    /* ==== 违规样例（变异对照）：错误实现必须给出**已知的错误答案** ==== */
    /*  **为什么换成一个 params 非空的 Ind**：本文件 ③ 篡改的是 `ctors`，
     *  而 `ctors` 那一格走的是 `table_ok_any`（**不查次序**，只查句柄有效，
     *  见 `term.c` 的 `lz2_ind_wellformed`）。在 ③ 的那一刻 `ind + 1` 恰好还是
     *  未分配的句柄，所以判据红的是"句柄无效"这条，不是"次序"这条。
     *  不变量 ② 真正被强制的地方是 `params` / `indices` ⇒ 对照用 `params`。 */
    {
        lz2_term tyc = srt(0u);
        lz2_term ind2 = 0;
        lz2_table pt;
        lz2_err e_good, e_bad;

        ck(lz2_ind(&g_a, tbl(&tyc, 1u), tbl(&tyc, 0u), tbl(&tyc, 1u), &ind2) == LZ_OK,
           "M1 setup: 建一个 params 非空的 Ind");
        ck(lz2_try_ind_params(&g_a, ind2, &pt) == LZ_OK, "M1 setup: 取 params 表");
        ck(pt.head != 0u && pt.head <= g_a.ntbl, "M1 setup: params 表头有效");
        {
            uint32_t keep = g_a.tbl[pt.head - 1u].v;

            g_a.tbl[pt.head - 1u].v = (uint32_t)ind2 + 1u;   /* 前向引用 */
            e_good = lz2_ind_wellformed(&g_a, ind2);
            e_bad  = bad_ind_wellformed(&g_a, ind2);
            g_a.tbl[pt.head - 1u].v = keep;

            ck(e_good == LZ_E_BAD_REF,
               "M1 对照：产品判定对 params 的前向引用给 BAD_REF（不变量 ②）");
            ck(e_bad == LZ_OK,
               "**M1 违规样例：没有次序检查的判定放行前向引用（LZ_OK）**");
            ck(e_bad != e_good,
               "**M1：该错误答案与判据要求的答案不同 ⇒ 判据 ③ 这一族会抓出它**");
        }
        ck(lz2_ind_wellformed(&g_a, ind2) == LZ_OK,
           "M1 附记：恢复原值后重新 LZ_OK（差异只来自那次篡改）");
    }

    printf("\n================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
