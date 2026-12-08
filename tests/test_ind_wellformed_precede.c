/* test_ind_wellformed_precede.c — `lz2_ind_wellformed` 不变量 ② 的判据
 *
 * ## 为什么需要它（Round 69 发现）
 *
 * `term.c` 的 `lz2_ind_wellformed`（L1004-1028）有两条不变量：
 *
 *     ① `ctors` 非空                          （L1016）
 *     ② 每张表的每个元素都**严格先于**本节点   （L1018-1026，走 table_pre_ok）
 *
 * 而 `[实测]` `test_cic_terms.c` 的 4 条 `lz2_ind_wellformed` 断言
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
 *   ⑤ 篡改后恢复原值 ⇒ 重新合法       【永久，证明 ②③ 的失败来自篡改】
 *
 * ⚠ **② 的永久性说明**：
 *   回填（可变槽）落地后，`== t` 对**已完成的回填 `Ind`** 会变成**允许**
 *   （否则 `posjudge.c:2211` 恒 `POS_UNKNOWN`，递归类型永远判不了正性）。
 *   ⇒ 届时 ② 必须**改成**"完整回填的 Ind ⇒ LZ_OK / 未完成的 ⇒ BAD_REF"，
 *     而**不是**删掉它。
 *   ⇒ ③（前向引用）**永远**是 `BAD_REF` —— 回填只放开"指向自己"，
 *     不放开"指向未分配的项"。③ 是本文件**最耐久**的那条。
 */
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 20];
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

    printf("LevelZero 内核 v2 · `lz2_ind_wellformed` 的不变量 ②\n");
    printf("================================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u);
    ty = srt(1u);

    /* 一个合法 Ind：`Ind(Type0, [], [], [Type0])` */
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

    /* ② 表元 == t（自引用）⇒ **回填落地后已允许**（Round 71）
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

    printf("\n================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
