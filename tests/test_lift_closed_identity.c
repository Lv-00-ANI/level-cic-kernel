/* test_lift_closed_identity.c - `lift` 对**闭项**是恒等：返回**同一句柄**、不分配、不受深度上限限制
 *
 * *
 * `lz2_lift` 对闭项语义上是恒等（没有自由 `Var` ⇒ 没有东西可提），但若仍整棵复制进 arena。
 * `subst.c` 里原来写着"闭项短路**不在这里**，因为改写方法靠**句柄**区分改没改"——
 * **那条理由是错的**：`rewrite.c:617-635` 逐字写着「判'改没改'必须用**结构相等**，不是句柄相等
 * （实测 ）」，并记了实测失效（用句柄比较会让**恒等回调**被误判成"改了" ⇒ `INTERNAL`）。
 *
 * 实测 闭 Π 链：
 *     深度 16（33 节点）   0.359 → 0.095 µs   **3.8x**
 *     深度 64（129 节点）  1.160 → 0.352 µs   **3.3x**
 *     深度 256（513 节点） 若err=16（失败）** → 新写成功
 *   ⇒ 短路不只省时间：**它取消了"归约深度上限"对闭项的假错误**
 *     （改写的 `depth` 上限是 128 层，而闭项的恒等根本不需要遍历）。
 *
 * ## 判据
 *
 *   1  闭项 `lift(1)` 返回**同一句柄**（恒等，不是"结构相同的新节点"）
 *   2  闭项 `lift(1)` 不受深度上限限制：513 节点的深层 Π 链也必须成功
 *   3  对照：**含自由 Var** 的项必须真的被改（句柄不同、索引 +1）
 *   4  对照：`lift(0)` 恒等（`d == 0` 在入口短路，与闭项无关，防止把它也"合并"进来）
 *   5  闭项 `lift` 重复 1000 次不再分配节点（arena 水位不变）—— 这是"真的没分配"
 */
#include "subst.h"
#include "term.h"

#include <stddef.h>
#include <stdio.h>

static _Alignas(16) unsigned char g_buf[LZ2_ARENA_MIN(200000u)];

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

/* 造一条深度 d 的闭 Π 链：Pi(Pi(... Pi(Sort0, Sort0) ..., Sort0), Sort0) */
static lz2_term mk_closed_pi(lz2_arena *a, uint32_t d)
{
    lz2_term s0 = 0, t = 0;
    uint32_t i;

    if (lz2_sort(a, 0u, &s0) != LZ_OK) return 0;
    t = s0;
    for (i = 0u; i < d; i += 1u) {
        lz2_term nx = 0;

        if (lz2_pi(a, t, s0, 0u, &nx) != LZ_OK) return 0;
        t = nx;
    }
    return t;
}

/* ------------------------------------------------------------------ */
/* 违规样例：**没有闭项短路**的 lift（修前的行为）                     */
/* ------------------------------------------------------------------ */
/* 修前的 `lz2_lift` 对闭项也走 `lz2_rewrite`，于是闭项被**整棵复制**：
 * 结构相同、句柄不同、每个节点都新分配。这与本文件三条判据（1 / 2 / 5）都冲突。
 *
 * 本节按 §3.2 把那个行为写成 `bad_lift_copy`：语义完全正确（自由 `Var` 仍然
 * `+d`），**唯一**的区别是不认得"闭 ⇒ 恒等"。因此它能证明判据 1 / 2 / 5
 * 抓的是"恒等 + 不分配"，而不是"结果碰巧结构相同"。
 *
 * ↯ 反向变异实测：`src/subst.c` 的 `lz2_lift` 删掉闭项短路（`lz2_term_is_closed`
 *   那段）⇒ 判据 1 与 5 红（见报告）。 */
static lz2_err bad_lift_copy(lz2_arena *a, lz2_term t, uint32_t d, lz2_term *out)
{
    const struct lz2_tnode *n;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    /* `d == 0` 的入口短路：错误实现也有（它不是本对照的靶子）。 */
    if (d == 0u) { *out = t; return LZ_OK; }

    n = lz2_get(a, t);
    if (n == NULL) return LZ_E_BAD_REF;

    switch ((lz2_tag)n->tag) {
    case LZ2_T_SORT:
    case LZ2_T_CONST:
        *out = t;                       /* 叶子：与正确实现一样不分配 */
        return LZ_OK;
    case LZ2_T_VAR:
        return lz2_var(a, n->a + d, out);
    case LZ2_T_PI:
    case LZ2_T_LAM: {
        lz2_term dom = 0, cod = 0;
        lz2_err e = bad_lift_copy(a, (lz2_term)n->a, d, &dom);

        if (e != LZ_OK) return e;
        e = bad_lift_copy(a, (lz2_term)n->b, d, &cod);
        if (e != LZ_OK) return e;
        /* **错误就在这里**：没有"整棵子树闭 ⇒ 直接返回原句柄"的短路，
         * 每个 binder 都新建一个节点。 */
        if (n->tag == (uint8_t)LZ2_T_PI) return lz2_pi(a, dom, cod, n->c, out);
        return lz2_lam(a, dom, cod, n->c, out);
    }
    case LZ2_T_APP: {
        lz2_term fn = 0, arg = 0;
        lz2_err e = bad_lift_copy(a, (lz2_term)n->a, d, &fn);

        if (e != LZ_OK) return e;
        e = bad_lift_copy(a, (lz2_term)n->b, d, &arg);
        if (e != LZ_OK) return e;
        return lz2_app(a, fn, arg, out);
    }
    default:
        *out = t;                       /* 带表形状不在本对照的靶子上 */
        return LZ_OK;
    }
}

int main(void)
{
    lz2_arena a;
    lz2_term closed, out = 0;
    lz2_err e;

    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 200000u) != LZ_OK) return 2;

    closed = mk_closed_pi(&a, 16u);
    ck(closed != 0, "setup: 闭 Π 链（深度 16）");

    /* 1: 恒等 */
    e = lz2_lift(&a, closed, 1u, &out);
    ck(e == LZ_OK, "**1: 闭项 lift(1) 成功**");
    ck(out == closed, "**1: 且返回【同一句柄】**（恒等，不是'结构相同的新节点'）");

    /* 5: 真的没分配 */
    {
        lz2_term before = a.nterms;
        uint32_t i;

        for (i = 0u; i < 1000u; i += 1u) (void)lz2_lift(&a, closed, 1u, &out);
        ck(a.nterms == before,
           "**5: 重复 1000 次 lift，arena 的 nterms 不变** ⇒ 一次都不分配");
    }

    /* 2: 深层闭项不受深度上限限制（若err=16） */
    {
        lz2_term deep = mk_closed_pi(&a, 256u);

        ck(deep != 0, "setup: 深度 256 的闭 Π 链（超过 128 的重写深度上限）");
        e = lz2_lift(&a, deep, 1u, &out);
        ck(e == LZ_OK, "**2: 深层闭项的 lift 成功**（旧写因遍历超深而失败）");
        ck(out == deep, "2: 且返回同一句柄");
    }

    /* 3: 对照 —— 含**自由** Var 的项必须真的被改
     *
     *  注意 `Pi(Sort0, Var0)` **是闭项**：`Var0` 在 Pi 的体里，被那个 binder 绑住。
     *   所以对照必须用**裸的自由 Var**（根 depth=0 ⇒ 它必然是自由的）。
     *   这一条也是本测试第一次写错的地方，留作记录。 */
    {
        lz2_term v = 0;

        ck(lz2_var(&a, 0u, &v) == LZ_OK, "setup: Var 0（根层，自由）");
        e = lz2_lift(&a, v, 1u, &out);
        ck(e == LZ_OK, "3: 含自由 Var 的项 lift 成功");
        ck(out != v, "**3: 且返回【新句柄】**（它真的被改了：Var0 → Var1）");
    }

    /* 4: lift(0) 恒等（入口短路，与闭项无关） */
    out = 0;
    e = lz2_lift(&a, closed, 0u, &out);
    ck(e == LZ_OK && out == closed, "**4: lift(0) 恒等**（`d == 0` 的入口短路仍然有效）");

    /* ---- 违规样例：无闭项短路的 lift 必须给出**不同**的答案 ---- */
    printf("\n[违规样例：无闭项短路的 lift]\n");
    {
        lz2_term bad_out = 0;
        lz2_term before;
        lz2_err eb;
        uint32_t i;
        int grew = 0;

        /* 判据 1 要求 `out == closed`；错误实现给一个新句柄。 */
        before = a.nterms;
        eb = bad_lift_copy(&a, closed, 1u, &bad_out);
        ck(eb == LZ_OK, "违规样例：整棵复制的 lift 在闭项上也能成功");
        ck(bad_out != closed,
           "**违规样例：无短路的实现返回【新句柄】**（判据 1 要求同一句柄）");
        ck(lz2_struct_eq(&a, bad_out, closed) == 1,
           "⇒ 结构相同、只有句柄不同 ⇒ 判据 1 钉的是「恒等」而不是「同构」");
        ck(a.nterms > before,
           "**违规样例：整棵复制会分配节点**（判据 5 要求 nterms 不变）");

        /* 判据 5 要求 1000 次不分配；错误实现每调用一次就长一截。 */
        before = a.nterms;
        for (i = 0u; i < 10u; i += 1u) (void)bad_lift_copy(&a, closed, 1u, &bad_out);
        if (a.nterms > before) grew = 1;
        ck(grew == 1,
           "**违规样例：重复调用持续分配** ⇒ 判据 5 的「nterms 不变」会因此失败");

        /* 判据 2 的深层闭项：错误实现同样给新句柄（512 节点的整棵复制）。 */
        {
            lz2_term deep2 = mk_closed_pi(&a, 256u);

            ck(deep2 != 0, "setup: 违规样例用的深度 256 闭 Π 链");
            eb = bad_lift_copy(&a, deep2, 1u, &bad_out);
            ck(eb == LZ_OK && bad_out != deep2,
               "**违规样例：深层闭项也被整棵复制**（判据 2 的同一句柄断言抓得住）");
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}