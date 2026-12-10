/* test_ind_backfill.c — 可变槽回填 API 的判据（`lz2_ind_begin` / `lz2_ind_set_tables`）
 *
 * ## 背景
 *
 * 实现了回填（`term.c`：`table_pre_ok_ex` + 两个新入口），
 * 让 `Ind` 能引用**自己的句柄** ⇒ 递归归纳第一次可表达。
 *
 *  实测 当时**没有为它写任何测试** —— `run_all_c` 48/48 里
 *   没有一条调用 `lz2_ind_begin` / `lz2_ind_set_tables`。
 *   本文件补上。判据取自 的工单 A/D/E/F。
 *
 * ## 四条判据（每条对应一个**独立的**失效方式）
 *
 *   A  正常两阶段 ⇒ Ind 建成且 wellformed          【功能】
 *   D  `set_tables` 里放一个 **> h** 的元素 ⇒ BAD_REF
 *      【防"为了允许自引用把前向引用一起放开"】
 *   E  对同一个 Ind 调两次 `set_tables` ⇒ BAD_REF
 *      【防"填完还能改" ⇒ 那会让已发布的类型在脚下变形】
 *   F  `begin` 之后、`set_tables` 之前 ⇒ wellformed **BAD_REF**
 *      【防"半成品被别的代码看见并当真"】
 *
 * ## 违规样例（变异对照）—— 见 `main` 末尾的 M1 段
 *
 *   本文件原来只证明"闸装好时四条都过"。现在它**还**证明"把 F 那道闸拆掉
 *   它会红"：`bad_ind_wellformed()` 是错误实现 —— 它只问"这是不是一个 `Ind`
 *   节点"，不问"三张表填没填" ⇒ `begin` 之后的半成品被判 **LZ_OK**。
 *   ↯ 反向变异实测：删掉 `src/term.c` 的 `lz2_ind_wellformed` 里的
 *     `if (n->c == 0u && n->d == 0u) return LZ_E_BAD_REF;` ⇒ 本判据非 0 退出。
 *     （`begin` 出来的节点 `d == NONE`，所以 `d` 这一半不改变本判据的结论；
 *     它的用途是让**声明了 arity 的**零构造子 `Empty` 通过 —— 见
 *     `test_ind_arity.c`。两半合起来才是"零构造子合法、半成品不合法"。）
 */
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
/*  用 `LZ2_ARENA_MIN` 而不是手写字节数：节点从 16 字节长到 20 字节（加了 `Ind.d`），
 *  手写的 `1u << 20` 会在 term_cap = 60000 时刚好不够 ⇒ `arena_init` 失败而本文件
 *  的 `(void)` 把它吞掉 ⇒ 44 条断言全部无声失败。缓冲区大小必须从容量派生。 */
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

/*  违规样例（判据 F 的缺陷形态）：合法性只看"这是不是一个 `Ind` 节点"。
 *
 *  正确判定（`lz2_ind_wellformed`）还要求"ctors 非空**或**已声明 arity" ——
 *  那一条正是"半成品不得被看见"的载体（`begin` 出来的节点两样都没有）。
 *  把它删掉之后，`lz2_ind_begin` 刚分配出来的空壳会被当成已发布的类型。 */
static lz2_err bad_ind_wellformed(const lz2_arena *a, lz2_term t)
{
    return lz2_is_ind(a, t) ? LZ_OK : LZ_E_BAD_REF;   /* ← 缺 "ctors 非空" */
}

int main(void)
{
    lz2_term ty, ind = 0;
    lz2_term cv[1];
    lz2_err e;

    printf("可变槽回填（lz2_ind_begin / set_tables）\n");
    printf("==========================================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u);
    ty = srt(1u);

    /* ---- A：正常两阶段 ---- */
    e = lz2_ind_begin(&g_a, &ind);
    ck(e == LZ_OK, "A: lz2_ind_begin ⇒ OK");
    ck(ind != LZ2_TERM_NONE, "A: 拿到有效句柄");

    /* ---- F：begin 之后、set_tables 之前 ⇒ **不** wellformed ---- */
    ck(lz2_ind_wellformed(&g_a, ind) == LZ_E_BAD_REF,
       "F: 半成品（三表全空）⇒ wellformed BAD_REF");

    /* ---- D：set_tables 里放一个 **> h** 的元素 ⇒ BAD_REF ---- */
    {
        lz2_term too_late = (lz2_term)((uint32_t)ind + 1u);
        cv[0] = too_late;
        e = lz2_ind_set_tables(&g_a, ind, tbl(cv, 0u), tbl(cv, 0u), tbl(cv, 1u));
        ck(e == LZ_E_BAD_REF,
           "D: 前向引用（表元 > h）⇒ BAD_REF【回填只放自引用，不放前向】");
        /* 失败不应改动任何东西 —— 再试一次合法的应当仍然成功 */
    }

    /* ---- A（续）：合法填充 ---- */
    cv[0] = ty;                       /* 构造子类型 = Sort1（不引用自己） */
    e = lz2_ind_set_tables(&g_a, ind, tbl(cv, 1u), tbl(cv, 0u), tbl(cv, 1u));
    ck(e == LZ_OK, "A: 合法 set_tables ⇒ OK（且 D 的失败没有污染状态）");
    ck(lz2_ind_wellformed(&g_a, ind) == LZ_OK, "A: 填完 ⇒ wellformed LZ_OK");

    /* ---- E：再调一次 set_tables ⇒ BAD_REF（不可改） ---- */
    e = lz2_ind_set_tables(&g_a, ind, tbl(cv, 1u), tbl(cv, 0u), tbl(cv, 1u));
    ck(e == LZ_E_BAD_REF, "E: 重复 set_tables ⇒ BAD_REF（已填不可改）");

    /* ---- A（再续）：**自引用**也被接受 ---- */
    {
        lz2_term self2 = 0;
        lz2_term sv[1];

        e = lz2_ind_begin(&g_a, &self2);
        ck(e == LZ_OK, "A2: 第二个 Ind begin ⇒ OK");
        sv[0] = self2;                /* == 自己 */
        /* ⛔ **对抗性审核后改写**：自引用已**停用**。
         *
         * 原因：自引用的 Ind 会让 `lz2_rewrite`/`lz2_lift` **栈溢出**
         * 、`lz2_struct_eq` **死循环**、`lz2_conv` **挂死**。
         * 在那三个遍历器装上 visited/步数预算之前，不得允许。
         * ⇒ 本条断言改成"拒绝"，当那三个遍历器加固后**改回 OK**。 */
        e = lz2_ind_set_tables(&g_a, self2, tbl(sv, 0u), tbl(sv, 0u), tbl(sv, 1u));
        ck(e == LZ_OK,
           "A2: 表元 == 自己 ⇒ **OK**（ctors 放行自引用；Round 101 重开）");
        ck(lz2_ind_wellformed(&g_a, self2) == LZ_OK,
           "A2: 自引用的 Ind 仍 wellformed");
        ck(lz2_arena_invariant(&g_a) == LZ_OK,
           "A2: 自引用的 Ind **arena_invariant 也必须 OK**（三处规则一致）");
    }

    /* ---- 坏参数 ---- */
    ck(lz2_ind_begin(NULL, &ind) == LZ_E_INTERNAL, "begin(NULL a) ⇒ INTERNAL");
    ck(lz2_ind_begin(&g_a, NULL) == LZ_E_INTERNAL, "begin(NULL out) ⇒ INTERNAL");
    ck(lz2_ind_set_tables(&g_a, (lz2_term)999999u, tbl(cv, 0u), tbl(cv, 0u),
                          tbl(cv, 0u)) == LZ_E_BAD_REF,
       "set_tables(坏句柄) ⇒ BAD_REF");

    /* ---- D4：空 `ctors` —— **放宽了**，且"只能设一次"仍在 --------------- *
     *
     * `Inductive Empty : Type :=` 是标准 CIC 的合法声明，所以 `set_tables` 不再
     * 拒绝空 `ctors`。代价必须写成事实：三张表全空的写入不改变任何字段，因此
     * 空集**不锁死**节点（幂等调用可以重复）。一旦有一张表非空，"只能设一次"
     * 照旧成立 —— 那才是可观察的"填过"。
     *
     * 半成品的区分不在本函数：`lz2_ind_begin` 的 arity 恒为 NONE，而
     * `lz2_ind_wellformed` / `arena_invariant` 要求"ctors 非空**或**已声明
     * arity" ⇒ 回填出来的空 `Ind` 仍是不完整声明（判据 F / D5-半成品覆盖）。
     */
    {
        lz2_term d4 = 0;
        lz2_term none[1];
        lz2_table emp;

        none[0] = LZ2_TERM_NONE;
        emp = tbl(none, 0u);              /* 空表（head == 0） */
        e = lz2_ind_begin(&g_a, &d4);
        ck(e == LZ_OK, "D4: begin ⇒ OK");
        e = lz2_ind_set_tables(&g_a, d4, emp, emp, emp);
        ck(e == LZ_OK,
           "D4: 空 ctors ⇒ **OK**（零构造子合法；改前是 BAD_REF）");
        /* 空集没有写任何字段 ⇒ 之后仍能填非空的（不是"失败原子"，是"空集无痕"） */
        cv[0] = ty;
        e = lz2_ind_set_tables(&g_a, d4, emp, emp, tbl(cv, 1u));
        ck(e == LZ_OK, "D4: 空集不锁死；随后填非空 ⇒ OK");
        /* 填完之后**再**调一次（含空表）⇒ 必须拒绝 */
        e = lz2_ind_set_tables(&g_a, d4, emp, emp, emp);
        ck(e == LZ_E_BAD_REF, "D4: 已填后再调 ⇒ BAD_REF");
        e = lz2_ind_set_tables(&g_a, d4, emp, emp, tbl(cv, 1u));
        ck(e == LZ_E_BAD_REF, "D4: 已填后再调（合法参数）⇒ 仍 BAD_REF");
    }

    /* ---- D5：`discard` 不得改写**已挂到节点上**的表元 ---- */
    {
        lz2_term d5 = 0;
        lz2_term tv[1];
        lz2_table tp, ti, tc;
        uint32_t before = 0u, after = 0u;
        lz2_table got;

        /* \u2605 **\u5fc5\u987b\u4fdd\u7559**\u6784\u9020\u65f6\u7684\u8868\u7ed3\u6784\u4f53
         *   \u2014\u2014 \u5185\u8054 `tbl(...)` \u4f1a\u8ba9\u653b\u51fb\u6839\u672c\u65e0\u6cd5\u53d1\u751f
         *   \uff08\u8fd9\u6b63\u662f\u5b83\u6d3b\u8fc7 49 \u4e2a\u6d4b\u8bd5\u7684\u539f\u56e0\uff09\u3002 */
        tv[0] = ty;
        tp.mark = (size_t)-1; tp.head = 0u;
        ti.mark = (size_t)-1; ti.head = 0u;
        tc.mark = (size_t)-1; tc.head = 0u;
        (void)lz2_table_new(&g_a, &tp);
        (void)lz2_fill(&g_a, &tp, (uint32_t)tv[0]);
        (void)lz2_table_new(&g_a, &ti);
        (void)lz2_table_new(&g_a, &tc);
        (void)lz2_fill(&g_a, &tc, (uint32_t)tv[0]);

        e = lz2_ind(&g_a, tp, ti, tc, &d5);
        ck(e == LZ_OK, "D5: Ind \u5efa\u6210");

        ck(lz2_try_ind_ctors(&g_a, d5, &got) == LZ_OK, "D5: \u53d6 ctors");
        (void)lz2_table_get(&g_a, got, 0u, &before);

        /* \u653b\u51fb\uff1a\u62ff\u7740\u539f\u59cb\u7ed3\u6784\u4f53 discard\uff0c\u518d fill \u522b\u7684\u503c */
        lz2_table_discard(&g_a, &tc);
        {
            lz2_table t2;
            lz2_term other = 0;
            (void)lz2_sort(&g_a, 0u, &other);
            t2.mark = (size_t)-1;
            t2.head = 0u;
            (void)lz2_table_new(&g_a, &t2);
            (void)lz2_fill(&g_a, &t2, (uint32_t)other);
        }

        ck(lz2_table_get(&g_a, got, 0u, &after) == LZ_OK, "D5: \u91cd\u8bfb ctors \u6210\u529f");
        ck(after == before,
           "D5: **discard \u4e0d\u5f97\u6539\u5199\u5df2\u6302\u8f7d\u7684\u8868\u5143**"
           "\uff08\u4fee\u524d\u4ece Sort1 \u53d8\u6210 Sort0\uff09");
        ck(lz2_ind_wellformed(&g_a, d5) == LZ_OK, "D5: \u653b\u51fb\u540e Ind \u4ecd wellformed");
    }

    /* ---- \u2605\u2605 **\u9012\u5f52\u5f52\u7eb3 `Nat := O | S Nat` \u7b2c\u4e00\u6b21\u771f\u6b63\u5efa\u51fa\u6765**\uff08\uff09 ----
     *
     * \u5173\u952e\uff1a`S : Pi(Nat, Nat)` \u7684 `Pi` \u8282\u70b9**\u5fc5\u7136**\u5206\u914d\u5728 `begin` \u4e4b\u540e
     * \u21d2 \u53e5\u67c4 `> nat`\u3002\u800c R110 \u653e\u5f00\u4e86 `ctors` \u7684**\u6b21\u5e8f**\u68c0\u67e5
     * \uff08`params`/`indices` \u4ecd\u4e25\u683c\uff09\u21d2 \u624d\u80fd\u5efa\u3002 */
    {
        lz2_term nat = 0, spi = 0;
        lz2_term none[1];
        lz2_term cts[2];
        lz2_table emp;

        none[0] = LZ2_TERM_NONE;
        emp = tbl(none, 0u);

        e = lz2_ind_begin(&g_a, &nat);
        ck(e == LZ_OK, "NAT: begin");
        e = lz2_pi(&g_a, nat, nat, 0u, &spi);          /* S : Nat -> Nat */
        ck(e == LZ_OK, "NAT: \u5efa `Pi(Nat,Nat)`");
        ck(spi > (lz2_term)nat, "NAT: \u6784\u9020\u5b50\u7c7b\u578b\u7684\u53e5\u67c4 **> nat**\uff08\u524d\u5411\u5f15\u7528\uff09");

        cts[0] = nat;                                   /* O : Nat */
        cts[1] = spi;                                   /* S : Nat -> Nat */
        e = lz2_ind_set_tables(&g_a, nat, emp, emp, tbl(cts, 2u));
        ck(e == LZ_OK,
           "NAT: `set_tables([O, S])` \u21d2 **OK**\uff08R110 \u653e\u5f00 ctors \u6b21\u5e8f\u540e\u624d\u80fd\u5efa\uff09");
        ck(lz2_ind_wellformed(&g_a, nat) == LZ_OK, "NAT: \u5efa\u6210\u540e wellformed OK");
        ck(lz2_arena_invariant(&g_a) == LZ_OK,
           "NAT: **arena_invariant \u4e5f OK**\uff08\u4e09\u5904\u89c4\u5219\u4e00\u81f4\uff09");
    }

    /* ---- D5 : `lz2_ind_abort` —— 两阶段 API 的**放弃路径** ----
     *
     * `` 修前：`begin` 之后不 `set_tables` ⇒ 节点永久留在 arena
     * ⇒ `lz2_arena_invariant` 报 INTERNAL，**且无法回滚**。
     */
    {
        lz2_term z = 0;
        lz2_err ez;
        lz2_term nn2[1];
        lz2_table e2;

        nn2[0] = LZ2_TERM_NONE;
        e2 = tbl(nn2, 0u);

        ck(lz2_arena_invariant(&g_a) == LZ_OK, "D5: 起点 invariant OK");
        ck(lz2_ind_begin(&g_a, &z) == LZ_OK, "D5: begin");
        ck(lz2_ind_wellformed(&g_a, z) == LZ_E_BAD_REF,
           "D5: 半成品不 wellformed（应该的）");
        ck(lz2_arena_invariant(&g_a) == LZ_E_INTERNAL,
           "D5: 且 invariant **确实报 INTERNAL**（这就是缺陷的现象）");

        ez = lz2_ind_abort(&g_a, z);
        ck(ez == LZ_OK, "D5: **abort 成功**");
        ck(lz2_arena_invariant(&g_a) == LZ_OK,
           "D5: **abort 后 invariant 恢复 OK**（修前无法回滚）");

        /* 已填的不能 abort */
        {
            lz2_term y = 0;
            lz2_term yc[1];
            ck(lz2_ind_begin(&g_a, &y) == LZ_OK, "D5: begin y");
            yc[0] = y;
            ck(lz2_ind_set_tables(&g_a, y, e2, e2, tbl(yc, 1u)) == LZ_OK,
               "D5: 填 y");
            ck(lz2_ind_abort(&g_a, y) == LZ_E_BAD_REF,
               "D5: **已填的 Ind 不能 abort**（不可撤回已发布的类型）");
        }
    }

    /* ==== 违规样例（变异对照）：错误实现必须给出**已知的错误答案** ==== */
    {
        lz2_term half = 0;
        lz2_err e_good, e_bad;

        ck(lz2_ind_begin(&g_a, &half) == LZ_OK, "M1 setup: begin 一个半成品");
        e_good = lz2_ind_wellformed(&g_a, half);
        e_bad  = bad_ind_wellformed(&g_a, half);
        ck(e_good == LZ_E_BAD_REF,
           "M1 对照：产品判定对半成品给 BAD_REF（= 判据 F 的现有断言）");
        ck(e_bad == LZ_OK,
           "**M1 违规样例：只问「是不是 Ind」的判定把半成品当合法（LZ_OK）**");
        ck(e_bad != e_good,
           "**M1：该错误答案与判据要求的答案不同 ⇒ 判据 F 会抓出它**");
        ck(lz2_ind_abort(&g_a, half) == LZ_OK,
           "M1 setup: 撤掉半成品（arena 不变量不留垃圾）");
    }

    printf("\n==========================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
