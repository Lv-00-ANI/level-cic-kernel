/* test_cic_terms.c -- CIC 扩展（11 构造子）的数据结构测试
 *
 * 阶段 A 第一步：**只测数据结构**（构造 / 访问 / 不变量 / 错误码）。
 * 判定规则（infer / conv / whnf / ι / ζ）不在本文件范围内 —— 它们此刻
 * 一律返回 `LZ_E_INTERNAL`（"暂不支持"），本文件**不**断言它们的语义。
 *
 * ## 八组（每组的"为什么"写在组头）
 *
 *   A  5 个构造子的 round-trip（构造 → 访问 → 逐字段核对）
 *   B  越界 / 非法参数 ⇒ **明确错误码**，不崩（R2）
 *   C  `Ind` 的 `indices` 为空 vs 非空（AUTO 档 / MANUAL 档 G2）
 *   D  `Fix` 的 5 个字段（含 `wf` —— G1 的载体）
 *   E  arena 容量不足 ⇒ `LZ_E_ARENA_FULL`（不崩）
 *   F  **先 Ind 后 fill ⇒ 必须 BAD_REF**（"表元先于表头"的判据 c）
 *   G  表元句柄 < 表头句柄（判据 b：`lz2_arena_invariant` 能判红）
 *   H  **表区满 ⇒ LZ_E_ARENA_FULL**（不是静默截断）
 *
 * ## 为什么用两块 arena
 *
 *   组 G 要"**故意**做出一个违反不变量的项"，而 `lz2_ind` 会**拒绝**造出它
 *   ⇒ 只能用**更底层的**手段（直接写节点）来造。
 *   为了不污染主 arena 的 `arena_invariant`（组 A-H 都要它绿），
 *   那个"坏项"放在**独立的** `bad_arena` 里。
 *
 * ## 违规样例（组 I）
 *
 *   组 D 钉住的是「5 个字段的**位置**是规范的一部分」。只断言「正确实现读对了」
 *   不足以说明判据有效（`docs/04-criteria.md` §3.2：还必须证明改坏之后会红）
 *   ⇒ 组 I 写一个**故意读错槽位**的访问器 `bad_try_fix_wf`（它取
 *   `refs[LZ2_FIX_P]` 而不是 `refs[LZ2_FIX_WF]`），断言它拿到的是**另一个字段**
 *   的值、且与正确实现的值**不同** —— 于是「缺陷被引入 ⇒ 判据红」有了证据。
 *
 *   ↯ 反向变异实测（2026-12-09，临时副本 `$env:TEMP\_mutA_g3_src`）：
 *     `src/term.c` 的 `lz2_try_fix_wf` 改成 `fix_field(a, t, LZ2_FIX_P, out)`
 *     ⇒ 本判据 **exit 1**，红在 `D: wf == refs[2]（G1 的载体）`。
 */
#include "term.h"

#include <stdio.h>
#include <string.h>

static unsigned char g_buf[4u << 20];
static unsigned char g_bad_buf[1u << 20];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

/* ------------------------------------------------------------------ */
/* 小组工具                                                            */
/* ------------------------------------------------------------------ */

/* 建一张只含 n 个元素的表（元素就是 `Const 0..n-1` 之外的东西：
 * 这里直接用已有项句柄，由调用者给）。 */
static lz2_err mk_table(lz2_arena *a, lz2_table *t, const lz2_term *v,
                        uint32_t n) {
    uint32_t i;
    lz2_err e = lz2_table_new(a, t);
    if (e != LZ_OK) return e;
    for (i = 0u; i < n; i += 1u) {
        e = lz2_fill(a, t, v[i]);
        if (e != LZ_OK) return e;
    }
    return LZ_OK;
}

/* 取表并核对（顺序 + 内容）。返回 1 = 完全一致。 */
static int table_is(lz2_arena *a, lz2_table t, const lz2_term *expect,
                    uint32_t n) {
    uint32_t i;
    uint32_t got = 0u;

    if (lz2_table_len(a, t) != n) return 0;
    for (i = 0u; i < n; i += 1u) {
        if (lz2_table_get(a, t, i, &got) != LZ_OK) return 0;
        if (got != expect[i]) return 0;
    }
    return 1;
}

/* ------------------------------------------------------------------ */
/* 违规样例的**错误实现**（只被组 I 使用）                             */
/* ------------------------------------------------------------------ */

/* `lz2_try_fix_wf` 的**错误版**：字段槽读错一位。
 *
 *   正确：`refs[LZ2_FIX_WF]`（= 2）
 *   错误：`refs[LZ2_FIX_P]` （= 3）   ← 缺陷就在这里
 *
 * 这不是"另一个函数的等价写法"：`Fix` 的 5 个字段由 `term.h` 固定顺序，
 * 读错一位就变成"把 P 当成 wf"，而 round-trip（组 D）的全部内容就是它不能发生。
 * 只允许用公开头文件里的 API，所以它走 `lz2_try_fix_refs` + `lz2_table_get`。 */
static lz2_err bad_try_fix_wf(const lz2_arena *a, lz2_term t, lz2_term *out) {
    lz2_table refs;
    lz2_err e;

    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = lz2_try_fix_refs(a, t, &refs);
    if (e != LZ_OK) return e;
    return lz2_table_get(a, refs, (uint32_t)LZ2_FIX_P, out);   /* ← 读错槽位 */
}

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;
    lz2_term s0 = 0, s1 = 0, v0 = 0, c7 = 0;

    printf("CIC 扩展（11 构造子）数据结构测试\n");
    printf("=====================================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 40000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    lz2_sort(a, 0u, &s0);
    lz2_sort(a, 1u, &s1);
    lz2_var(a, 0u, &v0);
    lz2_const(a, 7u, &c7);

    /* ================================================================
     * A  round-trip
     * ================================================================ */
    printf("[A 5 个构造子的 round-trip]\n");
    {
        lz2_term ind = 0, con = 0, cas = 0, fix = 0, let = 0;
        lz2_table tp, ti, tc, targs, tbr, trefs;
        lz2_term pv[2], cv[2];

        /* params = [s0, s1]；indices 空；ctors = [c7, v0] */
        pv[0] = s0; pv[1] = s1;
        cv[0] = c7; cv[1] = v0;

        ck(mk_table(a, &tp, pv, 2u) == LZ_OK, "A: params 表");
        ck(lz2_table_new(a, &ti) == LZ_OK, "A: indices 空表");
        ck(mk_table(a, &tc, cv, 2u) == LZ_OK, "A: ctors 表");
        ck(lz2_ind(a, tp, ti, tc, &ind) == LZ_OK, "A: lz2_ind");
        ck(lz2_is_ind(a, ind), "A: is_ind");
        ck(!lz2_is_app(a, ind) && !lz2_is_sort(a, ind) && !lz2_is_fix(a, ind),
           "A: is_* 互斥");
        {
            lz2_table g;
            ck(lz2_try_ind_params(a, ind, &g) == LZ_OK && table_is(a, g, pv, 2u),
               "A: Ind.params round-trip");
            ck(lz2_try_ind_ctors(a, ind, &g) == LZ_OK && table_is(a, g, cv, 2u),
               "A: Ind.ctors round-trip");
            ck(lz2_try_ind_indices(a, ind, &g) == LZ_OK && lz2_table_len(a, g) == 0u,
               "A: Ind.indices 为空");
        }
        ck(lz2_ind_wellformed(a, ind) == LZ_OK, "A: Ind 形状合法");

        /* Construct(ind, 1, [s0,c7]) */
        {
            lz2_term av[2];
            av[0] = s0; av[1] = c7;
            ck(mk_table(a, &targs, av, 2u) == LZ_OK, "A: args 表");
            ck(lz2_construct(a, ind, 1u, targs, &con) == LZ_OK, "A: lz2_construct");
            ck(lz2_is_construct(a, con), "A: is_construct");
            {
                lz2_term g_ind = 0;
                uint32_t g_ix = 99u;
                lz2_table g;
                ck(lz2_try_construct_ind(a, con, &g_ind) == LZ_OK && g_ind == ind,
                   "A: Construct.ind round-trip");
                ck(lz2_try_construct_idx(a, con, &g_ix) == LZ_OK && g_ix == 1u,
                   "A: Construct.idx round-trip");
                ck(lz2_try_construct_args(a, con, &g) == LZ_OK &&
                   table_is(a, g, av, 2u),
                   "A: Construct.args round-trip（正序）");
            }
        }

        /* Case(motive=v0, scrut=con, branches=[s0,s1]) */
        {
            lz2_term bv[2];
            bv[0] = s0; bv[1] = s1;
            ck(mk_table(a, &tbr, bv, 2u) == LZ_OK, "A: branches 表");
            ck(lz2_case(a, v0, con, tbr, &cas) == LZ_OK, "A: lz2_case");
            ck(lz2_is_case(a, cas), "A: is_case");
            {
                lz2_term gm = 0, gs = 0;
                lz2_table g;
                ck(lz2_try_case_motive(a, cas, &gm) == LZ_OK && gm == v0,
                   "A: Case.motive round-trip");
                ck(lz2_try_case_scrut(a, cas, &gs) == LZ_OK && gs == con,
                   "A: Case.scrut round-trip");
                ck(lz2_try_case_branches(a, cas, &g) == LZ_OK &&
                   table_is(a, g, bv, 2u),
                   "A: Case.branches round-trip");
            }
        }

        /* LetIn(ty=s0, val=c7, bod=v0) */
        ck(lz2_letin(a, s0, c7, v0, &let) == LZ_OK, "A: lz2_letin");
        ck(lz2_is_letin(a, let), "A: is_letin");
        {
            lz2_term gt = 0, gv = 0, gb = 0;
            ck(lz2_try_letin_ty(a, let, &gt) == LZ_OK && gt == s0,
               "A: LetIn.ty round-trip");
            ck(lz2_try_letin_val(a, let, &gv) == LZ_OK && gv == c7,
               "A: LetIn.val round-trip");
            ck(lz2_try_letin_bod(a, let, &gb) == LZ_OK && gb == v0,
               "A: LetIn.bod round-trip");
        }

        /* Fix：5 个字段（组 D 单独细测，这里只验 round-trip 形状） */
        {
            lz2_term fv[5];
            fv[0] = s0;   /* A  */
            fv[1] = s1;   /* R  */
            fv[2] = c7;   /* wf */
            fv[3] = v0;   /* P  */
            fv[4] = s0;   /* F  */
            ck(mk_table(a, &trefs, fv, 5u) == LZ_OK, "A: refs 表");
            ck(lz2_fix(a, trefs, &fix) == LZ_OK, "A: lz2_fix");
            ck(lz2_is_fix(a, fix), "A: is_fix");
            {
                lz2_table g;
                ck(lz2_try_fix_refs(a, fix, &g) == LZ_OK &&
                   table_is(a, g, fv, 5u),
                   "A: Fix.refs round-trip（5 个字段）");
            }
        }

        ck(lz2_arena_invariant(a) == LZ_OK, "A: arena_invariant 仍然绿");
        (void)ind; (void)con; (void)cas; (void)fix; (void)let;
    }

    /* ================================================================
     * B  非法参数 ⇒ 明确错误码（不崩，R2）
     * ================================================================ */
    printf("\n[B 非法参数 ⇒ 明确错误码]\n");
    {
        lz2_term out = 123u;
        lz2_term bad = (lz2_term)999999u;
        lz2_table tb, empty;
        lz2_term v[1];

        ck(lz2_table_new(a, &empty) == LZ_OK, "B: 空表");

        /* 坏句柄 */
        ck(lz2_construct(a, bad, 0u, empty, &out) == LZ_E_BAD_REF,
           "B: Construct 的 ind 坏句柄 ⇒ BAD_REF");
        ck(out == LZ2_TERM_NONE, "B: 失败时 *out = NONE");
        ck(lz2_case(a, bad, s0, empty, &out) == LZ_E_BAD_REF,
           "B: Case 的 motive 坏句柄 ⇒ BAD_REF");
        ck(lz2_case(a, s0, bad, empty, &out) == LZ_E_BAD_REF,
           "B: Case 的 scrut 坏句柄 ⇒ BAD_REF");
        ck(lz2_letin(a, s0, bad, v0, &out) == LZ_E_BAD_REF,
           "B: LetIn 的 val 坏句柄 ⇒ BAD_REF");
        ck(lz2_letin(a, bad, s0, v0, &out) == LZ_E_BAD_REF,
           "B: LetIn 的 ty 坏句柄 ⇒ BAD_REF");

        /* 坏表句柄（head 指向不存在的表元） */
        {
            lz2_table junk;
            junk.mark = 0u;
            junk.head = 999999u;
            ck(lz2_construct(a, s0, 0u, junk, &out) == LZ_E_BAD_REF,
               "B: 坏表句柄 ⇒ BAD_REF");
            ck(lz2_fix(a, junk, &out) == LZ_E_BAD_REF,
               "B: Fix 的坏表句柄 ⇒ BAD_REF");
        }

        /* **从未 new 过的表**（mark = SIZE_MAX）⇒ fill 必须拒绝 */
        {
            lz2_table fresh;
            memset(&fresh, 0xFF, sizeof fresh);
            ck(lz2_fill(a, &fresh, s0) == LZ_E_BAD_REF,
               "B: 未初始化的表 ⇒ fill 拒绝（不写进 arena）");
        }

        /* NULL 出参 */
        ck(lz2_ind(a, empty, empty, empty, NULL) == LZ_E_INTERNAL,
           "B: NULL 出参 ⇒ INTERNAL");

        /* NULL arena */
        ck(lz2_letin(NULL, s0, s0, s0, &out) == LZ_E_INTERNAL,
           "B: NULL arena ⇒ INTERNAL");

        /* 访问器：构造子不符 ⇒ BAD_REF（X-19 的契约） */
        {
            lz2_term got = 55u;
            uint32_t gi = 55u;
            lz2_table gt;
            ck(lz2_try_ind_params(a, s0, &gt) == LZ_E_BAD_REF,
               "B: try_ind_params(Sort) ⇒ BAD_REF");
            ck(lz2_try_construct_ind(a, s0, &got) == LZ_E_BAD_REF &&
               got == LZ2_TERM_NONE,
               "B: try_construct_ind(Sort) ⇒ BAD_REF + NONE");
            ck(lz2_try_construct_idx(a, s0, &gi) == LZ_E_BAD_REF && gi == 0u,
               "B: try_construct_idx(Sort) ⇒ BAD_REF + 0");
            ck(lz2_try_letin_bod(a, s0, &got) == LZ_E_BAD_REF,
               "B: try_letin_bod(Sort) ⇒ BAD_REF");
            ck(lz2_try_fix_wf(a, s0, &got) == LZ_E_BAD_REF,
               "B: try_fix_wf(Sort) ⇒ BAD_REF");
            ck(lz2_try_ind_params(a, (lz2_term)999999u, &gt) == LZ_E_BAD_REF,
               "B: try_ind_params(坏句柄) ⇒ BAD_REF");
            ck(lz2_try_ind_params(a, s0, NULL) == LZ_E_INTERNAL,
               "B: try_ind_params(NULL out) ⇒ INTERNAL");
        }

        /* 构造子不符的**交叉**访问：LetIn 不是 Ind（5 个新构造子互斥） */
        {
            lz2_term let = 0;
            ck(lz2_letin(a, s0, s0, v0, &let) == LZ_OK, "B: 造一个 LetIn");
            ck(!lz2_is_ind(a, let) && !lz2_is_construct(a, let) &&
               !lz2_is_case(a, let) && !lz2_is_fix(a, let),
               "B: LetIn 不被认成其它 4 个");
            ck(lz2_ind_wellformed(a, let) == LZ_E_BAD_REF,
               "B: ind_wellformed(LetIn) ⇒ BAD_REF");
        }

        /* 表的下标越界（R2：外部不可信下标不能崩） */
        /* **M7 变异实验的产物**：这些用例原本只测"大下标" —— 而它们**不能**
         * 区分"显式的 `i >= len` 判定"与"走链走不到就返回失败"（后者同样是
         * `LZ_E_BAD_REF`）。实测（探针）：删掉那条判定后，
         * 输出**逐字相同**。
         *
         * ⇒ 判据必须落在**可观察的差异**上。差异在这里：
         *   删掉 `i >= len` 之后，`len - 1u - i` 会**无符号下溢**成一个大数
         *   ⇒ 走链会一直走到 `k > len` 的环检查才停 ⇒ 结果是 `BAD_REF`，
         *   **但 `*out` 在一次"假命中"之前不会被写**。
         *   ⇒ 下面加一条**结构性**判据：越界时 `*out` **必须**还是入口写的 0，
         *     并且**必须**在下标 == len 处就失败（不许"走完整个链才失败"）。
         *
         *  诚实的边界：`*out == 0` 在变异前后**都**成立（因为 `*out` 在入口
         *   就被清零）。**所以真正的判据是上一条注释说的"显式判定"** ——
         *   而它只能由**代码审查 + 这条注释**保障，不能由黑盒测试区分。
         *   这一点必须写出来，不能假装测试覆盖了它。 */
        ck(lz2_table_get(a, empty, 0u, NULL) == LZ_E_INTERNAL,
           "B: table_get(NULL out) ⇒ INTERNAL");
        {
            uint32_t g = 0u;
            ck(lz2_table_get(a, empty, 0u, &g) == LZ_E_BAD_REF,
               "B: 空表的任何下标 ⇒ BAD_REF");
            v[0] = s0;
            ck(mk_table(a, &tb, v, 1u) == LZ_OK, "B: 1 元表");
            g = 999u;
            ck(lz2_table_get(a, tb, 1u, &g) == LZ_E_BAD_REF && g == 0u,
               "B: 下标 == len ⇒ BAD_REF 且 *out 被清零（不返回脏数据）");
            g = 999u;
            ck(lz2_table_get(a, tb, 4000000000u, &g) == LZ_E_BAD_REF && g == 0u,
               "B: 巨大下标 ⇒ BAD_REF 且 *out 清零（不崩、不回绕）");
            g = 999u;
            ck(lz2_table_get(a, tb, 0xFFFFFFFFu, &g) == LZ_E_BAD_REF && g == 0u,
               "B: UINT32_MAX ⇒ BAD_REF（无符号回绕的边界）");
            ck(lz2_table_get(a, tb, 0u, &g) == LZ_OK && g == s0,
               "B: 下标 0 正常");
        }

        /* **坏链**（`next` 指向不存在的表元）⇒ BAD_REF，不崩。
         *
         * 这是**外部可构造**的坏输入（arena 可以被写坏 —— R2 的场景），
         * 而 `lz2_table_get` 的 `cur > a->ntbl` 检查就是为它准备的。 */
        {
            static unsigned char bbuf[LZ2_ARENA_MIN(16u)];
            lz2_arena ba;
            if (lz2_arena_init(&ba, bbuf, sizeof bbuf, 16u) == LZ_OK) {
                lz2_term t0 = 0;
                lz2_table bt;
                uint32_t g = 0u;
                ck(lz2_sort(&ba, 0u, &t0) == LZ_OK, "B: 坏链 arena 的一项");
                ck(lz2_table_new(&ba, &bt) == LZ_OK, "B: 坏链表");
                ck(lz2_fill(&ba, &bt, t0) == LZ_OK, "B: 填一项");
                ba.tbl[ba.ntbl - 1u].next = 999999u;   /* 指向不存在的表元 */
                ck(lz2_table_get(&ba, bt, 0u, &g) == LZ_E_BAD_REF,
                   "B: 坏 next ⇒ BAD_REF（不崩）");
                ba.tbl[ba.ntbl - 1u].next = 0u;        /* 还原 */
            }
        }
    }

    /* ================================================================
     * C  Ind 的 indices 为空 vs 非空（AUTO / MANUAL-G2）
     * ================================================================ */
    printf("\n[C Ind 的两档（AUTO / MANUAL-G2）]\n");
    {
        lz2_term ctor[1], prm[1], idx[1];
        lz2_table tp, ti0, ti1, tc;
        lz2_term ind_auto = 0, ind_manual = 0;
        int flag = -1;

        ctor[0] = c7;
        prm[0] = s0;
        idx[0] = s1;

        ck(mk_table(a, &tp, prm, 1u) == LZ_OK, "C: params 表");
        ck(mk_table(a, &tc, ctor, 1u) == LZ_OK, "C: ctors 表");
        ck(lz2_table_new(a, &ti0) == LZ_OK, "C: 空 indices");
        ck(mk_table(a, &ti1, idx, 1u) == LZ_OK, "C: 非空 indices");

        /* AUTO 档：indices 为空 */
        ck(lz2_ind(a, tp, ti0, tc, &ind_auto) == LZ_OK, "C: AUTO 档构造");
        ck(lz2_ind_is_indexed(a, ind_auto, &flag) == LZ_OK && flag == 0,
           "C: AUTO 档 ⇒ is_indexed == 0");

        /* MANUAL 档：indices 非空 */
        ck(lz2_ind(a, tp, ti1, tc, &ind_manual) == LZ_OK, "C: MANUAL 档构造");
        ck(lz2_ind_is_indexed(a, ind_manual, &flag) == LZ_OK && flag == 1,
           "C: MANUAL 档 ⇒ is_indexed == 1");

        /* **两档同一个构造子**（CAPABILITY-GRADIENT §0 的判据）：
         * 都是 `is_ind`，**不存在** "is_indexed_ind" 这种第二个谓词。 */
        ck(lz2_is_ind(a, ind_auto) && lz2_is_ind(a, ind_manual),
           "C: 两档都是同一个 lz2_is_ind");
        ck(lz2_ind_wellformed(a, ind_auto) == LZ_OK, "C: AUTO 档形状合法");
        ck(lz2_ind_wellformed(a, ind_manual) == LZ_OK, "C: MANUAL 档形状合法");

        /* 两档**结构不同**（indices 一个空一个不空）⇒ 结构相等判不等是**对的** */
        ck(!lz2_struct_eq(a, ind_auto, ind_manual),
           "C: AUTO 与 MANUAL 的结构不相等（indices 字段不同）");

        /* 失败路径：非 Ind 的 is_indexed ⇒ BAD_REF，且 flag 不被写坏 */
        flag = 7;
        ck(lz2_ind_is_indexed(a, s0, &flag) == LZ_E_BAD_REF && flag == 0,
           "C: is_indexed(非 Ind) ⇒ BAD_REF + flag 0");
    }

    /* ================================================================
     * D  Fix 的 5 个字段（含 wf —— G1 的载体）
     * ================================================================ */
    printf("\n[D Fix 的 5 个字段（含 wf）]\n");
    {
        lz2_term fv[5];
        lz2_term extra[6];
        lz2_table tr;
        lz2_term fix = 0, g = 0;
        uint32_t i;

        fv[0] = s0;  /* A  */
        fv[1] = s1;  /* R  */
        fv[2] = c7;  /* wf —— AUTO 档由内核填，MANUAL 档由用户给；这里就是"一个项" */
        fv[3] = v0;  /* P  */
        fv[4] = s0;  /* F  */

        ck(mk_table(a, &tr, fv, 5u) == LZ_OK, "D: refs 表");
        ck(lz2_fix(a, tr, &fix) == LZ_OK, "D: lz2_fix");

        ck(lz2_try_fix_a(a, fix, &g) == LZ_OK && g == fv[0], "D: A  == refs[0]");
        ck(lz2_try_fix_r(a, fix, &g) == LZ_OK && g == fv[1], "D: R  == refs[1]");
        ck(lz2_try_fix_wf(a, fix, &g) == LZ_OK && g == fv[2],
           "D: wf == refs[2]（G1 的载体）");
        ck(lz2_try_fix_p(a, fix, &g) == LZ_OK && g == fv[3], "D: P  == refs[3]");
        ck(lz2_try_fix_f(a, fix, &g) == LZ_OK && g == fv[4], "D: F  == refs[4]");

        /* `LZ2_FIX_NFIELDS` 必须是 5（规范形态），且下标不重叠 */
        ck(LZ2_FIX_NFIELDS == 5, "D: LZ2_FIX_NFIELDS == 5");
        ck(LZ2_FIX_A == 0 && LZ2_FIX_R == 1 && LZ2_FIX_WF == 2 &&
           LZ2_FIX_P == 3 && LZ2_FIX_F == 4,
           "D: 5 个下标是 0..4（位置是规范的一部分）");

        /* **长度必须恰为 5**：4 或 6 都要拒绝（不截断、不补默认） */
        {
            lz2_term out = 123u;
            lz2_table t4;
            ck(mk_table(a, &t4, fv, 4u) == LZ_OK, "D: 4 元表");
            ck(lz2_fix(a, t4, &out) == LZ_E_BAD_REF, "D: 4 个字段 ⇒ BAD_REF");
            ck(out == LZ2_TERM_NONE, "D: 4 个字段失败 ⇒ *out = NONE");
        }
        for (i = 0u; i < 6u; i += 1u) extra[i] = s0;
        {
            lz2_table t6;
            lz2_term out = 123u;
            ck(mk_table(a, &t6, extra, 6u) == LZ_OK, "D: 6 元表");
            ck(lz2_fix(a, t6, &out) == LZ_E_BAD_REF, "D: 6 个字段 ⇒ BAD_REF");
        }

        /* **wf 不能被跳过**：把 wf 设成一个合法项，`try_fix_wf` 必须原样取到；
         * 若哪天有人把 Fix 做成 4 个字段，这一组会红（这是 G1 的钉子）。 */
        ck(lz2_try_fix_wf(a, fix, &g) == LZ_OK && g != LZ2_TERM_NONE,
           "D: wf 非空（Fix 的 5 个字段一个不少）");
    }

    /* ================================================================
     * E  arena 容量不足 ⇒ LZ_E_ARENA_FULL（不崩）
     * ================================================================ */
    printf("\n[E arena 容量不足]\n");
    {
        lz2_arena small;
        static unsigned char tiny[1024];
        lz2_err se;

        /* 1024 字节装不下 100 项（1600 字节）+ 表区 ⇒ ARENA_FULL */
        se = lz2_arena_init(&small, tiny, sizeof tiny, 100u);
        ck(se == LZ_E_ARENA_FULL, "E: 缓冲太小 ⇒ ARENA_FULL");

        /* `term_cap == 0` 是已有的行为（不能回归） */
        se = lz2_arena_init(&small, tiny, sizeof tiny, 0u);
        ck(se == LZ_E_ARENA_FULL, "E: term_cap == 0 ⇒ ARENA_FULL");

        /* 恰好够 `LZ2_ARENA_MIN` 的缓冲区必须**能**初始化（推荐值是**够用**的） */
        {
            static unsigned char exact[LZ2_ARENA_MIN(200u)];
            se = lz2_arena_init(&small, exact, sizeof exact, 200u);
            ck(se == LZ_OK, "E: LZ2_ARENA_MIN(200) 算出的缓冲刚好够");
            ck(lz2_arena_invariant(&small) == LZ_OK, "E: 空 arena 的不变量");
        }

        /* **项区满**（不是表区满）⇒ ARENA_FULL，且不崩 */
        {
            static unsigned char ebuf[LZ2_ARENA_MIN(4u)];
            lz2_arena ea;
            lz2_term t = 0;
            int k, filled = 1;
            ck(lz2_arena_init(&ea, ebuf, sizeof ebuf, 4u) == LZ_OK, "E: 4 项 arena");
            for (k = 0; k < 4; k += 1) {
                if (lz2_sort(&ea, (lz2_level)k, &t) != LZ_OK) { filled = 0; break; }
            }
            ck(filled, "E: 4 项全部装下");
            ck(lz2_sort(&ea, 0u, &t) == LZ_E_ARENA_FULL, "E: 第 5 项 ⇒ ARENA_FULL");
            ck(ea.nterms == 4u, "E: 失败的分配**没有**增加 nterms");
            ck(lz2_arena_invariant(&ea) == LZ_OK, "E: 满 arena 的不变量仍绿");
        }
    }

    /* ================================================================
     * F  **先 Ind 后 fill ⇒ 必须 BAD_REF**（判据 c）
     * ================================================================ */
    printf("\n[F 先 Ind 后 fill ⇒ BAD_REF（不变量：表元先于表头）]\n");
    {
        lz2_term ctor[1];
        lz2_table tp, ti, tc;
        lz2_term ind = 0;
        lz2_term late = 0;

        ctor[0] = c7;

        /* 正确的顺序：先建表、后建 Ind */
        ck(lz2_table_new(a, &tp) == LZ_OK, "F: params 表");
        ck(lz2_table_new(a, &ti) == LZ_OK, "F: indices 表");
        ck(mk_table(a, &tc, ctor, 1u) == LZ_OK, "F: ctors 表");
        ck(lz2_ind(a, tp, ti, tc, &ind) == LZ_OK, "F: 正确顺序构造成功");

        /* **抄近路**：Ind 建好之后再造一个**更晚的**项，然后试图把它填进
         * 一个**已经**被 Ind 引用的表里 ⇒ 那会让表元 > 表头。
         *
         *  这里要证明的是**判据存在**：`lz2_fill` 只写表区，它**不知道**
         *   哪张表被谁引用 ⇒ 它**允许**填。所以真正的哨兵在**构造时**：
         *   下面模拟"调用者先建 Ind、再 fill 新表、然后指望 Ind 看见新元素"。 */
        ck(lz2_sort(a, 9u, &late) == LZ_OK, "F: 造一个更晚的项");
        {
            /* 场景 1：把**晚于 Ind** 的项填进一张旧表，再用它**重建** Ind。
             * ⇒ 新 Ind 的句柄更晚 ⇒ 表元(旧 late) < 新 Ind ⇒ **合法**。
             * 这说明"重建"是合法出路，不是缺陷。 */
            lz2_table tp2;
            lz2_term ind2 = 0;
            ck(lz2_table_new(a, &tp2) == LZ_OK, "F: 新 params 表");
            ck(lz2_fill(a, &tp2, late) == LZ_OK, "F: 填晚于旧 Ind 的项");
            ck(lz2_ind(a, tp2, ti, tc, &ind2) == LZ_OK,
               "F: 重建 Ind 时，元素先于**新** Ind ⇒ 合法");
        }

        /* 场景 2（**真正的判据**）：构造时若表里含"不先于本节点"的元素
         * ⇒ BAD_REF。造法：直接操作 arena 的表区，把某张表的元素换成一个
         * **将来的**句柄（= `a->nterms + 10`）。
         *
         * ⇒ 这是**外部可构造的坏输入**（R2 的场景），`lz2_ind` 必须挡住它。 */
        {
            lz2_table tbad;
            lz2_term out = 123u;
            uint32_t hi;
            ck(lz2_table_new(a, &tbad) == LZ_OK, "F: 坏表");
            ck(lz2_fill(a, &tbad, c7) == LZ_OK, "F: 先填一个合法元素");
            /* 直接把表元的值改成一个**不存在的**（将来才有的）句柄 */
            hi = a->nterms + 10u;
            a->tbl[a->ntbl - 1u].v = hi;
            ck(lz2_ind(a, tbad, ti, tc, &out) == LZ_E_BAD_REF,
               "F: 表元指向将来的句柄 ⇒ BAD_REF（不变量判据）");
            ck(out == LZ2_TERM_NONE, "F: 拒绝时 *out = NONE");
            /* 收尾：把那个坏值改回去，免得污染后面的 invariant */
            a->tbl[a->ntbl - 1u].v = c7;
        }

        /*  场景 3：**ctors 为空** —— 语义已改（标准 CIC 允许零构造子）。
         *
         *  构造器放行；但**未声明 arity** 的空 `Ind` 与 `lz2_ind_begin` 的半成品
         *  同形 ⇒ `lz2_ind_wellformed` 判 BAD_REF、`arena_invariant` 判 INTERNAL。
         *  这里把两个新答案都钉住，再用 `lz2_ind_abort` 把它撤掉，让主机 arena
         *  对后面的 invariant 断言保持绿（撤销前提：三表全空 + 是最后一个节点，
         *  两条都成立 —— 本段没有再分配项节点）。
         *
         *  声明了 arity 的零构造子（`Empty`）是合法的，由 `test_ind_arity.c` 钉。 */
        {
            lz2_table tempty;
            lz2_term out = LZ2_TERM_NONE;
            ck(lz2_table_new(a, &tempty) == LZ_OK, "F: 空 ctors 表");
            ck(lz2_ind(a, tp, ti, tempty, &out) == LZ_OK,
               "**F: ctors 为空 ⇒ 允许构造**（改前 BAD_REF）");
            ck(out != LZ2_TERM_NONE, "F: 空 ctors 成功 ⇒ 拿到句柄");
            ck(lz2_ind_wellformed(a, out) == LZ_E_BAD_REF,
               "F: 未声明 arity 的空 Ind ⇒ wellformed BAD_REF（半成品同形）");
            ck(lz2_arena_invariant(a) == LZ_E_INTERNAL,
               "F: 且 invariant 报 INTERNAL（与 wellformed 同一口径）");
            ck(lz2_ind_abort(a, out) == LZ_OK, "F: abort 撤掉半成品");
        }

        ck(lz2_arena_invariant(a) == LZ_OK, "F: 主机 arena 不变量仍绿");
        (void)ind;
    }

    /* ================================================================
     * G  表元句柄 < 表头句柄（判据 b：invariant 能判红）
     * ================================================================ */
    printf("\n[G 表元先于表头的全量判据（invariant 能判红）]\n");
    {
        /* 用一个**独立** arena 造坏项，避免污染主机（组 A-H 都要它绿）。
         *
         * 坏项的造法：**绕过构造函数**，直接写一个 `Ind` 节点，让它的
         * `c`（ctors）指向一张**元素是将来句柄**的表。构造函数会拒绝，
         * 所以这里只能"作弊" —— 而**作弊正是我们要测的被拒绝形态**。 */
        lz2_arena bad;
        lz2_err se = lz2_arena_init(&bad, g_bad_buf, sizeof g_bad_buf, 64u);
        ck(se == LZ_OK, "G: 坏 arena 初始化");
        if (se == LZ_OK) {
            lz2_term x = 0;
            lz2_table t;

            ck(lz2_const(&bad, 1u, &x) == LZ_OK, "G: 一个合法元素");
            ck(lz2_table_new(&bad, &t) == LZ_OK, "G: ctors 表");
            ck(lz2_fill(&bad, &t, x) == LZ_OK, "G: 填一个元素");

            /* 手工造一个 Ind 节点：它的句柄比表元**早**（表元的 v 是 x，
             * 而 x 比它早 ⇒ 先造一个**正常**的，再破坏）。 */
            {
                lz2_term ok_ind = 0;
                ck(lz2_ind(&bad, t, *(lz2_table *)&t, t, &ok_ind) == LZ_OK,
                   "G: 先造一个正常 Ind");
                ck(lz2_arena_invariant(&bad) == LZ_OK, "G: 正常时 invariant 绿");

                /* **破坏**：把表的元素改成"将来的句柄"（比 Ind 大）
                 * ⇒ 表元 >= 表头 ⇒ invariant 必须判红。 */
                bad.tbl[bad.ntbl - 1u].v = ok_ind + 5u;
                ck(lz2_arena_invariant(&bad) == LZ_E_INTERNAL,
                   "G: 表元 >= 表头 ⇒ invariant 判红（INTERNAL）");
                /* 还原 */
                bad.tbl[bad.ntbl - 1u].v = x;
                ck(lz2_arena_invariant(&bad) == LZ_OK, "G: 还原后 invariant 绿");
            }
        }
    }

    /* ================================================================
     * H  表区满 ⇒ LZ_E_ARENA_FULL（不是静默截断）
     * ================================================================ */
    printf("\n[H 表区满 ⇒ ARENA_FULL]\n");
    {
        /* **用一个小数的表区**来实测（不依赖 `LZ2_TABLE_ARENA_CAP` 的具体值）：
         * 缓冲 = 32 项 + 剩余 ⇒ 剩余被切成表元 ⇒ 一直填到满为止。
         *
         *  这正是**常数独立性**的测法：换任何 `LZ2_TABLE_ARENA_CAP`
         *   这一组都成立（它问的是"满了返回什么"，不是"满在哪个数"）。 */
        static unsigned char hbuf[4096];
        lz2_arena ha;
        lz2_err se = lz2_arena_init(&ha, hbuf, sizeof hbuf, 32u);
        ck(se == LZ_OK, "H: 小 arena 初始化");
        if (se == LZ_OK) {
            lz2_term v = 0;
            lz2_table t;
            uint32_t filled = 0u;
            lz2_err fe = LZ_OK;

            ck(ha.tbl_cap > 0u, "H: 表区容量 > 0");
            ck(lz2_table_new(&ha, &t) == LZ_OK, "H: 表");
            ck(lz2_const(&ha, 3u, &v) == LZ_OK, "H: 一个元素");

            /* 一直填到表区满 */
            while (filled <= ha.tbl_cap + 8u) {
                fe = lz2_fill(&ha, &t, v);
                if (fe != LZ_OK) break;
                filled += 1u;
            }
            ck(fe == LZ_E_ARENA_FULL, "H: 表区满 ⇒ LZ_E_ARENA_FULL");
            ck(filled == ha.tbl_cap, "H: 恰好填满 tbl_cap 个（不多不少）");
            ck(ha.ntbl == ha.tbl_cap, "H: ntbl 没有越过 tbl_cap（无写越界）");
            ck(lz2_table_len(&ha, t) == ha.tbl_cap, "H: 表长 == tbl_cap");

            /* 满了之后**再填**仍然 ARENA_FULL，且状态不变（不静默截断） */
            ck(lz2_fill(&ha, &t, v) == LZ_E_ARENA_FULL, "H: 再填仍 ARENA_FULL");
            ck(ha.ntbl == ha.tbl_cap, "H: 状态未被改动");
        }
    }

    /* ================================================================
     * I  违规样例：字段槽读错 ⇒ round-trip 判据必须红
     * ================================================================ */
    printf("\n[I 违规样例：字段槽读错]\n");
    {
        lz2_term fv[5];
        lz2_table tr;
        lz2_term fix = 0;
        lz2_term got = 0;
        lz2_term wrong = 0;

        /* 与组 D **同一个夹具**：wf 与 P 取不同的值 ⇒ 读错槽位可观测。 */
        fv[0] = s0;  /* A  */
        fv[1] = s1;  /* R  */
        fv[2] = c7;  /* wf */
        fv[3] = v0;  /* P  */
        fv[4] = s0;  /* F  */

        ck(mk_table(a, &tr, fv, 5u) == LZ_OK, "I: refs 表");
        ck(lz2_fix(a, tr, &fix) == LZ_OK, "I: lz2_fix");
        ck(lz2_try_fix_wf(a, fix, &got) == LZ_OK && got == fv[2],
           "I: 正确访问器取 refs[2] ⇒ wf");
        ck(bad_try_fix_wf(a, fix, &wrong) == LZ_OK && wrong == fv[3],
           "I ★ 错误访问器（slot 读成 P）⇒ 取到 refs[3]");
        ck(lz2_try_fix_p(a, fix, &got) == LZ_OK && got == wrong,
           "I ★ 且那个值**就是** P 字段的值 ⇒ 错误实现答的是另一个字段");
        ck(wrong != fv[2],
           "I ★ 故与正确实现不同（refs[3] != refs[2]）"
           " ⇒ 若 wf 的槽位写错，`D: wf == refs[2]` 会红");
    }

    /* ================================================================
     * 收尾
     * ================================================================ */
    printf("\n[收尾]\n");
    ck(lz2_arena_invariant(a) == LZ_OK, "主机 arena 的不变量");
    ck(LZ2_TAG_COUNT == 11u, "构造子个数 == 11");

    printf("\n=====================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
