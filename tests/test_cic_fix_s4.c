/* test_cic_fix_s4.c -- `Fix` 的 **S4** 判据（`R` 与 `wf` 必须成对
 *
 * 规范出处：
 *   · `design/kernel/CIC-A5-FIX-WF-DESIGN.md` §2.3（S4 的原文与理由）
 *   · `design/kernel/CIC-STANDARD-CHOICE.md` 附录 B「更正 3」（新判据 S4）
 *
 * ## S4 是什么（一句话）
 *
 *     (refs[LZ2_FIX_R] == NONE) XOR (refs[LZ2_FIX_WF] == NONE)
 *       ⇒ `lz2_fix` **拒绝构造**（`LZ_E_BAD_REF`，坏形状**不进 arena**）
 *
 * ## 为什么要有它（不是"多一条检查"，是"堵一条洞"）
 *
 *   若 AUTO 档的 `R` 填一个"看起来像 subterm 的项"、而 `wf` 填哨兵：
 *     ⇒ `Fix` 的**类型**里出现了"这个 `R`"
 *     ⇒ `F` 的归纳假设 `∀y, R y x → P y` 是**关于这个 `R` 的**
 *     ⇒ 若 `R` 是假项，`F` 的类型就是错的
 *     ⇒ 而阶段 A 的内核**不检查 `F`** ⇒ **假定理可过**
 *
 * ## 四组（判据 ①②③④ 各一组，外加"坏形状不进 arena"的落地判据）
 *
 *   A  ① 两个都是 NONE ⇒ **OK**（AUTO 档合法形状）
 *   B  ② 两个都是真实项 ⇒ **OK**（完整档合法形状）
 *   C  ③ `R = NONE`、`wf = 真实` ⇒ **BAD_REF**
 *   D  ④ `R = 真实`、`wf = NONE` ⇒ **BAD_REF**
 *   E  坏形状的两条落地后果：
 *        · `*out == LZ2_TERM_NONE`（调用者拿不到半成品）
 *        · **arena 的项数不变**（坏形状**不进 arena**）—— 这是"在构造时拒绝
 *          比在 infer 才拒绝更强"的**唯一可测形式**
 *   F  单调性：左/右单边的判定**与 `A` / `P` / `F` 的值无关**
 *        （否则它就不是 `R`/`wf` 的判据，而是"某个别的东西恰好也能拒绝"）
 *
 * ## 为什么单独一个文件而不是塞进 `test_cic_terms.c`
 *
 *   `test_cic_terms.c` 的组 D 测的是**5 个字段的存取**（正形状），
 *   本文件测的是**形状的拒绝**（负形状）。两者的"为什么"完全不同
 *   —— 合在一起会让"哪天 D 红了"变成"不知道是存取坏了还是判据坏了"。
 *
 * ## 违规样例（本文件末尾的 `bad_s4_*` 对照）
 *
 *   ↯ 反向变异实测：`src/term.c` 的 `if (r_none != w_none) return LZ_E_BAD_REF;`
 *     改成 `if (w_none) ...`（只查 `wf` 一侧）⇒ 判据 ③ 与对照 A 红。
 *   ↯ 另两个模型：只查 `R` 一侧（判据 ④ 红）、把 XOR 读反（判据 ① 红）。
 *   ↯ 还有一条"测量灵敏度"：`nterms` 对真的构造必须 +1，否则
 *     "nterms 未变 ⇒ 坏形状不进 arena"是恒真。
 */

#include "term.h"

#include <stdio.h>

static unsigned char g_buf[4u << 20];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

/* 建一张恰 5 元的表：[A, R, wf, P, F]。 */
static lz2_err mk_refs(lz2_arena *a, lz2_table *t, lz2_term A, lz2_term R,
                       lz2_term wf, lz2_term P, lz2_term F) {
    lz2_err e = lz2_table_new(a, t);
    if (e != LZ_OK) return e;
    e = lz2_fill(a, t, A);
    if (e != LZ_OK) return e;
    e = lz2_fill(a, t, R);
    if (e != LZ_OK) return e;
    e = lz2_fill(a, t, wf);
    if (e != LZ_OK) return e;
    e = lz2_fill(a, t, P);
    if (e != LZ_OK) return e;
    return lz2_fill(a, t, F);
}

/* 读回 Fix 的第 k 个字段。返回 1 = 成功。 */
static int field_is(lz2_arena *a, lz2_term fix, uint32_t k, lz2_term want) {
    lz2_table refs;
    uint32_t got = 0u;

    if (lz2_try_fix_refs(a, fix, &refs) != LZ_OK) return 0;
    if (lz2_table_get(a, refs, k, &got) != LZ_OK) return 0;
    return got == (uint32_t)want;
}

/* ------------------------------------------------------------------ */
/* 违规样例：三种把 S4 写成别的形状的错误实现（只被末尾的对照用到）      */
/* 返回值 1 = 允许构造。                                                */
/* ------------------------------------------------------------------ */

/*  错误 A：只查 `wf` 一侧（`if (wf == NONE) return BAD_REF`）
 *  ⇒ (R = NONE, wf = 真实项) 被**接受**，那正是 S4 要堵的洞。 */
static int bad_s4_only_wf(uint32_t r, uint32_t wf) {
    (void)r;
    return wf != (uint32_t)LZ2_TERM_NONE;
}

/*  错误 B：只查 `R` 一侧 ⇒ (R = 真实项, wf = NONE) 被接受。 */
static int bad_s4_only_r(uint32_t r, uint32_t wf) {
    (void)wf;
    return r != (uint32_t)LZ2_TERM_NONE;
}

/*  错误 C：把 XOR 的对称条件读反（`!=` 写成 `==`）⇒ 双哨兵的 AUTO 档被拒。 */
static int bad_s4_inverted(uint32_t r, uint32_t wf) {
    return (r == (uint32_t)LZ2_TERM_NONE) != (wf == (uint32_t)LZ2_TERM_NONE);
}

/*  正确形态：两侧同为哨兵或同为真实项 ⇒ 允许。 */
static int good_s4(uint32_t r, uint32_t wf) {
    return (r == (uint32_t)LZ2_TERM_NONE) == (wf == (uint32_t)LZ2_TERM_NONE);
}

int main(void) {
    lz2_arena a;
    lz2_term s0 = 0, s1 = 0, c7 = 0, v0 = 0;
    lz2_err e;

    printf("=====================================================\n");
    printf("Fix 的 S4 判据（R 与 wf 成对；单边哨兵 ⇒ BAD_REF）\n");
    printf("=====================================================\n");

    e = lz2_arena_init(&a, g_buf, sizeof g_buf, 40000u);
    ck(e == LZ_OK, "arena 初始化");
    if (e != LZ_OK) {
        printf("  arena 初始化失败，无法继续\n");
        return 1;
    }

    /* 四个"真实项"（互不相同 ⇒ 断言能区分"取到了哪一个"） */
    ck(lz2_sort(&a, 0u, &s0) == LZ_OK, "Sort 0");
    ck(lz2_sort(&a, 1u, &s1) == LZ_OK, "Sort 1");
    ck(lz2_const(&a, 7u, &c7) == LZ_OK, "Const 7");
    ck(lz2_var(&a, 0u, &v0) == LZ_OK, "Var 0");

    /* ================================================================ */
    printf("\n[A 判据 ①：R = NONE，wf = NONE ⇒ OK]\n");
    /* ================================================================ */
    /* AUTO 档的合法形状：`Fix` **存在**，但**不计算**（S2：whnf 停在原地）。
     * ⇒ 这里只钉"能构造"，不钉任何计算行为。 */
    {
        lz2_table t;
        lz2_term fix = 123u;

        ck(mk_refs(&a, &t, s0, LZ2_TERM_NONE, LZ2_TERM_NONE, v0, s0) == LZ_OK,
           "A: refs 表");
        ck(lz2_fix(&a, t, &fix) == LZ_OK, "A: 双哨兵 ⇒ OK（判据 ①）");
        ck(fix != LZ2_TERM_NONE, "A: 且真的给出了一个项");
        ck(lz2_is_fix(&a, fix), "A: 它是 Fix");
        ck(field_is(&a, fix, (uint32_t)LZ2_FIX_R, LZ2_TERM_NONE),
           "A: refs[1] 原样是 NONE");
        ck(field_is(&a, fix, (uint32_t)LZ2_FIX_WF, LZ2_TERM_NONE),
           "A: refs[2] 原样是 NONE");
    }

    /* ================================================================ */
    printf("\n[B 判据 ②：R = 真实项，wf = 真实项 ⇒ OK]\n");
    /* ================================================================ */
    /* 完整档的合法形状：`wf` 由调用者提供，**类型对不对是 infer 的事**（S1），
     * 不是 S4 的事。S4 **只**拒绝形状上的自相矛盾。 */
    {
        lz2_table t;
        lz2_term fix = 123u;

        ck(mk_refs(&a, &t, s0, c7, s1, v0, s0) == LZ_OK, "B: refs 表");
        ck(lz2_fix(&a, t, &fix) == LZ_OK, "B: 双真实项 ⇒ OK（判据 ②）");
        ck(field_is(&a, fix, (uint32_t)LZ2_FIX_R, c7),
           "B: refs[1] == wf 那一行的 R（c7）");
        ck(field_is(&a, fix, (uint32_t)LZ2_FIX_WF, s1),
           "B: refs[2] == wf（s1）");

        /*  本组**不**断言 `infer(Fix)` 会接受它 —— 那是 S1 的地盘，
         *   今天是 INC（阶段 C）。这里越界断言会把两条判据混在一起。 */
    }

    /* ================================================================ */
    printf("\n[C 判据 ③：R = NONE，wf = 真实项 ⇒ BAD_REF]\n");
    /* ================================================================ */
    /* 这就是那个洞：`wf` 有"证明"，但它证明的 `R` 没写（= 哨兵）
     * ⇒ 两份真相不一致 ⇒ 拒绝。 */
    {
        lz2_table t;
        lz2_term fix = 123u;
        uint32_t before = a.nterms;

        ck(mk_refs(&a, &t, s0, LZ2_TERM_NONE, s1, v0, s0) == LZ_OK,
           "C: refs 表（R=NONE, wf=Sort 1）");
        ck(lz2_fix(&a, t, &fix) == LZ_E_BAD_REF,
           "C: R 单边哨兵 ⇒ BAD_REF（判据 ③）");
        ck(fix == LZ2_TERM_NONE, "C: 失败时 *out == NONE（不交半成品）");
        ck(a.nterms == before, "C: **nterms 未变** ⇒ 坏形状不进 arena");
    }

    /* ================================================================ */
    printf("\n[D 判据 ④：R = 真实项，wf = NONE ⇒ BAD_REF]\n");
    /* ================================================================ */
    /* 反过来同样非法。 特别用 `R = Sort 0`（一个"看起来像项"的东西）：
     * 若哪天 S4 被写成"只查 R 是不是合法句柄"，这条会**绿错**。 */
    {
        lz2_table t;
        lz2_term fix = 123u;
        uint32_t before = a.nterms;

        ck(mk_refs(&a, &t, s0, s0, LZ2_TERM_NONE, v0, s0) == LZ_OK,
           "D: refs 表（R=Sort 0, wf=NONE）");
        ck(lz2_fix(&a, t, &fix) == LZ_E_BAD_REF,
           "D: wf 单边哨兵 ⇒ BAD_REF（判据 ④）");
        ck(fix == LZ2_TERM_NONE, "D: 失败时 *out == NONE");
        ck(a.nterms == before, "D: **nterms 未变** ⇒ 坏形状不进 arena");
    }

    /* ================================================================ */
    printf("\n[E 单边的两侧对称：把 R/wf 对调，两次都必须红]\n");
    /* ================================================================ */
    /* 判据是 **XOR** ⇒ 对称。若谁把 `!=` 写成 `==`，A/B 会红；
     * 若谁只查一侧（`if (wf == NONE) return BAD_REF`），C 会绿错。
     * ⇒ 本组把"只查一侧"这类退化**钉死**。 */
    {
        static const int combos[2][2] = { {0, 1}, {1, 0} };
        uint32_t k;

        for (k = 0u; k < 2u; k += 1u) {
            lz2_table t;
            lz2_term fix = 123u;
            lz2_term R  = combos[k][0] ? c7 : LZ2_TERM_NONE;
            lz2_term wf = combos[k][1] ? c7 : LZ2_TERM_NONE;

            ck(mk_refs(&a, &t, s0, R, wf, v0, s0) == LZ_OK, "E: refs 表");
            ck(lz2_fix(&a, t, &fix) == LZ_E_BAD_REF,
               k == 0u ? "E: (NONE, 真实) ⇒ BAD_REF"
                       : "E: (真实, NONE) ⇒ BAD_REF");
            ck(fix == LZ2_TERM_NONE, "E: *out == NONE");
        }
    }

    /* ================================================================ */
    printf("\n[F 判据与 A / P / F 无关（只由 R 与 wf 决定）]\n");
    /* ================================================================ */
    /* 若哪天有人把 S4 写成"顺手也查查 A 是不是 Sort"之类，本组会**不变**
     * —— 判据的**域**必须是 `{refs[1], refs[2]}` 两个坐标，不是五个。
     * ⇒ 用一个**完全不同的**四元组 (A, P, F) 再跑一遍 ①②③④。 */
    {
        lz2_term A2 = s1;
        lz2_term P2 = c7;
        lz2_term F2 = v0;

        lz2_table t;
        lz2_term fix = 123u;

        ck(mk_refs(&a, &t, A2, LZ2_TERM_NONE, LZ2_TERM_NONE, P2, F2) == LZ_OK,
           "F: refs 表");
        ck(lz2_fix(&a, t, &fix) == LZ_OK, "F: ① 仍 OK");
    }
    {
        lz2_table t;
        lz2_term fix = 123u;

        ck(mk_refs(&a, &t, LZ2_TERM_NONE, LZ2_TERM_NONE, LZ2_TERM_NONE,
                   LZ2_TERM_NONE, LZ2_TERM_NONE) == LZ_OK,
           "F: refs 表（A/P/F 也是 0）");
        /*  `refs[i] == 0` 的表元**能填进去**（`lz2_fill` 只查表句柄与容量？
         *   若它拒绝 0 则这里提前红 —— 那也是**准确的红**：说明"哨兵能不能
         *   存进表"这件事被改过，而 S4 的判据依赖它）。 */
        ck(lz2_fix(&a, t, &fix) == LZ_OK,
           "F: R 与 wf 都是 0 ⇒ OK（**不**因为 A/P/F 是 0 而拒绝）");
    }
    {
        lz2_table t;
        lz2_term fix = 123u;

        ck(mk_refs(&a, &t, LZ2_TERM_NONE, LZ2_TERM_NONE, s0, c7, v0) == LZ_OK,
           "F: refs 表");
        ck(lz2_fix(&a, t, &fix) == LZ_E_BAD_REF,
           "F: ③ 仍 BAD_REF（与 A/P/F 无关）");
    }
    {
        lz2_table t;
        lz2_term fix = 123u;

        ck(mk_refs(&a, &t, c7, c7, LZ2_TERM_NONE, s0, s1) == LZ_OK,
           "F: refs 表");
        ck(lz2_fix(&a, t, &fix) == LZ_E_BAD_REF,
           "F: ④ 仍 BAD_REF（与 A/P/F 无关）");
    }

    /* ================================================================ */
    printf("\n[G S4 在长度检查**之后**：坏的 4/6 元表仍报 BAD_REF]\n");
    /* ================================================================ */
    /* 顺序问题：若 S4 先读表元，而 `refs` 长度不足 ⇒ `lz2_table_get` 会
     * 先报越界 —— 错误码**一样**（BAD_REF），但原因不同。
     * 本组只钉"两者都报 BAD_REF"（对调用者可观察的行为），
     * **不**钉内部顺序（那是实现细节，钉了就是第二份真相）。 */
    {
        lz2_term fv[4];
        lz2_table t;
        lz2_term fix = 123u;

        fv[0] = s0; fv[1] = LZ2_TERM_NONE; fv[2] = s1; fv[3] = v0;
        ck(lz2_table_new(&a, &t) == LZ_OK, "G: 表");
        ck(lz2_fill(&a, &t, fv[0]) == LZ_OK, "G: fill 0");
        ck(lz2_fill(&a, &t, fv[1]) == LZ_OK, "G: fill 1");
        ck(lz2_fill(&a, &t, fv[2]) == LZ_OK, "G: fill 2");
        ck(lz2_fill(&a, &t, fv[3]) == LZ_OK, "G: fill 3");
        ck(lz2_fix(&a, t, &fix) == LZ_E_BAD_REF, "G: 4 元表 ⇒ BAD_REF");
        ck(fix == LZ2_TERM_NONE, "G: *out == NONE");
    }

    /* ================================================================ */
    printf("\n[收尾]\n");
    /* ================================================================ */
    ck(lz2_arena_invariant(&a) == LZ_OK,
       "arena 的不变量仍绿（S4 的拒绝**没**留下孤儿节点 / 半张表）");

    /* ================================================================ */
    printf("\n[违规样例：三种错误实现都必须给出**可区分的错答案**]\n");
    /* ================================================================ */
    {
        lz2_table t;
        lz2_term fix;
        uint32_t n0;
        lz2_term probe = LZ2_TERM_NONE;

        /*  ① 单边哨兵 (R = NONE, wf = Sort 1)：实测 BAD_REF。
         *  "只查 wf"的错误实现会放行 ⇒ 与实测相反。 */
        fix = 123u;
        ck(mk_refs(&a, &t, s0, LZ2_TERM_NONE, s1, v0, s0) == LZ_OK &&
           lz2_fix(&a, t, &fix) == LZ_E_BAD_REF &&
           bad_s4_only_wf((uint32_t)LZ2_TERM_NONE, (uint32_t)s1) == 1 &&
           bad_s4_only_wf((uint32_t)LZ2_TERM_NONE, (uint32_t)s1) !=
           good_s4((uint32_t)LZ2_TERM_NONE, (uint32_t)s1),
           "**变异对照 A（只查 wf）**：该错误实现**接受** (R=NONE, wf=真实项)；"
           "实测是 BAD_REF（判据 ③ 抓它）");

        /*  ② 反向单边 (R = Sort 0, wf = NONE)：实测 BAD_REF。
         *  "只查 R"的错误实现会放行 ⇒ 与实测相反。 */
        fix = 123u;
        ck(mk_refs(&a, &t, s0, s0, LZ2_TERM_NONE, v0, s0) == LZ_OK &&
           lz2_fix(&a, t, &fix) == LZ_E_BAD_REF &&
           bad_s4_only_r((uint32_t)s0, (uint32_t)LZ2_TERM_NONE) == 1 &&
           bad_s4_only_r((uint32_t)s0, (uint32_t)LZ2_TERM_NONE) !=
           good_s4((uint32_t)s0, (uint32_t)LZ2_TERM_NONE),
           "**变异对照 B（只查 R）**：该错误实现**接受** (R=真实项, wf=NONE)；"
           "实测是 BAD_REF（判据 ④ 抓它）");

        /*  ③ 双哨兵的 AUTO 档：实测 OK。把 XOR 读反的错误实现会拒。 */
        {
            lz2_table t2;
            lz2_term fix2 = 123u;

            ck(mk_refs(&a, &t2, s0, LZ2_TERM_NONE, LZ2_TERM_NONE, v0, s0) == LZ_OK &&
               lz2_fix(&a, t2, &fix2) == LZ_OK &&
               good_s4((uint32_t)LZ2_TERM_NONE, (uint32_t)LZ2_TERM_NONE) == 1 &&
               bad_s4_inverted((uint32_t)LZ2_TERM_NONE,
                               (uint32_t)LZ2_TERM_NONE) == 0,
               "**变异对照 C（XOR 写反）**：该错误实现**拒绝**双哨兵（AUTO 档）；"
               "实测是 LZ_OK（判据 ① 抓它）");
        }

        /*  ④ 测量灵敏度：`nterms` 对**真的构造**必须 +1。
         *  否则 C/D 组断言的"nterms 未变"是恒真式（什么都没构造也会"未变"）。 */
        n0 = a.nterms;
        ck(lz2_sort(&a, 42u, &probe) == LZ_OK && a.nterms == n0 + 1u,
           "对照前提：`nterms` 对一次真的构造敏感（+1）⇒「坏形状不进 arena」不是恒真");
    }

    printf("\n=====================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
