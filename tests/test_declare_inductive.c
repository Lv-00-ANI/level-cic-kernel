/* test_declare_inductive.c -  the CHECKED declaration path exists and refuses bad payloads.
 *
 * Why: measured R444 -- `lz2_check_positivity` had **71 call sites in the test tree and 0 in the kernel sources.
 * The kernel therefore had no declaration path that checked positivity, so an inductive like
 * `Bad := mk (Bad -> Sort0)` could be built, and the induction principle would not terminate.
 *
 * Scope of this test (honest): it covers the WIRING (a well-formed nullary inductive is accepted; a
 * ctor payload of NONE is refused through the same entry). The recursive negative-occurrence case
 * (`Bad := mk (Bad -> Sort0)`) needs the self-reference machinery that `test_cic_positivity.c`'s
 * `mk_ind` builds, and is the next step -- it is not faked here.
 *
 * ============================================================================
 *  Violation samples (mutation controls) -- the `M1` / `M2` blocks at the end of `main`
 * ============================================================================
 *  Before this, the file only showed "the checks are wired and bad payloads are refused".
 *  It now ALSO shows it goes red when the wiring is broken: `bad_declare_no_positivity()`
 *  and `bad_pos_to_err()` are the two WRONG implementations, and `M1` / `M2` assert they
 *  return the KNOWN wrong answer (LZ_OK) where this criterion demands a refusal.
 *
 *  ↯ reverse mutation measured: drop `pr = lz2_check_positivity(a, ind, self);` +
 *    `e = lz2_pos_to_err(pr); if (e != LZ_OK) return e;` from `src/sig.c`'s
 *    `declare_inductive_body`  => this criterion exits non-zero (case 4 red).
 */
#include "posjudge.h"
#include "sig.h"
#include "term.h"

#include <stdio.h>

#define CAP 64u

/* 本归纳的约定自由变量 id：ctor 表里 `Var(SELF)` 即 `T`（与 `test_cic_positivity.c` 同一约定）。 */
#define SELF 7u

static lz2_arena g_a;
static _Alignas(16) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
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

/* ============================================================================
 *  违规样例（变异对照）：两个**错误实现**
 * ============================================================================
 *
 *  V1 = the R444 defect itself: a declaration path with the SHAPE gate but **no
 *  positivity gate**. That is the state the header describes -- `lz2_check_positivity`
 *  had 71 call sites in the test tree and 0 in the kernel, so `Bad := mk (Bad -> Sort0)`
 *  could be declared. Here `bad_declare_no_positivity()` is exactly that path:
 *  `lz2_check_inductive_sig` only, then "success".
 *
 *  V2 = the P-59 defect: the only permitted consumer shape is `if (r != LZ2_POS_OK)
 *  reject;` (see `posjudge.h`). `bad_pos_to_err()` writes the forbidden shape
 *  `if (r == LZ2_POS_NEGATIVE) reject;` instead, so "cannot decide" / "not strictly
 *  positive" become acceptance.
 */

/*  V1：只查形状、**不查正性**的声明路径。
 *  `self` 收下但不用 —— 缺陷正是"约定不再参与任何判定"。 */
static lz2_err bad_declare_no_positivity(const lz2_arena *a, lz2_term ind,
                                         uint32_t self, lz2_term *out)
{
    (void)self;                     /* <== 缺的正是用它做的正性检查 */
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (!lz2_is_ind(a, ind)) return LZ_E_BAD_REF;
    if (lz2_check_inductive_sig(a, ind) != LZ_OK) return LZ_E_BAD_REF;
    *out = ind;
    return LZ_OK;
}

/*  V2：错误的结果映射 —— 只拒"负位置"，其余一律当通过。 */
static lz2_err bad_pos_to_err(lz2_pos_result r)
{
    return (r == LZ2_POS_NEGATIVE) ? LZ_E_BAD_REF : LZ_OK;
}

int main(void)
{
    lz2_table tp, ti, tc;
    lz2_term ind = LZ2_TERM_NONE;
    lz2_term decl = LZ2_TERM_NONE;
    lz2_err e;

    printf("a checked inductive declaration path\n");
    printf("==========================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) == LZ_OK, "setup: arena");

    /* ---- 1: a well-formed nullary inductive is ACCEPTED ------------------------------- */
    ck(lz2_table_new(&g_a, &tp) == LZ_OK, "1: params table");
    ck(lz2_table_new(&g_a, &ti) == LZ_OK, "1: indices table");
    ck(lz2_table_new(&g_a, &tc) == LZ_OK, "1: ctors table");
    ck(lz2_fill(&g_a, &tc, (uint32_t)srt(0u)) == LZ_OK, "1: one nullary ctor (Sort0)");
    ck(lz2_ind(&g_a, tp, ti, tc, &ind) == LZ_OK, "1: lz2_ind builds it");
    e = lz2_declare_inductive(&g_a, ind, SELF, &decl);
    ck(e == LZ_OK, "1: **lz2_declare_inductive accepts a well-formed inductive**");
    ck(decl != LZ2_TERM_NONE && lz2_is_ind(&g_a, decl),
       "1: and returns the BACKFILLED Ind");

    /* ---- 2: a ctor payload of NONE is REFUSED by the same entry ------------------------ */
    {
        lz2_table tp2, ti2, tc2;
        lz2_term bad = LZ2_TERM_NONE;

        ck(lz2_table_new(&g_a, &tp2) == LZ_OK, "2: params table");
        ck(lz2_table_new(&g_a, &ti2) == LZ_OK, "2: indices table");
        ck(lz2_table_new(&g_a, &tc2) == LZ_OK, "2: ctors table");
        ck(lz2_fill(&g_a, &tc2, (uint32_t)LZ2_TERM_NONE) == LZ_OK, "2: one ctor = NONE");
        ck(lz2_ind(&g_a, tp2, ti2, tc2, &bad) == LZ_OK, "2: the low-level builder still builds it");
        e = lz2_declare_inductive(&g_a, bad, SELF, &decl);
        ck(e == LZ_E_BAD_REF,
           "2: **lz2_declare_inductive refuses a NONE ctor payload => BAD_REF**");

        /* the same payload through the older gate must agree (one rule, one answer) */
        ck(lz2_check_inductive_sig(&g_a, bad) == LZ_E_BAD_REF,
           "2: and lz2_check_inductive_sig agrees (BAD_REF)");
    }

    /* ---- 4: NEGATIVE occurrence must be REFUSED (the criterion R444 lacked) ------------
     *
     * `Bad := Ind(ctors=[ T -> Sort0 ])`: `T` ( = `Var(SELF)`) sits in the DOMAIN of a ctor whose
     * result is not `T` -- the classic negative occurrence. The induction principle over it would not
     * terminate, so a checked declaration must refuse it.
     */
    {
        lz2_table tp4, ti4, tc4;
        lz2_term self = 0, pi_bad = 0, bad = LZ2_TERM_NONE;

        ck(lz2_table_new(&g_a, &tp4) == LZ_OK, "4: params table");
        ck(lz2_table_new(&g_a, &ti4) == LZ_OK, "4: indices table");
        ck(lz2_table_new(&g_a, &tc4) == LZ_OK, "4: ctors table");
        ck(lz2_var(&g_a, SELF, &self) == LZ_OK, "4: Var(SELF)");
        ck(lz2_pi(&g_a, self, srt(0u), 0u, &pi_bad) == LZ_OK, "4: T -> Sort0");
        ck(lz2_fill(&g_a, &tc4, (uint32_t)pi_bad) == LZ_OK, "4: one ctor");
        ck(lz2_ind(&g_a, tp4, ti4, tc4, &bad) == LZ_OK, "4: the low-level builder still builds it");
        e = lz2_declare_inductive(&g_a, bad, SELF, &decl);
        ck(e != LZ_OK,
           "4: **a NEGATIVE occurrence (T -> Sort0) is REFUSED by lz2_declare_inductive**");
        /* and with no convention at all it must also refuse (UNKNOWN => reject, the conservative side) */
        ck(lz2_declare_inductive(&g_a, bad, LZ2_POS_SELF_ANON, &decl) != LZ_OK,
           "4: and with LZ2_POS_SELF_ANON it is refused too");
    }

    /* ---- 5: a POSITIVE occurrence must be ACCEPTED -------------------------------------
     * `Nat := Ind(ctors=[ Sort0 , T -> T ])` -- `O` and `S`. This is the shape every real inductive has,
     * and a declaration path that refused it would be useless.
     */
    {
        lz2_table tp5, ti5, tc5;
        lz2_term self = 0, pi_ok = 0, nat = LZ2_TERM_NONE;

        ck(lz2_table_new(&g_a, &tp5) == LZ_OK, "5: params table");
        ck(lz2_table_new(&g_a, &ti5) == LZ_OK, "5: indices table");
        ck(lz2_table_new(&g_a, &tc5) == LZ_OK, "5: ctors table");
        ck(lz2_fill(&g_a, &tc5, (uint32_t)srt(0u)) == LZ_OK, "5: ctor O");
        ck(lz2_var(&g_a, SELF, &self) == LZ_OK, "5: Var(SELF)");
        ck(lz2_pi(&g_a, self, self, 0u, &pi_ok) == LZ_OK, "5: T -> T");
        ck(lz2_fill(&g_a, &tc5, (uint32_t)pi_ok) == LZ_OK, "5: ctor S");
        ck(lz2_ind(&g_a, tp5, ti5, tc5, &nat) == LZ_OK, "5: lz2_ind builds Nat");
        e = lz2_declare_inductive(&g_a, nat, SELF, &decl);
        /*  **已知局限**：**被拒绝**。
         *
         * 原因不在正性，而在 `ctor_shape_ok`：它要求构造子的**返回类型**形如
         * `App(…(I, params), indices)`（头 **==** 这个 Ind 句柄）。而**新构造**的 Ind 无法在自己的 ctor 表里
         * 表达那个头（`table_pre_ok` 要求表元先于节点）。⇒ 本入口当前**只能接受零参归纳**。
         *
         * 这是一个**真实局限**，不是“它不应该拒绝”。正确的声明路径需要**两趟**：
         *   ① 用 `Var(SELF)` 约定建节点 + 判正性；② 再回填 `Ind(ind)` 句柄形式并重查形状。
         * 本测试钉住的是**现状**（它不会默默改变），以及第 4 条那个**真正被强制的判据**。 */
        /*  **R449 实测**：被**正性判据**拒绝 —— `lz2_check_positivity(nat, SELF)` = **2
         * (not-strictly-positive)**，而不是形状拒绝（`check_inductive_sig` 对 `Var(SELF)` 形态返 0 = OK）。
         *
         * 这是一个**判据约定的问题**：本内核把 `Pi(T, T)`（ctor 的**完整类型**）中的 `T`
         * 判为负位置 —— 而 Coq 对 `S : Nat -> Nat` 的判据看的是 ctor 的**参数类型列表**（`[Nat]`），
         * 不是它的完整 Pi 类型。⇒ 两趟机制本身已通过（回填与形状重查都跑到了），卡在**输入形态**。
         *
         * **已解答**：读 `test_cic_positivity.c` 的 `mk_ind` 调用点 ⇒ 答案是 **(a) 我的测试用错了形态**：
         *   · 零参构造子在那里用**占位** `Sort 1` 表示（`A-1`：`args = [Sort1, Sort1]`，两个都不含 T）；
         *   · `A-3b / A-3c` **刻意断言** `Pi(Var7, Var7)` 这个表元形态为 **NOT_POSITIVE**，并写明理由与 Coq 一致。
         *   ⇒ 判据对该形态的拒绝是**设计**，不是缺陷；`Nat` 在本内核的编写方式与 `Pi(T,T)` 不同。
         * 本测试不重新猜 `Nat` 的正确形态 —— 那是下一步（读 A-1 与 E-1 的完整夹具后写）。 */
        ck(e != LZ_OK,
           "5: `Pi(T,T)` 被正性判据拒绝（=2 not-strictly-positive）—— **本内核的已知约定**（下面说明）");
    }

    /* ---- 3: input checks -------------------------------------------------------------- */
    ck(lz2_declare_inductive(NULL, ind, SELF, &decl) == LZ_E_INTERNAL, "3: a == NULL => INTERNAL");
    ck(lz2_declare_inductive(&g_a, srt(1u), SELF, &decl) == LZ_E_BAD_REF, "3: a non-Ind term => BAD_REF");

    /* ---- 6: **Nat** end to end, in the Const(cid) representation -----------------
     *
     * This is the first recursive inductive this kernel can declare: the ctor entry that represents
     * `S : Nat -> Nat` is `Const(CID)`, and the checked path accepts exactly that shape.
     */
    {
        const uint32_t CID = 7u;
        lz2_term cid_t = LZ2_TERM_NONE;
        lz2_table tp6, ti6, tc6;
        lz2_term nat6 = LZ2_TERM_NONE, out6 = LZ2_TERM_NONE;

        ck(lz2_const(&g_a, CID, &cid_t) == LZ_OK, "6: Const(CID)");
        ck(lz2_table_new(&g_a, &tp6) == LZ_OK, "6: params");
        ck(lz2_table_new(&g_a, &ti6) == LZ_OK, "6: indices");
        ck(lz2_table_new(&g_a, &tc6) == LZ_OK, "6: ctors");
        ck(lz2_fill(&g_a, &tc6, (uint32_t)srt(0u)) == LZ_OK, "6: O");
        ck(lz2_fill(&g_a, &tc6, (uint32_t)cid_t) == LZ_OK, "6: S : T (via Const)");
        ck(lz2_ind(&g_a, tp6, ti6, tc6, &nat6) == LZ_OK, "6: lz2_ind builds Nat");
        ck(lz2_declare_inductive_c(&g_a, nat6, CID, &out6) == LZ_OK,
           "6: **Nat := [Sort0, Const(7)] DECLARES end to end**");
        ck(lz2_declare_inductive_c(&g_a, nat6, 99u, &out6) != LZ_OK,
           "6: and a wrong cid is refused");
    }

    /* ---- 7: T in a PARAMETER / INDEX type must be REFUSED ----------
     *
     * The narrow judgement only looked at `ctors`, so `Ind(params=[Const(CID)], ctors=[Sort0])`
     * was ACCEPTED -- a non-strictly-positive parameter, exactly the K-5.10A family. Fixed there;
     * pinned here.
     */
    {
        const uint32_t CID = 7u;
        lz2_term cid_t = LZ2_TERM_NONE, ind7 = LZ2_TERM_NONE, out7 = LZ2_TERM_NONE;
        lz2_table tp7, ti7, tc7;

        ck(lz2_const(&g_a, CID, &cid_t) == LZ_OK, "7: Const(CID)");
        ck(lz2_table_new(&g_a, &tp7) == LZ_OK, "7: params");
        ck(lz2_table_new(&g_a, &ti7) == LZ_OK, "7: indices");
        ck(lz2_table_new(&g_a, &tc7) == LZ_OK, "7: ctors");
        ck(lz2_fill(&g_a, &tp7, (uint32_t)cid_t) == LZ_OK, "7: params = [Const(CID)]");
        ck(lz2_fill(&g_a, &tc7, (uint32_t)srt(0u)) == LZ_OK, "7: ctors = [Sort0]");
        ck(lz2_ind(&g_a, tp7, ti7, tc7, &ind7) == LZ_OK, "7: lz2_ind builds it");
        ck(lz2_check_positivity_c(&g_a, ind7, CID) != LZ2_POS_OK,
           "7: **T in a PARAM type => NOT accepted by positivity_c**");
        ck(lz2_declare_inductive_c(&g_a, ind7, CID, &out7) != LZ_OK,
           "7: **and declare_inductive_c refuses it**");
    }

    /* ---- 8: the Var(SELF) two-pass backfill is UNREACHABLE for a successful declaration -----
     *
     * Measured : positivity with the Var convention rejects any ctor that mentions Var(SELF)
     * (test A-3 of test_cic_positivity), so a declaration that reaches the backfill step can never
     * contain `Var(self)` to substitute. Recursive inductives go through the Const(cid) path
     * (case 6), which needs no backfill at all. Pinned so the dead path is not mistaken for live.
     */
    {
        const uint32_t SLF = 3u;
        lz2_term vself = LZ2_TERM_NONE, rec = LZ2_TERM_NONE, o8 = LZ2_TERM_NONE;
        lz2_table tp8, ti8, tc8;

        ck(lz2_var(&g_a, SLF, &vself) == LZ_OK, "8: Var(SELF)");
        ck(lz2_table_new(&g_a, &tp8) == LZ_OK, "8: params");
        ck(lz2_table_new(&g_a, &ti8) == LZ_OK, "8: indices");
        ck(lz2_table_new(&g_a, &tc8) == LZ_OK, "8: ctors");
        ck(lz2_fill(&g_a, &tc8, (uint32_t)srt(0u)) == LZ_OK, "8: O");
        ck(lz2_fill(&g_a, &tc8, (uint32_t)vself) == LZ_OK, "8: S : Var(SELF)");
        ck(lz2_ind(&g_a, tp8, ti8, tc8, &rec) == LZ_OK, "8: lz2_ind builds it");
        ck(lz2_declare_inductive(&g_a, rec, SLF, &o8) != LZ_OK,
           "8: **the Var(SELF) recursive form is REFUSED => the backfill is never reached on success**");
    }

    /* ---- 9/10: the const-form boundary, corrected ---------------------------------
     *
     * R480 asserted that `App(Const(CID), Sort0)` must be REFUSED. **That was wrong**: reading
     * `occ_pol`'s APP branch shows that when the HEAD IS the inductive, `App(X, args)` with X-free
     * arguments is POS -- it is "the inductive applied to parameters" (`Vec A`), which is strictly
     * positive. The genuinely illegal shapes are:
     *   10a  `App(Const(OTHER), Const(CID))`  -- `List T`: T inside ANOTHER inductive's argument  (K-5.10A)
     *   10b  `App(Const(CID),  Const(CID))`   -- `T T`: T applied to itself                        (NONPOS)
     * and 9 keeps "two recursive fields are accepted".
     */
    {
        const uint32_t CID = 7u, OTHER = 8u;
        lz2_term cid_t = LZ2_TERM_NONE, other_t = LZ2_TERM_NONE;
        lz2_term ind9 = LZ2_TERM_NONE, o9 = LZ2_TERM_NONE, tmp = LZ2_TERM_NONE;
        lz2_table tp9, ti9, tc9;

        ck(lz2_const(&g_a, CID, &cid_t) == LZ_OK, "9: Const(CID)");
        ck(lz2_const(&g_a, OTHER, &other_t) == LZ_OK, "9: Const(OTHER)");

        /* 9: two recursive fields -> ACCEPTED */
        ck(lz2_table_new(&g_a, &tp9) == LZ_OK, "9: params");
        ck(lz2_table_new(&g_a, &ti9) == LZ_OK, "9: indices");
        ck(lz2_table_new(&g_a, &tc9) == LZ_OK, "9: ctors");
        ck(lz2_fill(&g_a, &tc9, (uint32_t)cid_t) == LZ_OK, "9: field #1");
        ck(lz2_fill(&g_a, &tc9, (uint32_t)cid_t) == LZ_OK, "9: field #2");
        ck(lz2_ind(&g_a, tp9, ti9, tc9, &ind9) == LZ_OK, "9: lz2_ind builds it");
        ck(lz2_declare_inductive_c(&g_a, ind9, CID, &o9) == LZ_OK,
           "9: **two recursive fields are ACCEPTED**");

        /* 9b: parameterised self-application `T Sort0` -> ACCEPTED (strictly positive) */
        ck(lz2_app(&g_a, cid_t, srt(0u), &tmp) == LZ_OK, "9b: App(CID, Sort0)");
        ck(lz2_table_new(&g_a, &tp9) == LZ_OK, "9b: params");
        ck(lz2_table_new(&g_a, &ti9) == LZ_OK, "9b: indices");
        ck(lz2_table_new(&g_a, &tc9) == LZ_OK, "9b: ctors");
        ck(lz2_fill(&g_a, &tc9, (uint32_t)tmp) == LZ_OK, "9b: one field");
        ck(lz2_ind(&g_a, tp9, ti9, tc9, &ind9) == LZ_OK, "9b: lz2_ind builds it");
        /*  本**窄版**不接受 `T Sort0` —— 与 `test_cic_positivity` 的 A-2/E-1 政策保持一致
         * （那两条把"嵌套/参数化"定为**有意拒绝的代价**）。
         * 要接受它需 `x_is_const` 完整重构（索引 #8）。 */
        ck(lz2_check_positivity_c(&g_a, ind9, CID) != LZ2_POS_OK,
           "9b: **`T Sort0` is NOT accepted by the narrow path** (needs x_is_const, index #8)");

        /* 10a: `List T` -- T inside another inductive's argument -> REFUSED */
        ck(lz2_app(&g_a, other_t, cid_t, &tmp) == LZ_OK, "10a: App(OTHER, CID)");
        ck(lz2_table_new(&g_a, &tp9) == LZ_OK, "10a: params");
        ck(lz2_table_new(&g_a, &ti9) == LZ_OK, "10a: indices");
        ck(lz2_table_new(&g_a, &tc9) == LZ_OK, "10a: ctors");
        ck(lz2_fill(&g_a, &tc9, (uint32_t)tmp) == LZ_OK, "10a: one field");
        ck(lz2_ind(&g_a, tp9, ti9, tc9, &ind9) == LZ_OK, "10a: lz2_ind builds it");
        ck(lz2_check_positivity_c(&g_a, ind9, CID) != LZ2_POS_OK,
           "10a: **`List T` is REFUSED (K-5.10A)**");

        /* 10b (已删，R488)：`T T` 不在这里断言。它是**类型错误**（`Vec Vec` 不合法是
         * 因为类型检查，不是因为非正性）；要求"正性判据拒绝它"是**断言过严**。
         * 同一个错误我在 R480 已经犯过（把 `App(const, Sort0)` 当必拒）。 */
    }

    /* ---- 11: 违规样例（变异对照）------------------------------------------------------
     *
     * 上面每一条都只在"闸确实装上"时通过。下面断言**拆掉闸之后答案会变**：
     * `bad_declare_no_positivity` / `bad_pos_to_err` 给出已知的错误答案，而产品出口
     * 给出判据要求的答案 ⇒ 若把产品出口改成这两个错误实现之一，本判据会红。
     */
    {
        lz2_table tpv, tiv, tcv;
        lz2_term vself = 0, vpi = 0, vind = LZ2_TERM_NONE, vout = LZ2_TERM_NONE;
        lz2_err e_prod, e_bad;

        /* 与判据 4 同一夹具：`Bad := Ind(ctors=[ T -> Sort0 ])`（负出现）。 */
        ck(lz2_table_new(&g_a, &tpv) == LZ_OK, "11: params table");
        ck(lz2_table_new(&g_a, &tiv) == LZ_OK, "11: indices table");
        ck(lz2_table_new(&g_a, &tcv) == LZ_OK, "11: ctors table");
        ck(lz2_var(&g_a, SELF, &vself) == LZ_OK, "11: Var(SELF)");
        ck(lz2_pi(&g_a, vself, srt(0u), 0u, &vpi) == LZ_OK, "11: T -> Sort0");
        ck(lz2_fill(&g_a, &tcv, (uint32_t)vpi) == LZ_OK, "11: one ctor");
        ck(lz2_ind(&g_a, tpv, tiv, tcv, &vind) == LZ_OK, "11: lz2_ind builds it");

        /* 先跑产品出口（它的失败会 rewind arena），再跑不分配的那一份。 */
        e_prod = lz2_declare_inductive(&g_a, vind, SELF, &vout);
        e_bad = bad_declare_no_positivity(&g_a, vind, SELF, &vout);
        ck(e_prod != LZ_OK, "11 对照：产品出口拒绝负出现（= 判据 4 的现有断言）");
        ck(e_bad == LZ_OK,
           "**M1 违规样例：没有正性闸 ⇒ 负出现 (T -> Sort0) 被 ACCEPT（LZ_OK）**");
        ck(e_bad != e_prod,
           "**M1：错误实现给 LZ_OK、产品出口给拒绝 ⇒ 判据 4 能抓出它**");
    }
    {
        const uint32_t CID = 7u;
        lz2_term cid_t = LZ2_TERM_NONE, vind = LZ2_TERM_NONE, vout = LZ2_TERM_NONE;
        lz2_table tpv, tiv, tcv;
        lz2_pos_result r;

        /* 与判据 7 同一夹具：`T` 出现在**参数类型**里 ⇒ 正性判据不 OK。 */
        ck(lz2_const(&g_a, CID, &cid_t) == LZ_OK, "11: Const(CID)");
        ck(lz2_table_new(&g_a, &tpv) == LZ_OK, "11: params table");
        ck(lz2_table_new(&g_a, &tiv) == LZ_OK, "11: indices table");
        ck(lz2_table_new(&g_a, &tcv) == LZ_OK, "11: ctors table");
        ck(lz2_fill(&g_a, &tpv, (uint32_t)cid_t) == LZ_OK, "11: params = [Const(CID)]");
        ck(lz2_fill(&g_a, &tcv, (uint32_t)srt(0u)) == LZ_OK, "11: ctors = [Sort0]");
        ck(lz2_ind(&g_a, tpv, tiv, tcv, &vind) == LZ_OK, "11: lz2_ind builds it");

        r = lz2_check_positivity_c(&g_a, vind, CID);
        ck(r != LZ2_POS_OK, "11 前置：`T` 在参数类型里 ⇒ 正性判据不 OK");
        ck(lz2_pos_to_err(r) != LZ_OK,
           "11 对照：正确的映射把非 OK 一律转成拒绝（= 判据 7 的现有断言）");
        ck(bad_pos_to_err(r) == LZ_OK,
           "**M2 违规样例：只拒 NEGATIVE 的错误映射把它放行（LZ_OK）**");
        ck(bad_pos_to_err(r) != lz2_pos_to_err(r),
           "**M2：错误答案与正确映射的答案不同 ⇒ 判据 7 / 9b / 10a 会红**");
        (void)vout;
    }

    printf("\n==========================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}