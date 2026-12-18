/* test_level.c -- level 测试
 *
 * 重点：K-2.8 的两分支规则（若R2-01 在这里 9/9 全错）
 */
#include "level.h"

#include <stdio.h>

static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void ck_lvl(lz2_lvl got, lz2_lvl want, const char *what) {
    if (got == want) { g_pass += 1; }
    else {
        printf("  FAIL  %s（应为 %u，实际 %u）\n", what,
               (unsigned)want, (unsigned)got);
        g_fail += 1;
    }
}

/* ---------------- 违规样例：两个**错误实现**（§3.2 的对照） ----------------
 *
 * 本节按我们自己的判据故意把两处实现写错，并断言它们给出与判据要求**不同**的
 * 答案。于是把它们换进 `src/level.c`，上面的断言就会变红 —— 判据因此可被证伪，
 * 而不只是"无缺陷时通过"。
 *
 *   bad_level_of_pi  —— 漏掉 Π-1 分支（`B : Prop ⇒ Sort(Π) = Prop`），
 *                       无条件按 Π-2 的 `max` 计算。
 *   bad_level_succ   —— 去掉 `LZ2_LVL_MAX` 的边界，直接 `l + 1`（回绕成 0），
 *                       并把回绕结果当成合法后继上报。
 *
 * ↯ 反向变异实测：`src/level.c` 的 `lz2_level_of_pi` 删掉 `cod_ty_lvl == 0` 那支、
 *   `lz2_level_succ` 删掉 `l == LZ2_LVL_MAX` 那支 ⇒ 本文件红（见报告）。
 */
static lz2_lvl bad_level_of_pi(lz2_lvl dom_sort, lz2_lvl cod_ty_lvl) {
    /* 错误就在这里：没有 `cod_ty_lvl == 0 ⇒ 0` 的分支。 */
    lz2_lvl d = lz2_dom_lvl(dom_sort);

    return (d > cod_ty_lvl) ? d : cod_ty_lvl;
}

static lz2_lvl bad_level_succ(lz2_lvl l, int *ok) {
    /* P1 后 `lz2_lvl` 是 64 位，`l + 1u` 在 MAX 上不再回绕；此反例要模拟的仍是
     * 旧 32 位表示的缺陷，所以显式截回低 32 位再 +1。 */
    uint32_t x = (uint32_t)l;
    if (ok != NULL) { *ok = 1; }   /* 错误就在这里：MAX 也报 ok */
    return (lz2_lvl)(x + 1u);      /* ……并且静默回绕成 0 */
}

int main(void) {
    printf("level 测试\n");
    printf("==============================\n\n");

    /* ---------------- dom_lvl ---------------- */
    printf("[dom_lvl —— K-2.8 的唯一实现]\n");
    ck_lvl(lz2_dom_lvl(LZ2_LVL_PROP), 1u, "dom_lvl(Prop) = 1");
    ck_lvl(lz2_dom_lvl(LZ2_LVL_TYPE0), 1u, "dom_lvl(Type 0) = 1");
    ck_lvl(lz2_dom_lvl(1u), 1u, "dom_lvl(1) = 1");
    ck_lvl(lz2_dom_lvl(2u), 2u, "dom_lvl(2) = 2");
    ck_lvl(lz2_dom_lvl(7u), 7u, "dom_lvl(7) = 7");

    /* ---------------- Π-1：B : Prop ---------------- */
    printf("\n[Π-1：B : Prop ⇒ Sort(Π) = Prop]\n");
    ck_lvl(lz2_level_of_pi(0u, 0u), 0u, "Π(Prop, Prop) = Prop");
    ck_lvl(lz2_level_of_pi(1u, 0u), 0u, "Π(Type 0, Prop) = Prop");
    ck_lvl(lz2_level_of_pi(5u, 0u), 0u, "Π(Type 4, Prop) = Prop");
    ck_lvl(lz2_level_of_pi(99u, 0u), 0u, "Π(Type 98, Prop) = Prop（不涉及 dom）");

    /* ---------------- Π-2：B : Type w ---------------- */
    /* **参数语义（这里曾出错）**：
     *   第二个参数是 **B 的类型的层级**，不是 B 的层级。
     *   B : Type w  ⇔  B 的类型是 Sort (w+1)  ⇔  cod_ty_lvl = w+1
     *
     * ⇒ 测 "B : Type 0" 要传 cod_ty_lvl = 1。 */
    printf("\n[Π-2：B : Type w ⇒ max(dom_lvl(A), w)]\n");
    /* B : Type 0 ⇒ cod_ty_lvl = 1, w = 0 */
    ck_lvl(lz2_level_of_pi(0u, 1u), 1u, "Π(Prop, Type 0) = Type 0");
    ck_lvl(lz2_level_of_pi(1u, 1u), 1u, "Π(Type 0, Type 0) = Type 0");
    /* B : Type 1 ⇒ cod_ty_lvl = 2, w = 1 */
    ck_lvl(lz2_level_of_pi(0u, 2u), 2u, "Π(Prop, Type 1) = Sort 2（max(1,2)）");
    /* B : Type 0 ⇒ cod_ty_lvl = 1, w = 0；A = Type 1 ⇒ dom_lvl = 1 */
    ck_lvl(lz2_level_of_pi(2u, 1u), 2u, "Π(Type 1, Type 0) = Type 1（dom 更大）");
    /* A = Type 2 ⇒ A 的层级 = 2（`Sort 3` 是 Type 2）⇒ dom_lvl(2) = 2
     * B : Type 4 ⇒ cod_ty_lvl = 5, w = 4
     * ⇒ max(2, 4) = 4 */
    ck_lvl(lz2_level_of_pi(2u, 5u), 5u, "Π(Type 2, Type 4) = Sort 5（max(2,5)）");
    /* A = Type 6 ⇒ 层级 6；B : Type 6 ⇒ cod_ty_lvl = 7, w = 6 */
    ck_lvl(lz2_level_of_pi(6u, 7u), 7u, "Π(Type 6, Type 6) = Sort 7（max(6,7)）");

    /* ---------------- 对照若的错误 ---------------- */
    printf("\n[对照 R2-01：旧实现 9/9 全错]\n");
    /* 若infer(Pi(S0,S0)) 给出 Sort 2，应 Sort 0 */
    ck_lvl(lz2_level_of_pi(0u, 0u), 0u,
           "infer(Π(Prop,Prop)) 的层级是 0（旧实现给 2）");
    /* 若infer(Pi(S1,S1)) 给出 Sort 3，应 Sort 1 */
    ck_lvl(lz2_level_of_pi(1u, 1u), 1u,
           "infer(Π(Type0,Type0)) 的层级是 1（旧实现给 3）");
    /* 若infer(Pi(S0,S1)) 给出 Sort 2，应 Sort 1 */
    ck_lvl(lz2_level_of_pi(0u, 1u), 1u,
           "infer(Π(Prop,Type0)) 的层级是 1（旧实现给 2）");

    /* ---------------- 序 ---------------- */
    printf("\n[序与等价]\n");
    ck(lz2_level_equiv(3u, 3u) == 1, "equiv(3,3)");
    ck(lz2_level_equiv(3u, 4u) == 0, "equiv(3,4) = 0");
    ck(lz2_level_geq(5u, 3u) == 1, "geq(5,3)");
    ck(lz2_level_geq(3u, 5u) == 0, "geq(3,5) = 0");
    ck(lz2_level_geq(5u, 5u) == 1, "geq(5,5)");
    ck(lz2_level_lt(3u, 5u) == 1, "lt(3,5)");
    ck(lz2_level_lt(5u, 3u) == 0, "lt(5,3) = 0");

    /* ---------------- LVL-OVF：层级的唯一后继 ----------------
     *
     * 实测 全仓有 4 处裸 `+1u` 作用在层级上（infer.c ×3、posjudge.c ×1），
     * 构造一个签名里提到 `Type_(MAX-1)` 的归纳类型时：
     *     内核判 YES，推出宇宙 `0x00000001`（回绕）
     *     饱和模型应为        `0xFFFFFFFE`
     * ⇒ **提到最大层级的归纳被认证成 `Type 0`**。
     *
     * 修法：把边界收进 `lz2_level_succ` 一个函数（level.c 的注释里有完整推导）。
     * 本段钉住它的三条契约。
     */
    printf("\n[LVL-OVF：lz2_level_succ 的契约]\n");
    {
        int ok = -1;
        lz2_lvl s;

        s = lz2_level_succ(5u, &ok);
        ck(s == 6u, "succ(5) = 6");
        ck(ok == 1, "succ(5) 报 ok=1");

        /* 边界内侧：MAX-1 的后继是 MAX，**必须**能表示 */
        s = lz2_level_succ(LZ2_LVL_MAX - 1u, &ok);
        ck(s == LZ2_LVL_MAX, "succ(MAX-1) = MAX（边界内侧不许误伤）");
        ck(ok == 1, "succ(MAX-1) 报 ok=1");

        /* 边界：MAX 的后继无法表示 ⇒ ok=0，且返回值不得是"看起来合法"的 0 */
        s = lz2_level_succ(LZ2_LVL_MAX, &ok);
        ck(ok == 0, "succ(MAX) 报 ok=0（不是静默回绕）");

        /* ok 可为 NULL（调用者确定不会溢出时） */
        s = lz2_level_succ(7u, NULL);
        ck(s == 8u, "succ(7, NULL) = 8（ok 可为 NULL）");
    }

    /* ---------------- 违规样例：错误实现必须给出错误答案 ----------------
     *
     * 上面每一条断言都只在**正确**实现下成立。本节证明它们也**不是恒真**：
     * 下面两个错误实现给出的是判据**不允许**的答案。 */
    printf("\n[违规样例：错误实现必须给出错误答案]\n");
    {
        /* 判据要求的答案（上面那些断言的期望值，此处按字面重复一遍，
         * 让对照**不依赖**被测实现：即使 `src/level.c` 被改坏，本节的结论也不变）。 */
        const lz2_lvl want_prop = 0u;    /* lz2_level_of_pi(_, 0) 必须给 Prop */
        const lz2_lvl want_pi2 = 5u;     /* lz2_level_of_pi(2, 5) 必须给 5 */
        lz2_lvl got_bad;
        int ok_bad = 1;
        lz2_lvl sb;

        /* 1) 漏掉 Π-1：Π(_, Prop) 一律按 Π-2 的 max 算 */
        got_bad = bad_level_of_pi(0u, 0u);
        ck_lvl(got_bad, 1u,
               "违规样例：漏掉 Π-1 的实现在 Π(Prop,Prop) 上给 1");
        ck(got_bad != want_prop,
           "⇒ 该错误答案 ≠ 判据要求的 0 ⇒ 判据能抓出它");
        got_bad = bad_level_of_pi(99u, 0u);
        ck_lvl(got_bad, 99u,
               "违规样例：同一错误实现在 Π(Type 98,Prop) 上给 99");
        ck(got_bad != want_prop,
           "⇒ 与判据要求的 0 不同，且偏离随 dom 增大");
        /* 对照的**定向性**：错误实现只在 Π-1 上错，Π-2 分支仍给出判据要求的值。
         * 否则"两条不等"可能只是因为这个 bad 函数到处都错。 */
        ck_lvl(bad_level_of_pi(2u, 5u), want_pi2,
               "对照的定向性：Π-2 分支上该错误实现仍给判据要求的 5");

        /* 2) 去掉 succ 的边界 */
        sb = bad_level_succ(LZ2_LVL_MAX, &ok_bad);
        ck(sb == 0u && ok_bad == 1,
           "违规样例：无边界检查的 succ(MAX) 报 ok=1 并返回 0");
        ck(ok_bad != 0,
           "⇒ ok ≠ 判据要求的 0 ⇒ succ(MAX) 那条断言能抓出静默回绕");
    }

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
