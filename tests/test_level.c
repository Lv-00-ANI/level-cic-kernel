/* LevelZero 内核 v2 · level 测试
 *
 * 重点：K-2.8 的两分支规则（旧实现 R2-01 在这里 9/9 全错）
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

int main(void) {
    printf("LevelZero 内核 v2 · level 测试\n");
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

    /* ---------------- 对照旧实现的错误 ---------------- */
    printf("\n[对照 R2-01：旧实现 9/9 全错]\n");
    /* 旧实现 infer(Pi(S0,S0)) 给出 Sort 2，应 Sort 0 */
    ck_lvl(lz2_level_of_pi(0u, 0u), 0u,
           "infer(Π(Prop,Prop)) 的层级是 0（旧实现给 2）");
    /* 旧实现 infer(Pi(S1,S1)) 给出 Sort 3，应 Sort 1 */
    ck_lvl(lz2_level_of_pi(1u, 1u), 1u,
           "infer(Π(Type0,Type0)) 的层级是 1（旧实现给 3）");
    /* 旧实现 infer(Pi(S0,S1)) 给出 Sort 2，应 Sort 1 */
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
     * `[实测，改前]` 全仓有 4 处裸 `+1u` 作用在层级上（infer.c ×3、posjudge.c ×1），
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

    printf("\n==============================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
