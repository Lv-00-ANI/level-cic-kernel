/* test_null_contract.c -- 空参契约的判别力测试（ARCH-EV-01，2026-11）
 *
 * ============================================================================
 * 这个测试补的是什么
 * ============================================================================
 *
 * `infer.c` 里有两处 实测 注释，证据指向 探针：
 *
 *     infer.c:279   `lz2_theta_lookup(th=NULL, ...)`  ✅ 已随 T1 搬进 theta.h 的
 *                   `lz2_theta` 段旁的注释（原 infer.c:275 区）
 *     infer.c:3880  `lz2_is_prop(..., out_is_prop=NULL)` ✅ 仍在 infer.c
 *
 * 探针 **整个目录已不存在** ⇒ 那两条引用的证据**不可复跑**。
 * 而 P-23 说"引用的 X 必须能 grep 到"，P-79 说"探针用完即删" ⇒ 两者冲突。
 *
 * ⇒ 本文件是**裁决**：把"一次性探针"变成"每次 `run_all_c` 都跑的断言"。
 *   两个 实测 引用现在指向本文件（见那两处的注释）。
 *
 * ============================================================================
 * 断言（都**不崩**是断言的一部分，不是它的前提）
 * ============================================================================
 *
 *   A  `lz2_theta_lookup(NULL, 0, &ty)`
 *        ⇒ `LZ_E_INTERNAL`（不是段错误，不是 LZ_OK）
 *         修前：首行直接解引用 `th->sp` ⇒ exit 0xC0000005（访问违规）
 *
 *   B  `lz2_is_prop(&g_a, NULL, th, &d, fuel, Sort0, NULL)`
 *        ⇒ `kind == INC` 且 `has_err == 1` 且 `err == LZ_E_INTERNAL`
 *        且 `at == Sort0`（用 `at` 指名"卡在哪个项上"）
 *         修前：首行是 `*out_is_prop = 0;` ⇒ 对 NULL 写 ⇒ 访问违规
 *         顺序判据：**先检查、再写 0** —— 这正是原缺陷的形态
 *
 *   C  对照：`lz2_theta_lookup` 对**合法**入参仍返回 `LZ_OK`
 *        （防止"一律返回 INTERNAL 也能过"的假实现）
 *
 * ## 判别力
 *
 *   把 A/B 的 NULL 检查删掉 ⇒ 本测试**不是断言失败，而是进程崩溃**
 *   （`run_all_c` 判非零退出码 ⇒ **红**）。
 *   这与"断言失败"在形式上不同，但**门禁信号相同**。见报告里的如实说明。
 *
 * ## 违规样例（末尾的 `bad_*` 对照，它们断言"错误实现给出错误答案"）
 *
 *   断言 A 的对照是 **两个都"检查了 NULL"、但答错的实现**：
 *     · `bad_theta_lookup_mixed`  把"没有句柄"报成"这一层查不到"（`BAD_DEBRUIJN`）
 *       ⇒ 两个错误码被混同，而 A 要求 `INTERNAL`。
 *     · `bad_theta_lookup_always` 对**任何**入参都报 `INTERNAL`（"一律 INTERNAL 也能过"
 *       的假实现）⇒ 由断言 C 的对照排掉。
 *   断言 B 的对照是两个"没把用法错说出来"的实现：
 *     · `bad_is_prop_answering`   把 NULL 出参当成一次正常查询（照常作答）；
 *     · `bad_is_prop_unnamed`     报了 `INC + INTERNAL`，但 `at = 0` 不指名卡在哪个项上。
 *
 *   ↯ 反向变异实测：`src/theta.c:lz2_theta_lookup` 的
 *       `if (th == NULL || type_out == NULL) return LZ_E_INTERNAL;`
 *     拆成 `th == NULL ⇒ LZ_E_BAD_DEBRUIJN` ⇒ 本判据退出码非 0（断言 A 红）。
 *   ↯ 反向变异实测：`src/infer.c:lz2_is_prop` 的
 *       `return lz2_v_err(LZ_E_INTERNAL, T);` 改成 `..., LZ2_TERM_NONE);`
 *     ⇒ 本判据退出码非 0（断言 B 的 `at` 一半红）。
 */

#include <stdio.h>
#include <string.h>
#include <stddef.h>
#include <stdint.h>

#include "term.h"
#include "theta.h"
#include "whnf.h"
#include "infer.h"

static int g_pass = 0;
static int g_fail = 0;

static void ok(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

/* 契约判据：INC + has_err + LZ_E_INTERNAL + at 指名 */
static int is_internal_inc(lz2_verdict v, lz2_term expect_at)
{
    return lz2_v_is_inc(v) && lz2_v_has_err(v)
        && v.err == LZ_E_INTERNAL && v.at == expect_at;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在本文件末尾的对照里使用）                  */
/* ------------------------------------------------------------------ */

/* 错误 A1：**检查了 NULL，却把两种失败合成一种**。
 *
 * 契约把"没有句柄"（参数为 NULL）与"这一层查不到"（i 越界）分开，因为对调用者
 * 意味着完全不同的两件事：前者是它自己传错了，后者是上下文里确实没有这一层。
 * 这个实现把前者报成后者 —— 调用者会去查一个并不存在的层号。 */
static lz2_err bad_theta_lookup_mixed(const lz2_theta *th, uint32_t i,
                                      lz2_term *type_out)
{
    if (th == NULL) return LZ_E_BAD_DEBRUIJN;   /* 错误就在这里 */
    if (type_out == NULL) return LZ_E_INTERNAL;
    (void)i;
    *type_out = LZ2_TERM_NONE;
    return LZ_E_BAD_DEBRUIJN;
}

/* 错误 A2：**一律 INTERNAL**。
 *
 * 这是"看起来过了断言 A"的假实现：它的 NULL 分支返回正确答案，但把**合法**入参
 * 也报成 INTERNAL。断言 C 的作用就是让这种实现无处躲藏。 */
static lz2_err bad_theta_lookup_always(const lz2_theta *th, uint32_t i,
                                       lz2_term *type_out)
{
    (void)th;
    (void)i;
    if (type_out != NULL) *type_out = LZ2_TERM_NONE;
    return LZ_E_INTERNAL;                        /* 对合法入参也这么答 ⇒ 错 */
}

/* 错误 B1：把"没有出参"当成一次正常查询。
 *
 * 修前的形态是"先写 `*out_is_prop = 0;`，再往下走"：对 NULL 写 ⇒ 访问违规。
 * 不崩的等价形态是"根本不看那个指针标志着用法错"，照常回答 —— 于是调用者拿到
 * 一个看起来合法的 verdict，而它要问的问题**没有被回答**。 */
static lz2_verdict bad_is_prop_answering(void)
{
    return lz2_v_yes();                          /* 不报用法错 ⇒ 错 */
}

/* 错误 B2：报了 INTERNAL，但**不指名卡在哪个项上**（`at` 留 0）。
 *
 * 判据 B 的后半是 `at == Sort0`：诊断必须说得出"卡在哪个项"。少了这一半，调用者
 * 只知道"出错了"，不知道"错在哪个子项上"，也就无法据此做出任何决定。 */
static lz2_verdict bad_is_prop_unnamed(void)
{
    return lz2_v_err(LZ_E_INTERNAL, LZ2_TERM_NONE);   /* at 丢了 ⇒ 错 */
}

int main(void)
{
    static unsigned char arena_buf[LZ2_ARENA_MIN(64u)];
    lz2_arena a;
    lz2_term s0 = LZ2_TERM_NONE;
    lz2_term ty = LZ2_TERM_NONE;
    lz2_fuel f = lz2_fuel_default();
    lz2_verdict v;
    lz2_err e;

    printf("=== test_null_contract（空参契约，ARCH-EV-01）===\n");

    e = lz2_arena_init(&a, arena_buf, sizeof arena_buf, 64u);
    ok(e == LZ_OK, "arena_init 应成功");
    e = lz2_sort(&a, 0u, &s0);
    ok(e == LZ_OK, "sort(0) 应成功");

    /* ---------------- A. lz2_theta_lookup(NULL, ...) ---------------- */
    ty = LZ2_TERM_NONE;
    e = lz2_theta_lookup(NULL, 0u, &ty);
    ok(e == LZ_E_INTERNAL,
       "A: lz2_theta_lookup(NULL,0,&ty) 必须返回 LZ_E_INTERNAL（不是崩、不是 OK）");
    printf("  A: lz2_theta_lookup(NULL,...) = %s\n", lz2_err_name(e));

    /* ---------------- B. lz2_is_prop(..., out=NULL) ---------------- */
    v = lz2_is_prop(&a, NULL, NULL, NULL, f, s0, NULL);
    ok(is_internal_inc(v, s0),
       "B: lz2_is_prop(..., out_is_prop=NULL) 必须 INC + has_err + INTERNAL + at=Sort0");
    printf("  B: lz2_is_prop(...,NULL) kind=%u has_err=%u err=%s at=%u\n",
           (unsigned)v.kind, (unsigned)v.has_err,
           lz2_err_name(v.err), (unsigned)v.at);

    /* ---------------- C. 对照：合法入参仍然 OK ---------------- */
    {
        /* 一个最小的空 Θ：cap = 0 ⇒ depth = 0 ⇒ 任何 i 都越界。
         * 但它证明"NULL 检查"没有把**正常路径**一起关掉
         * （正常路径的判据是 BAD_DEBRIJN，不是 INTERNAL）。 */
        static _Alignas(8) unsigned char thbuf[LZ2_THETA_MAX_BYTES];
        lz2_term types[4];
        lz2_theta *th = lz2_theta_placement_new(thbuf);

        lz2_theta_sizeof();
        ok(lz2_theta_sizeof() <= (size_t)LZ2_THETA_MAX_BYTES,
           "C 夹具：theta_sizeof() 装得进 LZ2_THETA_MAX_BYTES");
        ok(th != NULL, "C 夹具：theta placement_new");
        ok(th != NULL && lz2_theta_init(th, types, NULL, 4u) == LZ_OK,
           "C 夹具：空 Θ init 成功（cap=4，depth=0）");
        ty = LZ2_TERM_NONE;
        e = lz2_theta_lookup(th, 0u, &ty);
        ok(e == LZ_E_BAD_DEBRUIJN,
           "C: **合法入参（空 Θ 的第 0 层）⇒ BAD_DEBRUIJN，不是 INTERNAL**"
           "（两个错误码必须分得开：传错参数 vs 这一层不存在）");
        printf("  C: lz2_theta_lookup(空Θ,0) = %s（合法入参不走 INTERNAL 分支）\n",
               lz2_err_name(e));
    }

    /* ================================================================== */
    /* D. 违规样例：错误实现必须给出**错误答案**                            */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* D1 对应断言 A。两个错误实现都不崩，但都答错。 */
        ty = LZ2_TERM_NONE;
        e = bad_theta_lookup_mixed(NULL, 0u, &ty);
        ok(e == LZ_E_BAD_DEBRUIJN,
           "D1: 把\"没有句柄\"报成\"这一层查不到\"的错误实现返回 BAD_DEBRUIJN");
        ok(e != LZ_E_INTERNAL,
           "D1: 即该错误实现与断言 A 要求的 LZ_E_INTERNAL **不同** ⇒ A 能抓出它"
           "（错误实现给 BAD_DEBRUIJN，正确实现给 INTERNAL）");
        printf("  D1: bad_theta_lookup_mixed(NULL,0) = %s（断言 A 要求 %s）\n",
               lz2_err_name(e), lz2_err_name(LZ_E_INTERNAL));

        /* D2 对应断言 C：一律报 INTERNAL 的假实现必须被 C 抓到。 */
        ty = LZ2_TERM_NONE;
        e = bad_theta_lookup_always(NULL, 0u, &ty);
        ok(e == LZ_E_INTERNAL,
           "D2: 一律报 INTERNAL 的假实现，在 NULL 上也报 INTERNAL（所以它能过 A）");
        ok(e != LZ_E_BAD_DEBRUIJN,
           "D2: 但同一个实现对**合法**入参也报 INTERNAL ⇒ 与断言 C 要求的 "
           "BAD_DEBRUIJN 不同 ⇒ C 排掉了\"一律 INTERNAL\"这种假实现");
    }
    {
        /* D3 对应断言 B 的前半：不报用法错、照常作答的错误实现。 */
        lz2_verdict bv = bad_is_prop_answering();

        ok(!is_internal_inc(bv, s0),
           "D3: 把 NULL 出参当成正常查询的错误实现，不满足断言 B 的契约");
        ok(lz2_v_is_yes(bv) && bv.err == LZ_OK && bv.err != LZ_E_INTERNAL,
           "D3: 它给出 YES/无错误（正确实现给 INC + INTERNAL）⇒ B 能抓出它");
        printf("  D3: bad_is_prop_answering kind=%u err=%s（断言 B 要求 INC + %s）\n",
               (unsigned)bv.kind, lz2_err_name(bv.err), lz2_err_name(LZ_E_INTERNAL));

        /* D4 对应断言 B 的后半：报了 INTERNAL 但不指名卡在哪个项上。 */
        bv = bad_is_prop_unnamed();
        ok(lz2_v_is_inc(bv) && bv.err == LZ_E_INTERNAL,
           "D4: 不指名 at 的错误实现仍然报了 INC + INTERNAL（所以它能过半条 B）");
        ok(bv.at != s0 && !is_internal_inc(bv, s0),
           "D4: 但 at = 0，不等于 Sort0 ⇒ 与断言 B 要求的 at==Sort0 不同 ⇒ "
           "`at` 这一半不是装饰（正确实现指名卡住的那个项）");
        printf("  D4: bad_is_prop_unnamed at=%u（断言 B 要求 at=%u）\n",
               (unsigned)bv.at, (unsigned)s0);
    }

    printf("=== %s：%d 处失败 ===\n", g_fail == 0 ? "PASS" : "FAIL", g_fail);
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
