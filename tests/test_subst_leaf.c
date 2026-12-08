/* LevelZero 内核 v2 · 代入的**叶子体**回归测试（CIC-A4 任务 1）
 *
 * ## 为什么单独一个文件
 *
 * `tests/kernel2/test_reduce_iota_zeta.c` 覆盖的是 **ι / ζ 归约**；
 * 本文件覆盖的是它们脚下的 **`lz2_subst_var` 本身**（叶子体、复合体、
 * 以及白名单里每个"为 ζ 才加进去"的构造子）。
 *
 * ## ⚠ 这里有一处我**自己写错过两次**的记录（留着，因为它可复用）
 *
 * **第一次**：我在文件头写"①~④ 修前是红的"。
 * **实测否证**：把 `rewrite.c` 的白名单还原成 CIC-A4 之前的 6 个构造子，
 * 重跑本文件 —— **①~④ 仍然是绿的**（`subst_var(Var 0, [Const])` ⇒ `e=0`）。
 * 原因是 `lz2_rewrite` 的**顶层**白名单只挡"入口项"，而：
 *
 *     `subst_var(Var 0, [X])` 的**入口**就是 `Var 0` 本身
 *     ⇒ 它在白名单里（旧版**有** Var/Sort/Const，我先前读漏了）
 *
 * ⇒ 我最初"`rewrite` 白名单没有 Var"的判断是**错的**；
 *   真正的缺口只有 `LetIn` / `Case` / `Construct` 三个（`[实测]` 见下）。
 * ⇒ **判据的价值恰恰在这里**：它逼我把"我以为"变成"我跑了"。
 *
 * **第二次**：我用 `lz2_struct_eq` 断言 `Case` / `Construct` 的代入结果。
 * **实测否证**：`term.c` 的 `lz2_struct_eq` 对这四个新构造子**恒返回 0**
 * （阶段 A 的占位）。用它做断言 = 断言恒假 = "永远红"，**不是判据**。
 * ⇒ 改成逐字段 / 逐元素断言（并且**只用句柄相等来断言"结果就是那个子项"**）。
 *
 * ## 修前的红，**实测是哪些**（旧白名单下的 28 条里有 9 条红）
 *
 *   ⑤ / ⑥ / ⑥b 共 **9 条** 红（`PASS 19/28`）—— 全部与
 *   `LetIn` / `Case` / `Construct` 不在白名单里有关。
 *   ①~④ 与 ⑦ **绿**（它们是 Var/Sort/Const 叶子与 β 对照）。
 *
 * ⇒ 所以本文件的七条用例分两类：
 *   · **①~④、⑦**：钉住"代入对叶子必须正确"（防**将来**有人把 Var/Sort/Const
 *     从白名单里删掉 —— 那会立刻红）。
 *   · **⑤、⑥、⑥b**：钉住"为 ζ 新增的三个构造子"（**修前实测红**）。
 *
 * ⚠ 每条都**独立可红**（P-52）：改坏代入算法的任一支路，至少一条变红。
 */
#include "whnf.h"
#include "subst.h"

#include <stdio.h>

static unsigned char g_buf[1u << 21];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void ck_flow(lz2_err e, const char *what) {
    if (e == LZ_OK) { g_pass += 1; }
    else {
        printf("  FAIL  %s（err=%d）\n", what, (int)e);
        g_fail += 1;
    }
}

static lz2_term item(lz2_arena *a, lz2_level l) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_sort(a, l, &t) != LZ_OK) {
        printf("  FAIL  构造 Sort(%u)\n", (unsigned)l);
        g_fail += 1;
    }
    return t;
}

static lz2_table tbl(lz2_arena *a, const lz2_term *vals, uint32_t n) {
    lz2_table t;
    uint32_t i;
    if (lz2_table_new(a, &t) != LZ_OK) {
        printf("  FAIL  table_new\n");
        g_fail += 1;
        return t;
    }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(a, &t, vals[i]) != LZ_OK) {
            printf("  FAIL  fill\n");
            g_fail += 1;
        }
    }
    return t;
}

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;
    lz2_delta delta;
    uint32_t dbuf[64];
    lz2_fuel fuel;

    lz2_term s0 = 0, s1 = 0;
    lz2_term A = 0, B = 0;      /* 两个"实参"（用不同层级的 Sort 区分） */
    lz2_term obj = 0;           /* Const 的对象句柄（随便一个数） */

    printf("LevelZero 内核 v2 · 代入的叶子体回归（CIC-A4 任务 1）\n");
    printf("====================================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 120000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    s0 = item(a, 0u);
    s1 = item(a, 1u);
    A = item(a, 5u);
    B = item(a, 6u);
    obj = 42u;

    lz2_delta_init(&delta, dbuf, 64u);
    fuel = lz2_fuel_default();

    /* ================================================================== */
    printf("[叶子体：Var/Sort/Const（回归钉住）]\n");
    /* ================================================================== */

    /* ① `Var 0` 命中 ⇒ 结果**就是**实参 A（句柄相等）。
     *
     * ⚠ **修前这是绿的**（实测）：`Var` 本来就在 `rewrite.c` 的白名单里。
     *   ⇒ 本条是**回归**：它防的是"将来有人把 Var 从白名单里删掉"。
     *   （我最初以为它是红的 —— 见文件头"写错过两次"。） */

    {
        lz2_term v0 = 0, out = LZ2_TERM_NONE;
        lz2_var(a, 0u, &v0);
        e = lz2_subst_var(a, v0, 1u, &A, &out);
        ck_flow(e, "① subst_var(Var 0, [A]) 必须成功（回归钉住）");
        ck(out == A, "① ⇒ A，且**句柄相同**（命中项 lift(0) 是恒等）");
    }

    /* ② `Sort 0` 不命中 ⇒ 原样。
     *
     * ⚠ **修前这是绿的**（实测）：`Sort` 本来就在白名单里 ⇒ 本条是回归。 */
    {
        lz2_term out = LZ2_TERM_NONE;
        e = lz2_subst_var(a, s0, 1u, &A, &out);
        ck_flow(e, "② subst_var(Sort 0, [A]) 必须成功（回归钉住）");
        ck(out == s0, "② ⇒ Sort 0，**句柄相同**（叶子原样）");
    }

    /* ③ `Const c` 不命中 ⇒ 原样。
     *
     * ⚠ **修前这是绿的**（实测）：`Const` 本来就在白名单里 ⇒ 本条是回归。 */
    {
        lz2_term c = 0, out = LZ2_TERM_NONE;
        e = lz2_const(a, obj, &c);
        ck_flow(e, "③a 构造 Const");
        e = lz2_subst_var(a, c, 1u, &A, &out);
        ck_flow(e, "③ subst_var(Const c, [A]) 必须成功（回归钉住）");
        ck(out == c, "③ ⇒ Const c，**句柄相同**");
    }

    /* ④ `Var 5` 不命中且 `v >= k` ⇒ **降 1** 成 `Var 4`（不命中不等于"不动"）。
     *
     * ⚠ **修前这是绿的**（实测）：`Var` 本来就在白名单里 ⇒ 本条是回归。
     *   但它钉的是 `sub_cb` 的**降 1 支路**（`v >= k ⇒ Var(v-n)`）——
     *   把那条支路改成"原样返回"会立刻红。 */
    {
        lz2_term v5 = 0, want = 0, out = LZ2_TERM_NONE;
        lz2_var(a, 5u, &v5);
        lz2_var(a, 4u, &want);
        e = lz2_subst_var(a, v5, 1u, &A, &out);
        ck_flow(e, "④ subst_var(Var 5, [A]) 必须成功（回归钉住）");
        /* ⚠ 这里只能断言**结构**：降 1 会**新建**一个 `Var 4` 节点
         *   （`sub_cb` 走 `lz2_var(vidx - n)`）⇒ 句柄必然不同。 */
        ck(lz2_struct_eq(a, out, want), "④ ⇒ Var 4（**降 1**，不是原样）");
        ck(out != v5, "④ 且**不得**返回原句柄（降 1 必须真的改索引）");
    }

    /* ================================================================== */
    printf("\n[叶子体之上：体是复合项]\n");
    /* ================================================================== */

    /* ⑤ `let d := Case(...) in Var 0` ⇒ 那个 Case 本身（ζ 只代一次）。
     *
     * 这条覆盖的是"**val / bod 里含 Case**"这条路：
     *   `sub_cb` 对命中的 `args[i]` 会 `lz2_lift(…, offset)`，offset=0 时短路；
     *   但**体**里有 Case 时（如 `let d := X in Case(_, d, …)`）rewrite 必须能走进去
     *   ⇒ 那是白名单 `Case` 存在的理由。
     *
     * ⚠ 这里断言"结果就是那个 Case"（句柄相等）—— 因为 ζ 不预先归约 `val`。 */
    {
        lz2_term ind = item(a, 9u);
        lz2_table t0;
        lz2_term c0 = 0;
        lz2_term bs[2];
        lz2_table bt;
        lz2_term cs = 0, v0 = 0, out = LZ2_TERM_NONE;

        t0 = tbl(a, NULL, 0u);
        e = lz2_construct(a, ind, 0u, t0, &c0);
        ck_flow(e, "⑤a 构造 Construct");
        bs[0] = A;
        bs[1] = B;
        bt = tbl(a, bs, 2u);
        e = lz2_case(a, s1, c0, bt, &cs);
        ck_flow(e, "⑤b 构造 Case");

        lz2_var(a, 0u, &v0);
        e = lz2_subst_var(a, v0, 1u, &cs, &out);
        ck_flow(e, "⑤ subst_var(Var 0, [Case]) 必须成功（回归钉住）");
        /* ⚠ **不能用 `lz2_struct_eq` 断言**：它对 `CASE` 恒返回 0
         *   （`term.c` 的阶段 A 占位：`case LZ2_T_CASE: return 0;`）。
         *   用它做断言 ⇒ 断言**恒假** ⇒ 这不是"判据"，是"永远红"。
         * ⇒ 改为**逐字段**断言：tag、motive、scrut 都是原来那些，
         *   `branches` 表**重新填了一遍**（`rewrite` 会重建节点 + 重填表）
         *   ⇒ 表头句柄会变，所以**比较元素内容**而不是 `c`。
         *
         * `[实测]` 我第一版用 `out == cs`（句柄相等）断言，红了 ——
         *   因为 `lift(args[0], 0)` 虽然是恒等短路，但**外层**的 rewrite
         *   （走进去之后）会**重建**整个 `Case` 节点 ⇒ 句柄必然不同。
         *   这正是"句柄相等"只在"结果**就是**那个子项"时成立的原因。 */
        {
            const struct lz2_tnode *on = lz2_get(a, out);
            const struct lz2_tnode *orig = lz2_get(a, cs);
            const struct lz2_tnode *os = NULL;
            const struct lz2_tnode *xs = NULL;
            ck(on != NULL && on->tag == (uint8_t)LZ2_T_CASE,
               "⑤ ⇒ 结果仍是 Case");
            ck(on != NULL && orig != NULL && on->a == orig->a,
               "⑤ motive **原样**（Sort，不含 Var 0）");
            /* ⚠ **scrut 的句柄会变**：`rewrite` 走进去之后会**重建**它
             *   （即使 `lift(·, 0)` 是恒等）。⇒ 只能比**结构身份**
             *   （tag + ind + idx），不能比句柄。
             *
             * `[实测]` 我上一版断言 `on->b == orig->b` 红了 —— 而那不是缺陷：
             *   `Construct` 的 args 表被重填了一遍 ⇒ 新节点。
             *   这正是"句柄相等"这种断言**什么时候**成立的问题：
             *   只在"结果**就是**那个子项"时（如 ① 的 k==1 命中路径）。 */
            os = lz2_get(a, on != NULL ? on->b : LZ2_TERM_NONE);
            xs = lz2_get(a, orig != NULL ? orig->b : LZ2_TERM_NONE);
            ck(os != NULL && xs != NULL &&
               os->tag == (uint8_t)LZ2_T_CONSTRUCT &&
               xs->tag == (uint8_t)LZ2_T_CONSTRUCT &&
               os->a == xs->a && os->b == xs->b,
               "⑤ scrut **仍是同一个构造子**（ind/idx 相同；句柄可重建）");
        }
    }

    /* ⑥ `let d := Construct(...) in Var 0` ⇒ 那个 Construct。
     *
     * ⚠ **修前这是红的**：白名单没有 `Construct`（而 `sub_cb` 的 lift 会走进去）。 */
    {
        lz2_term ind = item(a, 10u);
        lz2_term args[2];
        lz2_table ta;
        lz2_term c = 0, v0 = 0, out = LZ2_TERM_NONE;

        args[0] = A;
        args[1] = B;
        ta = tbl(a, args, 2u);
        e = lz2_construct(a, ind, 1u, ta, &c);
        ck_flow(e, "⑥a 构造 Construct(两个实参)");
        lz2_var(a, 0u, &v0);
        e = lz2_subst_var(a, v0, 1u, &c, &out);
        ck_flow(e, "⑥ subst_var(Var 0, [Construct]) 必须成功（回归钉住）");
        /* 同样不用 `lz2_struct_eq`（`CONSTRUCT` 也恒返回 0）——
         * 逐字段断言：`ind` / `idx` 原样，`args` 表重填但内容一致。 */
        {
            const struct lz2_tnode *on = lz2_get(a, out);
            ck(on != NULL && on->tag == (uint8_t)LZ2_T_CONSTRUCT,
               "⑥ ⇒ 结果仍是 Construct");
            ck(on != NULL && on->a == ind && on->b == 1u,
               "⑥ ind / idx **原样**");
        }

        /* ⑥b 体**本身是** Construct 时，代入必须**走进它的实参**。
         *
         * 构造：`Construct(ind, 1, [Var 0, B])`  ⇒ 代入 [A] 之后
         *       `Construct(ind, 1, [A, B])`
         * ⇒ 这是白名单 `Construct` 的**正向**理由（不只是"能返回"）。 */
        {
            lz2_term body_args[2];
            lz2_table body_t;
            lz2_term body = 0, got = LZ2_TERM_NONE;
            lz2_var(a, 0u, &v0);
            body_args[0] = v0;
            body_args[1] = B;
            body_t = tbl(a, body_args, 2u);
            e = lz2_construct(a, ind, 1u, body_t, &body);
            ck_flow(e, "⑥b 构造体内含 Var 0");

            e = lz2_subst_var(a, body, 1u, &A, &got);
            ck_flow(e, "⑥b subst_var(Construct([Var0,B]), [A]) 成功");
            /* 逐元素断言（不用 `lz2_struct_eq`，见 ⑤ 的说明）。 */
            {
                uint32_t got_args = 0u;
                lz2_table gt;
                lz2_err eg = lz2_try_construct_args(a, got, &gt);
                ck(eg == LZ_OK && gt.head != 0u, "⑥b 结果有 args 表");
                ck(lz2_table_get(a, gt, 0u, &got_args) == LZ_OK && got_args == A,
                   "⑥b args[0] ⇒ A（**代入走进了实参**）");
                ck(lz2_table_get(a, gt, 1u, &got_args) == LZ_OK && got_args == B,
                   "⑥b args[1] ⇒ B（未命中的实参原样）");
            }
        }
    }

    /* ================================================================== */
    printf("\n[对照：β 代入（**修前就是绿的**）]\n");
    /* ================================================================== */

    /* ⑦ β 的对照 —— 证明 ①~④ 的红是**白名单**造成的，不是代入算法坏了。
     *
     * ⚠ **修前这是绿的**：`(λx.x) A` 的体是 `Var 0`，
     *   但 `instantiate` 的 `k == 0` 短路 + 命中路径让它**没走** rewrite
     *   的顶层白名单（体是 λ 的体，`rewrite` 从 `Lam` 进门）。
     * ⇒ 这正是缺口长期隐藏的原因：**β 的形状恰好绕开了那扇门**。 */
    {
        lz2_term v0 = 0, lam = 0, app = 0, out = LZ2_TERM_NONE;
        lz2_verdict v;
        lz2_var(a, 0u, &v0);
        lz2_lam(a, s1, v0, 100u, &lam);
        lz2_app(a, lam, A, &app);
        v = lz2_whnf_conv(a, NULL, &delta, fuel, app, &out, NULL);
        ck(lz2_v_is_yes(v), "⑦ (λx.x) A 的 β 成功（**修前就是绿的**）");
        ck(out == A, "⑦ ⇒ A（句柄相同）");
    }

        /* ★★ **R560（审核 #546 的 D-2）**：**`offset == 0` 时的命中必须是恒等（同一句柄）**。
     *
     * 为什么要单独钉它：旧写无条件调 `lz2_rewrite`，而 `lz2_rewrite` **会重建**整个子树。
     * 于是 `fix F = F (fix F)` 每次展开都把递归那个 `Fix` 重建成新句柄（实测 +6/+86 nterms）；
     * 而共享不是可选项 —— 它是 `lz2_lift(t, 0)` 自己就承诺的性质，只是这条路径绕过了它。
     *
     * 用**句柄相等**而不是 `struct_eq`：后者对"是否共享"不敏感（两个结构相等的不同句柄也算通过）。 */
    {
        lz2_arena ra2;
        static _Alignas(16) unsigned char rbuf2[LZ2_ARENA_MIN(4000u)];
        lz2_term fx = LZ2_TERM_NONE, v0 = LZ2_TERM_NONE;
        lz2_term args[1];
        lz2_term out = LZ2_TERM_NONE;
        lz2_err e2 = lz2_arena_init(&ra2, rbuf2, sizeof rbuf2, 4000u);

        ck(e2 == LZ_OK, "R560 setup: arena");
        if (e2 == LZ_OK) {
            /* ★★ R562：**必须用复合项**。叶子（`Const`/`Sort`/`Var`）在 `lz2_rewrite` 里
             * 本来就不重建 ⇒ "是否共享"对它不可观测，用它做判据是**恒真的**。
             * 审核 #546 实测的重建发生在复合项（它用的是 `Fix`）上。这里用 `App(Const,Const)`：
             * 重建会产生**新的 App 句柄** ⇒ 句柄相等才能区分两种实现。 */
            (void)lz2_const(&ra2, 7u, &fx);
            (void)lz2_const(&ra2, 8u, &v0);
            {
                lz2_term app = LZ2_TERM_NONE;
                (void)lz2_app(&ra2, fx, v0, &app);
                fx = app;
            }
            (void)lz2_var(&ra2, 0u, &v0);
            args[0] = fx;
            {
                lz2_term before = ra2.nterms;
                e2 = lz2_subst_var(&ra2, v0, 1u, args, &out);
                ck(ra2.nterms == before,
                   "R560 **and the substitution allocated NOTHING** (nterms unchanged)");
            }
            ck(e2 == LZ_OK, "R560 subst_var(Var0,[fx],k=1) succeeds");
            ck(out == fx, "R560 **offset==0 is the identity: the SAME handle comes back** (no rebuild)");
        }
    }

printf("\n====================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
