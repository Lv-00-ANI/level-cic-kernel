/* test_indexed.c -- 构造子签名形状（B1-R2）与**索引实例化**（CIC-B1 / B1-2
 *
 * ## 本文件钉住什么
 *
 *   ① `lz2_ind_indexed` / `lz2_check_inductive_sig` 接受规定形状：
 *      `Pi` 链，且链的**体**是应用串（= 返回类型 `I p1..pm i1..in`）
 *   ② 拒绝**形态 A**（表元本身是参数类型，没有返回类型）
 *   ③ 拒绝"体不是应用串"
 *   ④ 拒绝"索引个数 ≠ `indices` 长度" / "参数个数 ≠ `params` 长度"
 *   ⑤ **AUTO 档不收紧**：`indices` 空 ⇒ 形态 A 照样进得了 arena（零回归）
 *   ⑥ `lz2_construct_indices` 对 `Vec` 的 `nil` / `cons` 算出 `[0]` / `[S n]`
 *   ⑦ 实参个数错 ⇒ `LZ_E_BAD_REF`（B1-U0，不补参、不猜参）
 *   ⑧  **de Bruijn 代入顺序**：`cons` 的 4 个实参**两两不同** ⇒
 *      错序（把 `rev_args` 写成恒等）立刻红
 *   ⑪  **反向控制**（新节，见 main 末尾）：把 `rev_args` 写成恒等（正序代入）的
 *      **错误实现**给出 `S x` 而不是 `S n` ⇒ ⑧ 的断言能把它判错（⑧ 因此是可证伪的）
 *
 *   ↯ 反向变异实测：`src/sig.c` 的 `rev_args` 把 `args[k-1-i]` 改成 `args[i]`
 *     ⇒ ⑧c / ⑧f 红（另有 ⑨c–⑨e、⑪b / ⑪e 同时红），判据退出码 1（实测，非声明）。
 *
 * ## 为什么**不**测 D1（ι 与 motive 无关）
 *
 *   ι **一个字不改**（设计 §2.5）。D1 属于阶段 B 的后续块（infer 的 Case 规则）。
 *   在这里测它 = 测一件本块没有碰过的事 ⇒ 通过也不说明本块对。
 *   ⇒ 本文件**只**测"形状"与"算索引"。
 *
 * ## 三个实参为什么用**不同层级/不同下标**的项
 *
 *   一个代入顺序的错只会让**不同的**实参互相换位。若四个实参里有任意两个
 *   结构相同（比如都用 `Sort 2`），错序就可能**看不见** ⇒ 判据失效。
 *   ⇒ ⑥⑧ 的 `A` / `n` / `x` / `xs` 必须**逐位可区分**。本文件用：
 *      `A  = Sort 3`、`n = Var 7`、`x = Sort 5`、`xs = Var 11`
 *   再加 `n` 外面套一层 `S`（`S n`），使"索引"与"某个实参本身"也不相同。
 */
#include "sig.h"
#include "subst.h"

#include <stdio.h>

static unsigned char g_buf[1u << 23];
static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void ck_err(lz2_err got, lz2_err want, const char *what) {
    if (got == want) { g_pass += 1; }
    else {
        printf("  FAIL  %s（want=%d got=%d）\n", what, (int)want, (int)got);
        g_fail += 1;
    }
}

/* 建一张表（`n == 0` ⇒ 空表） */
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

/* 表长度（测试里用它断言"索引个数"） */
static uint32_t tlen(lz2_arena *a, lz2_table t) {
    uint32_t n = 0u;
    if (lz2_table_len_ex(a, t, &n) != LZ_OK) return (uint32_t)-1;
    return n;
}

/* 表的第 i 个元素；失败给 0 */
static lz2_term telem(lz2_arena *a, lz2_table t, uint32_t i) {
    uint32_t v = 0u;
    if (lz2_table_get(a, t, i, &v) != LZ_OK) return LZ2_TERM_NONE;
    return v;
}

/* `App(f, x)` 的简写 */
static lz2_term ap(lz2_arena *a, lz2_term f, lz2_term x) {
    lz2_term r = LZ2_TERM_NONE;
    if (lz2_app(a, f, x, &r) != LZ_OK) {
        printf("  FAIL  app\n");
        g_fail += 1;
    }
    return r;
}

static lz2_term srt(lz2_arena *a, lz2_level l) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_sort(a, l, &t) != LZ_OK) {
        printf("  FAIL  sort\n");
        g_fail += 1;
    }
    return t;
}

static lz2_term vvar(lz2_arena *a, uint32_t i) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_var(a, i, &t) != LZ_OK) {
        printf("  FAIL  var\n");
        g_fail += 1;
    }
    return t;
}

static lz2_term pii(lz2_arena *a, lz2_term dom, lz2_term cod) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_pi(a, dom, cod, 0u, &t) != LZ_OK) {
        printf("  FAIL  pi\n");
        g_fail += 1;
    }
    return t;
}

/* ---- 本文件用到的"世界" ------------------------------------------- */
/* `Nat` 用一个**具体的、结构可判**的项代替：`Sort 1`。
 * 这里不建真的 `Ind(Nat)`：⑥⑧ 判的是"代入顺序"，不是自然数的语义。
 * ⇒ `S n` 就用 `App(Sort 2, n)` 表示（一个 1 元"构造子"的形态）。 */
typedef struct {
    lz2_term sfn;      /* `S` 的替代物：Sort 2（当一元函数用） */
    lz2_term vec;      /* `Vec` 的替代物：一个 `Const` 引用（见 sig.h：头部不要求是本节点） */
} world;

typedef struct {
    lz2_term ind;
    lz2_term nil_sig;
    lz2_term cons_sig;
} vec_world;

/*  **de Bruijn 记账的唯一写法**：把整条链**按外层视角一次写死**。
 *
 * 下面每一行的 `Var i` 都是**在同一视角**（`Pi(A). Pi(n). Pi(x). Pi(xs). ret`）
 * 里写的 —— 也就是"把链展开成文本"时的那个视角。**不**在后面补 lift：
 * 补 lift 会与"已经算好的下标"叠加，那正是两处错（nil 双层 Pi、
 * cons 的 `x : A` 指向自己）的来源。
 *
 *     A  = Var3    n  = Var2    x  = Var1    xs = Var0
 *
 *     nil  = Pi(A : Type).  Vec A 0                     ← A = Var0（只有一层）
 *     cons = Pi(A : Type). Pi(n : Nat). Pi(x : A).
 *            Pi(xs : Vec A n).  Vec A (S n)
 *
 * ## 为什么这**不**需要在外面再包一层 lift
 *
 *   `lz2_pi(a, dom, cod)` 的 `cod` 已经是"**进入**这一层之后"的视角
 *   （`subst.h` / `term.h` 的 de Bruijn 约定：`Pi` 的体多一层）。
 *   ⇒ 从内往外套时，第 k 层的内层体里 `Var0..Var(k-1)` 指那 k 层 ——
 *     与上面表里的 `A = Var3 / n = Var2 / …` 完全一致。
 *   ⇒ **一次写死 = 正确**；再 lift = 错（探针实测：会得到双层 Pi）。 */
static lz2_err build_vec(lz2_arena *a, const world *w, vec_world *out) {
    lz2_term ty0 = srt(a, 0u);     /* Type */
    lz2_term nt1 = srt(a, 1u);     /* Nat（替代物） */
    lz2_term pv[1], iv[1], cv[2];
    lz2_table pt, it, ct;
    lz2_term nil_sig, cons_b, cons_sig;

    out->ind = LZ2_TERM_NONE;

    /* ---- nil : Pi(A : Type). Vec A 0 -------------------------------- */
    /* 视角：只有 A ⇒ Vec Var0 0 */
    nil_sig = pii(a, ty0, ap(a, ap(a, w->vec, vvar(a, 0u)), srt(a, 2u)));

    /* ---- cons : Pi(A). Pi(n). Pi(x : A). Pi(xs : Vec A n). Vec A (S n) */
    /* 先把**最内层**的返回类型写出来：A = Var3, n = Var2 */
    {
        lz2_term s_n = ap(a, w->sfn, vvar(a, 2u));            /* S n         */
        lz2_term vec_a = ap(a, w->vec, vvar(a, 3u));          /* Vec A       */
        lz2_term ret = ap(a, vec_a, s_n);                     /* Vec A (S n) */
        lz2_term dom_xs = ap(a, vec_a, vvar(a, 2u));          /* Vec A n     */
        lz2_term dom_x = vvar(a, 2u);                         /* x : A ⇒ A = Var2（在 x 的域里） */
        cons_b = pii(a, dom_xs, ret);                         /* Pi(xs). ret */
        cons_b = pii(a, dom_x, cons_b);                       /* Pi(x : A). … */
        cons_b = pii(a, nt1, cons_b);                         /* Pi(n : Nat). … */
        cons_sig = pii(a, ty0, cons_b);                       /* Pi(A : Type). … */
    }

    pv[0] = ty0;      /* params[0]  = A : Type   */
    iv[0] = nt1;      /* indices[0] = n : Nat    */
    cv[0] = nil_sig;
    cv[1] = cons_sig;
    pt = tbl(a, pv, 1u);
    it = tbl(a, iv, 1u);
    ct = tbl(a, cv, 2u);

    out->nil_sig = nil_sig;
    out->cons_sig = cons_sig;
    return lz2_ind_indexed(a, pt, it, ct, &out->ind);
}

/* ------------------------------------------------------------------ */
/*  判据 ⑧ 的**错误实现**：把 `rev_args` 写成恒等                      */
/* ------------------------------------------------------------------ */

/*  `src/sig.c` 的 `rev_args` 注释逐字预告过这个变异：
 *
 *    "把 `rev_args` 换成恒等，`test_indexed.c` 里那条 4 个实参两两不同的
 *     实例会立刻变红 —— 它断言的索引是 `S n`，错序会得到 `S xs` 或 `S A`。"
 *
 *  这里把那个"错误实现"真的写出来：与正确实现用**同一个** `lz2_subst_var`、
 *  **同一个**签名体，只把代入顺序从倒序换成正序（`sub[i] = args[i]`）。
 *  ⇒ 两者的差别只剩"哪个实参落在哪个绑定上"，那正是 ⑧ 钉住的东西。
 *
 *  返回 `LZ_OK` 时 `*out_body` 是**代入后的返回类型**（`Vec A (S n)` 那种应用串），
 *  调用者从它取索引。 */
static lz2_err bad_construct_indices_identity(lz2_arena *a, lz2_term ctor_sig,
                                              const lz2_term *args, uint32_t nargs,
                                              lz2_term *out_body) {
    lz2_term body = ctor_sig;
    lz2_term sub[8];
    uint32_t i;

    if (a == NULL || out_body == NULL) return LZ_E_INTERNAL;
    if (args == NULL || nargs == 0u || nargs > 8u) return LZ_E_BAD_REF;

    /* 剥掉整条 Π 链（与 `src/sig.c` 的 `pi_chain_bod` 同一条路） */
    for (i = 0u; i < nargs; i += 1u) {
        lz2_term bod = LZ2_TERM_NONE;
        if (lz2_try_binding_bod(a, body, &bod) != LZ_OK) return LZ_E_BAD_REF;
        if (bod == LZ2_TERM_NONE) return LZ_E_BAD_REF;
        body = bod;
    }

    /* **错误就在这里**：`rev_args` 本该是 `sub[i] = args[nargs-1-i]`。 */
    for (i = 0u; i < nargs; i += 1u) sub[i] = args[i];
    return lz2_subst_var(a, body, nargs, sub, out_body);
}

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;
    world w;
    vec_world vw;

    printf("构造子签名形状（B1-R2）与索引实例化\n");
    printf("==========================================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 100000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    w.sfn = srt(a, 2u);
    {
        lz2_term vec = LZ2_TERM_NONE;
        e = lz2_const(a, 900u, &vec);
        ck(e == LZ_OK, "const(Vec)");
        w.vec = vec;
    }

    /* ================================================================== */
    printf("[① 形状：接受 Pi 链 + 体是应用串]\n");
    /* ================================================================== */
    {
        e = build_vec(a, &w, &vw);
        ck_err(e, LZ_OK, "①a lz2_ind_indexed 接受 `Pi` 链 + 体是应用串");
        ck(vw.ind != LZ2_TERM_NONE, "①b 拿到了 Ind 句柄");
        ck_err(lz2_check_inductive_sig(a, vw.ind), LZ_OK,
               "①c lz2_check_inductive_sig 对同一个 Ind 也给 OK（两个入口同规则）");
        {
            int idx = 0;
            ck_err(lz2_ind_is_indexed(a, vw.ind, &idx), LZ_OK, "①d is_indexed 可读");
            ck(idx == 1, "①e 它是 MANUAL 档（indices 非空）");
        }
    }

    /* ================================================================== */
    printf("\n[② 拒绝：形态 A（表元本身是参数类型，没有返回类型）]\n");
    /* ================================================================== */
    {
        lz2_term pv[1], iv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term out = LZ2_TERM_NONE;

        pv[0] = srt(a, 0u);
        iv[0] = srt(a, 1u);
        cv[0] = srt(a, 4u);      /* 形态 A：一个裸的参数类型（不是 Pi 链） */
        pt = tbl(a, pv, 1u);
        it = tbl(a, iv, 1u);
        ct = tbl(a, cv, 1u);
        e = lz2_ind_indexed(a, pt, it, ct, &out);
        ck_err(e, LZ_E_BAD_REF, "②a 形态 A ⇒ BAD_REF");
        ck(out == LZ2_TERM_NONE, "②b 且 **不**返回句柄（没有半成品 Ind）");
    }

    /* ================================================================== */
    printf("\n[③ 拒绝：体不是应用串（没有返回类型）]\n");
    /* ================================================================== */
    {
        lz2_term pv[1], iv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term out = LZ2_TERM_NONE;

        pv[0] = srt(a, 0u);
        iv[0] = srt(a, 1u);
        /* Pi(A:Type). Type —— 链是对的，但体是 Sort，不是应用串 */
        cv[0] = pii(a, srt(a, 0u), srt(a, 9u));
        pt = tbl(a, pv, 1u);
        it = tbl(a, iv, 1u);
        ct = tbl(a, cv, 1u);
        e = lz2_ind_indexed(a, pt, it, ct, &out);
        ck_err(e, LZ_E_BAD_REF, "③ 体不是应用串 ⇒ BAD_REF");
    }

    /* ================================================================== */
    printf("\n[④ 拒绝：索引个数 ≠ indices 长度 / 参数个数 ≠ params 长度]\n");
    /* ================================================================== */
    {
        lz2_term pv[1], iv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term out = LZ2_TERM_NONE;
        lz2_term vec = LZ2_TERM_NONE;
        lz2_term a0 = srt(a, 3u);

        pv[0] = srt(a, 0u);
        iv[0] = srt(a, 1u);
        if (lz2_const(a, 900u, &vec) != LZ_OK) { ck(0, "④ const"); }
        /* Pi(A:Type). Vec A —— 只有 1 个位置（= 1 个参数、**0** 个索引） */
        cv[0] = pii(a, srt(a, 0u), ap(a, vec, a0));

        pt = tbl(a, pv, 1u);
        it = tbl(a, iv, 1u);     /* 声明了 1 个索引 */
        ct = tbl(a, cv, 1u);
        e = lz2_ind_indexed(a, pt, it, ct, &out);
        ck_err(e, LZ_E_BAD_REF, "④a 索引位置少一个（1 个位置 vs 参数1+索引1）⇒ BAD_REF");
    }
    {
        /* 反向：位置**多**一个 */
        lz2_term pv[1], iv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term out = LZ2_TERM_NONE;
        lz2_term vec = LZ2_TERM_NONE;

        pv[0] = srt(a, 0u);
        iv[0] = srt(a, 1u);
        if (lz2_const(a, 900u, &vec) != LZ_OK) { ck(0, "④ const"); }
        /* Pi(A:Type). Vec A X Y —— 3 个位置 */
        cv[0] = pii(a, srt(a, 0u),
                    ap(a, ap(a, ap(a, vec, srt(a, 3u)), srt(a, 4u)), srt(a, 5u)));
        pt = tbl(a, pv, 1u);
        it = tbl(a, iv, 1u);
        ct = tbl(a, cv, 1u);
        e = lz2_ind_indexed(a, pt, it, ct, &out);
        ck_err(e, LZ_E_BAD_REF, "④b 位置多一个 ⇒ BAD_REF");
    }
    {
        /* 参数个数 ≠ params 长度：声明的 params 有 2 个，返回类型只有 1 个参数位置 */
        lz2_term pv[2], iv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term out = LZ2_TERM_NONE;
        lz2_term vec = LZ2_TERM_NONE;

        pv[0] = srt(a, 0u);
        pv[1] = srt(a, 0u);
        iv[0] = srt(a, 1u);
        if (lz2_const(a, 900u, &vec) != LZ_OK) { ck(0, "④ const"); }
        cv[0] = pii(a, srt(a, 0u), ap(a, ap(a, vec, srt(a, 3u)), srt(a, 4u)));
        /* ↑ 2 个位置（1 参数 + 1 索引）—— 与 "params=2 + indices=1" 矛盾 */
        pt = tbl(a, pv, 2u);
        it = tbl(a, iv, 1u);
        ct = tbl(a, cv, 1u);
        e = lz2_ind_indexed(a, pt, it, ct, &out);
        ck_err(e, LZ_E_BAD_REF, "④c 参数个数 ≠ params 长度 ⇒ BAD_REF");
    }
    {
        /*  **④d 改语义**：零构造子不再是"构造时义务"。
         *
         * 标准 CIC 的 `Inductive Empty : Type :=` 合法，`params`/`indices` 非空
         * 而 `ctors` 空同样合法（`Inductive Vec (A:Type) : Nat -> Type :=`）。
         * 形状规则对空构造子表**空真**（没有构造子要校），不是静默放行：一份
         * 声明是否**完整**由 arity 判（`lz2_ind_wellformed`），不由形状判。
         * 这里钉住"新入口也放行"，即与 `lz2_ind` / `lz2_ind_set_tables` 同答案。 */
        lz2_term pv[1], iv[1];
        lz2_table pt, it, ct;
        lz2_term out = LZ2_TERM_NONE;

        pv[0] = srt(a, 0u);
        iv[0] = srt(a, 1u);
        pt = tbl(a, pv, 1u);
        it = tbl(a, iv, 1u);
        ct = tbl(a, NULL, 0u);
        e = lz2_ind_indexed(a, pt, it, ct, &out);
        ck_err(e, LZ_OK, "④d 零构造子 ⇒ OK（形状层放行；完整性由 arity 判）");
        ck(out != LZ2_TERM_NONE, "④d 零构造子的 Ind 真的建成了");
    }

    /* ================================================================== */
    printf("\n[⑤ AUTO 档不收紧：indices 空 ⇒ 形态 A 照样进]\n");
    /* ================================================================== */
    {
        lz2_term pv[1], cv[1];
        lz2_table pt, it, ct;
        lz2_term ind = LZ2_TERM_NONE;
        int idx = 7;

        pv[0] = srt(a, 0u);
        cv[0] = srt(a, 4u);          /* 形态 A：裸参数类型 */
        pt = tbl(a, pv, 1u);
        it = tbl(a, NULL, 0u);       /* **空** indices ⇒ AUTO 档 */
        ct = tbl(a, cv, 1u);
        e = lz2_ind_indexed(a, pt, it, ct, &ind);
        ck_err(e, LZ_OK, "⑤a AUTO 档：形态 A **照样**进得了 arena（零回归）");
        ck_err(lz2_check_inductive_sig(a, ind), LZ_OK,
               "⑤b AUTO 档：lz2_check_inductive_sig 也不收紧");
        ck_err(lz2_ind_is_indexed(a, ind, &idx), LZ_OK, "⑤c is_indexed 可读");
        ck(idx == 0, "⑤d 它是 AUTO 档");

        /*  **CIC-B3 的修法（协调者裁定）**：AUTO 档 ⇒ **OK + 空表**
         *
         * 修前这里断言的是 `LZ_E_INTERNAL`（"没有索引可算 ⇒ 不该调"）。
         * 那个契约**逼出第二份实现**：`infer(Construct)` 要给 AUTO 档另写一条
         * "把签名体里的实参换掉"的路径 —— 那正是本文件 §② 的那个代入（S2）
         * 的副本，也就是 P-47.1 要禁止的形态。
         *
         * ⇒ 新契约：AUTO 档的索引集合是**空表**（平凡结果，不是错误）。
         *   调用者读**长度**就知道拿到了什么（长度 0 = 没有索引 = 答案）。
         *
         *  这条断言**不是**"随便让它过"：它同时钉住
         *   ① 返回 OK（不是 INTERNAL / 不是 BAD_REF）
         *   ② 表**可读**且长度 **恰好 0**（不是"判了但长度不对"）
         *   ③ 形态 A（裸参数类型，没有应用串体）**也**走通 —— 因为"后 0 个位置"
         *      不需要体是应用串 */
        {
            lz2_table oi;
            uint32_t n_oi = 999u;
            oi = tbl(a, NULL, 0u);
            e = lz2_construct_indices(a, ind, 0u, NULL, 0u, &oi);
            ck_err(e, LZ_OK, "⑤e AUTO 档调 construct_indices ⇒ OK（平凡结果 = 空表）");
            ck_err(lz2_table_len_ex(a, oi, &n_oi), LZ_OK, "⑤f 那张表**可读**");
            ck(n_oi == 0u, "⑤g 且长度**恰好 0**（0 个索引 = 答案，不是沉默）");
        }
    }

    /* ================================================================== */
    printf("\n[⑥`Vec A 0` 的 nil ⇒ 索引 = [0]]\n");
    /* ================================================================== */
    {
        lz2_term args[1];
        lz2_table oi;
        lz2_term i0 = LZ2_TERM_NONE;
        lz2_term zero = srt(a, 2u);   /* `nil` 的签名里返回类型写的是 `Sort 2` 那个 0 */

        args[0] = srt(a, 6u);         /* A = Sort 6（与 nil 签名里的 A 不同：代入必须真生效） */
        oi = tbl(a, NULL, 0u);
        e = lz2_construct_indices(a, vw.ind, 0u, args, 1u, &oi);
        ck_err(e, LZ_OK, "⑥a nil：construct_indices 成功");
        ck(tlen(a, oi) == 1u, "⑥b 索引个数 = 1（= indices 长度）");
        i0 = telem(a, oi, 0u);
        ck(lz2_struct_eq(a, i0, zero),
           "⑥c 索引 = `0`（返回类型里写死的那个，不依赖实参 A）");
    }

    /* ================================================================== */
    printf("\n[⑦ 实参个数错 ⇒ BAD_REF（B1-U0：不补参、不猜参）]\n");
    /* ================================================================== */
    {
        lz2_term args[4];
        lz2_table oi;

        args[0] = srt(a, 3u);
        args[1] = vvar(a, 7u);
        args[2] = srt(a, 5u);
        args[3] = vvar(a, 11u);
        oi = tbl(a, NULL, 0u);

        /* `cons` 有 4 个绑定 ⇒ 给 3 个 / 5 个都必须拒 */
        e = lz2_construct_indices(a, vw.ind, 1u, args, 3u, &oi);
        ck_err(e, LZ_E_BAD_REF, "⑦a cons 给 3 个实参（少一个）⇒ BAD_REF");
        e = lz2_construct_indices(a, vw.ind, 1u, args, 4u, &oi);
        ck_err(e, LZ_OK, "⑦b cons 给 4 个实参 ⇒ OK（对照）");

        /* `nil` 只有 1 个绑定 ⇒ 给 4 个必须拒 */
        e = lz2_construct_indices(a, vw.ind, 0u, args, 4u, &oi);
        ck_err(e, LZ_E_BAD_REF, "⑦c nil 给 4 个实参 ⇒ BAD_REF");

        /* `idx` 越界 ⇒ INTERNAL（内核不变量坏，**不是**调用者的输入错） */
        e = lz2_construct_indices(a, vw.ind, 99u, args, 4u, &oi);
        ck_err(e, LZ_E_INTERNAL, "⑦d idx 越界 ⇒ INTERNAL（X-19：与 BAD_REF 分开）");

        /* `ind` 不是 Ind ⇒ BAD_REF */
        e = lz2_construct_indices(a, srt(a, 0u), 0u, args, 4u, &oi);
        ck_err(e, LZ_E_BAD_REF, "⑦e ind 不是 Ind ⇒ BAD_REF");
    }

    /* ================================================================== */
    printf("\n[⑧ ★ 代入顺序：cons 的索引必须是 `S n`，且四个实参两两不同]\n");
    /* ================================================================== */
    {
        lz2_term args[4];
        lz2_table oi;
        lz2_term got = LZ2_TERM_NONE;

        /* **两两不同**（见文件头的理由）：
         *     args[0] = A  = Sort 3
         *     args[1] = n  = Var 7
         *     args[2] = x  = Sort 5
         *     args[3] = xs = Var 11
         * ⇒ 若 `rev_args` 写成恒等（顺序错），索引会变成 `S xs` / `S A` / `S x`，
         *   而不是 `S n` ⇒ 本条**必红**。 */
        args[0] = srt(a, 3u);
        args[1] = vvar(a, 7u);
        args[2] = srt(a, 5u);
        args[3] = vvar(a, 11u);
        oi = tbl(a, NULL, 0u);

        e = lz2_construct_indices(a, vw.ind, 1u, args, 4u, &oi);
        ck_err(e, LZ_OK, "⑧a cons：construct_indices 成功");
        ck(tlen(a, oi) == 1u, "⑧b 索引个数 = 1");
        got = telem(a, oi, 0u);

        /* 期望：`App(S, n)` = `App(Sort 2, Var 7)` */
        {
            lz2_term want = ap(a, w.sfn, args[1]);
            ck(lz2_struct_eq(a, got, want),
               "⑧c 索引 = `S n`（第 **2** 个实参，不是第 4 个）★ 代入顺序");
            ck(!lz2_struct_eq(a, got, ap(a, w.sfn, args[3])),
               "⑧d 且**不是** `S xs`（把 rev 写成恒等就会得到这个）");
            ck(!lz2_struct_eq(a, got, ap(a, w.sfn, args[0])),
               "⑧e 也不是 `S A`");
            ck(!lz2_struct_eq(a, got, ap(a, w.sfn, args[2])),
               "⑧f 也不是 `S x`");
        }
    }

    /* ================================================================== */
    printf("\n[⑨ 同一条签名、不同实参 ⇒ 不同索引（它是**算**出来的，不是常量）]\n");
    /* ================================================================== */
    {
        lz2_term a1[4], a2[4];
        lz2_table o1, o2;
        lz2_term i1, i2;

        a1[0] = srt(a, 3u); a1[1] = vvar(a, 7u);
        a1[2] = srt(a, 5u); a1[3] = vvar(a, 11u);
        a2[0] = srt(a, 3u); a2[1] = vvar(a, 8u);   /* 只有 n 变了 */
        a2[2] = srt(a, 5u); a2[3] = vvar(a, 11u);

        o1 = tbl(a, NULL, 0u);
        o2 = tbl(a, NULL, 0u);
        ck_err(lz2_construct_indices(a, vw.ind, 1u, a1, 4u, &o1), LZ_OK, "⑨a");
        ck_err(lz2_construct_indices(a, vw.ind, 1u, a2, 4u, &o2), LZ_OK, "⑨b");
        i1 = telem(a, o1, 0u);
        i2 = telem(a, o2, 0u);
        ck(lz2_struct_eq(a, i1, ap(a, w.sfn, vvar(a, 7u))), "⑨c 第一次 = S n(7)");
        ck(lz2_struct_eq(a, i2, ap(a, w.sfn, vvar(a, 8u))), "⑨d 第二次 = S n(8)");
        ck(!lz2_struct_eq(a, i1, i2), "⑨e 两次不同 ⇒ 索引**随实参变**（不是常量）");
    }

    /* ================================================================== */
    printf("\n[⑩ 资源不足 ⇒ ARENA_FULL（不崩、不返回半成品）]\n");
    /* ================================================================== */
    /* 用**独立的小 arena**：把主 arena 塞满会影响后面的用例，且"塞满"这件事
     * 一旦泄漏到主 arena，本文件后面的断言就全部不可靠。
     *
     * 判据：表区耗尽时 `lz2_construct_indices` 必须**返回** `LZ_E_ARENA_FULL`，
     * 而不是崩溃、也不是返回一张"填了一半"的索引表。
     * （实测 这条在 `tools/_b2_probe3.c` 上跑过：`full => 1`。） */
    {
        static unsigned char small_buf[1u << 23];
        lz2_arena sa;
        lz2_err se = lz2_arena_init(&sa, small_buf, sizeof small_buf, 100000u);
        ck_err(se, LZ_OK, "⑩a 小 arena init");
        if (se == LZ_OK) {
            lz2_arena *sa_p = &sa;
            vec_world sv;
            lz2_err be = build_vec(sa_p, &w, &sv);
            ck_err(be, LZ_OK, "⑩b 小 arena 里建同一个 Vec");
            if (be == LZ_OK) {
                lz2_term sargs[4];
                lz2_table sbase;
                lz2_table junk;
                uint32_t guard = 0u;

                sargs[0] = srt(sa_p, 3u);
                sargs[1] = vvar(sa_p, 7u);
                sargs[2] = srt(sa_p, 5u);
                sargs[3] = vvar(sa_p, 11u);

                /* 先把表区灌满 */
                if (lz2_table_new(sa_p, &junk) != LZ_OK) {
                    ck(0, "⑩c table_new");
                } else {
                    while (lz2_fill(sa_p, &junk, 1u) == LZ_OK &&
                           guard < 1000000u) {
                        guard += 1u;
                    }
                    ck(guard > 0u, "⑩d 表区被灌满（guard > 0）");

                    if (lz2_table_new(sa_p, &sbase) != LZ_OK) {
                        /* 连"输出表"都开不出来 ⇒ 这本身就是 ARENA_FULL 的形态 */
                        ck(1, "⑩e 表区满到连输出表都开不出来（合法结果）");
                    } else {
                        lz2_err fe = lz2_construct_indices(sa_p, sv.ind, 1u,
                                                           sargs, 4u, &sbase);
                        ck_err(fe, LZ_E_ARENA_FULL,
                               "⑩e 表区满 ⇒ ARENA_FULL（不崩，不给半张表）");
                    }
                }
            }
        }
    }

    /* ----  AUTO must NOT skip the idx validity check ---- */
    {
        lz2_term none3[1];
        lz2_table e3;

        none3[0] = LZ2_TERM_NONE;
        e3 = tbl(a, none3, 0u);
        lz2_term cvals[1];
        lz2_table ct3;
        lz2_term ind3 = 0, c3 = 0;
        lz2_table o3;
        lz2_err err3;

        cvals[0] = srt(a, 0u);
        ct3 = tbl(a, cvals, 1u);
        ck(lz2_ind(a, e3, e3, ct3, &ind3) == LZ_OK, "R203: Ind with one ctor");
        ck(lz2_construct(a, ind3, 0u, ct3, &c3) == LZ_OK, "R203: a ctor");

        o3.mark = (size_t)-1;
        o3.head = 0u;
        err3 = lz2_construct_indices(a, ind3, 0u, NULL, 0u, &o3);
        ck(err3 == LZ_OK, "R203: a VALID AUTO call still succeeds");

        o3.mark = (size_t)-1;
        o3.head = 0u;
        err3 = lz2_construct_indices(a, ind3, 999u, NULL, 0u, &o3);
        ck(err3 == LZ_E_INTERNAL,
           "R203: **AUTO with idx >= |ctors| => INTERNAL** (was LZ_OK)");
    }

    /* ================================================================== */
    printf("\n[⑪ 反向控制：把 `rev_args` 写成恒等 ⇒ 索引变成 `S x`]\n");
    /* ================================================================== */
    /*  判据 ⑧ 只证明了"正确实现给出 `S n`"。这里要证明的是它的反面：
     *  那个被 `src/sig.c` 的 `rev_args` 注释预告的错法**真的**给另一个答案，
     *  且 ⑧ 的断言会把它判成错的。
     *
     *  实参仍用 ⑧ 的四个**两两不同**的值 —— 否则错序可能落在同一个项上，
     *  本对照就退化成恒真。 */
    {
        lz2_term ca[4];
        lz2_term cnt[4];
        lz2_term bad_fn = LZ2_TERM_NONE;
        lz2_term bad_body = LZ2_TERM_NONE;
        lz2_term ok_idx = LZ2_TERM_NONE;
        lz2_term bad_idx = LZ2_TERM_NONE;
        lz2_table coi;
        lz2_err ce;
        uint32_t cn = 0u;
        int ovf = 0;

        ca[0] = srt(a, 3u);    /* A  = Sort 3 */
        ca[1] = vvar(a, 7u);   /* n  = Var 7  */
        ca[2] = srt(a, 5u);    /* x  = Sort 5 */
        ca[3] = vvar(a, 11u);  /* xs = Var 11 */

        /* 正确实现：与 ⑧ 完全同一条调用 */
        coi = tbl(a, NULL, 0u);
        ck_err(lz2_construct_indices(a, vw.ind, 1u, ca, 4u, &coi), LZ_OK,
               "⑪a 正确实现：construct_indices 成功");
        ok_idx = telem(a, coi, 0u);
        ck(lz2_struct_eq(a, ok_idx, ap(a, w.sfn, ca[1])),
           "⑪b 正确实现的索引 = `S n`（第 2 个实参）");

        /* 错误实现：正序代入 */
        ce = bad_construct_indices_identity(a, vw.cons_sig, ca, 4u, &bad_body);
        ck_err(ce, LZ_OK, "⑪c 错误实现（正序代入）也拼出了一个返回类型");
        cn = lz2_get_app_num_args(a, bad_body);
        if (cn == 2u) {
            (void)lz2_get_app_args(a, bad_body, &bad_fn, cnt, 4u, &ovf);
            bad_idx = cnt[1];   /* 返回类型的第 2 个实参 = 索引 */
        }
        ck(cn == 2u && ovf == 0 && lz2_struct_eq(a, bad_idx, ap(a, w.sfn, ca[2])),
           "**⑪d 错误实现给出 `S x`（第 3 个实参）** —— 这正是 ⑧f 断言不得出现的答案"
           "（正确实现给 `S n`，见 ⑪b）");
        ck(!lz2_struct_eq(a, bad_idx, ok_idx),
           "**⑪e 该错误答案与正确实现的答案不同 ⇒ 判据 ⑧ 能抓出这个错误实现**");
    }

    printf("\n==========================================================\n");
    printf("通过 %d / 失败 %d\n", g_pass, g_fail);
    return g_fail == 0 ? 0 : 1;
}
