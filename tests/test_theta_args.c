/* test_theta_args.c -- 构造子实参的**逐位**检查
 *
 * ============================================================================
 * 本文件钉住的东西（补 `CIC-B3` 的 H-B3-4）
 * ============================================================================
 *
 *   A  正视：`out_used` 逐层递增，签名链走完 = `nargs`（ 任务②①）
 *   B  反视：实参类型不对 ⇒ `STUCK`，`out_used` 停在出错那一层之前（②②）
 *   C  实参个数多于签名层数 ⇒ `out_used < nargs`，不崩（②③）
 *   D   失败后 Θ 的深度**恢复原值**（②④ —— 本文件的重心）
 *   E  类别错 ⇒ `INC`（**不是** `STUCK`）
 *   F   嵌套/重复调用：深度与 `used` 互不继承（②⑤）
 *   G  接入：`infer(Construct)` 走这条设施，且 Θ 不留残留
 *   H  调用者 Θ 非空时照常工作
 *   I  资源边界：`nargs` 超缓冲上限 ⇒ 如实报错
 *
 * ============================================================================
 * 夹具：视角与**类别**
 * ============================================================================
 *
 * 设施的契约（`infer.h`）：`sig` 与 `args` 都在**调用时刻的 Θ 视角**下解释。
 *
 * ```text
 * Θ = [P : Prop]           ⇒  Var 0 = P      （Θ[0] 最外层、只有一层时 Var 0 就是它）
 * Θ = [Q : Type 0, P : Prop] ⇒  Var 0 = P, Var 1 = Q
 * ```
 * 实测 （`build/_dbg2.c` 的探针）：`infer(Var0)` 在 `Θ=[A:Type 0, NBO:Sort 2]`
 * 下给 `ty = Sort 2`（level 2），`infer(Var1)` 给 `ty = Sort 1`（level 1）。
 *
 * ##  CIC-B5：索引方向已实测钉死（**标准 de Bruijn**）
 *
 *   `theta_reset(th, types, n)` 里 `types[0]` 是**第一个** push 的（最外层），
 *   `types[n-1]` 是**最后一个** push 的（最内层）；`lz2_theta_lookup_ex` 取
 *   `th->types[sp-1-i]`。
 *
 * ```text
 *     theta_reset(th, [A, B], 2)   ≡  push A; push B
 *     ⇒ Var 0 = B（最近 push）、Var 1 = A
 * ```
 *
 *   实测 （探针）：`push(Sort0); push(Sort1)`
 *   ⇒ `infer(Var0) = Sort1`、`infer(Var1) = Sort0`。
 *   `CIC-B4` 的文件头把 `Θ=[Q:Type 0, P:Prop]` 读成"`Var 0 = P`"——**恰好反了**：
 *   那里 `Var 0 = P` 的前提是 **P 后 push**，也就是 `theta_reset(th, [Q, P])`。
 *   组 B 原来写的是 `base = [Prop, Type0]`（P 先 push）⇒ 实际 `Var 0 = Q`。
 *
 * ##  CIC-B6：`args[j]` 的编号**相对调用时刻的 Θ**（已修，夹具随之改）
 *
 *   CIC-B5 把"第 j >= 1 层判等失败"诊断成"实参要先 `lift(j)`"。**那个诊断是错的**
 *   （方向反了）。`argcheck.c` 现在的解释（§H-B6-ROOT）是：
 *
 * ```text
 *     实参是**外部项**：`args[j]` 的 `Var i` 指**调用时刻** Θ 的第 i 层。
 *     ⇒ `infer(args[j])` 必须在**调用时刻**的 Θ 下做，
 *       而不是在"已经 push 过前 j 个实参类型"的扩展 Θ 下做。
 * ```
 *
 *   ⇒ 实测 （探针，可复跑）：
 *
 * ```text
 *     Θ = [Q : Type 0, P : Prop]（Var0 = P, Var1 = Q）
 *     sig = Pi(_:Prop). Pi(_:Prop). Prop
 *     args = [Var 0, Var 1]           ← **外部编号**：[P, Q]，Q 的类型是 Sort 1 ⇒ 第 1 层错
 *       ② 用扩展 Θ（旧）⇒ YES   used=2     ← **假 YES**
 *       ② 用调用时刻 Θ（新）⇒ STUCK used=1  ← 正确
 *     args = [Var 0, Var 2]           ← **扩展编号**（CIC-B5 的换算写法）
 *       ② 用调用时刻 Θ（新）⇒ BAD_DEBRUIJN used=1   ← Var2 越界 ⇒ 夹具本身非法
 * ```
 *
 *   ⇒ 本文件 B-5 / D-4 原来把 `Q` 写成 `Var 2`（**扩展视角**），那是为了让**若
 *     看起来对；在新实现下它是越界项。现已改回 `Var 1`（`§H-B6-CLOSED`）。
 *
 * ##  为什么**大量**用例落在"元素层对宇宙层"上
 *
 *   签名第 j 层的域 `T_j` 是**一个类型**（如 `Nat`、`Prop`、`A`）。
 *   而 `args[j]` 的 infer 给的是"**它的类型**"。
 *   ⇒ 要让两边真相等，`args[j]` 必须是一个**元素**（变量，`infer 它 = 域本身`），
 *     而不是一个类型/宇宙。
 *   实测 这一条是 H-B3-4 的"另一半根因"：B3 说的"直接比较让每个 cons 判成
 *   STUCK"，其背后正是"拿类型当元素"。
 *
 * ##  诚实边界（**必须读**）
 *
 *   本文件**没有**一条"`cons` 的 4 层在真实元素世界里全部通过"的正视用例：
 *   那需要一个"`Vec A n` 的**元素**"的元素世界，而本仓的归纳还没有 `Case`
 *   （块 4）⇒ 造不出来。本文件**不伪造**它。
 *
 *   能钉住的是**设施本身**的三件事（它们与"那个世界存不存在"无关）：
 *     · Θ 逐层推入、逐层比较（组 A 的 4 层满串：`used == 4`）
 *     · 失败方向（组 B/D/E）
 *     · 视图一定回来（组 D，本文件重心）
 *
 * ##  违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   四个错误实现，各自模拟本文件钉住的一类决策，全部与实测答案并排断言
 *   （(a) 错误实现答什么、(b) 实测答什么、(c) 两者不同）：
 *
 *     · `bad_ck_ext`           扩展 Θ 视角（`§H-B6-CLOSED` 的旧 ②）+ 失败路径提前
 *                              return ⇒ B-5 的夹具答"假 YES / used==2"（B-5/B-6 抓），
 *                              且 Θ 停在深处（D-3/D-5/D-10 抓）；
 *     · `bad_guard_inc_first`  类别守卫 ② 抢在 ① 之前（`§TODO-B4-INC` 登记的变异）
 *                              ⇒ D-6/E-1 那一格答 INC 而不是 STUCK；
 *     · `bad_used_reports_nargs` `out_used` 报实参个数 ⇒ A-3/B-6/C-3 的对账失效；
 *     · `bad_clamp_nargs`      超上限时静默截断而不是 `ARENA_FULL` ⇒ I-1/I-2 失效。
 *
 *   ↯ 反向变异实测（都先复制 `src/` 再改坏，仓库 `src/` 未动；见
 *     `build/mutB-b15.json`）：
 *     · `argcheck.c` 的 `*out_used = used;` → `= nargs;` ⇒ B-3/B-6/C-3/D-8/F-6 红，exit 1；
 *     · 守卫 ① 的 `!dom_univ` 取反（E-1 那一格因此由 ② 接手）⇒ D-6/E-1 红（连带 A-5/A-6），exit 1；
 *     · `nargs > LZ2_SIG_STACK_ARGS` 的边界 +1 ⇒ I-1/I-2 红，exit 1。
 */
#include "infer.h"
#include "sig.h"

#include <stddef.h>
#include <stdio.h>

static unsigned char g_buf[1u << 22];
static lz2_term g_th_types[64];
static uint32_t g_th_names[64];
static _Alignas(sizeof(max_align_t)) unsigned char g_th_buf[LZ2_THETA_MAX_BYTES];

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what) {
    if (cond) {
        g_pass += 1;
    } else {
        g_fail += 1;
        printf("  FAIL  %s\n", what);
    }
}

/* 判"确定不等"：`LZ_E_STUCK` 走 `lz2_v_err` ⇒ `kind == INC` + `has_err`。
 * （`term.c:71-85`：`lz2_v_err` 把**任何**错误码映射成 INC。）
 *  不能写成"是 NO" —— 实测 那样会让每条 STUCK 断言假红。 */
static void ck_stuck(lz2_verdict v, const char *what) {
    if (lz2_v_is_inc(v) && lz2_v_has_err(v) && v.err == LZ_E_STUCK) {
        g_pass += 1;
    } else {
        g_fail += 1;
        printf("  FAIL  %s  （kind=%u err=%s cut=%u）\n",
               what, (unsigned)v.kind, lz2_err_name(v.err), (unsigned)v.cut);
    }
}

/*  `CIC-B5`：**`[x]` 通道已关闭**。
 *
 * 原来这里有一对 `xck` / `xck_stuck`：判据与 `ck` / `ck_stuck` **一样**，但
 * **失败时不计入 `g_fail`** ⇒ `run_all_c.py` 把它算成 **PASS**。
 * 那正是 `P-36` 的形态：*挂着 `[x]` 的断言等于没有断言*。
 *
 * `CIC-B5` 把最后 6 条 `[x]` 全部落成真断言（判据来自 探针*.c`
 * 的实测），于是这两个函数没有调用点了。**保留它们只会让下一次"先挂 `[x]`
 * 再说"的成本变成零** ⇒ 删掉，由 `-Werror=unused-function` 保证不会悄悄复活。
 *
 * ⇒ 规矩：断言只有 `ck` / `ck_stuck`，都计入 `g_fail`。
 *   真做不到的格子写进文件尾 `§TODO`，**不要**再造不计失败的通道。 */
static int g_skip = 0;      /* 恒为 0；保留只是为了让汇总行仍然打印这个数 */

/* ------------------------------------------------------------------ */
/* 夹具                                                               */
/* ------------------------------------------------------------------ */
static lz2_arena *g_a;

static lz2_term srt(lz2_level l) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_sort(g_a, l, &t) != LZ_OK) { printf("  FAIL  sort\n"); g_fail += 1; }
    return t;
}
static lz2_term vvar(uint32_t i) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_var(g_a, i, &t) != LZ_OK) { printf("  FAIL  var\n"); g_fail += 1; }
    return t;
}
static lz2_term cconst(uint32_t obj) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_const(g_a, obj, &t) != LZ_OK) { printf("  FAIL  const\n"); g_fail += 1; }
    return t;
}
static lz2_term ap(lz2_term f, lz2_term x) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_app(g_a, f, x, &t) != LZ_OK) { printf("  FAIL  app\n"); g_fail += 1; }
    return t;
}
static lz2_term pii(lz2_term dom, lz2_term cod) {
    lz2_term t = LZ2_TERM_NONE;
    if (lz2_pi(g_a, dom, cod, 0u, &t) != LZ_OK) { printf("  FAIL  pi\n"); g_fail += 1; }
    return t;
}
static lz2_table tbl(const lz2_term *vals, uint32_t n) {
    lz2_table t;
    uint32_t i;
    t.mark = (size_t)-1;
    t.head = 0u;
    if (lz2_table_new(g_a, &t) != LZ_OK) { printf("  FAIL  table_new\n"); g_fail += 1; }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(g_a, &t, (uint32_t)vals[i]) != LZ_OK) {
            printf("  FAIL  fill\n"); g_fail += 1;
        }
    }
    return t;
}

static lz2_delta g_delta;
static uint32_t g_dbuf[16];

/* 设施的**唯一**调用点（参数顺序在本文件里只写一次） */
static lz2_verdict chk(lz2_theta *th, lz2_term sig, const lz2_term *args,
                       uint32_t nargs, uint32_t *used) {
    return lz2_check_args_against_sig(g_a, NULL, th, &g_delta, lz2_fuel_default(),
                                      sig, args, nargs, used);
}

/* Θ ← 给定的若干层（`types[k]` = 第 k 层的类型；k=0 是**最外层**）。 */
static uint32_t theta_reset(lz2_theta *th, const lz2_term *types, uint32_t n) {
    uint32_t i;
    if (lz2_theta_init(th, g_th_types, g_th_names, 64u) != LZ_OK) {
        printf("  FAIL  theta_init\n"); g_fail += 1;
    }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_theta_push_ex(g_a, th, types[i], 0u, NULL) != LZ_OK) {
            printf("  FAIL  push_ex\n"); g_fail += 1;
        }
    }
    return lz2_theta_depth(th);
}

/* ------------------------------------------------------------------ */
/* 世界：`Vec`（indexed）+ 两条构造子签名                              */
/* ------------------------------------------------------------------ */
typedef struct {
    lz2_term vconst;
    lz2_term nil_sig;
    lz2_term cons_sig;
    lz2_term vec;
} world;

static lz2_err build_world(world *w) {
    lz2_term pt_v[1];
    lz2_term it_v[1];
    lz2_term ct_v[2];
    lz2_table pt, it, ct;
    lz2_term ty0 = srt(1u);    /* Type 0 */
    lz2_term nat = srt(2u);    /* `Nat` 的占位 */
    lz2_term sfn = srt(3u);    /* `S` 的占位 */

    w->vconst = cconst(900u);
    w->nil_sig = pii(ty0, pii(nat, ap(ap(w->vconst, vvar(1u)), vvar(0u))));
    {
        lz2_term vec_a = ap(w->vconst, vvar(3u));
        lz2_term ret = ap(vec_a, ap(sfn, vvar(2u)));
        lz2_term b = pii(ap(vec_a, vvar(2u)), ret);
        b = pii(vvar(2u), b);
        b = pii(nat, b);
        w->cons_sig = pii(ty0, b);
    }
    pt_v[0] = ty0;
    it_v[0] = nat;
    ct_v[0] = w->nil_sig;
    ct_v[1] = w->cons_sig;
    pt = tbl(pt_v, 1u);
    it = tbl(it_v, 1u);
    ct = tbl(ct_v, 2u);
    return lz2_ind_indexed(g_a, pt, it, ct, &w->vec);
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾 `[违规样例]` 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 违规样例 A：**扩展 Θ 视角**（历史 EXT 方向）+ 失败路径提前 return。
 *
 * 这是 `argcheck.c` 修 ② 之前的那一版：第 j 层在 `Θ' = saved + j` 下 infer
 * `args[j]`（`Θ'` 的第 i<j 层正是刚 push 的 `infer(args[i])`）。两个缺陷各对应
 * 本文件已登记的判据：
 *
 *   · `args[j]` 里的 `Var i` 因此读到**刚 push 的类型**，而不是外部第 i 层
 *     ⇒ B-5 的夹具被放行成"假 YES"（B-5/B-6 抓；见 `§H-B6-CLOSED` 的 `[P-a]`）；
 *   · 不进唯一出口的 `pop_to(saved)`，成功与失败都从循环里直接 `return`
 *     ⇒ Θ 停在比入口深的位置（D-3/D-5/D-10 抓）。
 *
 * 与本节其它 `bad_*` 不同，这一个跑**真实项**：`lz2_try_binding_dom`、`lz2_infer`、
 * `lz2_is_pi`、`lz2_struct_eq` 都是被钉设施实际用的那几件。两处简化，都只对本节
 * 的夹具成立（两个夹具的域都是闭的 `Sort 0`）：
 *   · 判等用 `lz2_struct_eq` 而不是转换 —— 两边的类型都是 `Sort n`，没有 redex；
 *   · 不做 `ac_subst_prefix` —— 域不引用链上绑定，代换是恒等。 */
static lz2_verdict bad_ck_ext(lz2_theta *th, lz2_term sig, const lz2_term *args,
                              uint32_t nargs, uint32_t *used) {
    lz2_term layer = sig;
    lz2_fuel fuel = lz2_fuel_default();
    uint32_t used_local = 0u;
    uint32_t j;

    if (used != NULL) *used = 0u;
    for (j = 0u; j < nargs; j += 1u) {
        lz2_term dom = LZ2_TERM_NONE;
        lz2_term arg_ty = LZ2_TERM_NONE;
        lz2_verdict v;

        if (layer == LZ2_TERM_NONE || !lz2_is_pi(g_a, layer)) break;
        if (lz2_try_binding_dom(g_a, layer, &dom) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, layer);
        }
        /* 缺陷 ①：在**已经 push 过前 j 个实参类型**的 Θ 下 infer 外部编号的实参 */
        v = lz2_infer(g_a, NULL, th, &g_delta, fuel, args[j], &arg_ty, &fuel);
        if (!lz2_v_is_yes(v)) return v;      /* 缺陷 ②：失败路径提前 return，不 pop */
        if (!lz2_struct_eq(g_a, arg_ty, dom)) {
            return lz2_v_err(LZ_E_STUCK, args[j]);
        }
        used_local += 1u;
        if (lz2_theta_push_ex(g_a, th, arg_ty, 0u, NULL) != LZ_OK) {
            return lz2_v_err(LZ_E_INTERNAL, arg_ty);
        }
        if (lz2_try_binding_bod(g_a, layer, &layer) != LZ_OK) {
            return lz2_v_err(LZ_E_BAD_REF, layer);
        }
    }
    if (used != NULL) *used = used_local;
    return lz2_v_yes();
}

/* 违规样例 B：类别守卫 ①/② 的**顺序**。
 *
 * 模型只保留 `argcheck.c` 的 `ac_kind_guard` 做决策用的四个布尔量
 * （`dom_univ` / `ty_univ` / `arg_tyish` / 实参自身是不是 `Sort`），
 * 因为该函数的全部判断就落在这四个量上：
 *
 * ```text
 *   ① !dom_univ && ty_univ && arg_tyish                ⇒ STUCK
 *   ② !dom_univ && (is_sort(warg) || is_app(wty))      ⇒ INC / CUT_LEVEL
 * ```
 *
 * `good_guard` 是 ① 在前的实现；`bad_guard_inc_first` 只把 ② 挪到 ① 之前
 * （其余逐字相同）。`§TODO-B4-INC` 登记的正是"② 一旦挪到 ① 之前，
 * D-6/E-1 立刻变红"。 */
typedef enum {
    BADK_YES = 0,
    BADK_STUCK = 1,
    BADK_INC_LEVEL = 2
} bad_kind;

static bad_kind good_guard(int dom_univ, int ty_univ, int arg_tyish, int arg_sort) {
    if (!dom_univ && ty_univ && arg_tyish) return BADK_STUCK;
    if (!dom_univ && arg_sort) return BADK_INC_LEVEL;
    return BADK_YES;
}

static bad_kind bad_guard_inc_first(int dom_univ, int ty_univ, int arg_tyish,
                                    int arg_sort) {
    /* ② 的 `is_sort(warg)` 那一半先判：E-1 的实参正是 `Prop`。
     * （② 的另一半 `is_app(wty)` 在本节网格里用不到，模型里省略。） */
    if (!dom_univ && arg_sort) return BADK_INC_LEVEL;
    if (!dom_univ && ty_univ && arg_tyish) return BADK_STUCK;
    return BADK_YES;
}

/* 违规样例 C：把 `out_used` 报成**实参个数**（"给了几个实参就算查过几层"），
 * 而不是"真的逐层比较过的层数"。`infer.h` 的调用者义务正是用 `out_used` 对账
 * （"每个实参都被消费"）⇒ 这一格空转，A-3/B-6/C-3 就全部失去咬合力。 */
static uint32_t bad_used_reports_nargs(uint32_t nargs) {
    return nargs;
}

/* 违规样例 D：`nargs` 超缓冲上限时**静默截断**到上限，而不是如实报 `ARENA_FULL`。
 * `argcheck.c` 的注释点名过这个方向："截断会让 `out_used` 说谎，也会让多出来的
 * 实参根本不被检查"。 */
static uint32_t bad_clamp_nargs(uint32_t nargs) {
    if (nargs > (uint32_t)LZ2_SIG_STACK_ARGS) return (uint32_t)LZ2_SIG_STACK_ARGS;
    return nargs;
}

/* ================================================================== */
int main(void) {
    lz2_arena ar;
    lz2_theta *th;
    lz2_err e;
    world w;
    lz2_term one[1];

    printf("构造子实参的逐位检查（CIC-B4）\n");
    printf("==========================================================\n\n");

    e = lz2_arena_init(&ar, g_buf, sizeof g_buf, 200000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;
    g_a = &ar;
    lz2_delta_init(&g_delta, g_dbuf, 16u);

    th = lz2_theta_placement_new(g_th_buf);
    ck(th != NULL, "theta_placement_new");
    if (th == NULL) return 1;
    e = lz2_theta_init(th, g_th_types, g_th_names, 64u);
    ck(e == LZ_OK, "theta_init");
    if (e != LZ_OK) return 1;

    e = build_world(&w);
    ck(e == LZ_OK, "夹具：Vec / nil / cons 建成");

    /* ================================================================== */
    printf("\n[组 A  正视：4 层全部按顺序比较 ⇒ YES, used == 4]\n");
    /* ================================================================== */
    {
        /* 4 层域全是 `Prop`；4 个实参全是 Θ 里的 `P : Prop`：
         *     Θ = [P : Prop]，args[j] = Var 0（= P）
         *     infer(Var 0) = Prop = 域 ✓（每一层都是）
         *
         * ⇒ 这一格直接钉"**逐层**推入并比较"：若实现只比第 0 层、
         *   或把后面的 infer 放在**外部**视角做，`used` 不会是 4。 */
        lz2_term sig = pii(srt(0u), pii(srt(0u), pii(srt(0u), pii(srt(0u), srt(0u)))));
        lz2_term args[4];
        lz2_term base[1];
        uint32_t used = 0u;
        lz2_verdict v;

        base[0] = srt(0u);
        ck(theta_reset(th, base, 1u) == 1u, "A-1 夹具 Θ = [P : Prop]");
        args[0] = vvar(0u);
        args[1] = vvar(0u);
        args[2] = vvar(0u);
        args[3] = vvar(0u);
        v = chk(th, sig, args, 4u, &used);
        ck(lz2_v_is_yes(v), "A-2 ★★ 4 个实参全部通过 ⇒ YES");
        ck(used == 4u, "A-3 ★★ `out_used == 4`：**四层都真的查过**（不是只看第 0 层）");
        ck(lz2_theta_depth(th) == 1u, "A-4 Θ 深度回到 1");
    }
    {
        /* 1 层的元素对元素：`Pi(_ : Prop). Prop`，实参 `P` */
        uint32_t used = 99u;
        lz2_verdict v;
        (void)theta_reset(th, NULL, 0u);
        one[0] = srt(1u);
        v = chk(th, pii(srt(2u), srt(0u)), one, 1u, &used);
        ck(lz2_v_is_yes(v), "A-5 1 层：域 `Sort 2` ↔ `infer(Sort 1) = Sort 2` ⇒ YES");
        ck(used == 1u, "A-6 且 used == 1");
        ck(lz2_theta_depth(th) == 0u, "A-7 空 Θ 下深度仍是 0");
    }
    {
        /* **逐位**：2 层签名 + 2 个元素实参 ⇒ used == 2 */
        lz2_term sig = pii(srt(0u), pii(srt(0u), srt(0u)));
        lz2_term args[2];
        lz2_term base[1];
        uint32_t used = 0u;
        lz2_verdict v;
        base[0] = srt(0u);
        (void)theta_reset(th, base, 1u);
        args[0] = vvar(0u);
        args[1] = vvar(0u);
        v = chk(th, sig, args, 2u, &used);
        ck(lz2_v_is_yes(v) && used == 2u, "A-8 2 层全对 ⇒ YES, used == 2");
    }

    /* ================================================================== */
    printf("\n[组 B  反视：实参类型不对 ⇒ STUCK，used 停在出错层之前]\n");
    /* ================================================================== */
    {
        /* Θ = [Q : Type 0, P : Prop] ⇒ Var 0 = P（类型 Prop），Var 1 = Q（类型 Sort 1）
         * sig = Pi(_ : Prop). Pi(_ : Prop). Prop */
        lz2_term sig = pii(srt(0u), pii(srt(0u), srt(0u)));
        lz2_term args[2];
        lz2_term base[2];
        uint32_t used = 99u;
        lz2_verdict v;

        /*  `CIC-B5` 订正（原注把索引方向写反了）：
         *   `theta_reset(th, [T0, T1], 2)` ≡ push T0 然后 push T1；
         *   `lz2_theta_lookup_ex(th, i)` = `th->types[sp-1-i]`
         *   ⇒ **`Var 0` = 最近 push 的 T1、`Var 1` = 先 push 的 T0**（标准 de Bruijn）。
         *   ⇒ 要 `Var 0 = P : Prop`（后 push）、`Var 1 = Q : Type 0`（先 push）：
         *     push 顺序 **[Q, P]**，即 `base = [Type0, Prop]`。
         *   实测 ：`probe24.c` 的 Θ 表 —— `infer(Var0) = Sort 0`（P 的类型 =
         *   `Prop`，level 0）、`infer(Var1) = Sort 1`（Q 的类型 = `Type 0`，level 1）。 */
        base[0] = srt(1u);      /* 第 1 个 push：Q : Type 0 ⇒ Var 1 */
        base[1] = srt(0u);      /* 第 2 个 push：P : Prop   ⇒ Var 0 */
        ck(theta_reset(th, base, 2u) == 2u, "B-1 夹具 Θ（Var0=P:Prop, Var1=Q:Type0）");

        /* B-2/B-3：第 0 层放 **Q**（本 Θ 里 `Q` 是 `Var 1`，**不是** `Var 0`），
         * `infer(Q) = Sort 1 ≠ Prop` ⇒ 一层也不该放行。
         * 实测 （`probe24.c` 的 Θ 表）：`infer(Var0) = level 0`、`infer(Var1) = level 1`
         * ⇒ `[Var1, ...]` 在第 0 层给 `kind=STUCK used=0`。 */
        args[0] = vvar(1u);     /* Var 1 = Q：类型 Sort 1 ≠ Prop ⇒ 第 0 层就错 */
        args[1] = vvar(1u);
        v = chk(th, sig, args, 2u, &used);
        ck_stuck(v, "B-2 ★ 第 0 层类型错 ⇒ STUCK");
        ck(used == 0u, "B-3 且 used == 0（一层也没放过）");

        /*  B-4 —— 本文件最要紧的一格，`CIC-B5` 重新推导过期望值。
         *
         *   要"两个实参都是 `P : Prop`"⇒ 两个都写 `Var 0`（**外部编号**）。
         *   第 0 层：域 `Prop` ↔ `infer(P) = Sort 0` ⇒ 相等 ✓
         *   第 1 层：域 `Prop` ↔ `infer(args[1] = Var 0)`，**仍在调用时刻的 Θ** 下
         *            解释 ⇒ 还是 `P` ⇒ `Sort 0` ⇒ 相等 ✓
         *   ⇒ **YES, used == 2**（实测 ：`probe24.c` 的 `[P,P]`、
         *     探针 的 P-c：EXT 与 SAV **都给** YES/2）。
         *
         *   `CIC-B4` 原文写 `Var 1`×2 —— 那是 **Q**（`Type 0`），第 0 层 `infer = Sort 1
         *   ≠ Prop` ⇒ `STUCK used=0`，正是它 `[info]` 里 `used=1`/`STUCK` 的来源。
         *
         *    这一条的咬合力**有限**（如实登记，实测 变异实验）：
         *     在**旧**实现（② 用扩展 Θ）下，第 1 层的 `infer(args[1])` 恰好落在
         *     **刚 push 的 `Sort 0`** 上 ⇒ 也过。⇒ B-4 在两种实现下都绿
         *     ⇒ 它**钉不住**"② 用哪个 Θ"。探针 的 M6 里
         *     **B-4 不红**，红的是 B-5 —— 与 CIC-B6 的探针 P-a 同一条结论。
         *     ⇒ B-4 钉的是"**第 0 层必须过**"，B-5 钉"**第 1 层真的看了外部项**"。
         *       真正的正面用例需要"元素世界"，本仓没有（见 §诚实边界）⇒ **不伪造**。 */
        args[0] = vvar(0u);     /* Var 0 = P ✓ */
        args[1] = vvar(0u);     /* Var 0 = P ✓ */
        v = chk(th, sig, args, 2u, &used);
        ck(lz2_v_is_yes(v) && used == 2u, "B-4 两个都是 P ⇒ YES, used == 2");
        printf("      [info] B-4 kind=%u err=%s used=%u\n",
               (unsigned)v.kind, lz2_err_name(v.err), (unsigned)used);

        /*  B-5/B-6：第 0 层 `P` ✓、第 1 层用 `Q` ✗。
         *
         *    这里**必须**写 `Var 1`（= Q），**不是** `Var 2`。
         *
         *   ```text
         *   实参是**外部项**：它的 Var 按**调用时刻**的 Θ 编号（§CIC-B6 / §H-B6-ROOT）。
         *   Θ = [Q : Type 0, P : Prop] ⇒ Var 0 = P、**Var 1 = Q**。
         *   ```
         *
         *    `CIC-B5` 曾要求这里写 `Var 2`（"扩展后 Q 变成 2"）—— 那是**若
         *     （② 在扩展 Θ 里查）的产物。实测 （探针）：
         *       · 若+ `[Var0, Var1]` ⇒ **YES used=2**（假 YES —— 它读的是刚 push 的
         *         `Sort 0`，正是 `Var 1` 那个位置）
         *       · 若+ `[Var0, Var2]` ⇒ STUCK used=1（"看起来"对了，但那是靠**越界**
         *         的编号骗出来的）
         *       · 新实现 + `[Var0, Var1]` ⇒ **STUCK used=1**（B-5/B-6 要的）
         *       · 新实现 + `[Var0, Var2]` ⇒ BAD_DEBRUIJN used=1（夹具非法）
         *   ⇒ 现在写 `Var 1`。这一条**现在真的咬住**了"第 1 层读的是外部项"，
         *     而不是咬住"实参编号被平移过"。 */
        args[1] = vvar(1u);     /* Var 1（外部视角）= Q ✗ 第 1 层错 */
        v = chk(th, sig, args, 2u, &used);
        ck_stuck(v, "B-5 ★ 第 1 层类型错 ⇒ STUCK");
        ck(used == 1u, "B-6 ★ 且 used == 1（第 0 层过了，第 1 层没过）");
        ck(lz2_theta_depth(th) == 2u, "B-7 Θ 深度回到 2");
    }

    /* ================================================================== */
    printf("\n[组 C  实参个数多于签名层数 ⇒ used < nargs，不崩]\n");
    /* ================================================================== */
    {
        lz2_term sig = pii(srt(0u), srt(0u));    /* **1 层** */
        lz2_term args[4];
        lz2_term base[1];
        uint32_t used = 99u;
        lz2_verdict v;

        base[0] = srt(0u);
        ck(theta_reset(th, base, 1u) == 1u, "C-1 夹具 Θ = [P : Prop]");
        args[0] = vvar(0u);
        args[1] = vvar(0u);
        args[2] = vvar(0u);
        args[3] = vvar(0u);
        v = chk(th, sig, args, 4u, &used);
        ck(lz2_v_is_yes(v), "C-2 ★ 签名只有 1 层 ⇒ 检查 1 层后**停止**（YES，不是错）");
        ck(used == 1u, "C-3 ★ used == 1 < nargs == 4（少检查，不是崩）");
        ck(lz2_theta_depth(th) == 1u, "C-4 Θ 深度回到 1");

        used = 99u;
        v = chk(th, sig, args, 0u, &used);
        ck(lz2_v_is_yes(v) && used == 0u, "C-5 nargs == 0 ⇒ YES 且 used == 0");
        ck(lz2_theta_depth(th) == 1u, "C-6 且 Θ 不动");
    }
    {
        /* 签名**不是** Pi（平类型）⇒ 一层也查不了 ⇒ YES + used == 0 */
        lz2_term args[2];
        uint32_t used = 99u;
        lz2_verdict v;
        args[0] = vvar(0u);
        args[1] = vvar(0u);
        v = chk(th, srt(0u), args, 2u, &used);
        ck(lz2_v_is_yes(v) && used == 0u, "C-7 平签名 ⇒ YES 且 used == 0（不崩）");
        ck(lz2_theta_depth(th) == 1u, "C-8 Θ 不动");
    }

    /* ================================================================== */
    printf("\n[组 D  ★ 失败后 Θ 的深度**恢复原值**（本文件重心）]\n");
    /* ================================================================== */
    {
        /* 判据为什么是"**等于**原值"而不是"更小"：
         *   忘了 pop ⇒ 深度**变大** ⇒ 下一次调用的 `saved` 基线悄悄上移
         *   ⇒ 错位会以"别处失败"的形式出现（最难查的那种）。
         *   ⇒ 只有"等于"这一条能抓住"变大"。
         *
         * Θ = [Q : Type 0, P : Prop] ⇒ Var 0 = P，Var 1 = Q。 */
        lz2_term sig2 = pii(srt(0u), pii(srt(0u), srt(0u)));
        lz2_term args[2];
        lz2_term base[2];
        uint32_t used = 0u;
        uint32_t d0;
        lz2_verdict v;

        base[0] = srt(1u);
        base[1] = srt(0u);
        d0 = theta_reset(th, base, 2u);
        ck(d0 == 2u, "D-1 基线深度 == 2");

        /* ① YES 出口 */
        args[0] = vvar(0u);
        args[1] = vvar(0u);
        v = chk(th, sig2, args, 2u, &used);
        ck(lz2_v_is_yes(v), "D-2 ① YES 出口");
        ck(lz2_theta_depth(th) == d0, "D-3 ★① YES 之后深度 == 2（pop 做了）");

        /* ② STUCK 出口：第 0 层 `P` ✓、第 1 层 `Q` ✗（同 B-5：Q 是 **外部** `Var 1`）。
         * 实测 ：`kind=INC err=STUCK used=1`
         *   （探针 的 P-a：SAV 变体，args=[Var0,Var1]）。 */
        args[1] = vvar(1u);     /* 外部视角下 = Q ✗ 第 1 层错 */
        v = chk(th, sig2, args, 2u, &used);
        ck_stuck(v, "D-4 ② STUCK 出口");
        ck(lz2_theta_depth(th) == d0,
           "D-5 ★② **失败之后**深度仍 == 2（【无条件 pop】的直接判据）");

        /* ③ INC 出口（类别错：实参自己就是宇宙，域不是 Sort） */
        {
            lz2_term b1[1];
            lz2_term sg;
            b1[0] = srt(1u);                 /* Θ = [T : Type 0] */
            (void)theta_reset(th, b1, 1u);
            d0 = lz2_theta_depth(th);
            sg = pii(vvar(0u), srt(0u));     /* Pi(_ : T). Prop */
            one[0] = srt(0u);                /* 实参 = Prop（一个宇宙）*/
            v = chk(th, sg, one, 1u, &used);
            /*  `CIC-B5`：期望值由**实测**确定，不是迁就实现。
             *
             *   实参 = `Prop`（`Sort 0`），域 = `Var 0 : Type 0`（一个**类型**）。
             *   `infer(Prop) = Sort 1`、`args[0]` 自身归一后是 `Sort`、域归一后是 `Var`
             *   ⇒ 命中 `argcheck.c` 的守卫 ①（"实参是类型、该位置要元素"）⇒ **STUCK**。
             *   实测 ：`probe.c` 组 E、`probe13.c` ⇒ `kind=INC has_err=1 err=STUCK used=0`。
             *
             *   ⇒ 这一格真实测到的是"**宇宙不能当元素** ⇒ 确定类型错"，
             *     不是"我判不了"。原 `[x]` 的期望（INC）与实现及
             *     `infer.h:349-357` 的失败方向表**都不一致**（那里把 INC 留给
             *     "域本身是 Π/Ind/…"那一族）。详见文件尾 `§TODO-B4-INC`。 */
            ck_stuck(v, "D-6 ③ 实参是宇宙、域要元素 ⇒ STUCK（非 INC，见 §TODO-B4-INC）");
            ck(lz2_theta_depth(th) == d0, "D-7 ★③ 失败之后深度仍 == 1");
            /* 回到 D 组基线 */
            base[0] = srt(1u);
            base[1] = srt(0u);
            d0 = theta_reset(th, base, 2u);
            (void)d0;
        }

        /* ④ 链断出口（签名比实参短 ⇒ 停止，不是错） */
        {
            lz2_term args3[3];
            args3[0] = vvar(0u);
            args3[1] = vvar(0u);
            args3[2] = vvar(0u);
            v = chk(th, sig2, args3, 3u, &used);
            ck(lz2_v_is_yes(v) && used == 2u, "D-8 ④ 链断 ⇒ 停止（YES, used == 2）");
            ck(lz2_theta_depth(th) == 2u, "D-9 ★④ 之后深度仍 == 2");
        }

        /* ⑤ 8 次连续失败 ⇒ 仍是 2（漏 pop 会被累积放大） */
        {
            uint32_t i;
            args[0] = vvar(0u);
            args[1] = vvar(1u);
            for (i = 0u; i < 8u; i += 1u) (void)chk(th, sig2, args, 2u, &used);
            ck(lz2_theta_depth(th) == 2u,
               "D-10 ★⑤ 8 次连续失败之后深度仍 == 2（没有累积泄漏）");
        }

        /* ⑥ **深层基线**：Θ 有 5 层、检查 3 层且**中途失败** ⇒ 仍回到 5 */
        {
            lz2_term b5[5];
            lz2_term sig3 = pii(srt(0u), pii(srt(0u), pii(srt(0u), srt(0u))));
            lz2_term a3[3];
            b5[0] = srt(1u); b5[1] = srt(1u); b5[2] = srt(1u);
            b5[3] = srt(0u); b5[4] = srt(2u);
            d0 = theta_reset(th, b5, 5u);
            ck(d0 == 5u, "D-11 深层夹具：深度 == 5");
            a3[0] = srt(1u);      /* 类型 Sort 2 ≠ Prop ⇒ 第 0 层就不等 */
            a3[1] = srt(1u);
            a3[2] = srt(1u);
            v = chk(th, sig3, a3, 3u, &used);
            ck_stuck(v, "D-12 深层：第 0 层就 STUCK");
            ck(lz2_theta_depth(th) == d0,
               "D-13 ★⑥ 从深度 5 出发、失败之后仍 == 5");
        }
    }

    /* ================================================================== */
    printf("\n[组 E  类别错 ⇒ INC（不猜，也不冤枉成 STUCK）]\n");
    /* ================================================================== */
    {
        /* 实参**自己**是一个宇宙（`Sort 0`），而**域不是 Sort**（Θ 里的
         * `T : Type 0`）⇒ 该位置要"T 的元素"，实参却是 A 本身 ⇒ **INC**。
         *
         * 这条断言是"不会把'我不该判'说成'你错了'"的唯一判据。 */
        lz2_term b1[1];
        lz2_term sg;
        uint32_t used = 99u;
        lz2_verdict v;
        b1[0] = srt(1u);
        (void)theta_reset(th, b1, 1u);
        sg = pii(vvar(0u), srt(0u));            /* Pi(_ : T). Prop */
        one[0] = srt(0u);                       /* 实参 = Prop */
        v = chk(th, sg, one, 1u, &used);
        /*  E-1 —— 这 6 条里**唯一一条"期望值本身错"**的断言。依据（三重）：
         *
         *   ① 实参是 `Prop`，即**一个宇宙**；该位置的域 `Var 0 : Type 0` 要的是
         *      "某个 `T` 的**元素**" ⇒ 拿宇宙当元素，是**确定的类型错**，
         *      不是"判不了"。契约（`infer.h:349-357`）把 "明确不等" 归为
         *      `LZ_E_STUCK`，把 INC 留给"域本身是 Π/Ind/…"那一族。
         *   ② `argcheck.c` 的守卫 ①（"实参是类型 且 类型是宇宙 且 域不是宇宙 ⇒ STUCK"）
         *      排在 ②（"域不是宇宙 + 实参是类型 ⇒ INC"）**之前**，而"实参是宇宙"
         *      同时满足两条 ⇒ ① 总是先命中，② 的这一半**不可达**。
         *   ③ 实测 ：探针 组 E、`probe13.c`、`probe24.c`
         *      在同一条调用上都给 `STUCK`（`kind=INC has_err=1 used=0`）。
         *
         *   ⇒ 期望改为 **STUCK**。同时把矛盾登记到 `§TODO-B4-INC`（**不改实现**）。
         *    若将来 CIC-B4 把 ② 移到 ① 前、或收紧 ①，本行会**变红**——
         *     这正是提醒，不是回归。 */
        ck_stuck(v, "E-1 ★ 实参是宇宙、域要元素 ⇒ STUCK（见 §TODO-B4-INC）");
        ck(lz2_v_is_inc(v) && v.cut != LZ2_CUT_NONE,
           "E-2 且 Cut **具名**（K-4.3：INC 必须有 Cut）");
        ck(used == 0u, "E-3 且没有把它算作【检查通过】");
    }

    /* ================================================================== */
    printf("\n[组 F  ★ 嵌套/重复：深度与 used 互不继承]\n");
    /* ================================================================== */
    {
        lz2_term sig = pii(srt(0u), pii(srt(0u), srt(0u)));
        lz2_term args[2];
        lz2_term base[1];
        uint32_t u_in = 0u;
        uint32_t u_out = 0u;
        uint32_t d0;
        lz2_verdict v_in;
        lz2_verdict v_out;

        base[0] = srt(0u);
        d0 = theta_reset(th, base, 1u);
        ck(d0 == 1u, "F-1 基线深度 == 1");
        args[0] = vvar(0u);
        args[1] = vvar(0u);

        v_in = chk(th, sig, args, 2u, &u_in);
        ck(lz2_v_is_yes(v_in) && u_in == 2u, "F-2 内层 YES / used == 2");
        ck(lz2_theta_depth(th) == d0, "F-3 ★ 内层返回后深度 == 1");

        v_out = chk(th, sig, args, 2u, &u_out);
        ck(lz2_v_is_yes(v_out) && u_out == 2u, "F-4 ★ 外层 YES / used == 2");
        ck(lz2_theta_depth(th) == d0, "F-5 ★ 外层返回后深度 == 1");

        /* 失败→再成功：失败那次的 used 不能被下一次继承 */
        {
            lz2_term bad[2];
            uint32_t u1 = 0u;
            uint32_t u2 = 0u;
            bad[0] = vvar(0u);       /* ✓ */
            bad[1] = srt(6u);        /* 类型 Sort 7 ≠ Prop ⇒ 第 1 层错 */
            (void)chk(th, sig, bad, 2u, &u1);
            ck(u1 == 1u, "F-6 外层：第 0 层过了、第 1 层没过 ⇒ used == 1");
            ck(lz2_theta_depth(th) == d0, "F-7 ★ 失败后深度 == 1");
            (void)chk(th, sig, args, 2u, &u2);
            ck(u2 == 2u, "F-8 ★ 下一次 used **从 0 起算**（不继承上一次的 1）");
            ck(lz2_theta_depth(th) == d0, "F-9 ★ 最终深度 == 1");
        }
    }

    /* ================================================================== */
    /* **本组不能到达 `argcheck`**。它用的那个世界里
     * 构造子签名的**返回头部是 `Const`**，而 `infer` 必须降窄到
     * `{ 本 Ind, Var(p) }`（K-7.7：它拿不到 `Const↔Ind` 登记表）⇒ 在
     * 形状检查就 `BAD_REF`，本组的断言因此**是空转的**。
     * 同一条路径现由 **`test_theta_views.c`** 用 form C（Var 头）真正覆盖。
     * 保留本组是为了钉住"该形状被拒"这个**契约结果**。 */
    printf("\n[组 G  接入：`infer(Construct)` 走这条设施]\n");
    /* ================================================================== */
    {
        /* 反视：`Construct(Vec, cons, [A, bad, bad, bad])` 的 infer 必须在
         * **算类型之前**就拒绝（B3 之前这里是"漏检查"）。 */
        lz2_term targs[4];
        lz2_table at;
        lz2_term con = LZ2_TERM_NONE;
        lz2_term ty = LZ2_TERM_NONE;
        lz2_term base[1];
        lz2_verdict v;

        base[0] = srt(1u);      /* A : Type 0 */
        (void)theta_reset(th, base, 1u);
        targs[0] = vvar(0u);    /* A ✓（第 0 层域 `Type 0`） */
        targs[1] = srt(7u);     /* 第 1 层域 `Nat`=Sort 2；类型 Sort 8 ⇒ 错 */
        targs[2] = srt(7u);
        targs[3] = srt(7u);
        at = tbl(targs, 4u);
        ck(lz2_construct(g_a, w.vec, 1u, at, &con) == LZ_OK, "G-1 建 Construct");
        v = lz2_infer(g_a, NULL, th, &g_delta, lz2_fuel_default(), con, &ty, NULL);
        ck(!lz2_v_is_yes(v), "G-2 ★ `infer(Construct)` **拒绝**类型错的实参（绝不给 YES）");
        ck(lz2_theta_depth(th) == 1u, "G-3 ★ 且 Θ 深度回到 1（`inf_construct` 里的 pop 有效）");

        targs[0] = srt(7u);     /* 第 0 层也错 */
        at = tbl(targs, 4u);
        ck(lz2_construct(g_a, w.vec, 1u, at, &con) == LZ_OK, "G-4 再建一个");
        v = lz2_infer(g_a, NULL, th, &g_delta, lz2_fuel_default(), con, &ty, NULL);
        ck(!lz2_v_is_yes(v), "G-5 ★ 第 0 层错 ⇒ **绝不**给 YES");
        ck(lz2_theta_depth(th) == 1u, "G-6 Θ 深度回到 1");
    }


    /* ================================================================== */
    printf("\n[组 H  调用者 Θ 非空时照常工作]\n");
    /* ================================================================== */
    {
        lz2_term sig = pii(srt(0u), pii(srt(0u), srt(0u)));
        lz2_term args[2];
        lz2_term base[3];
        uint32_t used = 99u;
        uint32_t d0;
        lz2_verdict v;

        base[0] = srt(0u);      /* P : Prop  （最外层 ⇒ Var 2） */
        base[1] = srt(1u);      /* Q : Type 0                  */
        base[2] = srt(0u);      /* R : Prop  （最内层 ⇒ Var 0） */
        d0 = theta_reset(th, base, 3u);
        ck(d0 == 3u, "H-1 Θ 深度 == 3");

        args[0] = vvar(1u);     /* Q：类型 Sort 1 ⇒ 域 Prop ⇒ 不等 */
        args[1] = vvar(1u);
        v = chk(th, sig, args, 2u, &used);
        ck_stuck(v, "H-2 非空 Θ 下判等照常（STUCK）");
        ck(lz2_theta_depth(th) == 3u, "H-3 ★ 深度回到 3");

        args[0] = vvar(0u);     /* R ✓ */
        args[1] = vvar(0u);
        v = chk(th, sig, args, 2u, &used);
        ck(lz2_v_is_yes(v) && used == 2u, "H-4 ★ 非空 Θ 下正确实参 ⇒ YES, used == 2");
        ck(lz2_theta_depth(th) == 3u, "H-5 深度回到 3");
    }

    /* ================================================================== */
    printf("\n[组 I  资源边界：nargs 超缓冲上限 ⇒ 如实报错]\n");
    /* ================================================================== */
    {
        uint32_t used = 99u;
        lz2_verdict v;
        one[0] = vvar(0u);
        v = chk(th, pii(srt(0u), srt(0u)), one,
                (uint32_t)LZ2_SIG_STACK_ARGS + 1u, &used);
        ck(lz2_v_has_err(v) && v.err == LZ_E_ARENA_FULL,
           "I-1 nargs > LZ2_SIG_STACK_ARGS ⇒ ARENA_FULL（与 H-B2-1 同一条边界）");
        ck(used == 0u, "I-2 且 used == 0（不假装检查过）");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**可区分的错答案**。
     * 本节断言按三步组织：(a) 错误实现答什么、(b) 实测答什么、(c) 两者不同
     * （(a)(c) 常常并进同一条，但每条的错答案都写成字面值，不写成 `bad != good`）。 */
    printf("\n[违规样例：错误实现给出的答案]\n");
    /* ================================================================== */
    {
        lz2_term sig2 = pii(srt(0u), pii(srt(0u), srt(0u)));   /* **2 层** */
        lz2_term b2[2];
        lz2_term a2[2];
        lz2_verdict v_good;
        lz2_verdict v_bad;
        uint32_t u_good = 99u;
        uint32_t u_bad = 99u;
        uint32_t d0;
        uint32_t d_bad;

        /* ---------------- 违规样例 A：扩展 Θ 视角（B-5 的同一夹具） -------- */
        b2[0] = srt(1u);      /* 第 1 个 push：Q : Type 0 ⇒ Var 1 */
        b2[1] = srt(0u);      /* 第 2 个 push：P : Prop   ⇒ Var 0 */
        a2[0] = vvar(0u);     /* P ✓ */
        a2[1] = vvar(1u);     /* Q ✗（外部视角；Q 的类型是 Sort 1 ≠ Prop） */
        d0 = theta_reset(th, b2, 2u);

        v_good = chk(th, sig2, a2, 2u, &u_good);
        v_bad = bad_ck_ext(th, sig2, a2, 2u, &u_bad);

        ck(lz2_v_is_yes(v_bad) && u_bad == 2u,
           "**违规样例 A（扩展 Θ 视角）：B-5 的夹具被答成 YES / used==2 —— 假 YES**"
           "（B-5 要 STUCK、B-6 要 used==1）");
        ck(lz2_v_has_err(v_good) && v_good.err == LZ_E_STUCK && u_good == 1u &&
           u_bad != u_good,
           "实测同一夹具是 STUCK / used==1 ⇒ 错误实现的 YES/2 与它**不同** ⇒ "
           "B-5/B-6 抓出它");
        d_bad = lz2_theta_depth(th);
        ck(d_bad != d0,
           "**违规样例 A：它还把 Θ 留在比入口深的位置**（漏掉唯一出口的 pop）⇒ "
           "D-3/D-5/D-10 抓『忘了恢复』");
        (void)theta_reset(th, b2, 2u);

        /* A（失败路径）：EXT 也会失败（第 1 层给一个类型），而它是从循环里直接
         * return 的 ⇒ 连 `out_used` 都没写（停在入口的 0），Θ 停在第 0 层 push 之后。 */
        {
            lz2_term b1[1];
            lz2_term af[2];
            lz2_verdict v_f_bad;
            lz2_verdict v_f_good;
            uint32_t u_f_bad = 99u;
            uint32_t u_f_good = 99u;
            uint32_t d_f;

            b1[0] = srt(0u);          /* Θ = [P : Prop] ⇒ 入口深度 1 */
            (void)theta_reset(th, b1, 1u);
            af[0] = vvar(0u);         /* 第 0 层 ✓ */
            af[1] = srt(7u);          /* 类型 Sort 8 ≠ Prop ⇒ 第 1 层错 */

            v_f_bad = bad_ck_ext(th, sig2, af, 2u, &u_f_bad);
            d_f = lz2_theta_depth(th);
            (void)theta_reset(th, b1, 1u);
            v_f_good = chk(th, sig2, af, 2u, &u_f_good);

            ck(lz2_v_has_err(v_f_bad) && v_f_bad.err == LZ_E_STUCK &&
               u_f_bad == 0u && d_f != 1u &&
               lz2_v_has_err(v_f_good) && v_f_good.err == LZ_E_STUCK &&
               u_f_good == 1u && lz2_theta_depth(th) == 1u,
               "**违规样例 A（失败路径）：它答 STUCK 但 out_used 停在 0、Θ 留在 2 层**"
               "（失败即提前 return ⇒ 唯一出口的两件事都没做）；实测同一条失败路径是 "
               "STUCK / used==1 / Θ 回到 1 ⇒ D-5/F-6 抓出它");
        }

        /* ---------------- 违规样例 B：类别守卫 ①/② 的顺序 ---------------- */
        {
            lz2_term b1[1];
            lz2_term a1[1];
            lz2_term sg;
            lz2_term wty = LZ2_TERM_NONE;
            lz2_verdict v_e;
            lz2_verdict v_ty;
            uint32_t u_e = 99u;
            int dom_univ;
            int ty_univ;
            int arg_sort;
            int arg_tyish;

            b1[0] = srt(1u);                /* Θ = [T : Type 0]：Var 0 是一个类型 */
            (void)theta_reset(th, b1, 1u);
            sg = pii(vvar(0u), srt(0u));    /* Pi(_ : T). Prop */
            a1[0] = srt(0u);                /* 实参 = Prop（一个宇宙） */

            v_e = chk(th, sg, a1, 1u, &u_e);
            /* 四个布尔量按 `ac_kind_guard` 的定义从**真实项**上取：
             *   wdom = `Var 0`（不是 Sort）、wty = infer(Prop) = `Sort 1`（是）、
             *   warg = `Prop`（是 Sort ⇒ arg_tyish） */
            v_ty = lz2_infer(g_a, NULL, th, &g_delta, lz2_fuel_default(),
                             a1[0], &wty, NULL);
            dom_univ = lz2_is_sort(g_a, vvar(0u));
            ty_univ = lz2_is_sort(g_a, wty);
            arg_sort = lz2_is_sort(g_a, a1[0]);
            arg_tyish = arg_sort || lz2_is_app(g_a, a1[0]);

            ck(bad_guard_inc_first(dom_univ, ty_univ, arg_tyish, arg_sort) ==
                   BADK_INC_LEVEL,
               "**违规样例 B（② 抢在 ① 之前）：E-1 那一格答 INC / CUT_LEVEL**"
               "（把『实参是宇宙 ⇒ 确定类型错』说成『判不了』）");
            ck(good_guard(dom_univ, ty_univ, arg_tyish, arg_sort) == BADK_STUCK &&
               lz2_v_is_yes(v_ty) && lz2_v_has_err(v_e) &&
               v_e.err == LZ_E_STUCK && u_e == 0u &&
               bad_guard_inc_first(dom_univ, ty_univ, arg_tyish, arg_sort) !=
                   good_guard(dom_univ, ty_univ, arg_tyish, arg_sort),
               "实测同一格是 STUCK / used==0 ⇒ 错误实现的 INC 与它**不同** ⇒ "
               "E-1/D-6 抓出它（§TODO-B4-INC 预告的正是这一次变色）");
            ck(good_guard(1, 1, 1, 0) == BADK_YES &&
               bad_guard_inc_first(1, 1, 1, 0) == BADK_YES,
               "非恒真：域本身是宇宙（A-5 那一格：`dom_univ=1`）时两个模型都答 YES"
               " ⇒ 该错误只在『域要元素』那一支出错");
        }

        /* ---------------- 违规样例 C：`out_used` 的记账 ---------------- */
        {
            lz2_term sig1 = pii(srt(0u), srt(0u));    /* **1 层**签名 */
            lz2_term b1[1];
            lz2_term a4[4];
            uint32_t u_c = 99u;
            lz2_verdict v_c;

            b1[0] = srt(0u);
            (void)theta_reset(th, b1, 1u);
            a4[0] = vvar(0u);
            a4[1] = vvar(0u);
            a4[2] = vvar(0u);
            a4[3] = vvar(0u);
            v_c = chk(th, sig1, a4, 4u, &u_c);

            ck(bad_used_reports_nargs(4u) == 4u,
               "**违规样例 C（used 报成实参个数）：C-3 那一格答 used==4**"
               "（把只比较过的 1 层说成 4 层）");
            ck(lz2_v_is_yes(v_c) && u_c == 1u &&
               bad_used_reports_nargs(4u) != u_c,
               "实测同一格是 YES / used==1 ⇒ 错误实现与实测**不同** ⇒ C-3 抓出它");
            ck(bad_used_reports_nargs(2u) == 2u &&
               bad_used_reports_nargs(2u) != u_good,
               "同一个错误实现在 B-5 那一格答 used==2（实测 1）⇒ B-6 也抓它");
        }

        /* ---------------- 违规样例 D：资源边界（静默截断） ---------------- */
        {
            lz2_term a1[1];
            uint32_t n1 = (uint32_t)LZ2_SIG_STACK_ARGS + 1u;
            uint32_t u_i = 99u;
            lz2_verdict v_i;

            a1[0] = vvar(0u);
            v_i = chk(th, pii(srt(0u), srt(0u)), a1, n1, &u_i);
            ck(bad_clamp_nargs(n1) == (uint32_t)LZ2_SIG_STACK_ARGS &&
               bad_clamp_nargs(n1) != n1,
               "**违规样例 D（静默截断）：nargs > LZ2_SIG_STACK_ARGS 被答成 64**"
               "（悄悄改小请求、不报 ARENA_FULL）");
            ck(lz2_v_has_err(v_i) && v_i.err == LZ_E_ARENA_FULL && u_i == 0u &&
               bad_clamp_nargs(n1) != u_i,
               "实测同一请求是 ARENA_FULL / used==0 ⇒ 错误实现『假装查了 64 层』"
               "与它**不同** ⇒ I-1/I-2 抓出它");
        }
    }

    /* ================================================================== */
    printf("\n[x] 未验证（如实登记，**不是**通过）：%d\n", g_skip);
    printf("\n通过 %d / 失败 %d\n", g_pass, g_fail);
    if (g_fail != 0) {
        printf("有失败\n");
        return 1;
    }
    /* 2026-11-16 round240: denominator was hardcoded to the numerator. [audit14 F1] */
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return 0;
}

/* ============================================================================
 * §TODO-B4-INC —— 守卫 ② 不可达（登记，**未**改实现；属 CIC-B4 的产物）
 * ============================================================================
 *
 * ## 现象
 *
 *   `argcheck.c` 的 `ac_kind_guard` 里两条守卫的顺序：
 *
 * ```text
 *     ① if (!dom_univ && ty_univ && arg_tyish)                    ⇒ STUCK
 *     ② if (!dom_univ && (is_sort(warg) || is_app(wty)))          ⇒ INC(LZ2_CUT_LEVEL)
 * ```
 *
 *   `arg_tyish = is_sort(warg) || is_app(warg)`。所以 `warg` 是 `Sort` 时，
 *   ① 与 ② **同时**成立，而 ① 在前 ⇒ ② 的这一半**永远不可达**。
 *   于是 ② 的注释（"`warg` 是 `Sort`（实参是类型）⇒ INC"）与代码行为相反。
 *
 * ## `CIC-B5` 的判断（为什么不改）
 *
 *   · ① 的注释自己写得很清楚："实参是一个类型、该位置要一个元素 ⇒ **确定错**"。
 *     "实参是宇宙"正是最典型的"类型当元素" ⇒ STUCK 是**可判定**的方向。
 *   · 契约（`infer.h:349-357`）里那条 INC 说的是**另一格**：域本身是
 *     `Pi`/`Lam`/`Ind`/`Case`/`Fix`（比较对象是"类型的类型"）。`wdom` 是 `Pi`
 *     并不意味着 `wdom` 是 `Sort` ⇒ ② 真正可达的是 `is_app(wty)` 那一半。
 *   · ⇒ 本文件把 D-6 / E-1 的期望落成 **STUCK**（依据写在各自的注释里）。
 *
 * ## 若要改实现，本文件会怎么反应
 *
 *   把 ② 挪到 ① 之前（或收紧 ①）⇒ D-6 / E-1 **立刻变红**。这是**提醒**，
 *   不是回归：届时请连同这两条的注释与本段一起更新。
 *
 * ============================================================================
 * §H-B6-CLOSED —— `j >= 1` 的实参视角（**已修**；CIC-B5 的修法方向是错的）
 * ============================================================================
 *
 * ## 根因（与 CIC-B5 的诊断**不同**）
 *
 *   CIC-B5 说"`args[j]` 的 `Var` 被遮蔽平移了 ⇒ 应当先 `lift(j)` 再 infer"。
 *   **那个诊断反了**：实参的编号**没有**被平移 —— 它本来就相对**调用时刻**的 Θ。
 *   真正的毛病是 `argcheck.c` 在**扩展后**的 Θ 上 infer 外部编号的实参：
 *
 * ```text
 *     旧 ②：infer(args[j]) 在 Θ' = saved + j 层下 ⇒ 读的是 Θ' 的 Var i
 *           而 Θ' 的 Var i（i < j）是**刚 push 的第 i 个实参类型**
 *           ⇒ 第 j >= 1 层恒真 ⇒ **假 YES**
 *     新 ②：pop_to(saved) 后 infer ⇒ 读的就是外部第 i 层 ⇒ 正确
 * ```
 *
 * ## 为什么"lift 实参"反而是错的（两段互斥注释里的那一段）
 *
 * ```text
 *     lift(arg, j) 把实参的自由 Var 全部 +j；
 *     而实参的编号**本来**就是外部的 ⇒ 变成"外部环境里第 i+j 层"
 *     ⇒ 在 `saved + j` 的 Θ 下 lookup_ex 取到的是**外部的第 i+j 层**，
 *       它通常不存在 ⇒ BAD_DEBRUIJN（不是 STUCK）
 *     实测 ：probe_theta_choice.c P-b —— 扩展夹具 [Var0, Var2] +
 *       调用时刻 Θ ⇒ `INC err=BAD_DEBRUIJN used=1`。
 * ```
 *
 *   ⇒ 两个错误方向各修一半都是错的：
 *       "lift 实参"            ⇒ 编号错（双重 +j）
 *       "不 lift + 扩展 Θ"     ⇒ Θ 错（读成刚 push 的类型）
 *     正确答案是**第三种**：编号不动、Θ 回到 saved（`argcheck.c` 的 ② + ②'）。
 *
 * ## 证据（可复跑）
 *
 *   探针 → 探针（PASS 10/10）：
 *
 * ```text
 *   [P-a] 外部夹具 args=[Var0,Var1]   EXT ⇒ YES used=2（假 YES）  SAV ⇒ STUCK used=1
 *   [P-b] 扩展夹具 args=[Var0,Var2]   EXT ⇒ STUCK used=1           SAV ⇒ BAD_DEBRUIJN used=1
 *   [P-c] Θ=[P] args=[Var0,Var0]      EXT ⇒ YES 2                  SAV ⇒ YES 2（两实现都过）
 *   [P-d] args=[Var1,Var1]            两者 ⇒ STUCK used=0（j=0 永远用原 Θ）
 *   [P-e] 空 Θ args=[Var1,Var0]       两者 ⇒ BAD_DEBRUIJN used=0（j=0 同一条底线）
 * ```
 *
 * ## 夹具的处理（B-5 / D-4）
 *
 *   两者的 `args[1]` 从 `Var 2` 改成 `Var 1`，并在原地注释里写明为什么。
 *   实测 ：改之前（新实现 + `Var 2`）⇒ `BAD_DEBRUIJN used=1`，B-5 与 D-4 红；
 *   改之后 25/25 全绿。
 *
 * ## 仍然诚实的边界
 *
 *   · 本文件**没有**"第 1 层域合法引用 x0（`x : A`）"的用例 ——
 *     那需要"元素世界"（本仓没有 `Case`，见文件头 §诚实边界）。
 *     ⇒ ②' 的**回推**（`ac_repush_prefix`）今天只有"结构上必须存在"的证据
 *       （③ 之后那行 `depth == saved + j + 1` 的断言），没有**语义**用例。
 *     这是**已登记的缺口**，不是"已验证"。
 *   · 若要补它：造一个 `Pi(A : Type 0). Pi(_ : A). …` 的签名 + 一个
 *     `infer(var) = Var k` 的实参（Θ 里让某格的类型**按 de Bruijn 引用外层**）。 */










