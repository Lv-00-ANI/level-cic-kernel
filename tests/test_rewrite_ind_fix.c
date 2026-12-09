/* test_rewrite_ind_fix.c -- `Ind` / `Fix` 的遍历
 *
 * ## 本文件钉住什么
 *
 * `rewrite.c` 修前对 `Ind` / `Fix` 在白名单里**明确拒绝**（`LZ_E_BAD_REF`）。
 * 实测 *
 *     lz2_rewrite(Ind, cb)  err=17 visits=0      ← 没进去
 *     lz2_lift(Ind, 1)      err=17
 *     lz2_subst_var(Ind,1,..) err=17
 *     lz2_rewrite(Fix, cb)  err=17 visits=0
 *
 * ⇒ **不是**静默原样返回（那会是 `err=0, out==e`），而是**显式拒绝**。
 *   但那仍然不够：`sub_cb` 在 `lift` 失败时**不设** `has_result` ⇒
 *   调用者会拿到"未替换"的项而**不知道**失败过 —— 静默错位在**上一层**。
 *
 * ## 六组用例（任务书 ①~⑥）
 *
 *   ① params 里的 Var       lift 1 ⇒ Var 0 变 Var 1
 *   ② indices 里的 Var      同上
 *   ③ ctors 里的 Pi 链       链上的 Var 正确处理（含"体在 offset+1"）
 *   ③b ctor 链**含自由 Var**   ⇒ **显式失败**（诚实边界 H-B7-1）
 *   ④ Fix 的 5 个字段各一个 Var ⇒ lift 1 后各自 +1
 *   ⑤ Fix 的 F 里的 binder      ⇒ 内层受绑的 Var **不动**（de Bruijn）
 *   ⑥ 对照组：无 Var 的 Ind/Fix ⇒ lift 后**逐字节相同**（句柄相同）
 *
 *  断言全部用**逐字段 / 逐元素**的方式（`lz2_struct_eq` 对 `Ind` / `Fix`
 *   在 `test_subst_leaf.c` 里记着是"阶段 A 的占位"）—— 见那个文件头。
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 * 五个「说得通的错误实现」，每个都是本文件某一段所钉规则的回退版；断言分两组：
 * 错答案是什么、它与**本次实测**的答案不同（末尾那节自己重跑夹具，实测值不是
 * 抄来的常量）。
 *
 *   · `bad_ind_elem_offset`         Ind 的表元用写死 0u（丢掉外层 binder 深度）
 *   · `bad_construct_arg_offset`    Construct 的实参用入口 `base_off`（不是 fr.offset）
 *   · `bad_pi_body_depth`           Pi 的体少算一层（`outer + n - 1`）
 *   · `bad_fix_field_offset`        Fix 的 5 个字段当成 `F` 的体内（offset + 1）
 *   · `bad_lift_ignores_depth`      lift 忽略 binder 深度（受绑的 Var 也被抬）
 */
#include "term.h"
#include "rewrite.h"
#include "subst.h"

#include <stdio.h>

static unsigned char g_buf[1u << 22];
static int g_pass = 0;
static int g_fail = 0;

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

/* 断言 `t` 是 `Var(expect)`，**按索引判**而不是按句柄判：
 * `lift` 会**新建**节点（`lift_cb` 走 `lz2_var(i + d)`）⇒ 句柄必然不同。 */
static int is_var_idx(const lz2_arena *a, lz2_term t, uint32_t expect) {
    uint32_t i = 0u;
    if (lz2_try_bvar_idx(a, t, &i) != LZ_OK) return 0;
    return i == expect;
}

static lz2_table mk_tbl(lz2_arena *a, const lz2_term *v, uint32_t n) {
    lz2_table t;
    uint32_t i;
    if (lz2_table_new(a, &t) != LZ_OK) { g_fail += 1; return t; }
    for (i = 0u; i < n; i += 1u) {
        if (lz2_fill(a, &t, v[i]) != LZ_OK) { g_fail += 1; }
    }
    return t;
}

/* 取 `Ind` 第 `s` 张表的第 0 个元素（s: 0=params 1=indices 2=ctors）。 */
static lz2_err ind_elem0(lz2_arena *a, lz2_term ind, int s, uint32_t *out) {
    lz2_table tb;
    lz2_err e;
    e = (s == 0) ? lz2_try_ind_params(a, ind, &tb)
      : (s == 1) ? lz2_try_ind_indices(a, ind, &tb)
                 : lz2_try_ind_ctors(a, ind, &tb);
    if (e != LZ_OK) return e;
    return lz2_table_get(a, tb, 0u, out);
}

static lz2_err fix_field(lz2_arena *a, lz2_term fix, uint32_t k,
                         uint32_t *out) {
    lz2_table r;
    lz2_err e = lz2_try_fix_refs(a, fix, &r);
    if (e != LZ_OK) return e;
    return lz2_table_get(a, r, k, out);
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 `[违规样例]` 一节里使用）          */
/* ------------------------------------------------------------------ */

/* de Bruijn 位移的**正确**规则（`src/subst.c:75` 的 `lift_cb`）：
 * `i >= depth`（自由）⇒ `i + d`；否则受绑 ⇒ **不动**。 */
static uint32_t lift_index(uint32_t i, uint32_t depth, uint32_t d) {
    return (i >= depth) ? (i + d) : i;
}

/* 错误 A（回退 D-2 的前一半）：`Ind` 的三张表元用**写死 0u**，而不是外层
 * binder 深度。⑦ (a) 里 `Ind` 在 Lam 的体内（外层深度 1）⇒ `Var 0` 被当成
 * 自由 ⇒ 抬成 `Var 1`（静默错位，`err = 0`）。 */
static uint32_t bad_ind_elem_offset(uint32_t outer) {
    (void)outer;                 /* 缺陷：外层 binder 深度被丢掉 */
    return 0u;
}

/* 错误 B（回退 D-2 的后一半）：`Construct` 的实参用**入口的 `base_off`**，
 * 而不是当前的 `fr.offset`。`base_off` 在顶层是 0 ⇒ binder 之下的实参被
 * 当成"没有外层绑定" ⇒ `Var 0` 抬成 `Var 1`。 */
static uint32_t bad_construct_arg_offset(uint32_t base_off, uint32_t fr_offset) {
    (void)fr_offset;             /* 缺陷：用的是入口偏移 */
    return base_off;
}

/* 错误 C（③b2 的对立面）：`Pi` 的体**少算一层** —— `n` 层 `Pi` 的体只按
 * `outer + n - 1` 层处理（正确是 `outer + n`）。于是 2 层链的体 `Var 1`
 * 被当成自由 ⇒ 抬成 `Var 2`。 */
static uint32_t bad_pi_body_depth(uint32_t n_pi, uint32_t outer) {
    return outer + ((n_pi > 0u) ? n_pi - 1u : 0u);
}

/* 错误 D（④）：把 `Fix` 的 5 个字段都当成 `F` 的**体内**（offset + 1），
 * 而正确是全部与 `Fix` 同层（offset 原样）。`refs[0] = Var 0` 于是不动，
 * 而正确是 `Var 1`。 */
static uint32_t bad_fix_field_offset(uint32_t outer) {
    return outer + 1u;           /* 缺陷：Fix 自己被当成了 binder */
}

/* 错误 E（⑤）：忽略 binder 深度 —— 所有 `Var` 一律 `+d`。于是被内层 Lam
 * 绑住的 `Var 0` 也被抬成 `Var 1`（de Bruijn 被破坏）。 */
static uint32_t bad_lift_ignores_depth(uint32_t i, uint32_t d) {
    return i + d;                /* 缺陷：没有 `i >= depth` 这道守卫 */
}

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;

    lz2_term s0 = 0, s1 = 0;
    lz2_term v0 = 0, v1 = 0, v2 = 0, v3 = 0;

    printf("Ind / Fix 的遍历（CIC-B7）\n");
    printf("==============================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 200000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;
    (void)lz2_sort(a, 0u, &s0);
    (void)lz2_sort(a, 1u, &s1);
    (void)lz2_var(a, 0u, &v0);
    (void)lz2_var(a, 1u, &v1);
    (void)lz2_var(a, 2u, &v2);
    (void)lz2_var(a, 3u, &v3);

    /* ================================================================== */
    printf("[① params 里的 Var]\n");
    /* ================================================================== */
    {
        lz2_term ctor = 0, ind = 0, out = 0, got = 0;
        lz2_table par, idc, cts;
        lz2_term pv[1];

        /* ctor 链**不含**自由 Var（终点域是 Sort 0）—— 见 ③b 的边界 */
        ck(lz2_pi(a, s0, s0, 0u, &ctor) == LZ_OK, "① 建 Pi(Sort 0, Sort 0)");
        pv[0] = v0;
        par = mk_tbl(a, pv, 1u);
        idc = mk_tbl(a, NULL, 0u);
        {
            lz2_term cv[1];
            cv[0] = ctor;
            cts = mk_tbl(a, cv, 1u);
        }
        ck_flow(lz2_ind(a, par, idc, cts, &ind), "① 建 Ind(params=[Var 0])");

        ck_flow(lz2_lift(a, ind, 1u, &out), "① lift 1 必须成功");
        ck(out != ind, "① 结果**是新节点**（params 被真的改了）");
        ck_flow(ind_elem0(a, out, 0, &got), "① 读 params[0]");
        ck(is_var_idx(a, got, 1u), "① params[0] : Var 0 ⇒ **Var 1**");
    }

    /* ================================================================== */
    printf("\n[② indices 里的 Var]\n");
    /* ================================================================== */
    {
        lz2_term ctor = 0, ind = 0, out = 0, got = 0;
        lz2_table par, idc, cts;
        lz2_term iv[1];
        (void)lz2_pi(a, s0, s0, 0u, &ctor);
        par = mk_tbl(a, NULL, 0u);
        iv[0] = v0;
        idc = mk_tbl(a, iv, 1u);
        {
            lz2_term cv[1];
            cv[0] = ctor;
            cts = mk_tbl(a, cv, 1u);
        }
        ck_flow(lz2_ind(a, par, idc, cts, &ind), "② 建 Ind(indices=[Var 0])");

        ck_flow(lz2_lift(a, ind, 1u, &out), "② lift 1 必须成功");
        ck_flow(ind_elem0(a, out, 1, &got), "② 读 indices[0]");
        ck(is_var_idx(a, got, 1u), "② indices[0] : Var 0 ⇒ **Var 1**");
    }

    /* ================================================================== */
    printf("\n[③ ctors 的 Pi 链：链上的 Var 与 offset]\n");
    /* ================================================================== */
    {
        /* ctor = Pi(A : Type). Pi(n : Var 2). Var 2
         *
         * 外层视角：第 1 个 binder 的域 Sort 0（不涉及 Var），
         * 第 2 个 binder 的域 `Var 2`（越过 2 个 binder 指外面），
         * 体 `Var 2`（越过 2 个 binder）。
         * lift 1 之后：**域里的 Var 2 在 offset=1 层被处理 ⇒ Var 3**；
         * 体里的 `Var 2` 在 offset=2 层仍然自由 ⇒ 也变 Var 3。
         * 实测 用 `for_each` 量过 offset：Pi 的域 0、体 1；再一层域 1、体 2。 */
        lz2_term inner = 0, ctor = 0, ind = 0, out = 0;
        lz2_term got = 0, gdom = 0, gbod = 0;
        lz2_table par, idc, cts;
        lz2_term cv[1];
        (void)lz2_pi(a, v2, v2, 0u, &inner);
        ck(lz2_pi(a, s0, inner, 0u, &ctor) == LZ_OK,
           "③ 建 ctor = Pi(Sort 0, Pi(Var 2, Var 2))");
        par = mk_tbl(a, NULL, 0u);
        idc = mk_tbl(a, NULL, 0u);
        cv[0] = ctor;
        cts = mk_tbl(a, cv, 1u);
        ck_flow(lz2_ind(a, par, idc, cts, &ind), "③ 建 Ind(ctors=[Pi 链])");

        /* ③a 先固定一条**必须成立**的弱判据：整条链只被**问一次**在 offset 0，
         *     它的内部由 Pi 分支自己算 ⇒ 只要 ctor 里有 Var 就会被改写。 */
        e = lz2_lift(a, ind, 1u, &out);
        if (e == LZ_OK) {
            ck_flow(ind_elem0(a, out, 2, &got), "③ 读 ctors[0]");
            /*  这里原写 `binding_bod(a, **gdom**, ...)`
             * —— 把 `got` 的**域**当成了项。而且整段在 `if (e == LZ_OK)` 里，修前 `e` 恒为 255
             * （rewrite 拒绝重建 ctors）⇒ **这两条断言从未执行过**（死代码）。
             * D-2 修好后它们第一次真跑，且立刻暴露了这个 typo。 */
            ck(lz2_try_binding_dom(a, got, &gdom) == LZ_OK &&
               lz2_try_binding_bod(a, got, &gbod) == LZ_OK,
               "③ ctors[0] 仍是 2 层 Pi 链");
            /* `gbod` 是**内层 Pi**本身（不是 Var）。并排探针实测：
             * 内层 Pi 的**域**与**体**均为 `Var 3` ⇒ 取域再判。 */
            {
                lz2_term gin = 0;

                ck(lz2_try_binding_dom(a, gbod, &gin) == LZ_OK && is_var_idx(a, gin, 3u),
                   "③ 内层域 Var 2 ⇒ **Var 3**（offset 1 层 + lift 1）");
            }
        }
        /*  旧版在这里断言 `LZ_E_INTERNAL`（"H-B7-1：ctor 表装不下新句柄"）。
         * 实测该理由**在代码顺序上不成立**（`lz2_fill` 在 `lz2_ind` 之前），
         * 并且修好后 ctor 表确实被正确重建（并排探针：`Pi(S0, Pi(Var 3, Var 3))`）。
         * ⇒ 断言改成"被改写且结果不是原项"。 */
        ck(e == LZ_OK && out != ind,
           "**③b ctor 链含自由 Var ⇒ 成功改写**（D-2：ctors 表不是“装不下”）");

        /* ③b2 **offset 层数的决定性判据**（实测 反证法）
         *
         * ctor = Pi(Sort 0) . Pi(Sort 0) . **Var 1**
         *
         *   链的**体**在第 2 层 ⇒ 它的 offset 是 **2**。
         *   `lift_cb` 的条件是 `i >= depth` ⇒ `1 >= 2` 为假 ⇒ **不动**
         *   ⇒ 结构不变 ⇒ lift 成功且句柄相同。
         *
         *   反证：若实现把 ctor 的外层 offset 写成 +1（或把体少算一层），
         *   体的 offset 会变成 1 ⇒ `1 >= 1` ⇒ 提成 Var 2 ⇒ 结构变化
         *   ⇒ 走 ③b 的失败分支（`LZ_E_INTERNAL`）。
         *
         * ⇒ **③b2 绿 且 ③b 红/绿之分明确**，就钉住了"ctor 链的体在 offset+1"。
         *   实测 探针：err=0，且 `out == ind`。 */
        {
            lz2_term in2 = 0, ct2 = 0, ind2 = 0, o2 = 0;
            lz2_table p2, i2, c2;
            lz2_term cv2[1];
            (void)lz2_pi(a, s0, v1, 0u, &in2);
            ck(lz2_pi(a, s0, in2, 0u, &ct2) == LZ_OK,
               "③b2 建 ctor = Pi(S0). Pi(S0). Var 1");
            p2 = mk_tbl(a, NULL, 0u);
            i2 = mk_tbl(a, NULL, 0u);
            cv2[0] = ct2;
            c2 = mk_tbl(a, cv2, 1u);
            ck_flow(lz2_ind(a, p2, i2, c2, &ind2), "③b2 建 Ind");
            ck_flow(lz2_lift(a, ind2, 1u, &o2), "③b2 lift 成功（体在 offset 2）");
            ck(o2 == ind2,
               "③b2 句柄相同 ⇒ 体的 Var 1 **确实没被提**（offset 正好是 2）");
        }

        /* ③c 同一棵树，lift **0** 是恒等（不遍历 ⇒ 不撞边界、句柄相同） */
        {
            lz2_term same = 0;
            ck_flow(lz2_lift(a, ind, 0u, &same), "③c lift 0 成功");
            ck(same == ind, "③c lift 0 是恒等（句柄相同）");
        }
    }

    /* ================================================================== */
    printf("\n[④ Fix 的 5 个字段各一个 Var]\n");
    /* ================================================================== */
    {
        lz2_term refs[5];
        lz2_term fx = 0, out = 0;
        lz2_table rt;
        uint32_t k;
        /* 5 个字段全是**自由**的 Var 0..3 / Var 0
         * ⇒ lift 1 后每个都 +1（Fix 自身不打开 banner ⇒ 5 个字段都是 offset 0） */
        refs[0] = v0;   /* A  */
        refs[1] = v1;   /* R  */
        refs[2] = v2;   /* wf */
        refs[3] = v3;   /* P  */
        refs[4] = v0;   /* F  */
        rt = mk_tbl(a, refs, 5u);
        ck_flow(lz2_fix(a, rt, &fx), "④ 建 Fix(refs[5])");

        ck_flow(lz2_lift(a, fx, 1u, &out), "④ lift 1 必须成功");
        for (k = 0u; k < 5u; k += 1u) {
            uint32_t got = 0u;
            uint32_t want = (k == 0u || k == 4u) ? 1u : (k + 1u);
            ck_flow(fix_field(a, out, k, &got), "④ 读 refs[k]");
            if (!is_var_idx(a, got, want)) {
                printf("  FAIL  ④ refs[%u] 应为 Var %u\n", (unsigned)k,
                       (unsigned)want);
                g_fail += 1;
            } else {
                g_pass += 1;
            }
        }
    }

    /* ================================================================== */
    printf("\n[⑤ Fix 的 F 里的 binder：内层受绑的 Var **不动**]\n");
    /* ================================================================== */
    {
        lz2_term refs[5];
        lz2_term fbody = 0, fx = 0, out = 0;
        lz2_table rt;
        uint32_t got = 0u, gdom = 0u;
        refs[0] = s0;
        refs[1] = s1;
        refs[2] = s0;
        refs[3] = s1;
        /* F = Lam(Sort 0, Var 0)：体里的 Var 0 **受这个 Lam 绑定**。
         *
         * ⇒ `lift 1` 进 Lam 的体时 offset 是 1；`lift_cb` 的条件是
         *   `i >= depth` ⇒ `0 >= 1` 为假 ⇒ **不动**。
         *   这正是 de Bruijn：外层 lift 不该动受内层 binder 绑住的变量。
         *
         * 实测 校准（探针）：
         *   `Lam(dom=Var0, bod=Var1)` 经 lift 1 得 `Lam(dom=Var1, bod=Var2)`
         *   ⇒ 域的 Var0 是**自由**的（被提）、体的 Var1 也是自由的（被提）。
         *   而这里体的 Var **0** < offset 1 ⇒ 受绑 ⇒ 不动。 */
        ck(lz2_lam(a, s0, v0, 0u, &fbody) == LZ_OK, "⑤ 建 F = Lam(Sort 0, Var 0)");
        refs[4] = fbody;
        rt = mk_tbl(a, refs, 5u);
        ck_flow(lz2_fix(a, rt, &fx), "⑤ 建 Fix");

        ck_flow(lz2_lift(a, fx, 1u, &out), "⑤ lift 1 成功");
        ck_flow(fix_field(a, out, LZ2_FIX_F, &got), "⑤ 读 refs[F]");
        ck_flow(lz2_try_binding_bod(a, got, &gdom), "⑤ F 的体");
        /* 体的 Var 0 仍指那个 Lam ⇒ 索引**必须还是 0** */
        ck(is_var_idx(a, gdom, 0u),
           "⑤ F 的体内 **Var 0 不动**（受 Lam 绑定，de Bruijn）");
        /* 反面对照：若有人把 F 的 offset 写成 +2/+1，这里会变成 Var 1/2 ⇒ 红。 */
        ck(!is_var_idx(a, gdom, 1u) && !is_var_idx(a, gdom, 2u),
           "⑤ 且**不是** Var 1 / Var 2（证明偏移层数没写多）");
    }

    /* ================================================================== */
    printf("\n[⑥ 对照组：不含 Var 的 Ind / Fix ⇒ 逐字节相同]\n");
    /* ================================================================== */
    {
        lz2_term ctor = 0, ind = 0, out = 0;
        lz2_table par, idc, cts;
        lz2_term pv[1], cv[1];

        (void)lz2_pi(a, s0, s1, 0u, &ctor);
        pv[0] = s0;
        cv[0] = ctor;
        par = mk_tbl(a, pv, 1u);
        idc = mk_tbl(a, NULL, 0u);
        cts = mk_tbl(a, cv, 1u);
        ck_flow(lz2_ind(a, par, idc, cts, &ind), "⑥ 建 Ind（无 Var）");
        ck_flow(lz2_lift(a, ind, 1u, &out), "⑥ lift 1 成功");
        ck(out == ind,
           "⑥ Ind **句柄相同**（无改动 ⇒ 原样返回 = 逐字节相同）");
    }
    {
        lz2_term refs[5];
        lz2_term fx = 0, out = 0;
        lz2_table rt;
        refs[0] = s0;
        refs[1] = s1;
        refs[2] = s0;
        refs[3] = s1;
        refs[4] = s0;
        rt = mk_tbl(a, refs, 5u);
        ck_flow(lz2_fix(a, rt, &fx), "⑥ 建 Fix（无 Var）");
        ck_flow(lz2_lift(a, fx, 1u, &out), "⑥ lift 1 成功");
        /* `Fix` 的字段是**节点**不是表头 ⇒ 重建是**允许的**（也是必须的：
         * `Fix` 不保存表头）。判据是**逐字段结构相同**，不是句柄相同。 */
        {
            uint32_t k;
            int same = 1;
            for (k = 0u; k < 5u; k += 1u) {
                uint32_t x = 0u, y = 0u;
                if (fix_field(a, fx, k, &x) != LZ_OK) { same = 0; break; }
                if (fix_field(a, out, k, &y) != LZ_OK) { same = 0; break; }
                if (!lz2_struct_eq(a, (lz2_term)x, (lz2_term)y)) { same = 0; break; }
            }
            ck(same, "⑥ Fix 的 5 个字段**逐字段结构相同**（逐字节相同）");
        }
    }

    /* ================================================================== */
    printf("\n[⑦ 审核 #47 的 D-2：binder 之下 lift 不得移动**被绑定**的 Var]\n");
    /* ================================================================== */
    /* 修前两处重入丢掉了外层 binder 深度（Ind 的表元用写死 0u；Construct 的实参用
     * `base_off`）。在 Lam 之下，那些 Var 是**被绑定**的，lift 只该动自由变量。
     * 修前实测：param0 / arg0 都从 Var 0 变成 Var 1，且 `err = 0`（静默错位）。 */
    {
        lz2_term vv0 = 0, ctor = 0, ind7 = 0;
        lz2_term lam7 = 0, out7 = 0, got7 = 0;
        lz2_table par, idc, cts;
        lz2_term pv[1];

        ck(lz2_var(a, 0u, &vv0) == LZ_OK, "⑦ setup: Var 0");
        ck(lz2_pi(a, s0, s0, 0u, &ctor) == LZ_OK, "⑦ setup: Pi(S0,S0)");
        pv[0] = vv0;
        par = mk_tbl(a, pv, 1u);
        idc = mk_tbl(a, NULL, 0u);
        {
            lz2_term cv[1];

            cv[0] = ctor;
            cts = mk_tbl(a, cv, 1u);
        }
        ck_flow(lz2_ind(a, par, idc, cts, &ind7), "⑦ setup: Ind(params=[Var 0])");

        /* (a) Ind 的表元：整体在 Lam 的体内 ⇒ Var 0 被 Lam 绑定 ⇒ 不动 */
        ck_flow(lz2_lam(a, s0, ind7, 0u, &lam7), "⑦ setup: Lam(S0, Ind)");
        ck_flow(lz2_lift(a, lam7, 1u, &out7), "⑦ (a) lift(Lam(S0, Ind), 1)");
        if (out7 != LZ2_TERM_NONE) {
            const struct lz2_tnode *n = lz2_get(a, out7);

            ck(n != NULL && n->tag == (uint8_t)LZ2_T_LAM, "⑦ (a) 结果仍是 Lam");
            if (n != NULL && n->tag == (uint8_t)LZ2_T_LAM) {
                ck_flow(ind_elem0(a, (lz2_term)n->b, 0, &got7), "⑦ (a) 读体内 Ind 的 params[0]");
                ck(is_var_idx(a, got7, 0u),
                   "**⑦ (a) binder 之下 params[0] 仍是 Var 0**（D-2 修法：Ind 带 offset）");
            }
        }

        /* (b) Construct 的实参：同一形状 */
        {
            lz2_term con7 = 0, lam7b = 0, out7b = 0;
            lz2_term av[1];

            av[0] = vv0;
            ck_flow(lz2_construct(a, ind7, 0u, mk_tbl(a, av, 1u), &con7),
                    "⑦ setup: Construct(ind,0,[Var 0])");
            ck_flow(lz2_lam(a, s0, con7, 0u, &lam7b), "⑦ setup: Lam(S0, Construct)");
            ck_flow(lz2_lift(a, lam7b, 1u, &out7b), "⑦ (b) lift(Lam(S0, Construct), 1)");
            if (out7b != LZ2_TERM_NONE) {
                /* 判据不读 args 表（没有公开访问器）：直接与**期望项**做结构比较。
                 * Var 若被错挪成 Var 1，`lz2_struct_eq` 必为 0。 */
                lz2_term expect7 = 0;

                ck_flow(lz2_lam(a, s0, con7, 0u, &expect7), "⑦ (b) setup: 期望项 Lam(S0, Construct)");
                ck(lz2_struct_eq(a, out7b, expect7) == 1,
                   "**⑦ (b) binder 之下 Construct 实参仍是 Var 0**（D-2 修法：实参用 fr.offset）");
            }
        }
    }

    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    /* ================================================================== */

    /* ---- A：Ind 的表元用写死 0u（回退 D-2 的前一半） ---- */
    {
        lz2_term vv = 0, ct = 0, ind = 0, lm = 0, ou = 0, el = 0;
        lz2_table par, idc, cts;
        lz2_term pv[1];
        uint32_t real_idx = 99u;
        int ok = 0;

        (void)lz2_var(a, 0u, &vv);
        (void)lz2_pi(a, s0, s0, 0u, &ct);
        pv[0] = vv;
        par = mk_tbl(a, pv, 1u);
        idc = mk_tbl(a, NULL, 0u);
        cts = mk_tbl(a, &ct, 1u);
        (void)lz2_ind(a, par, idc, cts, &ind);
        (void)lz2_lam(a, s0, ind, 0u, &lm);          /* Ind 在 Lam 的体内 */
        if (lz2_lift(a, lm, 1u, &ou) == LZ_OK) {
            const struct lz2_tnode *n = lz2_get(a, ou);

            if (n != NULL && n->tag == (uint8_t)LZ2_T_LAM &&
                ind_elem0(a, (lz2_term)n->b, 0, &el) == LZ_OK &&
                lz2_try_bvar_idx(a, el, &real_idx) == LZ_OK) {
                ok = 1;
            }
        }
        ck(ok && real_idx == 0u &&
           lift_index(0u, bad_ind_elem_offset(1u), 1u) == 1u &&
           lift_index(0u, bad_ind_elem_offset(0u), 1u) == 1u,
           "**违规样例 A（Ind 表元用写死 0u）**：Lam 之下 params[0] 答 **Var 1**；"
           "本次实测是 Var 0（⑦ (a)）⇒ 该判据抓得出它；"
           "非恒真：外层深度本就是 0 时它答 Var 1 —— 与 ① 的实测一致");
        ck(ok && lift_index(0u, bad_ind_elem_offset(1u), 1u) != real_idx,
           "违规样例 A：错答案 Var 1 与本次实测的 Var 0 不同");
    }

    /* ---- B：Construct 的实参用入口 base_off（回退 D-2 的后一半） ---- */
    {
        lz2_term vv = 0, ct = 0, ind = 0, con = 0, lm = 0, ou = 0, exp = 0;
        lz2_table par, idc, cts;
        lz2_term pv[1], av[1];
        int real_same = 0;

        (void)lz2_var(a, 0u, &vv);
        (void)lz2_pi(a, s0, s0, 0u, &ct);
        pv[0] = ct;
        par = mk_tbl(a, pv, 1u);
        idc = mk_tbl(a, NULL, 0u);
        cts = mk_tbl(a, &ct, 1u);
        (void)lz2_ind(a, par, idc, cts, &ind);
        av[0] = vv;
        (void)lz2_construct(a, ind, 0u, mk_tbl(a, av, 1u), &con);
        (void)lz2_lam(a, s0, con, 0u, &lm);
        if (lz2_lift(a, lm, 1u, &ou) == LZ_OK) {
            (void)lz2_lam(a, s0, con, 0u, &exp);     /* 期望：实参仍是 Var 0 */
            real_same = lz2_struct_eq(a, ou, exp);
        }
        ck(real_same == 1 &&
           lift_index(0u, bad_construct_arg_offset(0u, 1u), 1u) == 1u &&
           lift_index(0u, bad_construct_arg_offset(0u, 0u), 1u) == 1u,
           "**违规样例 B（Construct 实参用 base_off）**：Lam 之下实参答 **Var 1**；"
           "本次实测与 Lam(S0, Construct(…Var 0…)) 结构相同（⑦ (b)）⇒ 抓得出；"
           "非恒真：入口与当前偏移同为 0 时它答 Var 1，与正确规则一致");
        ck(real_same == 1 &&
           lift_index(0u, bad_construct_arg_offset(0u, 1u), 1u) != 0u,
           "违规样例 B：错答案 Var 1 与本次实测的 Var 0 不同");
    }

    /* ---- C：Pi 的体少算一层（③b2 的边界） ---- */
    {
        lz2_term in2 = 0, ct = 0, ind = 0, ou = 0, c0 = 0, b1 = 0, b2 = 0;
        lz2_table par, idc, cts;
        lz2_term cv[1];
        uint32_t real_idx = 99u;
        int ok = 0;

        (void)lz2_pi(a, s0, v1, 0u, &in2);          /* Pi(S0, Var 1) */
        (void)lz2_pi(a, s0, in2, 0u, &ct);          /* Pi(S0, <in2>) */
        par = mk_tbl(a, NULL, 0u);
        idc = mk_tbl(a, NULL, 0u);
        cv[0] = ct;
        cts = mk_tbl(a, cv, 1u);
        (void)lz2_ind(a, par, idc, cts, &ind);
        if (lz2_lift(a, ind, 1u, &ou) == LZ_OK &&
            ind_elem0(a, ou, 2, &c0) == LZ_OK &&
            lz2_try_binding_bod(a, c0, &b1) == LZ_OK &&
            lz2_try_binding_bod(a, b1, &b2) == LZ_OK &&
            lz2_try_bvar_idx(a, b2, &real_idx) == LZ_OK) {
            ok = 1;
        }
        ck(ok && real_idx == 1u &&
           lift_index(1u, bad_pi_body_depth(2u, 0u), 1u) == 2u &&
           lift_index(3u, bad_pi_body_depth(2u, 0u), 1u) ==
               lift_index(3u, 2u, 1u),
           "**违规样例 C（Pi 的体少算一层）**：2 层链的体答 **Var 2**；"
           "本次实测仍是 Var 1（③b2：句柄相同）⇒ 抓得出；"
           "非恒真：同一个错误深度下，真自由的 Var 3 仍被正确地抬成 Var 4");
        ck(ok && lift_index(1u, bad_pi_body_depth(2u, 0u), 1u) != real_idx &&
           lift_index(1u, 2u, 1u) == real_idx,
           "违规样例 C：错答案 Var 2 ≠ 本次实测的 Var 1；"
           "而按正确深度 2 算出的索引与实测一致 ⇒ 模型不是恒错");
    }

    /* ---- D：Fix 的 5 个字段当成 F 的体内（回退 ④ 的 offset 规则） ---- */
    {
        lz2_term refs[5];
        lz2_term fx = 0, ou = 0, f0 = 0;
        lz2_table rt;
        uint32_t real_idx = 99u;
        int ok = 0;

        refs[0] = v0;   /* A  */
        refs[1] = v1;   /* R  */
        refs[2] = v2;   /* wf */
        refs[3] = v3;   /* P  */
        refs[4] = v0;   /* F  */
        rt = mk_tbl(a, refs, 5u);
        (void)lz2_fix(a, rt, &fx);
        if (lz2_lift(a, fx, 1u, &ou) == LZ_OK &&
            fix_field(a, ou, 0u, &f0) == LZ_OK &&
            lz2_try_bvar_idx(a, f0, &real_idx) == LZ_OK) {
            ok = 1;
        }
        ck(ok && real_idx == 1u &&
           lift_index(0u, bad_fix_field_offset(0u), 1u) == 0u &&
           lift_index(3u, bad_fix_field_offset(0u), 1u) == lift_index(3u, 0u, 1u),
           "**违规样例 D（Fix 的字段当成 F 的体内）**：refs[0] 答 **Var 0**；"
           "本次实测是 Var 1（④）⇒ 抓得出；"
           "非恒真：同一个错误偏移下 Var 3 仍被抬成 Var 4（自由变量那一半是对的）");
        ck(ok && lift_index(0u, bad_fix_field_offset(0u), 1u) != real_idx,
           "违规样例 D：错答案 Var 0 与本次实测的 Var 1 不同");
    }

    /* ---- E：lift 忽略 binder 深度（⑤ 的 de Bruijn 规则） ---- */
    {
        lz2_term refs[5];
        lz2_term fb = 0, fx = 0, ou = 0, ff = 0, bod = 0;
        lz2_table rt;
        uint32_t real_idx = 99u;
        int ok = 0;

        refs[0] = s0;
        refs[1] = s1;
        refs[2] = s0;
        refs[3] = s1;
        (void)lz2_lam(a, s0, v0, 0u, &fb);           /* F = Lam(S0, Var 0) */
        refs[4] = fb;
        rt = mk_tbl(a, refs, 5u);
        (void)lz2_fix(a, rt, &fx);
        if (lz2_lift(a, fx, 1u, &ou) == LZ_OK &&
            fix_field(a, ou, LZ2_FIX_F, &ff) == LZ_OK &&
            lz2_try_binding_bod(a, ff, &bod) == LZ_OK &&
            lz2_try_bvar_idx(a, bod, &real_idx) == LZ_OK) {
            ok = 1;
        }
        ck(ok && real_idx == 0u && bad_lift_ignores_depth(0u, 1u) == 1u &&
           bad_lift_ignores_depth(2u, 1u) == lift_index(2u, 1u, 1u),
           "**违规样例 E（忽略 binder 深度）**：F 的体内 Var 0 答 **Var 1**；"
           "本次实测仍是 Var 0（⑤：受内层 Lam 绑定）⇒ 抓得出；"
           "非恒真：真自由的 Var 2 它仍抬成 Var 3 —— 与正确规则一致");
        ck(ok && bad_lift_ignores_depth(0u, 1u) != real_idx,
           "违规样例 E：错答案 Var 1 与本次实测的 Var 0 不同");
    }

    printf("\n==============================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
