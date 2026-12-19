/* test_faces_equiv.c -- 可见面等价性测试（VIS-01 / REFERENCE-KOKA-ANDROMEDA §4.1 的 (a)
 *
 * ============================================================================
 * 这个文件**只回答一个问题**，并且允许答案是否定的
 * ============================================================================
 *
 * 问题：**面 2（TypeBody）/ 面 3（Strong）/ 面 4（Conv）
 *        在 `whnf` 的归约结果上可区分吗？**
 *
 *     若**全部相同**  => 三个面在归约上不可区分 => §1.2.5 的 (a) 不可能
 *     若**有不同**    => 打印那个项 => (a) 可能 => **停手，上报**
 *
 * 本文件是**证伪装置**：它的正常结局是 "0 处差异"。
 * 因此它必须自己证明"即使有差异我也能看见"——见第 [4] 段。
 *
 * ----------------------------------------------------------------------------
 * 判据（按任务书）
 * ----------------------------------------------------------------------------
 *   · 项集 >= 50，覆盖全部六构造子（Sort / Var / Const / Pi / Lam / App），
 *     含深层嵌套、应用串、δ→β 串联、opaque 常量、递归常量、ε 链。
 *   · **控制变量**：除 `face`/`vis` 外，两次调用的 arena / env / 对象表 /
 *     Δ / fuel 起点**完全相同**，且 Δ 每次调用前清零（Δ 是**一次调用**的
 *     状态，K-3.5；不清零会把"上一次展开过"误记成"这一面展开了"）。
 *   · **测试本身要能判红**：第 [4] 段故意让"面 4"与"面 2"传不同的 vis
 *     （vis={面2} 配 face=面4 ⇒ `vis & face == 0`），若结果**仍**相同，
 *     则本测试的观测窗是死的，全绿不算数。
 *
 * ----------------------------------------------------------------------------
 * 三个"面配置"就是 whnf.c:364-390 里 {KAPPA, NU} 映射到的**形状**
 * ----------------------------------------------------------------------------
 *   P_TYPING : face=面2, vis={面2}      （旧「判型进入感」取值的形状）
 *   P_CONV   : face=面4, vis={面4}      （旧「判等进入感」取值的形状）
 *   P_STRONG : face=面3, vis={面3}      （面 3：src/ 下**零调用点**，此处补上）
 *
 * 每个面配置的输入 = {该面 vis} / 全集 / 空集（单元素 vis 是上面两个真实
 * 入口的**实际**形态，全集是"三面都开"，空集是 lz2_whnf_no_delta 的形状）。
 * ⇒ 每个项 3 面 × 3 vis = 9 次 whnf。
 *
 * ----------------------------------------------------------------------------
 * 比较的是**整个 Verdict**，不只是结果项
 * ----------------------------------------------------------------------------
 *   两个面的差异可以藏在三个地方：结果项、kind（YES/NO/INC）、cut/err。
 *   只比结果项会漏掉"一面 YES 一面 INC"这种差异 => 三类全比。
 *   另外**返回值**与 delta 里的已展开集合也比（后者记录"穿过了哪些常量"）。
 * ============================================================================
 *  违规样例（变异对照）：第 [⑨] 段。它把 `conv.c` 修前的缺陷（两次 whnf **共用**
 *  一份可变 Δ、不恢复）写成可执行版本，断言它把两个**结构相同**的常量判成 **NO**，
 *  而第 [⑧] 段要求 YES。↯ 实测：删掉 `src/conv.c` 的 `delta->n = snap_n;`
 *  ⇒ 本判据非 0 退出。
 * ============================================================================
 */
#include "whnf.h"
#include "conv.h"   /* ⑧ : the D-1 criterion compares two terms with lz2_conv */

#include <stdio.h>
#include <string.h>

/* ------------------------------------------------------------------ */
/* 对象表（覆盖的可展开形态）                                          */
/* ------------------------------------------------------------------ */
/*
 *   1  c_lam      可展开，体 = λx:Prop.x          （δ 一步停在 Lam）
 *   2  c_pi       可展开，体 = Π(x:Prop).Prop     （δ 一步，非 Lam）
 *   3  c_self     可展开，体 = App(c_self,junk)   （**递归**：靠 Δ 停）
 *   4  c_opaque   有体但 **is_transparent == 0**
 *   5  c_nobody   有常量、**无体**（LZ2_LOOKUP_NO_BODY）
 *   6  c_chain2   可展开，体 = Const 7            （ε 链，一步一常量）
 *   7  c_sort     可展开，体 = Sort 0
 *   8  c_pi_lam   可展开，体 = λx:Prop.λy:Prop.x  （δ 后剩 Lam 待 β）
 *   9  c_missing  常量存在但对象层回 **MISSING**（错误路径）
 *  10  c_bigchain 可展开，第 n 层是 Const(10-n)…… 见 c_const_chain
 *  20+ 其余可展开常量，体 = 一个固定项（由场景填充）
 *
 *  每个场景**重新初始化 arena**（同一块 buf、同一 term_cap）
 *   ⇒ 句柄逐个相同、arena 状态逐位相同 ⇒ 两次调用之间唯一的变量是面配置。
 *   构造是确定性的（无 hash/无时间）⇒ 该因果成立。
 */
#define NOBJ 64u

typedef struct {
    int      has_body;
    int      transparent;
    int      missing;      /* 对象层回 MISSING（错误路径） */
    lz2_term body;
} v_obj;

static v_obj go[NOBJ];

static lz2_lookup v_get_type(void *c, uint32_t o, lz2_term *out) {
    (void)c; (void)o;
    if (out) *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}

static lz2_lookup v_get_body(void *c, uint32_t o, lz2_term *out) {
    const v_obj *e = (const v_obj *)c + (size_t)o;
    /* (o) 参数必须用上：本文件第一版写成了 `(void)o;` 而只读 c[0]
     * —— 于是**每个常量都变成了 0 号常量**，所有可展开的常量都读不到体。
     * 它会让【面间差异】恢在一个恒空的物体上——比不认真还坏。 */
    if (out) *out = LZ2_TERM_NONE;
    if (e->missing) return LZ2_LOOKUP_MISSING;
    if (!e->has_body) return LZ2_LOOKUP_NO_BODY;
    if (!e->transparent) return LZ2_LOOKUP_NO_BODY;   /* opaque */
    if (out) *out = e->body;
    return LZ2_LOOKUP_OK;
}

static int v_trans(void *c, uint32_t o) {
    return ((const v_obj *)c + (size_t)o)->transparent;
}

static uint32_t v_height(void *c, uint32_t o) { (void)c; (void)o; return 0u; }

static void v_mk_env(lz2_env *env) {
    env->get_type = v_get_type;
    env->get_body = v_get_body;
    env->is_transparent = v_trans;
    env->get_height = v_height;
    env->get_level_arity = NULL;
    env->get_recursor = NULL;
    env->get_recursor_rule = NULL;
    env->is_well_founded = NULL;
    env->ctx = (void *)(go + 0);
}

/* ------------------------------------------------------------------ */
/* arena：**每个项一份**，避免项集大小的上限与"构造顺序"耦合            */
/* ------------------------------------------------------------------ */

#define VT_CAP   4096u
#define VBUF_BYTES (sizeof(struct lz2_tnode) * VT_CAP + 256u)
/*  **不能靠 `#pragma pack` 缩小 lz2_tnode**（那是内核的布局事实）。
 *   这里给一个与其它测试同量级的 buf。 */
static unsigned char g_buf[4u << 20] __attribute__((aligned(8)));

static lz2_arena g_a;

static void tc(lz2_err e) {
    if (e != LZ_OK) {
        printf("  FATAL 构造失败 err=%d（arena 太小）\n", (int)e);
    }
}

static lz2_term mk_sort(lz2_level l) {
    lz2_term t = LZ2_TERM_NONE; tc(lz2_sort(&g_a, l, &t)); return t;
}
static lz2_term mk_var(uint32_t i) {
    lz2_term t = LZ2_TERM_NONE; tc(lz2_var(&g_a, i, &t)); return t;
}
static lz2_term mk_const(uint32_t o) {
    lz2_term t = LZ2_TERM_NONE; tc(lz2_const(&g_a, o, &t)); return t;
}
static lz2_term mk_pi(lz2_term d, lz2_term c, uint32_t nm) {
    lz2_term t = LZ2_TERM_NONE; tc(lz2_pi(&g_a, d, c, nm, &t)); return t;
}
static lz2_term mk_lam(lz2_term d, lz2_term b, uint32_t nm) {
    lz2_term t = LZ2_TERM_NONE; tc(lz2_lam(&g_a, d, b, nm, &t)); return t;
}
static lz2_term mk_app(lz2_term f, lz2_term x) {
    lz2_term t = LZ2_TERM_NONE; tc(lz2_app(&g_a, f, x, &t)); return t;
}

/* 应用链：f a1 a2 … an（左结合） */
static lz2_term mk_app_chain(lz2_term f, const lz2_term *args, uint32_t n) {
    lz2_term t = f;
    uint32_t i;
    for (i = 0u; i < n; i += 1u) t = mk_app(t, args[i]);
    return t;
}

/* ------------------------------------------------------------------ */
/* 场景构造：**每个项**（scene id）独立重建                            */
/* ------------------------------------------------------------------ */

/* 返回该场景的"输入项"（要喂给 whnf 的那个） */
static lz2_term scene_build(unsigned id, const char **desc, lz2_env *env) {
    uint32_t i;
    lz2_term s0, s5, v0, v1, v7, junk, nat, twopi, lamx, lamy, pi1, pi2;
    lz2_term c[24];

    *desc = "";

    /* --- 对象表：全部重置 --- */
    for (i = 0u; i < NOBJ; i += 1u) {
        go[i].has_body = 0;   /* DEBUG */
        go[i].transparent = 0;
        go[i].missing = 0;
        go[i].body = LZ2_TERM_NONE;
    }
    v_mk_env(env);

    /* --- arena：重新初始化（同 buf、同 cap ⇒ 句柄可复现）--- */
    if (lz2_arena_init(&g_a, g_buf, sizeof g_buf, VT_CAP) != LZ_OK) {
        printf("  FATAL arena_init\n");
        return LZ2_TERM_NONE;
    }

    /* --- 基础项 --- */
    s0   = mk_sort(0u);          /* Prop        */
    s5   = mk_sort(5u);          /* Type 4（垃圾层） */
    v0   = mk_var(0u);
    v1   = mk_var(1u);
    v7   = mk_var(7u);
    junk = mk_sort(3u);
    nat  = mk_const(40u);        /* 不可展开的"原子类型" */
    twopi = mk_pi(s0, s0, 90u);
    lamx = mk_lam(s0, v0, 11u);  /* λx:Prop.x   */
    lamy = mk_lam(s0, v0, 12u);  /* λy:Prop.y   */
    pi1  = mk_pi(s0, s0, 91u);
    pi2  = mk_pi(s0, mk_pi(s0, s0, 92u), 93u);

    for (i = 0u; i < 24u; i += 1u) c[i] = mk_const(i + 1u);

    /* --- 对象表：可展开常量（面配置不同 ⇒ 是否穿过它们也不同）--- */
    go[1].has_body = 1; go[1].transparent = 1;  go[1].body = lamx;
    go[2].has_body = 1; go[2].transparent = 1;  go[2].body = pi1;
    /* 3 在下面填（递归，需要自身句柄） */
    /*  **下标 == 常量号**。句柄 0 是 LZ2_TERM_NONE，不可用作常量号；
     *   所以"4 号常量"是 go[4]，不是 go[3]。
     *   （本文件第一版把 go[4] 当成"3 号"用 —— 于是 opaque 那几条
     *     打到了 4 号，而 c[3] 是**没有体**的 4 号 ⇒ δ 本就不该发生，
     *     "面 4 开过门"的探针因此恒 0。见 [2c]/[4a] 的注释。） */
    go[3].has_body = 0; go[3].transparent = 0;
    go[4].has_body = 1; go[4].transparent = 0;  go[4].body = lamx;  /* opaque */
    go[5].has_body = 0; go[5].transparent = 1;                         /* NO_BODY */
    go[6].has_body = 1; go[6].transparent = 1;  go[6].body = c[6];  /* -> 常量 7 */
    go[7].has_body = 1; go[7].transparent = 1;  go[7].body = s0;
    go[8].has_body = 1; go[8].transparent = 1;  go[8].body = lamy;  /* λx.λy.x */
    go[9].has_body = 1; go[9].transparent = 1;  go[9].missing = 1;  /* MISSING */
    for (i = 10u; i < 24u; i += 1u) {
        go[i].has_body = 1;
        go[i].transparent = 1;
        go[i].body = s5;
    }

    switch (id) {
        /* ---------------- 快路径：非 App 非 Const ---------------- */
        case 0:  *desc = "Sort 0";                                return s0;
        case 1:  *desc = "Sort 5";                                return s5;
        case 2:  *desc = "Var 0";                                 return v0;
        case 3:  *desc = "Var 7";                                 return v7;
        case 4:  *desc = "Pi(x:Prop).Prop";                       return twopi;
        case 5:  *desc = "Pi(x:Prop).Pi(x:Prop).Prop（嵌套 Pi）";  return pi2;
        case 6:  *desc = "Lam(x:Prop).x";                         return lamx;
        case 7:  *desc = "Lam(x:Prop).Lam(y:Prop).y（嵌套 Lam）";  return mk_lam(s0, lamy, 13u);

        /* ---------------- 裸 Const：δ 的唯一开关点 ---------------- */
        case 8:  *desc = "Const 1（可展开，体=λx.x）";              return c[0];
        case 9:  *desc = "Const 2（可展开，体=Π）";                 return c[1];
        case 10: *desc = "Const 4（opaque，有体但不可展开）";       return c[3];
        case 11: *desc = "Const 5（可展开但**无体** NO_BODY）";     return c[4];
        case 12: *desc = "Const 9（对象层 MISSING ⇒ E-BAD_REF）";   return c[8];
        case 13: *desc = "Const 40（不可展开的原子）";              return nat;

        /* ---------------- 应用串 ---------------- */
        case 14: *desc = "App(Const1, junk)（δ 后 β 一步）";        return mk_app(c[0], junk);
        case 15: *desc = "App(Const2, junk)（δ 后剩 Π）";           return mk_app(c[1], junk);
        case 16: *desc = "App(Const4, junk)（opaque 头部）";        return mk_app(c[3], junk);
        case 17: *desc = "App(Const5, junk)（no body 头部）";       return mk_app(c[4], junk);
        case 18: *desc = "App(Var0, junk)（头部不可归约）";         return mk_app(v0, junk);
        case 19: *desc = "App(App(Const1,x),y)（δ+β+β）";           return mk_app(mk_app(c[0], junk), v0);
        case 20: *desc = "App(Lam, junk)（纯 β，与面无关）";        return mk_app(lamx, junk);
        case 21: {
            lz2_term a[5];
            a[0] = junk; a[1] = s0; a[2] = v0; a[3] = nat; a[4] = v1;
            *desc = "App(Var0, a1..a5)（5 元应用串，头部 Var）";
            return mk_app_chain(v0, a, 5u);
        }
        case 22: {
            lz2_term a[4];
            a[0] = junk; a[1] = v1; a[2] = s0; a[3] = junk;
            *desc = "App(Const1, a1..a4)（δ 后 β 多层）";
            return mk_app_chain(c[0], a, 4u);
        }
        case 23: {
            lz2_term a[3];
            a[0] = junk; a[1] = junk; a[2] = junk;
            *desc = "App(Const8, a1..a3)（体=λ.λ.x ⇒ 只 β 两层）";
            return mk_app_chain(c[7], a, 3u);
        }
        case 24: *desc = "App(App(Const1,junk),Const2)";           return mk_app(mk_app(c[0], junk), c[1]);
        case 25: *desc = "App(App(Const1,Const2),Const4)";         return mk_app(mk_app(c[0], c[1]), c[3]);

        /* ---------------- 嵌套：头部在里 / 在外 ---------------- */
        case 26: *desc = "App(Lam(x:Prop.App(Const1,x)), junk)";   return mk_app(mk_lam(s0, mk_app(c[0], v0), 21u), junk);
        case 27: *desc = "App(Pi(...), junk)（头部 Π 不可归约）";  return mk_app(twopi, junk);
        case 28: *desc = "App(Sort0, junk)（头部 Sort）";          return mk_app(s0, junk);
        case 29: *desc = "Lam(x:App(Const1,x)).x";                 return mk_lam(mk_app(c[0], v0), v0, 22u);
        case 30: *desc = "Pi(x:App(Const1,x)).App(Const2,x)";      return mk_pi(mk_app(c[0], v0), mk_app(c[1], v0), 23u);
        case 31: *desc = "App(Lam(x:x), App(Const1,junk))";        return mk_app(mk_lam(s0, v0, 24u), mk_app(c[0], junk));

        /* ---------------- 递归 / ε 链（Δ 参与）---------------- */
        case 32: {
            *desc = "Const 3（**自引用**体=App(c3,junk) ⇒ Δ 必须停）";
            go[3].has_body = 1; go[3].transparent = 1;
            go[3].body = mk_app(c[2], junk);
            return c[2];
        }
        case 33: {
            *desc = "App(Const3, junk)（自引用 + 参数）";
            go[3].has_body = 1; go[3].transparent = 1;
            go[3].body = mk_app(c[2], junk);
            return mk_app(c[2], junk);
        }
        case 34: *desc = "Const 6（ε 链 c6 -> Const 7 -> Sort 0）"; return c[5];
        case 35: *desc = "App(Const6, junk)（ε 链 + 参数）";        return mk_app(c[5], junk);
        case 36: {
            /* 真正的链：c10 -> c11 -> c12 -> … -> c19（10 个常量） */
            for (i = 10u; i < 20u; i += 1u) go[i].body = c[i];  /* c[i] 是常量 i+1 */
            go[20].body = s0;
            *desc = "Const 10（ε 链 10 步，每步一个常量）";
            return c[9];
        }
        case 37: {
            for (i = 10u; i < 20u; i += 1u) go[i].body = mk_app(c[i], junk);
            go[20].body = mk_lam(s0, v0, 31u);
            *desc = "Const 10（ε 链 10 步，每步带参数 ⇒ δ×β 交替）";
            return mk_app(c[9], junk);
        }

        /* ---------------- 混合：δ 与 β 交替 ---------------- */
        case 38: *desc = "App(Const1, App(Const2, junk))";         return mk_app(c[0], mk_app(c[1], junk));
        case 39: *desc = "App(App(Const1, Const2), App(Const4, junk))";
            return mk_app(mk_app(c[0], c[1]), mk_app(c[3], junk));
        case 40: *desc = "App(Const1, Const1, Const1)（同常量重复）";
            return mk_app_chain(c[0], (const lz2_term[]){ c[0], c[0] }, 2u);
        case 41: *desc = "App(Const8, Const8, junk)（体=λ.λ.x，参数含常量）";
            return mk_app_chain(c[7], (const lz2_term[]){ c[7], junk }, 2u);
        case 42: *desc = "App(Const2, App(Const2, App(Const2, junk)))";
            return mk_app(c[1], mk_app(c[1], mk_app(c[1], junk)));

        /* ---------------- 深嵌套（δ 只在最里）---------------- */
        case 43: *desc = "App(Const1, App(Const1, App(Const1, junk)))"; return mk_app(c[0], mk_app(c[0], mk_app(c[0], junk)));
        case 44: {
            lz2_term t = c[0];
            for (i = 0u; i < 6u; i += 1u) t = mk_lam(s0, t, 40u + i);
            *desc = "6 层 Lam 包裹 Const1（头部 Lam，无参 ⇒ 不动）";
            return t;
        }
        case 45: {
            lz2_term t = c[0];
            for (i = 0u; i < 4u; i += 1u) t = mk_app(t, junk);
            *desc = "App^4(Const1, junk)（4 元应用串）";
            return t;
        }
        case 46: {
            lz2_term t = mk_app(c[0], junk);
            for (i = 0u; i < 3u; i += 1u) t = mk_app(mk_lam(s0, t, 50u + i), junk);
            *desc = "3 层 β 包裹着一个 δ 应用";
            return t;
        }

        /* ---------------- 深链：混合到灰堆 ---------------- */
        case 47: *desc = "App(Const1, junk) 与 Pi 混合";  return mk_app(mk_pi(mk_app(c[0], v0), s0, 60u), junk);
        case 48: *desc = "App(App(Var0, Const1), Const2)"; return mk_app(mk_app(v0, c[0]), c[1]);
        case 49: *desc = "App(Const4, Const4)（opaque 头 + opaque 参）"; return mk_app(c[3], c[3]);
        case 50: *desc = "App(Const9, junk)（MISSING 头部）";  return mk_app(c[8], junk);
        case 51: *desc = "App(Lam(x:Const9), junk)（MISSING 在体里，β 之后可能不碰）";
            return mk_app(mk_lam(s0, c[8], 61u), junk);
        case 52: *desc = "App(Const5, Const9)（no body 头 + MISSING 参）"; return mk_app(c[4], c[8]);
        case 53: *desc = "Const 1 深套：App(Const1, App(Const9, junk))";
            return mk_app(c[0], mk_app(c[8], junk));
        case 54: *desc = "双 Lam 应用：((λx.λy.x) junk) Prop";
            return mk_app(mk_app(mk_lam(s0, lamy, 62u), junk), s0);
        case 55: *desc = "App(Const8, junk)（体=λ.λ.x，只一个参数 ⇒ 剩一个 Lam）";
            return mk_app(c[7], junk);
        case 56: *desc = "Pi(x:Sort0).Const1";            return mk_pi(s0, c[0], 63u);
        case 57: *desc = "Lam(x:Const1).Var0（域里有常量，不可见）"; return mk_lam(c[0], v0, 64u);
        case 58: {
            lz2_term a[3];
            a[0] = mk_app(c[0], junk);
            a[1] = mk_app(c[1], junk);
            a[2] = mk_app(c[3], junk);
            *desc = "App(Var0, [App(c1,j), App(c2,j), App(c4,j)])（3 元串，头部 Var）";
            return mk_app_chain(v0, a, 3u);
        }
        case 59: {
            lz2_term a[3];
            a[0] = junk; a[1] = v0; a[2] = s0;
            *desc = "App(Const3(自引用), a1..a3)";
            go[3].has_body = 1; go[3].transparent = 1;
            go[3].body = mk_app(c[2], junk);
            return mk_app_chain(c[2], a, 3u);
        }
        default: *desc = "?"; return LZ2_TERM_NONE;
    }
}

/* ------------------------------------------------------------------ */
/* 三入口配置（VIS-02 步 B：原「面配置」的替换）                        */
/* ------------------------------------------------------------------ */
/*  **历史段（不要删）**
 *
 * 本文件在 VIS-02 之前测的是 K-4.6 的「可见面」。当时的配置是：
 *
 *     CFG[9] = { 面2/面3/面4 } × { 单元素 vis / 全集 / 空集 }
 *
 * 60 个项 × 9 配置 = **540 格**，结论：
 *
 *     面间差异 = 0 处；单元素 vis 与全集 0 处差异（60/60）；
 *     KAPPA 与 NU 0 处差异（60/60）；
 *     三个面都真的开过门（ndelta > 0）⇒ 不是"全都没动"的伪证据
 *     红探针（故意错配 face/vis）= **62/62 格全部命中** ⇒ 测试能判红
 *
 * ⇒ 这就是"删位集"的**唯一实证**：`(vis & face)` 对三个面完全对称，
 *   三个位在语义上就是**一个布尔量**。
 *
 * ⇒ 步 B 把「面」这一维换成了「**具名入口**」这一维。变的只是**轴的名字**，
 *   **项集与格数结构逐字保留** —— 这样"为什么删"的证据链不会随着代码一起消失。
 *
 * ---------------------------------------------------------------------------
 * 新轴：三个具名入口
 * ---------------------------------------------------------------------------
 *
 *     E_TYPING   lz2_whnf_typing     δ 允许     （原面 2 的读者：判型 / isProp）
 *     E_CONV     lz2_whnf_conv       δ 允许     （原面 4 的读者：判等 κ）
 *     E_NODELTA  lz2_whnf_nodelta    δ 禁止     （正性判据 K-5.5）
 *
 * 三个入口的差异**只有 `allow_delta`**。于是本文件的新判据是：
 *
 *     typing ≡ conv            逐位相同（同 540 格的结论，但现在测的是入口）
 *     nodelta 与 conv 的差异   **只**出现在"该项含可展开常量"时
 *     nodelta 在别处**完全不动**（β / 快路径 / 错误码 / Δ 记录）
 *
 * ⇒ 格数：60 项 × 3 入口 = **180 格**（原来 540 格 = 60 × 3 面 × 3 vis）。
 *   减掉的 360 格是 `vis` 那一维 —— 它测的是"同理可证但更弱"的东西：
 *   单元素 vis 与全集结果相同（第 [3] 段已证 0/60）。位集一删，那一维不存在。
 */

typedef struct {
    const char *name;
    int         kind;    /* 0 = typing  1 = conv  2 = nodelta */
} v_cfg;

enum { P_TYPING = 0, P_CONV = 1, P_NODELTA = 2 };

static const v_cfg CFG[3] = {
    { "入口 typing  （δ 允许）", P_TYPING  },
    { "入口 conv    （δ 允许）", P_CONV    },
    { "入口 nodelta （δ 禁止）", P_NODELTA }
};

#define NENTRY 3u

#define NDELTA 32u

typedef struct {
    lz2_verdict v;
    lz2_term    out;
    uint32_t    ndelta;
    uint32_t    delta_ids[NDELTA];
    int         aborted;
} v_obs;

/* 一次**受控**观察：arena/env/对象表由调用者事先建好；这里只清零 Δ 后调入口 */
static v_obs observe(lz2_arena *a, const lz2_env *env, int kind, lz2_term t) {
    v_obs o;
    lz2_delta d;
    uint32_t buf[NDELTA];
    lz2_fuel fuel = lz2_fuel_default();
    lz2_term out = LZ2_TERM_NONE;
    uint32_t i;

    memset(&o, 0, sizeof o);
    o.out = LZ2_TERM_NONE;

    /* **控制变量**：每次调用前 Δ 清零（K-3.5：Δ 属于一次调用）。
     * 同一份 buf、同一 cap、同一 fuel 起点。 */
    lz2_delta_init(&d, buf, NDELTA);

    switch (kind) {
        case P_TYPING:
            o.v = lz2_whnf_typing(a, env, &d, fuel, t, &out, NULL);
            break;
        case P_CONV:
            o.v = lz2_whnf_conv(a, env, &d, fuel, t, &out, NULL);
            break;
        case P_NODELTA:
            o.v = lz2_whnf_nodelta(a, env, &d, fuel, t, &out, NULL);
            break;
        default:
            o.v = lz2_v_err(LZ_E_INTERNAL, t);
            break;
    }
    o.out = out;
    o.ndelta = (d.n < NDELTA) ? d.n : NDELTA;
    for (i = 0u; i < o.ndelta; i += 1u) o.delta_ids[i] = d.ids[i];
    return o;
}

static int obs_same(const lz2_arena *a, const v_obs *x, const v_obs *y) {
    uint32_t i;
    if (x->v.kind != y->v.kind) return 0;
    if (x->v.has_err != y->v.has_err) return 0;
    if (x->v.cut != y->v.cut) return 0;
    if (x->v.err != y->v.err) return 0;
    /*  R707\uff08\u5ba1\u6838 #699 \u7684 C-1\uff09\uff1a`lz2_struct_eq` \u7684\u5951\u7ea6\u6539\u4e86 \u2014\u2014 **\u65e0\u6548\u53e5\u67c4\u4e0d\u518d\u76f8\u7b49**\uff08`NONE` \u81ea\u6bd4\u5f97 0\uff09\u3002
     * \u672c\u5939\u5177\u8981\u7684\u662f"\u4e24\u8fb9\u90fd\u6ca1\u6709\u8f93\u51fa \u21d2 \u89c6\u4e3a\u76f8\u540c"\u8fd9\u4e2a**\u8c03\u7528\u65b9\u7ea6\u5b9a**\uff0c\u5b83\u5fc5\u987b\u5728**\u8fd9\u91cc**\u8868\u8fbe\uff0c
     * \u800c\u4e0d\u662f\u9760\u88ab\u8c03\u65b9\u628a `NONE` \u5f53\u6210\u5408\u6cd5\u9879\u3002 */
    if (x->out == LZ2_TERM_NONE || y->out == LZ2_TERM_NONE) {
        if (x->out != y->out) return 0;
    } else if (!lz2_struct_eq(a, x->out, y->out)) {
        return 0;
    }
    if (x->ndelta != y->ndelta) return 0;
    for (i = 0u; i < x->ndelta; i += 1u) {
        if (x->delta_ids[i] != y->delta_ids[i]) return 0;
    }
    return 1;
}

static const char *kname(lz2_vkind k) {
    switch (k) {
        case LZ2_V_YES: return "YES";
        case LZ2_V_NO:  return "NO";
        case LZ2_V_INC: return "INC";
    }
    return "?";
}

/* ------------------------------------------------------------------ */

#define NSCENE 60u

static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what) {
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

/* ============================================================================
 *  违规样例（变异对照）：两侧**共用**一份可变 Δ
 * ============================================================================
 *
 *  第 [⑧] 段钉住的是 `lz2_conv` 的反射性：两个**结构相同**的常量必须 YES，
 *  即使 δ 会展开它们。修前 `conv.c` 把**同一份**可变 Δ 传给两次 `whnf`：
 *  一侧展开成 `Sort 0`、另一侧因"这个常量已在 Δ 里"停在 `Const c`
 *  ⇒ 结构不等 ⇒ **NO**（反射性被破坏）。
 *
 *  `bad_conv_shared_delta()` 就是那个错误实现的可执行版本：它**不**在两次调用
 *  之间恢复 Δ，直接用 `lz2_struct_eq` 判两个归约结果。正确的做法是两侧从
 *  同一起点展开（`conv.c` 里的 `delta->n = snap_n` 那一行）。
 *
 *  ↯ 反向变异实测：删掉 `src/conv.c` 的 `struct_conv` 里 `delta->n = snap_n;`
 *    那一行 ⇒ 本判据非 0 退出（第 [⑧] 段 (a) 变红）。
 */
static int bad_conv_shared_delta(lz2_arena *a, const lz2_env *env,
                                 lz2_delta *d, lz2_term x, lz2_term y) {
    lz2_fuel f = lz2_fuel_default();
    lz2_term ox = LZ2_TERM_NONE, oy = LZ2_TERM_NONE;
    lz2_verdict vx, vy;

    vx = lz2_whnf_conv(a, env, d, f, x, &ox, NULL);
    vy = lz2_whnf_conv(a, env, d, f, y, &oy, NULL);
    if (!lz2_v_is_yes(vx) || !lz2_v_is_yes(vy)) return 0;
    if (ox == LZ2_TERM_NONE || oy == LZ2_TERM_NONE) return ox == oy;
    return lz2_struct_eq(a, ox, oy);
}

int main(void) {
    unsigned sc;
    unsigned diff_tc = 0u;      /* typing vs conv */
    unsigned diff_tn = 0u;      /* nodelta vs conv：偏离「只关 δ」 */
    unsigned diff_refint = 0u;  /* 引用完整性被 δ 影响 */
    unsigned refint_cases = 0u; /* 实际遇到的 MISSING 项数（分母） */
    unsigned refint_nested = 0u;/* 只有**展开后**才暴露的 MISSING（只登记，不判红） */
    unsigned cells = 0u;

    /* print 用的格式串（-Wformat-nonliteral 在 -Werror 下要小心，这里都是字面量） */
    printf("三个具名入口的等价性（VIS-02 步 B / 原 test_faces_equiv）\n");
    printf("=============================================================\n");
    printf("历史：本文件曾用 60 项 × 面 2/3/4 × 3 种 vis = 540 格证明\n");
    printf("      「面间差异 = 0」，并据此删除了位集。\n");
    printf("现在：同一批项 × **三个具名入口** = %u 格，测「差异只有 allow_delta」。\n\n",
           NSCENE * NENTRY);

    /* ================================================================ */
    /* [0] 最小复现：一个裸常量必须走 δ                                 */
    /* ================================================================ */
    {
        lz2_term s0m, v0m, s3m, lamx_m, c1m, om = LZ2_TERM_NONE;
        lz2_delta dm; uint32_t bm[8]; lz2_fuel fm; lz2_verdict vm;
        printf("[0] 最小复现（裸常量必须走 δ）\n");
        for (sc = 0u; sc < NOBJ; sc += 1u) {
            go[sc].has_body = 0; go[sc].transparent = 0;
            go[sc].missing = 0; go[sc].body = LZ2_TERM_NONE;
        }
        lz2_arena_init(&g_a, g_buf, sizeof g_buf, VT_CAP);
        lz2_sort(&g_a, 0u, &s0m);
        lz2_var(&g_a, 0u, &v0m);
        lz2_var(&g_a, 7u, &s3m);
        lz2_sort(&g_a, 3u, &s3m);
        lz2_pi(&g_a, s0m, s0m, 90u, &s3m);
        lz2_lam(&g_a, s0m, v0m, 11u, &lamx_m);
        lz2_const(&g_a, 1u, &c1m);
        go[1].has_body = 1; go[1].transparent = 1; go[1].body = lamx_m;
        {
            lz2_env envm;
            v_mk_env(&envm);
            lz2_delta_init(&dm, bm, 8u);
            fm = lz2_fuel_default();
            vm = lz2_whnf_conv(&g_a, &envm, &dm, fm, c1m, &om, NULL);
            printf("      c1=%u lamx=%u => out=%u d.n=%u kind=%u\n",
                   c1m, lamx_m, om, dm.n, (unsigned)vm.kind);
            ck(om == lamx_m, "(0a) 最小复现：裸常量展开到它的体");
        }
    }

    /* ================================================================ */
    /* [1] 项集规模与构造子覆盖                                           */
    /* ================================================================ */
    printf("[1] 项集规模\n");
    {
        unsigned tags = 0u;
        int seen[6] = { 0, 0, 0, 0, 0, 0 };
        for (sc = 0u; sc < NSCENE; sc += 1u) {
            const char *d = "";
            lz2_env env;
            lz2_term t = scene_build(sc, &d, &env);
            const struct lz2_tnode *n = lz2_get(&g_a, t);
            if (t == LZ2_TERM_NONE || n == NULL) {
                printf("  FAIL  场景 %u 构造失败\n", sc);
                g_fail += 1;
                continue;
            }
            seen[(unsigned)n->tag] = 1;
        }
        {
            unsigned k;
            for (k = 0u; k < 6u; k += 1u) if (seen[k]) tags += 1u;
        }
        printf("      项数 = %u（要求 >= 50）\n", NSCENE);
        printf("      顶层构造子覆盖 = %u/6（非 App 项另有内部覆盖）\n", tags);
        ck(NSCENE >= 50u, "(1a) 项集规模 >= 50");
        ck(tags >= 6u, "(1b) 六个构造子全部出现在项集的顶层");
    }

    /* ================================================================ */
    /* [2]  主判据：同一项，三个入口两两比较                            */
    /* ================================================================ */
    printf("\n[2] ★ 主判据：typing vs conv vs nodelta\n");
    {
        unsigned opened_by_entry[NENTRY] = { 0u, 0u, 0u };

        for (sc = 0u; sc < NSCENE; sc += 1u) {
            const char *desc = "";
            lz2_env env;
            lz2_term t;
            v_obs o[NENTRY];
            unsigned e;

            t = scene_build(sc, &desc, &env);
            if (t == LZ2_TERM_NONE) {
                printf("  FAIL  场景 %u 构造失败\n", sc);
                g_fail += 1;
                continue;
            }

            for (e = 0u; e < NENTRY; e += 1u) {
                o[e] = observe(&g_a, &env, (int)e, t);
                cells += 1u;
            }

            /* 每个入口是否真的开过门（排除"三个入口都不动"的伪证据） */
            for (e = 0u; e < NENTRY; e += 1u) {
                if (o[e].ndelta > 0u) opened_by_entry[e] += 1u;
            }

            /* (2a) typing ≡ conv —— **全部 60 项** */
            if (!obs_same(&g_a, &o[P_TYPING], &o[P_CONV])) {
                diff_tc += 1u;
                printf("  ★★ typing≠conv  #%u  %s\n", sc, desc);
            }

            /* ------------------------------------------------------------------
             * [2c]  引用完整性：**与 δ 无关**
             * ------------------------------------------------------------------
             * 应当分开的两件事：
             *   ① 引用完整性   **无条件**：看到一个 Const，它必须存在（K-2.6 / K-7.1b.2）
             *   ② 是否需要 δ   有条件：allow_delta
             *
             * 历史缺陷（**本文件的 180 格发现的**）：
             *   ② 包住了 ① ⇒ 关 δ 时 ① 也失效
             *       conv    => INC + E-BAD_REF(17)
             *       nodelta => YES（安静成功）
             *   3 个 MISSING 项（#12 / #50 / #51）把它照了出来。
             *
             * ⇒ 判据（**收紧过，见下面的 **）：
             *   对"引用不存在的常量"的拒绝，**不得**由 `allow_delta` 决定。
             *
             *  **第一次写成"三个入口必须给出完全相同的错误"——那是错的**，
             *   本条随即在 #53 变红，而 #53 的差异**不是缺陷**：
             *
             *       #53 = App(Const1, App(Const9, junk))
             *             MISSING 的 Const9 藏在 Const1 的**参数**里。
             *
             *       conv    : 展开 Const1 ⇒ 参数进入头部位置 ⇒ 走到 Const9 ⇒ 报错
             *       nodelta : 不展开 Const1 ⇒ Const9 **从未被访问** ⇒ YES
             *
             *   ⇒ whnf 只承诺**头部**归约，不遍历参数（那是 `lz2_for_each` 的
             *     职责，不是 whnf 的）。`nodelta` 没有"拒绝一个它从没看见的常量"
             *     的义务 —— 要求它拒绝就等于要求 whnf 做全项遍历。
             *   ⇒ "三入口必须完全相同"在 δ 会**暴露新子项**的项上**不可实现**，
             *     把它当判据会逼出一处错误的实现。
             *
             * ⇒ 正确的判据分两种情形，各自都不依赖 allow_delta：
             *
             *   (i)  **头部/裸项可见的 MISSING**（conv 报错且 ndelta == 0，
             *        即没有靠展开才看见它）⇒ **每个入口都必须报**
             *        ⇒ 这正是 2026-11-08 的缺陷形态（#12 / #50 / #51）。
             *
             *   (ii) **只有展开后才暴露的 MISSING**（conv 的 ndelta > 0）
             *        ⇒ 只要求"**若**某入口访问到了它，**则**它必须报错"，
             *          已由 (i) 的逻辑在每个入口各自满足。
             *
             *  只有 `LZ2_LOOKUP_MISSING` 才是"引用不存在"。`NO_BODY`
             *   （opaque / assume / 只有签名）是**合法**的常量，不得报错。 */
            if (o[P_CONV].v.has_err && o[P_CONV].v.err == LZ_E_BAD_REF &&
                o[P_CONV].ndelta == 0u) {
                unsigned k;
                int all_same_err = 1;
                for (k = 0u; k < NENTRY; k += 1u) {
                    if (!o[k].v.has_err || o[k].v.err != LZ_E_BAD_REF) {
                        all_same_err = 0;
                    }
                }
                refint_cases += 1u;
                if (!all_same_err) {
                    diff_refint += 1u;
                    printf("  ★★ 引用完整性被 δ 影响了  #%u  %s\n", sc, desc);
                    for (k = 0u; k < NENTRY; k += 1u) {
                        printf("        %s => kind=%s err=%d\n",
                               CFG[k].name, kname(o[k].v.kind), (int)o[k].v.err);
                    }
                }
            }
            /* (ii) 只登记，不计入 diff_refint：它的差异来自"δ 暴露了新子项" */
            if (o[P_CONV].v.has_err && o[P_CONV].v.err == LZ_E_BAD_REF &&
                o[P_CONV].ndelta > 0u) {
                refint_nested += 1u;
            }

            /* ------------------------------------------------------------------
             * [2d] nodelta 与 conv 的差异**只能**是"conv 展开了、它没展开"
             * ------------------------------------------------------------------ */
            if (o[P_CONV].ndelta == 0u) {
                /* 没有常量被展开（**且不是引用错误**）⇒ 两者必须逐位相同。
                 * 引用错误那类已由 [2c] 单独判，这里不重复计。 */
                if (!o[P_CONV].v.has_err &&
                    !obs_same(&g_a, &o[P_CONV], &o[P_NODELTA])) {
                    diff_tn += 1u;
                    printf("  ★★ 无可展开常量却不同  #%u  %s\n", sc, desc);
                    printf("        conv    => kind=%s out=%p delta=%u\n",
                           kname(o[P_CONV].v.kind), (void *)(size_t)o[P_CONV].out,
                           o[P_CONV].ndelta);
                    printf("        nodelta => kind=%s out=%p delta=%u\n",
                           kname(o[P_NODELTA].v.kind), (void *)(size_t)o[P_NODELTA].out,
                           o[P_NODELTA].ndelta);
                }
            } else {
                /* 有常量被展开 ⇒ nodelta 必须与 conv **不同**，否则它是个空壳 */
                if (obs_same(&g_a, &o[P_CONV], &o[P_NODELTA])) {
                    diff_tn += 1u;
                    printf("  ★★ conv 展开了而 nodelta 结果相同  #%u  %s\n", sc, desc);
                }
            }
        }

        printf("      观察格数 = %u（%u 项 × %u 入口）\n", cells, NSCENE, NENTRY);
        printf("      typing≠conv 的项 = %u\n", diff_tc);
        printf("      nodelta 偏离「只关 δ」的项 = %u\n", diff_tn);
        printf("      引用完整性（MISSING）项 = %u，其中被 δ 影响的 = %u\n",
               refint_cases, diff_refint);
        printf("      （另有 %u 项的 MISSING 只有展开后才暴露 ⇒ 不判红，见 [2c] 的 ⚠）\n",
               refint_nested);

        ck(cells == NSCENE * NENTRY, "(2a) 每个项都跑了全部 3 个入口");

        /*  这就是主判据 */
        ck(diff_tc == 0u,
           "(2b) ★ typing 与 conv 在**全部** 60 项上逐位相同"
           "（原 540 格的结论：面 2 与面 4 在归约上不可区分）");

        /*  引用完整性与 δ 无关 —— 这是本文件发现的那个缺陷的**回归钉子**。
         * 门禁：分母必须非空，否则这条是空的（"0 个 MISSING 项"也满足 0 差异）。 */
        ck(refint_cases > 0u,
           "(2c 门禁) 项集里**确实**含引用不存在的常量"
           "（否则下面那条是空分母）");
        ck(diff_refint == 0u,
           "(2c) ★ 引用完整性**与 δ 无关**：对**头部/裸项可见**的 MISSING，"
           "三个入口给出**相同**的 E-BAD_REF（修前 nodelta 返回 YES）");

        ck(diff_tn == 0u,
           "(2d) ★ nodelta 与 conv 的差异**只**出现在有常量被展开的项上"
           "（它只关 δ，不关别的）");

        /* 三个入口里两个开 δ 的必须真的开过门；nodelta **不得**开过门 */
        printf("      开过门的项数：typing=%u / conv=%u / nodelta=%u\n",
               opened_by_entry[P_TYPING], opened_by_entry[P_CONV],
               opened_by_entry[P_NODELTA]);
        ck(opened_by_entry[P_TYPING] > 0u && opened_by_entry[P_CONV] > 0u,
           "(2e) ★ 两个开 δ 入口**都**真的展开过常量"
           "（否则'全相同'是'全都没动'的伪证据）");
        ck(opened_by_entry[P_NODELTA] == 0u,
           "(2f) ★ nodelta 一次都没进过 Δ（它**真的**关掉了 δ）");
    }

    /* ================================================================ */
    /* [3]  红探针：测试自身必须能判红                                  */
    /* ================================================================ */
    /* 原文件的 [4] 段用"故意错配 face/vis"作红探针。位集删掉后"错配"不存在了，
     * 但**判据的形式**必须保留：我们必须证明"若三个入口真的不同，本文件看得见"。
     *
     * 做法：不改 whnf.c，而是**换一个入口**当作"如果有两个开 δ 入口不同"的模拟。
     *   · 探针 A：把 `nodelta` 当成"另一个 typing" ⇒ 它必须与 conv **不同**
     *     （在可展开项上）。若这里看不出差异 ⇒ 本文件观测窗是死的。
     *   · 探针 B：把 `typing` 与 `conv` 比 —— 必须**相同**；这是真的结论，
     *     它与探针 A 一起构成"既看得见差异、也看得见相同"的双向证明。
     */
    printf("\n[3] ★★ 红探针：本文件的观测窗是活的吗\n");
    {
        unsigned seen_delta_diff = 0u;
        unsigned seen_nodelta_same_as_itself = 0u;

        for (sc = 0u; sc < NSCENE; sc += 1u) {
            const char *desc = "";
            lz2_env env;
            lz2_term t;
            v_obs conv_o, nd_o;

            t = scene_build(sc, &desc, &env);
            if (t == LZ2_TERM_NONE) continue;

            conv_o = observe(&g_a, &env, P_CONV, t);
            nd_o   = observe(&g_a, &env, P_NODELTA, t);

            if (conv_o.ndelta > 0u && !obs_same(&g_a, &conv_o, &nd_o)) {
                seen_delta_diff += 1u;
            }
            /* 同一个入口跑两次必须逐位相同（确定性 + Δ 每次清零） */
            {
                v_obs again = observe(&g_a, &env, P_NODELTA, t);
                if (obs_same(&g_a, &nd_o, &again)) seen_nodelta_same_as_itself += 1u;
            }
        }

        printf("      探针 A（conv 展开的项上 nodelta 必须不同）= %u 项命中\n",
               seen_delta_diff);
        printf("      探针 B（同一入口两次调用逐位相同）= %u/%u 项\n",
               seen_nodelta_same_as_itself, NSCENE);
        ck(seen_delta_diff > 0u,
           "(3a) ★★ 探针 A：在 conv 真的展开过的项上，nodelta **确实不同**"
           "（若这里为 0，第 [2] 段的绿不成立）");
        ck(seen_nodelta_same_as_itself == NSCENE,
           "(3b) ★★ 探针 B：同一入口重复调用逐位相同（控制变量成立，Δ 每次清零）");
    }

    /* ================================================================ */
    /* [4] 三个入口的差异**只有 allow_delta**（签名级）                   */
    /* ================================================================ */
    printf("\n[4] 三个入口签名逐一相同（差异只在 allow_delta）\n");
    {
        /* 用同一个函数指针类型容纳三者 ⇒ 编译器核对签名。
         * 若哪天有人给某个入口加参数（例如又加一个 face），这里编译失败。 */
        typedef lz2_verdict (*entry_fn)(lz2_arena *, const lz2_env *,
                                        lz2_delta *, lz2_fuel, lz2_term,
                                        lz2_term *, lz2_fuel *);
        entry_fn fns[NENTRY];
        fns[P_TYPING]  = lz2_whnf_typing;
        fns[P_CONV]    = lz2_whnf_conv;
        fns[P_NODELTA] = lz2_whnf_nodelta;
        ck(fns[P_TYPING] != fns[P_CONV] && fns[P_CONV] != fns[P_NODELTA] &&
           fns[P_TYPING] != fns[P_NODELTA],
           "(4a) ★ 三个入口是三个**不同**的函数（不是同一个别名的三次声明）");
    }

    /* ================================================================ */
    /* [5] 原始探针：同一个裸常量，三个入口逐个打印                        */
    /* ================================================================ */
    printf("\n[5] 原始探针（同一个裸常量，三个入口逐个打印）\n");
    {
        lz2_env env;
        const char *d0 = "";
        lz2_term t;
        unsigned e;
        t = scene_build(8u, &d0, &env);
        for (e = 0u; e < NENTRY; e += 1u) {
            v_obs o = observe(&g_a, &env, (int)e, t);
            uint32_t k;
            printf("      %s => kind=%s out=%u delta=[", CFG[e].name,
                   kname(o.v.kind), o.out);
            for (k = 0u; k < o.ndelta; k += 1u) {
                printf("%u%s", o.delta_ids[k],
                       (k + 1u < o.ndelta) ? "," : "");
            }
            printf("]\n");
        }
    }

    /* ================================================================ */
    /* [6] typing ≡ conv 的**逐项**证据（不是"总体差异 0"）               */
    /* ================================================================ */
    /* 为什么要单独一段：`diff_tc == 0` 是一个**汇总**数字。
     * 若 60 项里有 59 项构造失败，它也会是 0。所以这里显式数"真的比过的项数"。 */
    printf("\n[6] typing ≡ conv 的样本量\n");
    {
        unsigned compared = 0u;
        for (sc = 0u; sc < NSCENE; sc += 1u) {
            const char *desc = "";
            lz2_env env;
            lz2_term t = scene_build(sc, &desc, &env);
            v_obs a1, a2;
            if (t == LZ2_TERM_NONE) continue;
            a1 = observe(&g_a, &env, P_TYPING, t);
            a2 = observe(&g_a, &env, P_CONV, t);
            compared += 1u;
            (void)a1; (void)a2;
        }
        printf("      实际比较的项数 = %u / %u\n", compared, NSCENE);
        ck(compared == NSCENE,
           "(6a) ★ 全部 60 项都真的被比较过（否则 (2b) 的 0 是空分母）");
    }

    printf("\n=============================================================\n");
    printf("结论：typing≠conv = %u 处；nodelta 偏离「只关 δ」= %u 处\n",
           diff_tc, diff_tn);
    if (diff_tc == 0u && diff_tn == 0u) {
        printf("      ⇒ 三个入口的差异**只有 allow_delta** ⇒ 位集无处可依\n");
    } else {
        printf("      ⇒ **有偏离** ⇒ 见上方打印的项，停手上报\n");
    }
    /* ================================================================== */
    printf("\n[⑧ 审核 #47 的 D-1：conv 对**结构相同的项**必须 YES（即使它展开了常量）]\n");
    /* ================================================================== */
    /* 修前 conv 把**同一份可变 Δ** 传给两次 whnf：一侧展开成 Sort0、另一侧停在 Const
     * ⇒ 两个**结构相同**的节点被判 **NO**（反射性被破坏，`infer` 会因此拒绝合法项）。
     * 这里的两个常量**有体**，所以 δ 一定会被走到 —— 这是该缺陷的必要条件。 */
    {
        lz2_env env8;
        lz2_fuel f8;
        lz2_conv_hooks h8;
        lz2_delta d8;
        uint32_t b8[NDELTA];
        lz2_term cA = 0, cB = 0, cC = 0, apA = 0, apB = 0, arg8 = 0;

        memset(&go[60], 0, sizeof go[60]);
        memset(&go[61], 0, sizeof go[61]);
        go[60].has_body = 1; go[60].transparent = 1; go[60].body = mk_sort(0u);
        go[61].has_body = 1; go[61].transparent = 1; go[61].body = mk_sort(1u);
        v_mk_env(&env8);

        cA = mk_const(60u);
        cB = mk_const(60u);          /* a SEPARATE node, same id */
        cC = mk_const(61u);
        arg8 = mk_sort(1u);
        apA = mk_app(mk_const(60u), arg8);
        apB = mk_app(mk_const(60u), arg8);
        ck(lz2_struct_eq(&g_a, cA, cB) == 1, "⑧ setup: the two Const 60 nodes are structurally equal");

        memset(&h8, 0, sizeof h8);
        f8 = lz2_fuel_default();
        h8.fuel = &f8;

        lz2_delta_init(&d8, b8, NDELTA);
        ck(lz2_v_is_yes(lz2_conv(&g_a, &env8, &d8, &h8, cA, cB)),
           "**⑧ (a) conv(two equal Const 60 nodes) = YES** (the delta made one side expand alone)");
        lz2_delta_init(&d8, b8, NDELTA);
        ck(lz2_v_is_yes(lz2_conv(&g_a, &env8, &d8, &h8, apA, apB)),
           "**⑧ (b) conv(two equal App nodes) = YES**");
        lz2_delta_init(&d8, b8, NDELTA);
        ck(!lz2_v_is_yes(lz2_conv(&g_a, &env8, &d8, &h8, cA, cC)),
           "⑧ (c) control: Const 60 vs Const 61 (bodies differ) is NOT YES");
    }

    /* ================================================================== */
    printf("\n[⑨] ★ 违规样例：两侧共用一份 Δ 时，结构相同的项被判 NO\n");
    /* ================================================================== */
    /*  与第 [⑧] 段同一夹具、同一问题，只是换成了**错误实现**：
     *  若 conv 不在两次 whnf 之间恢复 Δ，`Const 60` 一侧展开成 `Sort 0`、
     *  另一侧停在 `Const 60` ⇒ 答 NO，而判据 ⑧(a) 要求 YES。 */
    {
        lz2_env env9;
        lz2_fuel f9;
        lz2_conv_hooks h9;
        lz2_delta d9;
        uint32_t b9[NDELTA];
        lz2_term x9 = LZ2_TERM_NONE, y9 = LZ2_TERM_NONE;
        int good_same, bad_same;

        memset(&go[60], 0, sizeof go[60]);
        go[60].has_body = 1; go[60].transparent = 1; go[60].body = mk_sort(0u);
        v_mk_env(&env9);
        x9 = mk_const(60u);
        y9 = mk_const(60u);          /* 另一个节点，同一个常量号 */

        memset(&h9, 0, sizeof h9);
        f9 = lz2_fuel_default();
        h9.fuel = &f9;
        lz2_delta_init(&d9, b9, NDELTA);
        good_same = lz2_v_is_yes(lz2_conv(&g_a, &env9, &d9, &h9, x9, y9)) ? 1 : 0;

        lz2_delta_init(&d9, b9, NDELTA);
        bad_same = bad_conv_shared_delta(&g_a, &env9, &d9, x9, y9);

        ck(good_same == 1,
           "[⑨] 对照：产品路径 conv(两个结构相同的 Const 60) = YES（= 判据 ⑧(a)）");
        ck(bad_same == 0,
           "**M1 违规样例：两侧共用一份 Δ ⇒ 结构相同的项被判 NO（正确是 YES）**");
        ck(bad_same != 1,
           "**M1：该错误答案（NO）与判据 ⑧ 要求的 YES 不同 ⇒ 删掉 Δ 恢复会让判据 ⑧ 变红**");
    }

    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
