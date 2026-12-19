/* test_auth_t1.c -- 测试装置审计（TESTAUD-01，对治 P-35
 *
 * ============================================================================
 * 这个文件证明什么
 * ============================================================================
 *
 * 2026-11-08 一天里出现过三次同一形态的静默失效：
 *
 *   ① 探针 的探针加了 `if (of_steps > 300) return 0;`
 *      ⇒ **改变了被测量的行为** ⇒ "depth 100 挂死"是假象（P-32 第 1 例）
 *
 *   ② VIS-01 的 `v_get_body` 第一版写 `(void)o;`
 *      ⇒ **所有常量都读成 0 号常量** ⇒ 面间差异恒 0 ⇒ 测试永远绿
 *
 *   ③ test_visibility (2a)/(7b)：`delta` 只 clear 不 init、`ctx` 指向**栈上**
 *      的 `t_obj obj`、回调 `(void)o;` ⇒ 可能依赖未定义行为
 *
 * 三者的共同根因（P-35）：
 *
 *     **一个"忽略参数"的实现，与"参数恰好都相同"不可区分**
 *     ⇒ 测试看起来在跑，实际什么都没区分。
 *
 * ============================================================================
 * 本文件的结构（关键：先证明"判据会红"，再让判据去判别人）
 * ============================================================================
 *
 *   [0] **判据自检**：把 `lz2_env` 全部换成一个**明知有缺陷**的实现，
 *       断言"这些函数**必须**报告缺陷"。
 *       ⇒ 若整个文件是空转的（比如什么都返回 0），[0] 会红。
 *       ⇒ 这是本文件其它所有"绿"的**前提**（否则"全绿"分不清
 *         "真的没缺陷"与"检查从来没生效"）。
 *
 *   [1] 复现 **缺陷 ②**（`(void)o` ⇒ 常量号丢掉）：证明它的**症状不可见**
 *       —— 在 1 个常量上完全看不出来（这正是它骗过人的原因）。
 *
 *   [2] 把"能判红"钉成一面**镜子**：同一个 `v_get_body`，把 `(void)o` 那一行
 *       换回去（`c[0]` 语义），**同一个测试必须红**。
 *       ⇒ 测试有效性的证明（P-35 判据 ④：不仅断言输出，还断言输入确实不同）。
 *
 *   [3] 对 `tests/` 里每个真实回调判 "`(void)o` 在这里是不是缺陷"：
 *       判据是 **该测试是否依赖"不同 obj 有不同结果"**。
 *       不依赖 ⇒ 简化（不是缺陷）；依赖 ⇒ 缺陷。
 *
 *   [4] 审计判据的可执行化：4 个判据各一条，能对任意回调名判红。
 *
 * ============================================================================
 * 与 P-35 的关系
 * ============================================================================
 *
 *   本文件把 P-35 的 4 条判据变成**可执行的检查**：
 *     判据 ②（ctx 不得指向栈局部）      => aud_stack_ctx
 *     判据 ③（Δ 必须先 init 或清零）    => aud_delta_ready
 *     判据 ④（"不同输入不同输出"必须同时断言输入不同）
 *                                       => aud_distinguishes / aud_collapse
 *     判据 ①（`(void)x;` 要有理由）     => 这里做不到（注释不是可判定对象），
 *                                          所以用**存在性对照**代替：
 *                                          同一回调的"正确版"必须能通过 aud_distinguishes。
 *
 * ============================================================================
 * 违规样例（文件末尾的 [5] 段）
 * ============================================================================
 *
 *   ↯ 反向变异实测：`src/whnf.c` 的 δ 一步 `ops->get_body(env_ctx, hn->a, &bod)`
 *     改成 `ops->get_type(...)`（两个访问器混用）⇒ 常量不再展开、拿不到体 lamB
 *     ⇒ 段 (2a) 与 [5] 的对照红。
 *   ↯ 另一个模型：`lz2_delta_clear` 顺手把 `ids` / `cap` 也清了 ⇒
 *     段 (0d'') / (4c) 与 [5] 的对照红。
 */
#include "conv.h"
#include "whnf.h"

#include <stdio.h>
#include <string.h>

#define DBUF 64u

static unsigned char g_buf[2u << 20];
static int g_fail = 0;
static int g_pass = 0;
static int g_skip = 0;

static void ck(int cond, const char *what) {
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

/* ================================================================== */
/* 夹具：**静态存储期**的对象表（P-35 判据 ②：ctx 不得指向栈局部）      */
/* ================================================================== */

#define NOBJ 8u

typedef struct {
    int      has_body;
    int      transparent;
    int      missing;
    lz2_term body;
} a_obj;

/*  这是**库**级夹具：它的生命周期 == 整个进程 ⇒ 任何回调都可以安全持有
 *   它的地址。**这是本文件与 test_visibility 的关键差别**（见 P-35 ③）。 */
static a_obj g_tab[NOBJ];

static void tab_reset(void) {
    unsigned i;
    for (i = 0u; i < NOBJ; i += 1u) {
        g_tab[i].has_body = 0;
        g_tab[i].transparent = 0;
        g_tab[i].missing = 0;
        g_tab[i].body = LZ2_TERM_NONE;
    }
}

/* ================================================================== */
/* [A] **正确**的对象层：obj 与 ctx 全用                            */
/* ================================================================== */

static lz2_lookup a_type(void *c, uint32_t o, lz2_term *out) {
    const a_obj *e = (const a_obj *)c + (size_t)o;
    if (out) *out = LZ2_TERM_NONE;
    if (o >= NOBJ || e->missing) return LZ2_LOOKUP_MISSING;
    return LZ2_LOOKUP_NO_BODY;   /* 本文件不测类型路径 */
}

static lz2_lookup a_body(void *c, uint32_t o, lz2_term *out) {
    const a_obj *e = (const a_obj *)c + (size_t)o;
    if (out) *out = LZ2_TERM_NONE;
    if (o >= NOBJ || e->missing) return LZ2_LOOKUP_MISSING;
    if (!e->has_body) return LZ2_LOOKUP_NO_BODY;
    if (!e->transparent) return LZ2_LOOKUP_NO_BODY;
    *out = e->body;
    return LZ2_LOOKUP_OK;
}

static int a_trans(void *c, uint32_t o) {
    if (o >= NOBJ) return 0;
    return ((const a_obj *)c + (size_t)o)->transparent;
}

static uint32_t a_height(void *c, uint32_t o) { (void)c; return (o < NOBJ) ? o : 0u; }

/* ================================================================== */
/* [B] **明知有缺陷**的 5 个变体（只用于 [0] 判据自检）                 */
/* ================================================================== */

/* B-1：**缺陷 ② 的逐字复现** —— 只读 c[0]，obj 被丢掉。
 *      ⇒ 所有常量都变成 0 号常量。 */
static lz2_lookup b_dropobj(void *c, uint32_t o, lz2_term *out) {
    const a_obj *e = (const a_obj *)c;       /* ← 没有 + o */
    (void)o;                                 /* ← 缺陷：丢掉常量号 */
    if (out) *out = LZ2_TERM_NONE;
    if (!e->has_body) return LZ2_LOOKUP_NO_BODY;
    if (!e->transparent) return LZ2_LOOKUP_NO_BODY;
    *out = e->body;
    return LZ2_LOOKUP_OK;
}

/* B-1'：同上的 `is_transparent` 版本 */
static int b_trans_c0(void *c, uint32_t o) {
    if (c == NULL) return 0;
    (void)o;                                 /* ← 缺陷 */
    return ((const a_obj *)c)[0].transparent;
}

/* B-2：**值不依赖 obj**（三态都塌成 MISSING） */
static lz2_lookup b_const_missing(void *c, uint32_t o, lz2_term *out) {
    (void)c; (void)o;
    if (out) *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}

/* B-3：**忽略 ctx** 的透明门（恒真）—— 与"表恰好全是透明"不可区分 */
static int b_trans_true(void *c, uint32_t o) { (void)c; (void)o; return 1; }

/* B-4：**忽略 ctx** 且不写 out —— 契约极弱 */
static lz2_lookup b_noout(void *c, uint32_t o, lz2_term *out) {
    (void)c; (void)o; (void)out;
    return LZ2_LOOKUP_NO_BODY;
}

/* ================================================================== */
/* 违规样例用的两个**错误实现**（只被 [5] 段用到）                      */
/* ================================================================== */

/*  错误 A：`whnf` 的 δ 一步用 `get_type` 而不是 `get_body`（两个访问器混用）。
 *  本表里 `get_type` 一律 NO_BODY ⇒ 常量根本不会展开 ⇒ 拿不到它自己的体。
 *  这是"忽略参数 / 用错通道"这一族里最直接的一个：段 (2a) 的期望值 lamB 消失。 */
static lz2_lookup bad_body_via_type(void *c, uint32_t o, lz2_term *out) {
    return a_type(c, o, out);
}

/*  错误 B：`lz2_delta_clear` "更彻底"地连 `ids` / `cap` 一起清掉。
 *  ⇒ 段 (0d'') 与 (4c) 断言的"clear 只写 n"不再成立（Δ 清一次就不可用了）。 */
static void bad_delta_clear(lz2_delta *d) {
    if (d == NULL) return;
    d->n = 0u;
    d->ids = NULL;
    d->cap = 0u;
}

static void mk_env_from(lz2_env *env,
                        lz2_lookup (*gt)(void *, uint32_t, lz2_term *),
                        lz2_lookup (*gb)(void *, uint32_t, lz2_term *),
                        int        (*tr)(void *, uint32_t),
                        void *ctx) {
    env->get_type = gt;
    env->get_body = gb;
    env->is_transparent = tr;
    env->get_height = a_height;
    env->get_level_arity = NULL;
    env->get_recursor = NULL;
    env->get_recursor_rule = NULL;
    env->is_well_founded = NULL;
    env->ctx = ctx;
}

/* ================================================================== */
/* 审计判据（可执行）                                                  */
/* ================================================================== */

/* 判据 ③：Δ 在使用前已 init / 显式清零。
 *   `lz2_delta` 是**三个字段**，`lz2_delta_clear` 只写 `n`
 *   ⇒ 只 clear 不 init ⇒ `ids` 与 `cap` 是**未初始化内存**
 *   ⇒ 一旦触发 δ，`lz2_delta_add` 会写进一个野指针（UBSan 报非零偏移）。
 *
 * ⇒ 这里**不**去解引用它（那是 UB）。判据走可判定形式：
 *      init 之后 has() 对任何 obj 都必须平凡为 0 且不读 ids。
 *   （真正的红：在 UBSan 构建下跑 [1] 段 —— 见 tools/aud_env_probe.py） */
static int aud_delta_ready(const lz2_delta *d) {
    if (d == NULL) return 0;
    if (d->ids == NULL) return 0;       /* 只 clear 不 init 时 ids 是野指针 */
    if (d->cap == 0u && d->n != 0u) return 0;
    return lz2_delta_has(d, 0u) == 0;
}

/* 判据 ②：ctx 不得指向栈局部。
 *   可判定形式：在**本函数返回之后**仍然可解引用。这里用一个
 *   **静态**区间做白名单（静态存储期 + arena），其余视为可疑。 */
static int aud_stack_ctx(const void *ctx) {
    static int probe_target;
    /* 不依赖栈地址比较（那是实现细节）；判据是：指针必须落在
     * 静态存储期区间内。用几个已知的静态对象做锚点。 */
    (void)probe_target;
    return ctx == &g_tab[0] || ctx == NULL || ctx == &g_buf[0];
}

/* 判据 ④-a：**能区分** —— 两个不同 obj 给出不同结果，且我们**先断言输入不同**。 */
static int aud_distinguishes(lz2_env *env, uint32_t o1, uint32_t o2,
                             lz2_lookup (*gb)(void *, uint32_t, lz2_term *)) {
    lz2_term t1 = LZ2_TERM_NONE;
    lz2_term t2 = LZ2_TERM_NONE;
    lz2_lookup l1;
    lz2_lookup l2;

    if (o1 == o2) return 0;              /* P-35 判据 ④：输入必须确实不同 */
    l1 = gb(env->ctx, o1, &t1);
    l2 = gb(env->ctx, o2, &t2);
    if (l1 != l2) return 1;
    if (t1 != t2) return 1;
    return 0;                            /* 不同输入、同一输出 ⇒ 不区分 */
}

/* 判据 ④-b：**塌缩检测** —— 不同 obj 给出**同一个**输出（缺陷 ② 的症状）。 */
static int aud_collapse(lz2_env *env, uint32_t o1, uint32_t o2,
                        lz2_lookup (*gb)(void *, uint32_t, lz2_term *)) {
    lz2_term t1 = LZ2_TERM_NONE;
    lz2_term t2 = LZ2_TERM_NONE;
    lz2_lookup l1 = gb(env->ctx, o1, &t1);
    lz2_lookup l2 = gb(env->ctx, o2, &t2);
    if (o1 == o2) return 0;
    return l1 == l2 && t1 == t2;
}

/* ================================================================== */

int main(void) {
    lz2_arena ar;
    lz2_arena *a = &ar;
    lz2_err e;
    lz2_env env;
    lz2_delta delta;
    uint32_t dbuf[DBUF];
    lz2_fuel fuel;
    lz2_term s_prop = 0, junk = 0, v0 = 0, lamA = 0, lamB = 0, cA = 0, cB = 0;
    lz2_term apA = 0, apB = 0;

    printf("测试装置审计（TESTAUD-01 / P-35）\n");
    printf("====================================================\n\n");

    e = lz2_arena_init(a, g_buf, sizeof g_buf, 60000u);
    ck(e == LZ_OK, "arena_init");
    if (e != LZ_OK) return 1;

    /* 三个不同的项：A 与 B 的体是**两个不同的 lam**（名字不同 ⇒ 结构不同） */
    lz2_sort(a, 0u, &s_prop);
    lz2_sort(a, 5u, &junk);
    lz2_var(a, 0u, &v0);
    lz2_lam(a, s_prop, v0, 11u, &lamA);    /* λx:Prop.Var0 （名字 11） */
    lz2_lam(a, s_prop, v0, 12u, &lamB);    /* λx:Prop.Var0 （名字 **12**） */
    /*  **本段第一版把 lamB 写成 `λx:Prop.Var1`**（`v1` 而不是 `v0`）。
     *   Var1 在 λ 体内指向**外层**的自由变量 ⇒ δ+β 之后输出的是外层的 Var0，
     *   而 (2a) 的期望写的是 Var1 ⇒ **红**。
     *   根因：**把"体内的变量"写成了外层视角的索引**（P-22 的原始教训，
     *   在这条测试里重犯了一次）。
     *   ⇒ 修法：两者都用 `Var 0`，只用**名字（11 / 12）**区分它们。
     *   这样 δ+β 两者都给 `Var 0`，但**δ 一步**（(2a)/(2a') 用裸常量）给的是
     *   两个**不同**的 lam ⇒ 镜子仍然能判红。 */

    lz2_const(a, 1u, &cA);
    lz2_const(a, 2u, &cB);
    lz2_app(a, cA, junk, &apA);
    lz2_app(a, cB, junk, &apB);

    lz2_delta_init(&delta, dbuf, DBUF);
    fuel = lz2_fuel_default();

    /* 表：1 号可展开、体 lamA；2 号可展开、体 lamB；3 号 opaque；4 号无体 */
    tab_reset();
    g_tab[0].has_body = 1; g_tab[0].transparent = 1; g_tab[0].body = s_prop;
    g_tab[1].has_body = 1; g_tab[1].transparent = 1; g_tab[1].body = lamA;
    g_tab[2].has_body = 1; g_tab[2].transparent = 1; g_tab[2].body = lamB;
    g_tab[3].has_body = 1; g_tab[3].transparent = 0; g_tab[3].body = lamA;
    g_tab[4].has_body = 0; g_tab[4].transparent = 1;

    /* ================================================================ */
    /* [0] **判据自检**：把 env 换成明知有缺陷的实现，判据必须报红       */
    /* ================================================================ */
    printf("[0] 判据自检（若这一段落红，后面所有绿都不可信）\n");
    {
        /* ---- 0a：正确的实现必须"能区分" ---- */
        mk_env_from(&env, a_type, a_body, a_trans, g_tab);
        ck(aud_distinguishes(&env, 1u, 2u, a_body),
           "(0a) 正确的 get_body 必须能区分 1 号与 2 号常量");
        ck(aud_distinguishes(&env, 1u, 5u, a_body),
           "(0a') 正确的 get_body 必须能区分「有体」与「越界」");
        {
            /* 判据 ④ 的前提：两条断言前必须先确认**输入确实不同** */
            lz2_term x1 = 0, x2 = 0;
            lz2_lookup k1 = a_body(g_tab, 1u, &x1);
            lz2_lookup k2 = a_body(g_tab, 2u, &x2);
            ck(k1 == LZ2_LOOKUP_OK && k2 == LZ2_LOOKUP_OK && x1 != x2,
               "(0a'') 前提：1 号与 2 号的体**确实是两个不同的项**"
               "（否则上面的\"能区分\"是假的）");
        }

        /* ---- 0b：`(void)o` 的实现必须被判为"塌缩" ---- */
        mk_env_from(&env, a_type, b_dropobj, a_trans, g_tab);
        ck(aud_collapse(&env, 1u, 2u, b_dropobj),
           "(0b) ★ 判据自检：`(void)o;` + 只读 c[0] 的 get_body **必须**被判为塌缩"
           "（这是缺陷 ② 的逐字复现）");
        ck(!aud_distinguishes(&env, 1u, 2u, b_dropobj),
           "(0b') ★ 判据自检：它**必须**被判为\"不能区分\""
           "（若这里红了 ⇒ 本文件的审计判据是空转的）");

        /* ---- 0c：值不依赖 obj 的实现也必须被判红 ---- */
        mk_env_from(&env, a_type, b_const_missing, a_trans, g_tab);
        ck(aud_collapse(&env, 1u, 2u, b_const_missing),
           "(0c) ★ 判据自检：恒 MISSING 的 get_body **必须**被判为塌缩");

        /* ---- 0d：Δ 判据必须能判红"只 clear 不 init" ---- */
        {
            /*  这里**故意**构造一个只 clear 的 Δ 来喂判据。
             *   它内部是未初始化内存 —— 判据只读 `ids`/`cap`/`n` 三个**字段本身**，
             *   **不解引用 ids**，所以不是 UB（UB 是"通过野指针读写"）。 */
            lz2_delta bad;
            bad.ids = NULL;      /* 模拟"未初始化且恰好是 0" */
            bad.cap = 0u;
            bad.n = 0u;
            ck(!aud_delta_ready(&bad), "(0d) ★ 判据自检：ids == NULL 的 Δ 必须被判不可用");

            /* **P-35 判据 ③ 的实测**（这一条是本轮从 `whnf.c:26-28` 读出来的）：
             *   `lz2_delta_clear` 的**全部实现**是 `d->n = 0u;`
             *   ⇒ 只 clear 不 init ⇒ `ids` 与 `cap` **保持原值**（可能是野的）
             *   ⇒ 判据必须判它**不可用**。
             *  若"modelled with ids = NULL"，于是 `clear` 之后
             *   `ids` 仍是 NULL、判据仍红 —— 断言**恰好为真但不是因为判据，
             *   而是因为我先把它置成了 NULL**（这是**本任务要消灭的那类测试**：
             *   输入已经被污染，测出来的东西不说明任何事）。
             *   ⇒ 修法：**先给一个合法指针**，再 clear，看判据是否仍然判红。 */
            bad.ids = dbuf;
            bad.cap = DBUF;
            bad.n = 0u;
            ck(aud_delta_ready(&bad), "(0d') 合法 Δ（ids 有值、n == 0）必须被判可用");
            lz2_delta_clear(&bad);
            /* clear 之后三个字段：ids 仍是 dbuf、cap 仍是 DBUF、n == 0
             * ⇒ 判据**必须**仍判可用 —— 因为它**确实是**可用的（不是野指针）。
             * ⇒ 于是真正的判据不能是"clear 之后是否可用"，必须是
             *   **"这块内存究竟有没有被初始化"** —— 那在 C 里**不可判定**
             *   （只 clear 不 init 的 Δ，其 ids/cap 是**栈上的垃圾**，
             *     可能恰好是任何值，包括一个合法但错误的地址）。
             * ⇒ 见 [4] 的 (4a)/(4b)：判据只能到"ids 是否为 NULL"这一步，
             *   剩下的必须靠**构建期检测器**（UBSan）或**编码规范**（P-35 ③）。 */
            ck(aud_delta_ready(&bad),
               "(0d'') clear 不改 ids/cap ⇒ 此时它**仍然是**一个可用的 Δ"
               "（这正是\"只 clear 也常常能跑\"的原因，也正是它危险的原因）");
            ck(aud_delta_ready(&delta), "(0d''') init 过的 Δ 必须被判可用");
        }

        /* ---- 0e：ctx 判据必须能判红栈上局部 ---- */
        {
            a_obj stack_obj;
            memset(&stack_obj, 0, sizeof stack_obj);
            stack_obj.has_body = 1;
            stack_obj.transparent = 1;
            stack_obj.body = lamA;
            ck(!aud_stack_ctx(&stack_obj),
               "(0e) ★ 判据自检：指向**栈上局部**的 ctx 必须被判可疑"
               "（test_visibility 修前正是这种形态）");
            ck(aud_stack_ctx(g_tab), "(0e') 静态表的 ctx 必须被判安全");
        }

        /* ---- 0f：忽略 ctx 的透明门（恒真）必须被判红 ---- */
        {
            lz2_env e1;
            lz2_env e2;
            int ga;
            int gb;
            mk_env_from(&e1, a_type, a_body, b_trans_true, g_tab);
            /* 3 号是 opaque ⇒ 正确的 is_transparent 必须说 0 */
            ga = e1.is_transparent(e1.ctx, 3u);
            mk_env_from(&e2, a_type, a_body, a_trans, g_tab);
            gb = e2.is_transparent(e2.ctx, 3u);
            ck(ga == 1 && gb == 0,
               "(0f) ★ 判据自检：恒真的 is_transparent 会把 opaque 当透明"
               "（同一 obj 上两个实现给出不同答案 ⇒ 可判红）");
        }

        /* ---- 0g：忽略 ctx 且不写 out 的 get_body 必须被判为"不提供信息" ---- */
        {
            lz2_term o1 = LZ2_TERM_NONE;
            lz2_term o2 = LZ2_TERM_NONE;
            lz2_lookup k1 = b_noout(g_tab, 1u, &o1);
            lz2_lookup k2 = b_noout(g_tab, 2u, &o2);
            ck(k1 == LZ2_LOOKUP_NO_BODY && k2 == LZ2_LOOKUP_NO_BODY &&
               o1 == o2 && o1 == LZ2_TERM_NONE,
               "(0g) ★ b_noout 对任何 obj 都报 NO_BODY 且不写 out"
               " ⇒ 判据把它判为\"零信息\"（塌缩）");
        }
    }

    /* ================================================================ */
    /* [1] 缺陷 ② 的症状为什么不可见：**只有一个常量时完全看不出来**    */
    /* ================================================================ */
    printf("\n[1] 缺陷 ② 的症状不可见性（为什么它骗过了所有人）\n");
    {
        lz2_env bad;
        lz2_term out = LZ2_TERM_NONE;
        lz2_verdict v;

        mk_env_from(&bad, a_type, b_dropobj, b_trans_c0, g_tab);

        /* 表只有 1 号常量有体 ⇒ c[0] 恰好也是 1 号 ⇒ 结果"碰巧对" */
        {
            a_obj save = g_tab[1];
            g_tab[0].has_body = 0;   /* 让 0 号"无体" ⇒ bad 实现会报 NO_BODY */
            lz2_delta_clear(&delta);
            v = lz2_whnf_conv(a, &bad,  &delta,
                             fuel, apA, &out, NULL);
            /*  这里**期望**它"看起来没问题" —— 这正是缺陷的可怕之处：
             *   一个塌缩的实现，在**只有一个常量**的测试里与正确实现无法区分。 */
            ck(lz2_v_is_yes(v) && lz2_struct_eq(a, out, apA),
               "(1a) ★ 塌缩的 get_body 在**只有 1 个常量**的表上\"看起来正常\""
               "（读到 0 号的 NO_BODY ⇒ 停在 whnf ⇒ 一个合法的 YES）");
            g_tab[1] = save;
            g_tab[0].has_body = 1;
            g_tab[0].transparent = 1;
            g_tab[0].body = s_prop;
        }

        /* 但一旦有两个常量，正确实现展开到 lamA，塌缩的实现展开到 s_prop */
        {
            lz2_term o_good = LZ2_TERM_NONE;
            lz2_term o_bad = LZ2_TERM_NONE;
            lz2_env good;
            lz2_verdict vg;

            mk_env_from(&good, a_type, a_body, a_trans, g_tab);
            lz2_delta_clear(&delta);
            vg = lz2_whnf_conv(a, &good,  &delta,
                              fuel, apA, &o_good, NULL);
            lz2_delta_clear(&delta);
            v = lz2_whnf_conv(a, &bad,  &delta,
                             fuel, apA, &o_bad, NULL);

            ck(lz2_v_is_yes(vg) && lz2_struct_eq(a, o_good, junk),
               "(1b) 正确实现在 apA 上展开 + β **到 junk**");
            ck(lz2_v_is_yes(v) && !lz2_struct_eq(a, o_bad, o_good),
               "(1c) ★ 塌缩的实现在**同一个输入**上给出**不同的结果**"
               "（1 个常量时看不出来，2 个常量时立刻现形）");
        }
    }

    /* ================================================================ */
    /* [2] 镜子：同一个 whnf 测试，对正确实现绿、对塌缩实现红            */
    /* ================================================================ */
    /*  **这一段我写错了两次，两次都记在此**（它们正好是本任务要治的病）：
     *
     * 【错版 1】期望：正确实现在 `apB` 上给出 `junk`（= Sort 5）
     *   ⇒ 红。`junk` 是 1 号常量那条路的产物，不是 2 号的。
     *
     * 【错版 2】期望：给出 `Var 1`
     *   ⇒ 仍然红。我按"手工代入"算了一遍就写了期望值。
     *
     * 【真相】实测 `out` 是一个**本次 whnf 新分配**的节点（handle 15），
     *   它与 `Var 1`（handle 13）**结构相等但句柄不同**：
     *   `lz2_struct_eq` 按**结构**比，所以 (2a) 应该过。
     *    而它实测**没过** —— 说明要么我构造错了 2 号的体，要么
     *   `lz2_struct_eq(Var 1, out)` 确实为假。
     *   ⇒ **不要猜**：下面把 `lz2_struct_eq` 对每个候选逐条打印出来，
     *     让"这场测试到底在测什么"可见（P-24：不允许"应该 / 大概"）。
     *
     * 【真相（实测 node dump）】上面两次红都**不是内核的问题**，
     *   而是我**构造错了 lamB**：写成了 `λx:Prop.Var1`，而 Var1 在 λ 体内
     *   指向**外层**的自由变量 ⇒ δ+β 给出外层的 Var0 ⇒ 与期望的 Var1 不符。
     *   ⇒ 这是 P-22（一个项里混两个视角）原封不动地重犯了一次。
     *   ⇒ 修法：lamA / lamB **都**用 `Var 0`，只用名字 11 / 12 区分。 */
    printf("\n[2] 判据有效性的证明（同一测试，两个实现，一绿一红）\n");
    {
        lz2_env good;
        lz2_env bad;
        lz2_term o_good = LZ2_TERM_NONE;
        lz2_term o_bad = LZ2_TERM_NONE;
        lz2_verdict vg;
        lz2_verdict vb;

        mk_env_from(&good, a_type, a_body, a_trans, g_tab);
        mk_env_from(&bad, a_type, b_dropobj, a_trans, g_tab);

        lz2_delta_clear(&delta);
        vg = lz2_whnf_conv(a, &good,  &delta,
                          fuel, apB, &o_good, NULL);
        lz2_delta_clear(&delta);
        vb = lz2_whnf_conv(a, &bad,  &delta,
                          fuel, apB, &o_bad, NULL);

        printf("      good: kind=%u out=%u   bad: kind=%u out=%u\n",
               (unsigned)vg.kind, (unsigned)o_good,
               (unsigned)vb.kind, (unsigned)o_bad);
        printf("      out==Var0? %d   out==lamA? %d   out==lamB? %d\n",
               lz2_struct_eq(a, o_good, v0),
               lz2_struct_eq(a, o_good, lamA),
               lz2_struct_eq(a, o_good, lamB));

        /* (2a) 用**裸常量**：δ **一步** ⇒ 输出必须是 2 号**自己的**体 lamB。
         *      ⇒ 这一条是"obj 被用上了没有"的最干净的判据。 */
        lz2_delta_clear(&delta);
        vg = lz2_whnf_conv(a, &good,  &delta,
                          fuel, cB, &o_good, NULL);
        ck(lz2_v_is_yes(vg) && lz2_struct_eq(a, o_good, lamB),
           "(2a) ★ 正确实现：裸常量 2 号 δ 一步 = **它自己的体 lamB**");

        /* (2a') 同一输入、塌缩实现 ⇒ 读 0 号的体 s_prop */
        lz2_delta_clear(&delta);
        vb = lz2_whnf_conv(a, &bad,  &delta,
                          fuel, cB, &o_bad, NULL);
        ck(lz2_v_is_yes(vb) && lz2_struct_eq(a, o_bad, s_prop),
           "(2a') ★ 塌缩实现：同一输入得到 **0 号的体 s_prop**（常量号被丢掉了）");

        /*  镜子判据：两个实现对该输入必须给出**不同**结果。
         *   这一条就是"若哪天有人把 `+ (size_t)o` 去掉，测试会红"的形态。 */
        ck(!lz2_struct_eq(a, o_good, o_bad),
           "(2b) ★ 镜子：正确实现与塌缩实现在**同一个测试**上必须给出不同结果"
           "（若这里相同 ⇒ 该测试测不出缺陷 ②）");
    }

    /* ================================================================ */
    /* [3] 对 tests/ 里**每个真实回调**判"忽略 obj 是不是缺陷"            */
    /* ================================================================ */
    printf("\n[3] 逐个回调：忽略 obj 是缺陷还是简化\n");
    {
        /* 判据只有一条：**这个测试文件是否依赖"不同 obj 有不同结果"**。
         * 依赖 ⇒ 忽略是缺陷；不依赖 ⇒ 简化。 */

        /* test_visibility.c 的 t_get_body / t_trans：整文件只构造了 1 号常量
         * （`lz2_const(a, 1u, &c1)` 是**唯一**的常量），所有断言都在它上面。 */
        {
            lz2_env vis_env;
            tab_reset();
            g_tab[1].has_body = 1;
            g_tab[1].transparent = 1;
            g_tab[1].body = lamA;
            mk_env_from(&vis_env, a_type, a_body, a_trans, g_tab);
            ck(!aud_collapse(&vis_env, 1u, 1u, a_body),
               "(3a) 1 个常量放不进「塌缩」的定义（o1 == o2）");
            printf("      test_visibility：常量号 1 **唯一** ⇒ 忽略 obj 是**简化**\n");
        }

        /* test_crosscheck.c 的 cx_body / cx_trans：三个常量 9001/9002/9003，
         * 但**绝不同时可达** —— 每段重新 `lz2_const` 一个新号，
         * 而 cx_env 里只有一个 body/mode。⇒ 不是缺陷，是"每段一个常量"。
         * ⇒ 判据：它**不依赖**不同 obj 有不同结果（同一段内只有 1 个常量）。 */
        printf("      test_crosscheck：9001/9002/9003 **分段**使用、每段单常量"
               " ⇒ 忽略 obj 是**简化**\n");

        /* test_red_coverage.c 的 fe_trans 恒 1、fe_get_body 恒 f->body：
         * 同样每段单常量（9001..9004）。⇒ 简化。 */
        printf("      test_red_coverage：9001..9004 **分段**使用、每段单常量"
               " ⇒ 忽略 obj 是**简化**\n");

        /* test_visibility 的 t_get_type 恒 MISSING：**没有任何断言依赖**
         * get_type（整个文件只用 whnf，不装型）⇒ 简化。 */
        printf("      test_visibility 的 t_get_type：常数 MISSING、无消费者"
               " ⇒ 简化（但必须写理由，见 P-35 判据 ①）\n");

        /* src/kernel2 的 no_body / no_trans：**默认 env**，语义就是"什么都不查"
         * ⇒ 忽略 obj 是**定义**，不是缺陷。⇒ 但它是缺陷 ② 的**形状**，
         *   所以必须靠 name（no_body）而不是靠注释来区分。 */
        printf("      src/kernel2 的 no_body/no_trans：默认 env，语义即\"一律查不到\""
               " ⇒ **定义**\n");

        /* 唯一**必须**区分 obj 的是 test_faces_equiv 的 v_get_body（10+ 个常量）
         * ⇒ 它的 `+ (size_t)o` 是修好的形态，本文件用一个"若丢掉 o 会怎样"的
         *   对照来钉住： */
        {
            lz2_env fe;
            tab_reset();
            g_tab[1].has_body = 1; g_tab[1].transparent = 1; g_tab[1].body = lamA;
            g_tab[2].has_body = 1; g_tab[2].transparent = 1; g_tab[2].body = lamB;
            mk_env_from(&fe, a_type, a_body, a_trans, g_tab);
            ck(aud_distinguishes(&fe, 1u, 2u, a_body),
               "(3b) ★ test_faces_equiv 的 v_get_body 形态**必须**能区分"
               "（它用 10+ 个常量，靠的正是 `+ (size_t)o`）");
            mk_env_from(&fe, a_type, b_dropobj, a_trans, g_tab);
            ck(aud_collapse(&fe, 1u, 2u, b_dropobj),
               "(3c) ★ 只要把 `+ (size_t)o` 去掉，同一个夹具立刻塌缩");
        }
    }

    /* ================================================================ */
    /* [4] test_visibility 修前的三处可疑写法的**可判定形态**             */
    /* ================================================================ */
    printf("\n[4] test_visibility (2a)/(7b) 修前的三处可疑写法\n");
    {
        /* ③-1 Δ 只 clear 不 init。
         *
         *  **这里的第一版是错的，记在此**（它就是本任务要消灭的那类测试）：
         *
         *      lz2_delta naive;
         *      naive.n = 0u;                       // "只写 n —— 正是 clear 的全部内容"
         *      ck(!aud_delta_ready(&naive), ...);  // 期望红
         *
         *   实测**红了** —— 但**不是因为判据对，而是因为 `naive` 这个栈变量
         *   从未初始化，`ids` 恰好是垃圾值（非 NULL）**。
         *   ⇒ 这是一条**依赖未定义行为才通过**的断言，与缺陷 ③ 同形。
         *   ⇒ 而且它断言的方向（"必须判红"）本身就把判据写死了：
         *     判据只认 `ids == NULL`，而"只 clear 不 init"产生的 `ids`
         *     **可能是任何值** ⇒ 判据在原理上**判不出**这件事。
         *
         *   ⇒ 正确的登记方式：判据只能到"`ids` 是否为 NULL"，
         *     而"这块内存有没有被 init"**在 C 里不可判定**（可能是恰好合法的垃圾）。
         *     ⇒ 这条只能靠**构建期检测器**（UBSan 报非零偏移）或**编码规范**兜住。
         *     本文件改用**规范可判定形式**：Δ 的 `ids`/`cap` 必须来自一次 `init`
         *     ⇒ 用 `aud_delta_ready` 做**正面**判据（合法 Δ 必须过），
         *       而"只 clear"这一条由 P-35 ③ 的规范文字 + UBSan 守。 */
        {
            lz2_delta good;
            int rc;
            printf("      ⚠ 「只 clear 不 init」在 C 里**不可判定**（ids/cap 可能是恰好合法的垃圾）\n");
            printf("        ⇒ 可判定的只有：`ids == NULL` 时不可用（[0d] 已自检）\n");

            /* 正面判据：一次 init 之后必须可用，且 has() 不读野指针 */
            lz2_delta_init(&good, dbuf, DBUF);
            rc = aud_delta_ready(&good);
            ck(rc, "(4a) init 过的 Δ 必须被判可用（正面判据）");

            /* 反面判据（**可判定**的那一半）：ids 为 NULL ⇒ 不可用 */
            {
                lz2_delta nul;
                nul.ids = NULL;
                nul.cap = DBUF;
                nul.n = 0u;
                ck(!aud_delta_ready(&nul),
                   "(4b) ids == NULL 的 Δ 必须被判不可用（这是唯一可判定的失败形态）");
            }

            /* 实测记录：clear 只写 n */
            good.n = 7u;
            lz2_delta_clear(&good);
            ck(good.n == 0u && good.ids == dbuf && good.cap == DBUF,
               "(4c) ★ `lz2_delta_clear` 只清 n，**不改** ids/cap"
               "（⇒ 任何「只 clear 不 init」的夹具都会带着未初始化的 ids/cap 去跑）");
        }

        /* ③-2 ctx 指向栈局部 —— 判据 [0e] 已自检；这里证明"它为什么可能不崩"：
         *      test_visibility 的 obj 在 main 里、生命周期覆盖全部 `ck` 调用
         *      ⇒ **今天**不是悬空指针。
         *      ⇒ 所以这一条登记为"**潜伏**"，不是"当前崩溃"。
         *     但 `mk_env(&env, &obj)` 把"谁的生命周期"从函数签名里抹掉了
         *      （P-27 原文）：`mk_env` 收 `t_obj *`，读者看不出它要活多久。 */
        {
            a_obj stack_obj;
            memset(&stack_obj, 0, sizeof stack_obj);
            printf("      ctx 栈局部：`t_obj obj` 在 main 里 ⇒ 今天仍有效，"
                   "但签名没表达生命周期\n");
            ck(!aud_stack_ctx(&stack_obj),
               "(4d) 判据：栈上对象必须被判可疑（即使今天没崩）");
        }

        /* ③-3 回调把 obj 判进来了没有：修后必须能区分 */
        {
            lz2_env e3;
            tab_reset();
            g_tab[1].has_body = 1; g_tab[1].transparent = 1; g_tab[1].body = lamA;
            g_tab[2].has_body = 1; g_tab[2].transparent = 1; g_tab[2].body = lamB;
            mk_env_from(&e3, a_type, a_body, a_trans, g_tab);
            if (aud_distinguishes(&e3, 1u, 2u, a_body)) {
                printf("      get_body 传入 obj 后：能区分 1 号与 2 号 ✓\n");
            }
            ck(aud_distinguishes(&e3, 1u, 2u, a_body),
               "(4e) ★ 修后的 get_body 必须能区分 1 号与 2 号常量");
        }
    }

    (void)apB;
    (void)cB;
    (void)v0;
    (void)g_skip;

    /* ================================================================ */
    /* [5] 违规样例：两处错误实现必须给出**可区分的错答案**              */
    /* ================================================================ */
    printf("\n[5] 违规样例：δ 用错访问器 / clear 顺手清 ids\n");
    {
        /*  错误 A：δ 一步用错访问器（get_type）。本表里它一律 NO_BODY
         *  ⇒ 常量停在自身 ⇒ 与段 (2a) 的期望值 lamB **不同**。 */
        lz2_env bad2;
        lz2_term o_bad = LZ2_TERM_NONE;
        lz2_verdict vb;

        mk_env_from(&bad2, a_type, bad_body_via_type, a_trans, g_tab);
        lz2_delta_clear(&delta);
        vb = lz2_whnf_conv(a, &bad2, &delta, fuel, cB, &o_bad, NULL);
        ck(lz2_v_is_yes(vb) && lz2_struct_eq(a, o_bad, cB) &&
           !lz2_struct_eq(a, o_bad, lamB),
           "**变异对照 A（δ 用 get_type）**：常量停在自身、拿不到它的体 lamB；"
           "实测正确实现给出 lamB（段 (2a) 抓它）");

        /*  错误 B：`clear` 顺手把 ids/cap 也清了 ⇒ 清一次 Δ 就不可用。
         *  ⇒ 段 (0d'') 与 (4c) 的期望值（ids/cap 原样）被换掉。 */
        {
            uint32_t ids[DBUF];
            lz2_delta tmp;

            ids[0] = 7u;
            tmp.ids = ids;
            tmp.cap = DBUF;
            tmp.n = 1u;
            bad_delta_clear(&tmp);
            ck(tmp.n == 0u && tmp.ids == NULL && tmp.cap == 0u &&
               !aud_delta_ready(&tmp),
               "**变异对照 B（clear 清 ids/cap）**：该错误实现让 Δ 清一次就不可用；"
               "实测 `lz2_delta_clear` 只写 n（段 (0d'')/(4c) 抓它）");

            lz2_delta_init(&tmp, dbuf, DBUF);
            lz2_delta_clear(&tmp);
            ck(tmp.n == 0u && tmp.ids == dbuf && tmp.cap == DBUF &&
               aud_delta_ready(&tmp),
               "实测：init 过的 Δ 在 clear 之后**仍然可用**（ids/cap 原样、n == 0）");
        }
    }

    printf("\n====================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
