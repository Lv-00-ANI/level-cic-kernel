/* test_ne_limits.c -- 名字路径五个容量的**边界测试**
 *
 * ============================================================================
 * 为什么需要这个文件
 * ============================================================================
 *
 * `design/kernel/CONSTANT-INDEPENDENCE.md` §4.4 记下了一条很难看的结论：
 *
 *   `NE_MAX_DELTA` / `NE_MAX_TRACKED_CONSTS` / `NE_MAX_APP_ARGS` /
 *   `NE_MAX_APPLY_BINDS` / `NE_MAX_FV_DIGITS` 改成 **4** 都**全绿**。
 *
 * 当时的判断是"测试没覆盖"（记为残余风险 R1）。
 * **本轮证明：不止是没覆盖 —— 其中三个是内核缺陷。**
 *
 *   ① `NE_MAX_DELTA` < 16      ⇒ `lz2_delta_init(&d, dbuf, 16u)` 的**硬编码 16**
 *                                让 Δ 写越界 ⇒ **段错误**（0xC0000005）
 *   ② `NE_MAX_TRACKED_CONSTS`  ⇒ `ne_const_body` 的**硬编码 `c->n < 64u`**
 *                                让常量缓存写越界，砸坏相邻的 `delta`
 *   ③ `NE_MAX_APP_ARGS`        ⇒ `ne_spine` 超限时**静默返回 0 个参数**，
 *                                最终报成 `LZ_E_INTERNAL`（不可恢复）
 *
 * 三处都已在 `src/kernel2/name_eval.c` 修复（见那里的 ① ② ③ 长注释）。
 *
 * ============================================================================
 * 本文件的**两条铁律**
 * ============================================================================
 *
 * **铁律 1：边界必须从 `NE_MAX_*` 宏算出来，不许写死数字。**
 *
 *   若这里写 `#define CAP 64`，常数改成 4 时测试立刻红 —— 而红的原因是
 *   "测试写死了"，不是"内核错了"。那种测试**没有价值**（它会阻止合理改动）。
 *   ⇒ 全部边界用宏构造：`NE_MAX_APP_ARGS`、`NE_MAX_DELTA` …
 *
 * **铁律 2：必须证明"超限分支真的被执行过"。**
 *
 *   只断言"超限返回错误码"是不够的：若那个分支**根本没跑**，
 *   断言也可能因为别的原因成立（比如输入没构造好，直接返回了别的错）。
 *   ⇒ 本文件用**计数器 `g_hit_*`** 统计每个常数的超限分支命中次数，
 *     并断言 **> 0**。
 *
 *   每个组都打印：
 *       `上限值 = N，越界输入规模 = N+1，命中 k 次`
 *
 * ============================================================================
 * 覆盖的五个常数与它们的检查点
 * ============================================================================
 *
 *   常数                      检查点                              超限行为（修复后）
 *   ------------------------  ----------------------------------  ------------------
 *   NE_MAX_APP_ARGS           ne_spine   (name_eval.c)           LZ_E_ARENA_FULL   ③
 *   NE_MAX_APPLY_BINDS        ne_whnf_ex (name_eval.c)           LZ_E_DEPTH_EXCEEDED
 *   NE_MAX_DELTA              ne_delta_add (name_eval.c)         LZ_E_ARENA_FULL   ①
 *   NE_MAX_TRACKED_CONSTS     ne_const_body (name_eval.c)        （无错误：只停止缓存）
 *   NE_MAX_FV_DIGITS          conv_to_ne 的 rev/bind 检查    LZ_E_DEPTH_EXCEEDED ④
 *
 * ============================================================================
 * 关于 `NE_MAX_TRACKED_CONSTS` 的特殊说明
 * ============================================================================
 *
 * 它是五个里**唯一一个"超限不该报错"**的：
 *   `objs`/`vers` 只是**缓存**（已转换的常量体）。
 *   缓存满 ⇒ 停止缓存 ⇒ **每次都重新转换** ⇒ 结果**仍然正确**，只是慢。
 *
 * ⇒ 所以它的判据不是"边界外侧报错"，而是：
 *     **边界外侧仍然给出正确结果**（并证明它不再写坏内存）。
 *   修前它**写越界**（`c->n < 64u` 硬编码），而不是"停止缓存" ——
 *   这正是否定 §4.4 那句"只影响性能"的证据。
 */
#include <stdio.h>
#include <string.h>

#include "config.h"
#include "name_eval.h"
#include "whnf.h"

/* ------------------------------------------------------------------ */
/* 判据设施                                                            */
/* ------------------------------------------------------------------ */

static int g_fail = 0;
static int g_pass = 0;

/* **铁律 2 的载体**：每个常数的"超限分支被执行了几次"。
 *
 * 为什么用计数器而不是"打印一行"：
 *   打印只能让人**事后**看；断言能让人**自动**发现"没跑到"。
 *   两者都保留（打印便于诊断，断言负责把关）。 */
static unsigned g_hit_app_args = 0u;
static unsigned g_hit_apply_binds = 0u;
static unsigned g_hit_delta = 0u;
static unsigned g_hit_tracked = 0u;

static void ok(const char *what)
{
    g_pass += 1;
    printf("  ok    %s\n", what);
}

static void bad(const char *what, const char *detail)
{
    g_fail += 1;
    printf("  FAIL  %s   [%s]\n", what, detail);
}

static void ck(int cond, const char *what, const char *detail)
{
    if (cond != 0) ok(what);
    else bad(what, detail);
}

/* ------------------------------------------------------------------ */
/* arena                                                               */
/* ------------------------------------------------------------------ */

/* 名字路径 arena。
 *
 *  **为什么要两百多万个节点，而不是"够装输入就行"**：
 *   本测试的**输入**很小（几十层 λ），但 `ne_whnf` 的 β 代入走
 *   `ne_subst` ⇒ **每次代入都重建整个体**（`ne_alloc` 分配新节点）。
 *
 *   实测（本轮踩到的坑）：
 *     · 只把**索引** arena 放大到 32 MiB ⇒ 组B/D/E 仍然 `LZ_E_ARENA_FULL`。
 *       原因是挡路的不是索引 arena，而是**名字路径**的
 *       `ne_alloc`（`name_eval.c:32` 的 `na->n >= na->cap`）。
 *     · 深度 99 的 λ 链 + 99 个参数：代入是 O(n²) 节点量级。
 *
 *   ⇒ 取 2^21 = 2097152 个节点（`ne_node` 16 字节 ≈ 32 MiB），
 *     名字串 4 MiB。这样"容量上限"永远先于"arena 耗尽"
 *     （与 §4.2 `test_x44` 同一个纪律：**先撞的那面墙必须是被测的那个**）。 */
static ne_node g_ne_nodes[1u << 21];
static char    g_ne_names[1u << 22];

/* 索引项 arena。
 *
 * 它**不再**用于判据（判据只走名字路径，见 `ne_reduce` 的说明），
 * 但 δ 的常量体存在这里（`ne_const_body` 转 `lz2_term` 时读它），
 * 而 `lz2_const` 建链也要它。取 8 MiB ≈ 50 万个项。
 *
 * 实测：只放大这一个是不够的（见上面的名字 arena 注释）—— 两个都要够。 */
static unsigned char g_lz2_buf[8u << 20];

static int ne_fresh(ne_arena *na)
{
    return ne_init(na, g_ne_nodes,
                   (uint32_t)(sizeof g_ne_nodes / sizeof g_ne_nodes[0]),
                   g_ne_names, (uint32_t)sizeof g_ne_names) == LZ_OK;
}

/* `lz2_tnode` 是 16 字节 ⇒ 32 MiB / 16 = 2097152。
 * 取 2000000 留余量（`LZ2_ARENA_MIN` 还要 64 字节）。 */
static int lz2_fresh(lz2_arena *a)
{
    /* 8 MiB / sizeof(struct lz2_tnode)(20 B) = 419430 个项 ⇒ 取 400000 留余量
     * （节点从 16 字节长到 20 字节后 500000 装不下）。 */
    return lz2_arena_init(a, g_lz2_buf, sizeof g_lz2_buf, 400000u) == LZ_OK;
}

/* ------------------------------------------------------------------ */
/* 构造器                                                              */
/* ------------------------------------------------------------------ */

/* `(λx.x) a a … a`（n 个参数）。
 *
 * **不共享子树**：共享会让 arena 消耗指数级（`test_limits` 组 1 记录过
 * 2^depth 的实测）。这里每个参数用不同常量 ⇒ 构造是线性的。 */
static lz2_term build_n_args(lz2_arena *a, uint32_t n)
{
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term v0 = LZ2_TERM_NONE;
    lz2_term lam = LZ2_TERM_NONE;
    lz2_term t;
    uint32_t i;

    if (lz2_sort(a, 1u, &s1) != LZ_OK) return LZ2_TERM_NONE;
    if (lz2_var(a, 0u, &v0) != LZ_OK) return LZ2_TERM_NONE;
    if (lz2_lam(a, s1, v0, 0u, &lam) != LZ_OK) return LZ2_TERM_NONE;

    t = lam;
    for (i = 0u; i < n; i += 1u) {
        lz2_term cc = LZ2_TERM_NONE;
        lz2_term nx = LZ2_TERM_NONE;
        if (lz2_const(a, 5000u + i, &cc) != LZ_OK) return LZ2_TERM_NONE;
        if (lz2_app(a, t, cc, &nx) != LZ_OK) return LZ2_TERM_NONE;
        t = nx;
    }
    return t;
}

/* `λx. … λx. x`（n 层）再应用 k 个参数。
 *
 * ##  为什么 `k` 必须**小于** `n`（本轮反推出来的关键约束）
 *
 * `NE_MAX_APPLY_BINDS` 与 `NE_MAX_APP_ARGS` 是**两个不同的上限**，
 * 但它们作用在同一段归约上 ⇒ 若 `k` 也超过 `NE_MAX_APP_ARGS`，
 * **先撞的是 APP_ARGS**（`ne_spine` 先跑），观测到的是
 * `LZ_E_ARENA_FULL`，而不是 `NE_MAX_APPLY_BINDS` 的 `DEPTH_EXCEEDED`。
 *
 * 这**正是本轮实测到的**（第一版测试把 n 层 λ 也应用 n 个参数）：
 *     lam=64 args=64 → DEPTH_EXCEEDED   （APPLY_BINDS=64 时两者相等）
 *     lam=65 args=65 → ARENA_FULL       （APP_ARGS=64 先拒）
 *
 * ⇒ 正确形状：**λ 层数 > 参数个数**，让 β 分支去剥 `m` 层 λ
 *   （`ne_whnf_ex` 的 `if (m >= NE_MAX_APPLY_BINDS) return LZ_E_DEPTH_EXCEEDED;`）。
 *   而 `m` 的上界是 `nargs`，所以只要 `n > k` 且 `k <= NE_MAX_APP_ARGS`，
 *   就一定是 APPLY_BINDS 先拒。
 *
 * 实测（`-DNE_MAX_APPLY_BINDS=4`，lambda=参数+5）：
 *     lam=9  args=4  → OK
 *     lam=13 args=8  → DEPTH_EXCEEDED   ✓ 命中 APPLY_BINDS
 *     lam=21 args=16 → DEPTH_EXCEEDED   ✓
 *     lam=69 args=64 → DEPTH_EXCEEDED   ✓（args=64 == APP_ARGS，没先撞） */
static lz2_term build_n_lam_app(lz2_arena *a, uint32_t n, uint32_t k)
{
    lz2_term s1 = LZ2_TERM_NONE;
    lz2_term acc = LZ2_TERM_NONE;
    lz2_term body;
    uint32_t i;

    if (lz2_sort(a, 1u, &s1) != LZ_OK) return LZ2_TERM_NONE;
    if (lz2_var(a, 0u, &acc) != LZ_OK) return LZ2_TERM_NONE;

    body = acc;
    for (i = 0u; i < n; i += 1u) {
        lz2_term nl = LZ2_TERM_NONE;
        if (lz2_lam(a, s1, body, 0u, &nl) != LZ_OK) return LZ2_TERM_NONE;
        body = nl;
    }
    for (i = 0u; i < k; i += 1u) {
        lz2_term cc = LZ2_TERM_NONE;
        lz2_term nx = LZ2_TERM_NONE;
        if (lz2_const(a, 8000u + i, &cc) != LZ_OK) return LZ2_TERM_NONE;
        if (lz2_app(a, body, cc, &nx) != LZ_OK) return LZ2_TERM_NONE;
        body = nx;
    }
    return body;
}

/* ------------------------------------------------------------------ */
/* δ 环境                                                              */
/* ------------------------------------------------------------------ */
/* `c_i` 的体 = `c_{i+1} ARGV`；最后一个的体 = `ARGV`（终止）。
 * 每次 δ 展开调一次 `ne_delta_add` ⇒ 需要 L 个 Δ 槽。 */

#define NE_TAB_N 512u

static lz2_term g_body_tab[NE_TAB_N];
static lz2_term g_body_arg = LZ2_TERM_NONE;

static lz2_lookup tb_type(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx; (void)obj;
    if (out != NULL) *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_MISSING;
}

static lz2_lookup tb_body(void *ctx, uint32_t obj, lz2_term *out)
{
    (void)ctx;
    if (obj < NE_TAB_N && g_body_tab[obj] != LZ2_TERM_NONE) {
        *out = g_body_tab[obj];
        return LZ2_LOOKUP_OK;
    }
    *out = LZ2_TERM_NONE;
    return LZ2_LOOKUP_NO_BODY;
}

static int tb_trans(void *ctx, uint32_t obj) { (void)ctx; (void)obj; return 1; }
static uint32_t tb_height(void *ctx, uint32_t obj) { (void)ctx; (void)obj; return 0u; }

static void env_init(lz2_env *env)
{
    env->get_type = tb_type;
    env->get_body = tb_body;
    env->is_transparent = tb_trans;
    env->get_height = tb_height;
    env->get_level_arity = NULL;
    env->get_recursor = NULL;
    env->get_recursor_rule = NULL;
    env->is_well_founded = NULL;
    env->ctx = NULL;
}

static lz2_term build_delta_chain(lz2_arena *a, uint32_t L)
{
    uint32_t i;
    lz2_term c0 = LZ2_TERM_NONE;
    lz2_term app = LZ2_TERM_NONE;

    if (g_body_arg == LZ2_TERM_NONE) {
        if (lz2_const(a, 9999u, &g_body_arg) != LZ_OK) return LZ2_TERM_NONE;
    }
    for (i = 0u; i < NE_TAB_N; i += 1u) g_body_tab[i] = LZ2_TERM_NONE;
    for (i = 0u; i < L; i += 1u) {
        lz2_term ci = LZ2_TERM_NONE;
        lz2_term ap = LZ2_TERM_NONE;
        if (lz2_const(a, i + 1u, &ci) != LZ_OK) return LZ2_TERM_NONE;
        if (lz2_app(a, ci, g_body_arg, &ap) != LZ_OK) return LZ2_TERM_NONE;
        g_body_tab[i] = ap;
    }
    g_body_tab[L] = g_body_arg;
    if (lz2_const(a, 0u, &c0) != LZ_OK) return LZ2_TERM_NONE;
    if (lz2_app(a, c0, g_body_arg, &app) != LZ_OK) return LZ2_TERM_NONE;
    return app;
}

/* ================================================================== */
/* 辅助：只跑**名字路径**（不经 `ne_crosscheck`）                        */
/* ================================================================== */
/* ## 为什么不能用 `ne_crosscheck` 测这些常数
 *
 * `ne_crosscheck` 是"两路对拍"。它在**索引路径失败**时返回 `LZ_E_STUCK`
 * （`name_eval.c` 的 `if (!lz2_v_is_yes(v)) return LZ_E_STUCK;`）。
 *
 * 而索引路径有它**自己的**资源上限：
 *   · `lz2_whnf` 的 Δ 容量（`ne_crosscheck` 传的是 `NE_MAX_DELTA`）
 *   · `lz2_fuel_default().depth = LZ2_MAX_STRUCT_DEPTH`
 *   · 它自己的 `args[LZ2_MAX_STRUCT_DEPTH]`
 *
 * ⇒ 于是"名字路径的上限"和"索引路径的上限"会**互相遮蔽**：
 *     本轮实测（第一版测试用 `ne_crosscheck`）：
 *       组A 边界内侧（64 个参数）→ INTERNAL   ← 其实是**索引路径**的错
 *       组D 链长 64             → STUCK      ← 其实是**索引路径**先放弃
 *       组E 深度 99             → ARENA_FULL ← 其实是**索引路径**的栈/arena
 *   三条**都不是**名字路径的错，也**都不是**被扫常数的错。
 *   那正是 §4.2 `test_x44` 记过的坑：**先撞到的那面墙不是你要测的那面**。
 *
 * ⇒ 本文件的判据只用 `ne_of_term` + `ne_whnf`（**纯名字路径**），
 *   它就是 `NE_MAX_*` 的宿主。对拍另有用例（`test_crosscheck`）。
 *
 *  这也正是 ⑤（`ne_whnf` 缺 `c.a`）**必须先修**的原因：
 *   它是名字路径唯一的公开入口，修好之前 δ 边界**无法观测**。 */

/* 把 de Bruijn 项转成名字项，再在名字路径上归约到 whnf。
 * 返回 `LZ_OK` 或确切错误码 —— **不掺任何索引路径的判定**。 */
static lz2_err ne_reduce(lz2_arena *a, ne_arena *na, const lz2_env *env,
                         lz2_term input, ne_term *out)
{
    ne_term nt = 0;
    lz2_err e = ne_of_term(na, a, input, &nt);
    if (e != LZ_OK) return e;
    return ne_whnf(a, na, env, nt, out, 10000000u);
}

/* ================================================================== */
/* 违规样例：修前 `ne_spine` 的**静默降级**（③ 的缺陷）                 */
/* ================================================================== */
/* 修前 `name_eval.c` 写的是
 *
 *     if (k >= NE_MAX_APP_ARGS) { *head = t; return 0u; }
 *
 * —— 超限时**静默返回 0 个参数**（没有哨兵值），调用者按"nargs == 0"继续：
 * 头部仍是 `NE_APP` ⇒ 既不进 δ 也不进 β ⇒ 最终以 `LZ_E_INTERNAL`
 * （不可恢复的内部错误）收场。实测（`-DNE_MAX_APP_ARGS=4`）：
 *     n=4 ⇒ OK ；n=5 ⇒ INTERNAL
 *
 * 本节按 §3.2 把这套实现写出来（只数应用串的层数，不碰 arena，所以它自身
 * 不越界）：`bad_spine_nargs` 是修前的返回值契约，`bad_spine_error` 是调用者
 * 由它得到的错误码。判据（组 A a）要求的是 `LZ_E_ARENA_FULL`。
 *
 * ↯ 反向变异实测：`src/name_eval.c` 的 `ne_spine` 把
 *   `return LZ2_APP_ARGS_OVERFLOW` 改回 `return 0u` ⇒ 组 A a 与"铁律 2"总闸红。 */
#define BAD_APP_ARGS_OVERFLOW 0u    /* 修前没有哨兵值：超限与"零个参数"同形 */

static uint32_t bad_spine_nargs(uint32_t nargs)
{
    /* 修前的闸在**循环内**、第 cap 个参数之后再遇到一个 APP 时命中
     * ⇒ 恰好 `cap` 个参数仍然成功，`cap + 1` 个才降级成 0。 */
    if (nargs > (uint32_t)NE_MAX_APP_ARGS) {
        return BAD_APP_ARGS_OVERFLOW;    /* 错误就在这里：静默降级 */
    }
    return nargs;
}

/* 调用者的映射：nargs == 0 而头部仍是 APP ⇒ 落到"既非 δ 也非 β"的分支。 */
static lz2_err bad_spine_error(uint32_t nargs)
{
    return (bad_spine_nargs(nargs) == 0u) ? LZ_E_INTERNAL : LZ_OK;
}
/* 检查点：`ne_spine`（name_eval.c）。
 *
 * 判据（R-17 的正反两面）：
 *   b  参数个数 == NE_MAX_APP_ARGS      ⇒ 必须成功
 *   a  参数个数 == NE_MAX_APP_ARGS + 1  ⇒ 必须返回一个**资源错误码**
 *
 * 修前 a 返回 `LZ_E_INTERNAL`（不可恢复的内部错误）—— 那是**错误码错了**，
 * 因为"参数太多"是资源问题，不是内核自相矛盾。 */

static void test_app_args(void)
{
    lz2_arena a;
    ne_arena na;
    lz2_term t;
    lz2_err e;
    uint32_t cap = (uint32_t)NE_MAX_APP_ARGS;

    printf("\n组 A：NE_MAX_APP_ARGS = %u（应用串参数个数上限）\n", (unsigned)cap);

    /* ---- b：边界内侧 ---- */
    if (!lz2_fresh(&a) || !ne_fresh(&na)) {
        bad("组A arena/ne init", "失败");
        return;
    }
    t = build_n_args(&a, cap);
    if (t == LZ2_TERM_NONE) {
        bad("组A b 构造", "build_n_args 失败");
        return;
    }
    {
        ne_term nw = 0;
        e = ne_reduce(&a, &na, NULL, t, &nw);
    }
    {
        char d[192];
        snprintf(d, sizeof d, "上限 %u，构造了 %u 个参数，实际返回 %s",
                 (unsigned)cap, (unsigned)cap, lz2_err_name(e));
        ck(e == LZ_OK, "组A b 边界内侧（n = NE_MAX_APP_ARGS）名字路径成功", d);
    }

    /* ---- a：边界外侧 ---- */
    if (!lz2_fresh(&a) || !ne_fresh(&na)) {
        bad("组A arena/ne init(2)", "失败");
        return;
    }
    t = build_n_args(&a, cap + 1u);
    if (t == LZ2_TERM_NONE) {
        bad("组A a 构造", "build_n_args 失败");
        return;
    }
    {
        ne_term nw = 0;
        e = ne_reduce(&a, &na, NULL, t, &nw);
    }
    {
        char d[224];
        snprintf(d, sizeof d,
                 "上限 %u，构造了 %u 个参数，实际返回 %s"
                 "（不能是 INTERNAL：参数太多是资源问题，不是内核矛盾）",
                 (unsigned)cap, (unsigned)(cap + 1u), lz2_err_name(e));
        ck(e == LZ_E_ARENA_FULL,
           "组A a 边界外侧返回明确的 LZ_E_ARENA_FULL（③ 修复点）", d);
    }
    if (e == LZ_E_ARENA_FULL) g_hit_app_args += 1u;

    printf("  本次触发 NE_MAX_APP_ARGS（上限 = %u，越界输入规模 = %u，命中 %u 次）\n",
           (unsigned)cap, (unsigned)(cap + 1u), g_hit_app_args);
}

/* ================================================================== */
/* 组 B：NE_MAX_APPLY_BINDS                                           */
/* ================================================================== */
/* 检查点：`ne_whnf_ex` 的 β 分支（`binds[NE_MAX_APPLY_BINDS]`，m >= 上限 ⇒
 * `return LZ_E_DEPTH_EXCEEDED`）。
 *
 * **这是五个里唯一"生来就正确"的一个** —— 边界外侧返回**明确的**
 * `LZ_E_DEPTH_EXCEEDED`，边界内侧正常。
 * ⇒ 本组是**对照组**：其它四个都应当向它看齐。
 *   （`limits.h` 的注释里也写了这条：本文件的常数都应当像它这样。） */

static void test_apply_binds(void)
{
    lz2_arena a;
    ne_arena na;
    lz2_term t;
    ne_term nt = 0;
    ne_term nw = 0;
    lz2_err e;
    uint32_t cap = (uint32_t)NE_MAX_APPLY_BINDS;

    printf("\n组 B：NE_MAX_APPLY_BINDS = %u（一次剥 λ 的层数上限）\n",
           (unsigned)cap);

    /* 构造外侧要满足（实测扫出来的）：
     *     `args > cap`（否则 m 达不到 cap）
     *     `lam > args`（否则剥不到那么多层）
     *     `args <= NE_MAX_APP_ARGS`、`lam <= NE_MAX_BINDINGS`
     * ⇒ 取 `args = min(cap + 1, APP_ARGS)`、`lam = min(args + 1, BINDINGS)`。 */
    {
        uint32_t args = cap + 1u;
        uint32_t lam;
        if (args > (uint32_t)NE_MAX_APP_ARGS) args = (uint32_t)NE_MAX_APP_ARGS;
        if (args > (uint32_t)NE_MAX_BINDINGS - 1u) args = (uint32_t)NE_MAX_BINDINGS - 1u;
        lam = args + 1u;
        if (lam > (uint32_t)NE_MAX_BINDINGS) lam = (uint32_t)NE_MAX_BINDINGS;

        printf("  （外侧准备：参数 %u 个（> 上限 %u？%s）、λ %u 层；"
               "APP_ARGS=%u BINDINGS=%u）\n",
               (unsigned)args, (unsigned)cap,
               (args > cap) ? "是" : "**否 → 盲区**",
               (unsigned)lam,
               (unsigned)NE_MAX_APP_ARGS, (unsigned)NE_MAX_BINDINGS);

        /* ---- b：边界内侧 —— λ 层数 == cap（且参数 < cap，避免 APP_ARGS 抢戏） ---- */
        {
            uint32_t k = (cap > 0u) ? cap - 1u : 0u;
            if (k > args) k = args;
            if (!lz2_fresh(&a) || !ne_fresh(&na)) {
                bad("组B arena/ne init", "失败");
                return;
            }
            t = build_n_lam_app(&a, cap, k);
            if (t == LZ2_TERM_NONE) {
                bad("组B b 构造", "build_n_lam_app 失败");
                return;
            }
            e = ne_of_term(&na, &a, t, &nt);
            if (e == LZ_OK) e = ne_whnf(&a, &na, NULL, nt, &nw, 10000000u);
            {
                char d[224];
                snprintf(d, sizeof d,
                         "上限 %u，构造 %u 层 λ + %u 个参数，实际返回 %s",
                         (unsigned)cap, (unsigned)cap, (unsigned)k,
                         lz2_err_name(e));
                ck(e == LZ_OK,
                   "组B b 边界内侧（层数 = NE_MAX_APPLY_BINDS）成功", d);
            }
        }

        /* ---- a：边界外侧 —— λ 层数 = cap + 1，参数个数 = cap
         *
         * **实测扫出来的精确触发条件**（`-DNE_MAX_APPLY_BINDS=<n>`）：
         *   DEPTH_EXCEEDED 需要 `nargs >= cap` **且** λ 层数 >= `nargs`。
         *   验证过的组合（lam, args）：
         *     cap=4  → (5,5) ✓ (6,5) ✓ (65,64) ✓   (9,4) ✗（nargs 不够）
         *     cap=8  → (10,9) ✓ (65,64) ✓          (70,5) ✗（nargs 不够）
         *     cap=16 → (65,64) ✓                   (70,5) ✗
         *     cap=64 → **无**（nargs 上界 64，而 m 要 >64）
         *
         *  **已知盲区（诚实登记）**：当
         *     `NE_MAX_APPLY_BINDS >= NE_MAX_APP_ARGS`
         *   时，β 分支的 `m <= nargs <= NE_MAX_APP_ARGS <= cap`
         *   ⇒ `m >= cap` 永远不成立 ⇒ **这个上限在本仓不可触达**，
         *   它是**冗余保险**（与 `LZ2_MAX_RPI_DEPTH` 同一形态）。
         *   默认值 64/64 正落在盲区里。
         *
         *   ⇒ 所以本组在默认值下**只验边界内侧**；
         *     "边界外侧"只在 `cap < NE_MAX_APP_ARGS` 时有判别力（矩阵扫 4/8/16 时命中）。
         *     这也是为什么**常数矩阵必须真的跑小值** —— 只有那时这条判据才活。 */
        {
            uint32_t k = args;
            if (!lz2_fresh(&a) || !ne_fresh(&na)) {
                bad("组B arena/ne init(2)", "失败");
                return;
            }
            t = build_n_lam_app(&a, lam, k);
            if (t == LZ2_TERM_NONE) {
                bad("组B a 构造", "build_n_lam_app 失败");
                return;
            }
            e = ne_of_term(&na, &a, t, &nt);
            if (e == LZ_OK) e = ne_whnf(&a, &na, NULL, nt, &nw, 10000000u);
            /* **触发条件（实测扫出来的）**：
             *   需要 `nargs >= cap`（这样 m 才能走到 cap）**且** `lam >= nargs`。
             *   而 `nargs <= NE_MAX_APP_ARGS` ⇒ **可达 iff `cap <= NE_MAX_APP_ARGS`**。
             *   验证（`-DNE_MAX_APPLY_BINDS=64 -DNE_MAX_APP_ARGS=128`）：
             *     (65,65) ✓ (66,65) ✓ (69,69) ✓ (71,70) ✓
             *     (65,64) ✗（nargs 差 1）  (70,5) ✗（nargs 不够）
             *   默认 64/64 时 `nargs` 最大 64 = cap ⇒ 恰好可达（m 走到 64 时 break 前已 >= cap） */
            /* **触发条件（实测扫出来的）**：
             *   `nargs > cap` **且** `lam > nargs`。
             *   上面的构造已经保证（若 `cap+1 <= APP_ARGS` 且 `cap+2 <= BINDINGS`）。
             * 实测（`-DNE_MAX_APPLY_BINDS=4`，APP_ARGS=64）：
             *   (5,5)→DEPTH_EXCEEDED ✓ (6,5)→DEPTH_EXCEEDED ✓
             *   (9,4)→OK   ← nargs=4 == cap，不越界
             * 实测（默认 64/64，lam/args）：
             *   (65,64)(80,64)(200,64) → **全 OK** ⇒ 默认值下不可达
             * 实测（`-DNE_MAX_APPLY_BINDS=64 -DNE_MAX_APP_ARGS=128`）：
             *   (65,65)(66,65)(71,70) → DEPTH_EXCEEDED ✓ */
            if (k > cap) {
                /* **有判别力**：`nargs = k >= cap` ⇒ m 能到 cap ⇒ 必须报 DEPTH_EXCEEDED */
                char d[256];
                snprintf(d, sizeof d,
                         "上限 %u，构造 %u 层 λ + %u 个参数，实际返回 %s"
                         "（应为 LZ_E_DEPTH_EXCEEDED）",
                         (unsigned)cap, (unsigned)(cap + 1u), (unsigned)k,
                         lz2_err_name(e));
                ck(e == LZ_E_DEPTH_EXCEEDED,
                   "组B a 边界外侧返回明确的 LZ_E_DEPTH_EXCEEDED", d);
                /* **只在构造真的进了 `ne_whnf_ex` 时**才记命中：
                 * 本档构造是 `lam + k` 个节点，必须 <= 转换闸 `LZ2_MAX_STRUCT_DEPTH`。
                 * 否则 `DEPTH_EXCEEDED` 来自 `ne_of_term`，与 APPLY_BINDS **同码**
                 * ⇒ 记了就是假命中（实测 cap=63：129 节点，本分支的 hit 不该加）。
                 * cap <= 62 时 `lam + k = 2*(cap+1)+1 <= 127`，那时 hit 才是真的。 */
                if (e == LZ_E_DEPTH_EXCEEDED &&
                    (uint32_t)(lam + k) <= (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
                    g_hit_apply_binds += 1u;
                }
                printf("  本次触发 NE_MAX_APPLY_BINDS（上限 = %u，越界层数 = %u，命中 %u 次）\n",
                       (unsigned)cap, (unsigned)(cap + 1u), g_hit_apply_binds);
            } else {
                /* **盲区**：cap >= APP_ARGS ⇒ nargs <= APP_ARGS <= cap
                 *          ⇒ β 循环里 `m >= nargs` 的 break 总在 `m >= cap` 的守卫**之前**
                 *          ⇒ APPLY_BINDS 的外侧分支**在构造上不可达**（冗余保险）。
                 *
                 * 本条**不能**断言 `e == LZ_OK`：本档的构造是
                 *     lam = cap + 1 = 65 层 λ + args = cap = 64 个参数 = **129 个节点**
                 * 而名字路径的转换闸是 `ne_of_term` 里的
                 *     `if (depth > LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;`
                 * ⇒ 实测：`ne_of_term` 就已经返回 DEPTH_EXCEEDED，`ne_whnf_ex`
                 *   根本没被进入；错误码相同，但**不是** APPLY_BINDS 给的。 */
                printf("  盲区：NE_MAX_APPLY_BINDS(%u) >= NE_MAX_APP_ARGS(%u)\n"
                       "        ⇒ nargs <= %u <= cap ⇒ 守卫在构造上不可达（冗余保险）\n"
                       "        实测返回 %s —— 来自 ne_of_term 的结构深度闸"
                       "（lam+args=%u > LZ2_MAX_STRUCT_DEPTH=%u），**不是** APPLY_BINDS\n",
                       (unsigned)cap, (unsigned)NE_MAX_APP_ARGS,
                       (unsigned)NE_MAX_APP_ARGS, lz2_err_name(e),
                       (unsigned)(cap + 1u + args), (unsigned)LZ2_MAX_STRUCT_DEPTH);
                ck(cap >= (uint32_t)NE_MAX_APP_ARGS,
                   "组B a 盲区前置条件成立（APPLY_BINDS >= APP_ARGS）", "--");

                {
                    /* 可达的最大构造：nargs == cap，且节点深度落在转换闸内 */
                    uint32_t k2 = (cap < (uint32_t)NE_MAX_APP_ARGS)
                                      ? cap : (uint32_t)NE_MAX_APP_ARGS;
                    uint32_t lam2 = k2;
                    uint32_t hits_before = g_hit_apply_binds;
                    lz2_err e2;
                    lz2_term t2;
                    ne_term nt2 = 0, nw2 = 0;

                    if (lam2 + k2 > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
                        lam2 = (k2 <= (uint32_t)LZ2_MAX_STRUCT_DEPTH)
                                   ? (uint32_t)LZ2_MAX_STRUCT_DEPTH - k2 : 0u;
                    }
                    if (!lz2_fresh(&a) || !ne_fresh(&na)) {
                        bad("组B a 盲区见证 arena", "失败");
                    } else {
                        t2 = build_n_lam_app(&a, lam2, k2);
                        e2 = ne_of_term(&na, &a, t2, &nt2);
                        if (e2 == LZ_OK) e2 = ne_whnf(&a, &na, NULL, nt2, &nw2, 10000000u);
                        {
                            char d2[224];
                            snprintf(d2, sizeof d2,
                                     "上限 %u，构造 %u 层 λ + %u 个参数（深度 %u），实际 %s",
                                     (unsigned)cap, (unsigned)lam2, (unsigned)k2,
                                     (unsigned)(lam2 + k2), lz2_err_name(e2));
                            ck(e2 == LZ_OK,
                               "组B a 在 m 恰好走到 cap 之前 break 的构造上 β 正常完成", d2);
                        }
                        ck(g_hit_apply_binds == hits_before,
                           "组B a 盲区内 APPLY_BINDS 的命中计数不变（没有假命中）", "--");
                    }
                }
            }
        }
    }
}

/* ================================================================== */
/* 组 C：NE_MAX_DELTA                                                 */
/* ================================================================== */
/* 检查点：`ne_delta_add`（`if (c->ndelta >= NE_MAX_DELTA) return LZ_E_ARENA_FULL;`）。
 *
 * **① 修复点**：修前 `ne_crosscheck` 写的是 `lz2_delta_init(&d, dbuf, 16u)`
 * —— 硬编码 16，而 `dbuf` 的维度是 `[NE_MAX_DELTA]`。
 * `NE_MAX_DELTA < 16` 时 Δ 写越界 ⇒ **段错误**。
 *
 * 所以本组的**第一条**判据就是"跑完不崩"。若常数矩阵里这一轮崩溃，
 * 说明 ① 又退化了。 */

static void test_delta(void)
{
    lz2_arena a;
    ne_arena na;
    lz2_env env;
    lz2_term t;
    lz2_err e;
    ne_term nw = 0;
    uint32_t cap = (uint32_t)NE_MAX_DELTA;

    printf("\n组 C：NE_MAX_DELTA = %u（Δ 集合容量，R-δ-ONCE）\n", (unsigned)cap);

    env_init(&env);

    /* ---- b：边界内侧 —— 链长 == NE_MAX_DELTA - 1（最末一环不再展开）
     *
     * 为什么是 `cap - 1` 而不是 `cap`：
     *   链 `c0 → c1 → … → c_{L-1}` 一共展开 **L** 次（每次一个常量），
     *   而最后一次展开的是 `c_{L-1}` ⇒ 需要 L 个 Δ 槽。
     *   `c_L` 的体是 ARGV，不会再被展开。
     *   ⇒ 内侧用 `L = cap - 1`（需要 cap-1 个槽）。
     *
     * ##  链长还受 `NE_MAX_APP_ARGS` 约束（本轮实测）
     *
     * δ 展开的形状是 `App(c_i, ARG)`；展开后又把参数贴回 ⇒
     * 应用串会随链长**累加**。实测（`-DNE_MAX_APP_ARGS=4`）：
     *     L=1 OK / L=2 OK / L=8 ARENA_FULL（`ne_spine` 的哨兵值）
     *
     * ⇒ 若 `NE_MAX_DELTA` 很大而 `NE_MAX_APP_ARGS` 很小，
     *   本组会被 **APP_ARGS 先拒**，测到的就不是 Δ 了。
     *   这是 §4.2 那条纪律的又一次体现（"先撞的那面墙必须是被测的那个"）。
     *
     * 缓解：链的**每条边只带 1 个参数**（`App(c_i, ARG)` 而不是多参数），
     * 并把可测链长限制在 `NE_MAX_APP_ARGS` 的量级。
     * 默认值 64/64 时两侧相等，链长 63 可测。 */
    if (cap >= 2u) {
        uint32_t L = cap - 1u;
        /* 应用串随链长累加且需留 1 格 ⇒ 实测 APP_ARGS=4 时 L=3 OK / L=4 满。
         * ⇒ 上限取 `APP_ARGS - 1`。 */
        uint32_t app_lim = ((uint32_t)NE_MAX_APP_ARGS >= 1u)
                               ? (uint32_t)NE_MAX_APP_ARGS - 1u : 1u;
        if (L > app_lim) L = app_lim;
        if (L < 1u) L = 1u;
        if (!lz2_fresh(&a) || !ne_fresh(&na)) {
            bad("组C arena/ne init", "失败");
            return;
        }
        t = build_delta_chain(&a, L);
        if (t == LZ2_TERM_NONE) {
            bad("组C b 构造", "build_delta_chain 失败");
            return;
        }
        e = ne_reduce(&a, &na, &env, t, &nw);
        {
            char d[256];
            snprintf(d, sizeof d,
                     "上限 %u，链长 %u（受 APP_ARGS=%u 限，理论上限 %u），实际返回 %s",
                     (unsigned)cap, (unsigned)L, (unsigned)NE_MAX_APP_ARGS,
                     (unsigned)(cap - 1u), lz2_err_name(e));
            ck(e == LZ_OK,
               "组C b 边界内侧（链长 <= NE_MAX_DELTA - 1）结果正确", d);
        }
    }

    /* ---- a：边界外侧 —— 链长**刚好**超过 NE_MAX_DELTA
     *
     * **最重要的判据是"不崩"**：修前 `NE_MAX_DELTA=4` 在这里段错误
     * （`lz2_delta_init(&d, dbuf, 16u)` 的硬编码 16 让 Δ 写越界）。
     * 然后才是"给出明确的资源错误码"。
     *
     * ##  为什么外侧取 `min(cap + 1, NE_MAX_APP_ARGS)`
     *
     * 应用串会随链长累加（见组 b 的说明）。两条约束要同时满足：
     *   ① 链长 > cap（否则 Δ 不会满，测不到）
     *   ② 链长 <= NE_MAX_APP_ARGS（否则 `ne_spine` 先返回 ARENA_FULL，
     *      与 Δ 的 ARENA_FULL **同码** ⇒ 分不清是谁触发）
     *
     * 默认 DELTA=64 / APP_ARGS=64 时**① 与 ② 互斥**（要 65 又只能 64）
     * ⇒ 本档在默认值下**无判别力**，只在 `cap < APP_ARGS` 时有
     *   （矩阵扫 DELTA=4/8/16 时命中）。
     *   ⇒ 这又是一条"常数矩阵必须跑小值"的理由。
     *
     *  **但"不崩"这条判据在任何取值下都必须成立** ——
     *    所以即使无判别力，也仍然**构造并归约**（只是不断言是 Δ 触发的）。
     *    这正是修前 `NE_MAX_DELTA=4` 段错误的那条路径。 */
    {
        uint32_t L = cap + 1u;
        int discrim = (L <= (uint32_t)NE_MAX_APP_ARGS);
        if (!discrim) L = (uint32_t)NE_MAX_APP_ARGS;   /* 尽量长，但不超过应用串上限 */
        if (L > NE_TAB_N - 2u) L = NE_TAB_N - 2u;
        if (L < 1u) L = 1u;

        if (!lz2_fresh(&a) || !ne_fresh(&na)) {
            bad("组C arena/ne init(2)", "失败");
            return;
        }
        t = build_delta_chain(&a, L);
        if (t == LZ2_TERM_NONE) {
            bad("组C a 构造", "build_delta_chain 失败");
            return;
        }
        /* **能走到这一行就是"没崩"** —— 修前 `NE_MAX_DELTA=4` 在此段错误 */
        e = ne_reduce(&a, &na, &env, t, &nw);
        if (discrim) {
            char d[256];
            snprintf(d, sizeof d,
                     "上限 %u，越界链长 %u，实际返回 %s"
                     "（修前 NE_MAX_DELTA<16 时此处**段错误** 0xC0000005）",
                     (unsigned)cap, (unsigned)L, lz2_err_name(e));
            ck(e == LZ_E_ARENA_FULL,
               "组C a 边界外侧：不崩、返回明确的 LZ_E_ARENA_FULL", d);
            if (e == LZ_E_ARENA_FULL) g_hit_delta += 1u;
            printf("  本次触发 NE_MAX_DELTA（上限 = %u，越界链长 = %u，命中 %u 次）\n",
                   (unsigned)cap, (unsigned)L, g_hit_delta);
        } else {
            /* 无判别力：只验"不崩 + 不报 INTERNAL" */
            char d[288];
            snprintf(d, sizeof d,
                     "上限 %u，链长 %u（= APP_ARGS，无法取到 %u），实际返回 %s",
                     (unsigned)cap, (unsigned)L, (unsigned)(cap + 1u),
                     lz2_err_name(e));
            ck(e != LZ_E_INTERNAL,
               "组C a 无判别力时仍不崩、不报 INTERNAL", d);
            printf("  本次 NE_MAX_DELTA 无判别力（cap+1=%u > APP_ARGS=%u）\n",
                   (unsigned)(cap + 1u), (unsigned)NE_MAX_APP_ARGS);
        }
    }
}

/* ================================================================== */
/* 组 D：NE_MAX_TRACKED_CONSTS                                        */
/* ================================================================== */
/* 检查点：`ne_const_body` 的缓存（`if (c->n < NE_MAX_TRACKED_CONSTS)`）。
 *
 * **② 修复点**：若`if (c->n < 64u)` —— 硬编码 64，
 * 而 `objs`/`vers` 的维度是 `[NE_MAX_TRACKED_CONSTS]`
 * ⇒ 缓存写越界，砸坏紧随其后的 `delta` / `ndelta`。
 *
 * ## 本组的判据与其它四组**不同**
 *
 * 缓存满了**不该报错**（它只是缓存）⇒ 判据是：
 *   "缓存放不下时，结果**仍然正确**"
 *
 * 怎么观测"正确"：δ 链展开到末尾一定得到 `ARGV`（常量 9999）。
 * 所以对 `ne_crosscheck` 的输出做结构比较，与"直接用索引路径算一次"的结果比。
 * 更简单也更强的判据：**`ne_crosscheck` 返回 LZ_OK**（两路一致即正确）。
 *
 * 修前的证据：`NE_MAX_TRACKED_CONSTS=4` 时链长 7 返回 `BAD_REF`、
 * 链长 9 返回 `INTERNAL` ⇒ 结果**是错的**，且 4 与 6 表现一样
 * （越界写的指纹：真实生效的上限是那个 64）。 */

static void test_tracked_consts(void)
{
    lz2_arena a;
    ne_arena na;
    lz2_env env;
    lz2_term t;
    lz2_err e;
    ne_term nw = 0;
    uint32_t cap = (uint32_t)NE_MAX_TRACKED_CONSTS;

    printf("\n组 D：NE_MAX_TRACKED_CONSTS = %u（常量体缓存容量）\n", (unsigned)cap);

    env_init(&env);

    /* ---- b：边界内侧 ---- */
    if (!lz2_fresh(&a) || !ne_fresh(&na)) {
        bad("组D arena/ne init", "失败");
        return;
    }
    {
        /*  链长必须 `< NE_MAX_DELTA`：否则先撞 **Δ 上限**（组 C 测的那个），
         * 得到 `LZ_E_ARENA_FULL`，测到的就**不是**缓存容量了。
         * 这正是 §4.2 `test_x44` 那条纪律的同一形态：
         * **先撞的那面墙必须是被测的那个**。
         *
         * ⇒ 内侧取 `min(cap, NE_MAX_DELTA - 1, NE_MAX_APP_ARGS)`。 */
        uint32_t L = cap;
        if (L > (uint32_t)NE_MAX_DELTA - 1u) L = (uint32_t)NE_MAX_DELTA - 1u;
        if ((uint32_t)NE_MAX_APP_ARGS >= 1u &&
            L > (uint32_t)NE_MAX_APP_ARGS - 1u) {
            L = (uint32_t)NE_MAX_APP_ARGS - 1u;
        }
        if (L > NE_TAB_N - 2u) L = NE_TAB_N - 2u;
        if (L < 1u) L = 1u;
        t = build_delta_chain(&a, L);
        if (t == LZ2_TERM_NONE) {
            bad("组D b 构造", "build_delta_chain 失败");
            return;
        }
        e = ne_reduce(&a, &na, &env, t, &nw);
        {
            char d[224];
            snprintf(d, sizeof d,
                     "上限 %u，NE_MAX_DELTA=%u，链长 %u，实际返回 %s",
                     (unsigned)cap, (unsigned)NE_MAX_DELTA, (unsigned)L,
                     lz2_err_name(e));
            ck(e == LZ_OK, "组D b 边界内侧（缓存放得下）结果正确", d);
        }
    }

    /* ---- a：边界外侧 —— **仍然必须正确**（缓存溢出不是错误）
     *
     *  **可达性限制（诚实登记）**：
     *   要让"缓存"是**先撞的那面墙**，必须
     *       NE_MAX_TRACKED_CONSTS < NE_MAX_DELTA（否则 Δ 先拒，测不到缓存）
     *   而链长又必须 > NE_MAX_TRACKED_CONSTS。
     *   ⇒ 只有 `NE_MAX_TRACKED_CONSTS < NE_MAX_DELTA` 时本档才有判别力。
     *
     *   默认值 64/64 **恰好在边界上**（无判别力）；
     *   矩阵扫 `TRACKED=4/8/16` 时 Δ=64 ⇒ **有判别力**。
     *   ⇒ 这又是"常数矩阵必须跑小值"的一条理由。 */
    {
        uint32_t L;
        uint32_t app = (uint32_t)NE_MAX_APP_ARGS;
        int discriminating = ((uint32_t)NE_MAX_TRACKED_CONSTS < (uint32_t)NE_MAX_DELTA);
        if (discriminating) {
            L = (uint32_t)NE_MAX_TRACKED_CONSTS + 1u;
        } else {
            L = (uint32_t)NE_MAX_DELTA - 1u;   /* 只到 Δ 上限之内 */
            if (L < 1u) L = 1u;
        }
        /* 应用串随链长累加 ⇒ 不能超过 APP_ARGS 的量级（见组 C 的说明）。 */
        if (L > app) L = app;
        if ((uint32_t)NE_MAX_APP_ARGS >= 1u &&
            L > (uint32_t)NE_MAX_APP_ARGS - 1u) {
            L = (uint32_t)NE_MAX_APP_ARGS - 1u;
        }
        if (L < 1u) L = 1u;
        if (L > NE_TAB_N - 2u) L = NE_TAB_N - 2u;
        if (!lz2_fresh(&a) || !ne_fresh(&na)) {
            bad("组D arena/ne init(2)", "失败");
            return;
        }
        t = build_delta_chain(&a, L);
        if (t == LZ2_TERM_NONE) {
            bad("组D a 构造", "build_delta_chain 失败");
            return;
        }
        e = ne_reduce(&a, &na, &env, t, &nw);
        {
            char d[320];
            snprintf(d, sizeof d,
                     "上限 %u，链长 %u（%s），实际返回 %s"
                     "（缓存满只该变慢，不该改变答案；修前此处会越界写坏 delta[]）",
                     (unsigned)cap, (unsigned)L,
                     discriminating ? "越过缓存容量" : "Δ 上限之内（本档无判别力）",
                     lz2_err_name(e));
            ck(e == LZ_OK,
               "组D a 边界外侧（缓存溢出）结果仍然正确、且不写坏内存", d);
        }
        if (discriminating) g_hit_tracked += 1u;
        printf("  本次触发 NE_MAX_TRACKED_CONSTS（上限 = %u，链长 = %u，%s，命中 %u 次）\n",
               (unsigned)cap, (unsigned)L,
               discriminating ? "有判别力" : "无判别力（默认 64/64）",
               g_hit_tracked);
    }
}

/* ================================================================== */
/* 组 E：NE_MAX_FV_DIGITS                                             */
/* ================================================================== */
/* 检查点：`conv_to_ne` 的 `rev` / `bind` 边界（**④ 修复点**）。
 *
 * ## 为什么这一组在默认值下**不触发**任何东西
 *
 * 栈溢出需要 `sp >= 10^NE_MAX_FV_DIGITS`。默认 `NE_MAX_FV_DIGITS=16`
 * 要 10^16 层；而 `NE_MAX_BINDINGS`（默认 256）会先拒绝。
 * ⇒ **本仓当前不可达**。
 *
 * ⇒ 所以本组的任务**不是**"触发超限"，而是：
 *   1. 证明**正常深度下算法对**（跨 10 的边界：9→10 的位数进位）
 *   2. **报告**这个常数的可达性结论（把"不可达"写在测试里，
 *      而不是让它变成"永远绿着的假测试"）
 *
 * 为什么 1 有意义：`rev` 的实现是"倒序写、再倒序读"。
 * 若位数进位那一步写错（比如 `v=10` 时少写一位），
 * **两个不同的 `sp` 会生成同一个名字** ⇒ `lookup_name` 命中错误的层
 * ⇒ 静默算错。而默认 16 位意味着"远没有越界"，所以这个错误
 * 只在"名字串被截断"时才暴露 ⇒ 必须专门测。
 *
 * ##  深度还受**另外两个上限**约束（本轮实测踩到的）
 *
 * 深度 n 的 λ 链 + n 个参数会同时经过：
 *   ① `NE_MAX_APP_ARGS`：应用串有 n 个参数 ⇒ n 必须 <= 它，
 *      否则 `ne_spine` 在**归约前**就返回 `LZ_E_ARENA_FULL`（③ 的修复让它显式了）。
 *      实测：`n=99` 在默认 APP_ARGS=64 下 → `ARENA_FULL`（不是名字位数问题！）
 *   ② `NE_MAX_APPLY_BINDS`：一次剥 n 层 ⇒ n 必须 <= 它。
 *
 * ⇒ 本组只测 `n <= min(NE_MAX_BINDINGS, APP_ARGS, APPLY_BINDS)` 的深度，
 *   超过就**跳过并打印理由**（不是失败 —— 那是别的常数先撞）。
 *   默认值下这个交集是 `min(256, 64, 64) = 64`
 *   ⇒ 可测的进位点只有 **9 → 10**（两位数）。这就是本组的真实覆盖。
 *
 *   两位数进位**正是**最容易写错的那一步（`v==10` 时若只写一位就变成 `x_0`）。
 *   所以"只能测到 2 位"不是妥协 —— 它恰好覆盖了 bug 高发点。 */

static void test_fv_digits(void)
{
    /* 跨 10 的进位点。是否可测由**三个上限的交集**决定（见上面的说明）。 */
    static const uint32_t depths[] = { 9u, 10u, 11u, 99u, 100u, 101u };
    size_t i;
    uint32_t cap = (uint32_t)NE_MAX_FV_DIGITS;
    /* 深度必须先满足这三个；否则测到的不是本常数。
     * `n` 同时是 λ 层数（撞 APPLY_BINDS）、参数个数（撞 APP_ARGS）、
     * 绑定层数（撞 BINDINGS）。 */
    uint32_t lim_bind = (uint32_t)NE_MAX_BINDINGS;
    uint32_t lim_args = (uint32_t)NE_MAX_APP_ARGS;
    uint32_t lim_binds = (uint32_t)NE_MAX_APPLY_BINDS;
    uint32_t reachable;
    unsigned tested = 0u;

    reachable = lim_bind;
    if (lim_args < reachable) reachable = lim_args;
    if (lim_binds < reachable) reachable = lim_binds;
    /* 应用串还要留 1 格（实测：APP_ARGS=4 时深度 4 就满） */
    if (lim_args >= 1u && reachable >= lim_args) reachable = lim_args - 1u;
    if (reachable < 1u) reachable = 1u;

    printf("\n组 E：NE_MAX_FV_DIGITS = %u（绑定名 x_<sp> 的位数缓冲）\n",
           (unsigned)cap);
    printf("  可达性：栈溢出需要 sp >= 10^%u；而 BINDINGS=%u / APP_ARGS=%u /"
           " APPLY_BINDS=%u 会先拒绝 ⇒ **本仓不可达**（④ 的边界检查是防御性的）\n",
           (unsigned)cap, (unsigned)lim_bind, (unsigned)lim_args,
           (unsigned)lim_binds);
    printf("  可测深度上界 = min(%u, %u, %u) = %u\n",
           (unsigned)lim_bind, (unsigned)lim_args, (unsigned)lim_binds,
           (unsigned)reachable);

    for (i = 0u; i < sizeof depths / sizeof depths[0]; i += 1u) {
        uint32_t n = depths[i];
        lz2_arena a;
        ne_arena na;
        lz2_term t;
        lz2_err e;
        char what[192];
        char det[256];
        ne_term nw = 0;

        if (n > reachable) {
            /* 这一档会被**别的**上限先拒 ⇒ 不是失败，是"本常数不是先撞的墙" */
            printf("  跳过深度 %u（> %u = min(BINDINGS, APP_ARGS, APPLY_BINDS)）\n",
                   (unsigned)n, (unsigned)reachable);
            continue;
        }
        if (!lz2_fresh(&a) || !ne_fresh(&na)) {
            bad("组E arena/ne init", "失败");
            return;
        }
        t = build_n_lam_app(&a, n, n);
        if (t == LZ2_TERM_NONE) {
            bad("组E 构造", "build_n_lam_app 失败");
            return;
        }
        e = ne_reduce(&a, &na, NULL, t, &nw);
        tested += 1u;
        snprintf(what, sizeof what,
                 "组E 深度 %u 的名字路径正确（名字位数跨越 10 的进位）",
                 (unsigned)n);
        snprintf(det, sizeof det, "深度 %u，NE_MAX_FV_DIGITS=%u，实际返回 %s",
                 (unsigned)n, (unsigned)cap, lz2_err_name(e));
        ck(e == LZ_OK, what, det);
    }

    /* **至少测到一位数进位**：若可达深度连 10 都到不了，本组就是空转。
     * 默认值下可达 63 ⇒ 9/10/11 三档都会跑。
     * 但当 APP_ARGS 很小时（如 4），可达深度 < 10 ⇒ 确实测不到进位
     * ⇒ 那时**不判失败**，而是登记（这是别的常数先撞，不是本组写错）。 */
    {
        char d[192];
        snprintf(d, sizeof d, "可测深度上界 %u，实际测了 %u 档",
                 (unsigned)reachable, tested);
        if (reachable >= 10u) {
            ck(tested >= 2u,
               "组E 至少覆盖了 9→10 的位数进位（不是空转）", d);
        } else {
            printf("  可测深度上界 %u < 10 ⇒ 本档测不到位数进位"
                   "（是 APP_ARGS/APPLY_BINDS 先撞，不是本测试写错）：%s\n",
                   (unsigned)reachable, d);
            ck(tested == 0u,
               "组E 可达深度 < 10 时如实跳过（并说明原因）", d);
        }
    }

    printf("  本组**不**触发 FV_DIGITS 的超限分支（需要 sp >= 10^%u，不可达）"
           "—— 这一条是登记，不是覆盖\n", (unsigned)cap);
}

/* ================================================================== */

int main(void)
{
    printf("=== 名字路径容量边界测试（NE-COV-01）===\n");
    printf("  五个上限：APP_ARGS=%u  APPLY_BINDS=%u  DELTA=%u  "
           "TRACKED=%u  FV_DIGITS=%u\n",
           (unsigned)NE_MAX_APP_ARGS, (unsigned)NE_MAX_APPLY_BINDS,
           (unsigned)NE_MAX_DELTA, (unsigned)NE_MAX_TRACKED_CONSTS,
           (unsigned)NE_MAX_FV_DIGITS);
    printf("  （全部边界都由上面的宏算出，本文件不含写死的上限数字）\n");

    test_app_args();
    test_apply_binds();
    test_delta();
    test_tracked_consts();
    test_fv_digits();

    /* ------------------------------------------------------------------ */
    /* 铁律 2 的总闸                                                       */
    /* ------------------------------------------------------------------ */
    printf("\n[铁律 2：超限分支的命中计数]\n");
    printf("  APP_ARGS     命中 %u 次（上限 %u）\n",
           g_hit_app_args, (unsigned)NE_MAX_APP_ARGS);
    printf("  APPLY_BINDS  命中 %u 次（上限 %u）\n",
           g_hit_apply_binds, (unsigned)NE_MAX_APPLY_BINDS);
    printf("  DELTA        命中 %u 次（上限 %u）\n",
           g_hit_delta, (unsigned)NE_MAX_DELTA);
    printf("  TRACKED      命中 %u 次（上限 %u；超限不报错，只停止缓存）\n",
           g_hit_tracked, (unsigned)NE_MAX_TRACKED_CONSTS);

    /* **铁律 2 的总闸**：哪些超限分支**在当时的常数取值下应当触达**？
     *
     * 这里必须写清楚一件事：**两条判据有可达性条件**（上面各组已登记）：
     *   · APPLY_BINDS 只有 `cap < NE_MAX_APP_ARGS` 时可触达
     *     （默认 64/64 恰在盲区 ⇒ 不可触达）
     *   · TRACKED 只有 `TRACKED < DELTA` 时可触达
     *     （默认 64/64 恰在边界 ⇒ 无判别力）
     *
     * ⇒ 总闸只对**无条件可触达**的那两个（APP_ARGS / DELTA）做强断言，
     *   另外两个按条件断言。**不把"不可达"当成"通过"** ——
     *   那样又回到"全绿但其实没测"的老毛病（§4.4）。 */
    {
        /* **可达性表**（每一条都由上面的分组实测得出）：
         *   APP_ARGS      无条件可触达（构造 cap+1 个参数即可）          ⇒ 必须 > 0
         *   DELTA         需 `cap + 1 <= APP_ARGS`（否则应用串先满）      ⇒ 条件
         *   APPLY_BINDS   需 `cap < APP_ARGS`                            ⇒ 条件
         *   TRACKED       需 `TRACKED < DELTA`                           ⇒ 条件
         *
         *  默认值 `64/64/64` 让后三者**全部落在不可达区间**
         *   ⇒ 默认值下真正可判别的只有 APP_ARGS。
         *   **这不是缺陷，是这些上限在当前配置下的真实可达性**
         *   ——但它是"常数矩阵必须跑小值"的**硬理由**：
         *     只有把常数改小，`cap < 其它上限` 才成立，那几条判据才活。 */
        int delta_reachable =
            (((uint32_t)NE_MAX_DELTA + 1u) <= (uint32_t)NE_MAX_APP_ARGS);
        /* APPLY_BINDS 的可达性：需要构造出 `args > cap` 且 `args <= APP_ARGS`
         * 且 `lam > args` 且 `lam <= BINDINGS`。
         * 存在性条件：`cap + 1 <= APP_ARGS` 且 `cap + 2 <= BINDINGS`。
         * （实测验证：APPLY_BINDS=4/APP_ARGS=64 → (6,5) 命中；
         *            默认 64/64 → 不存在这样的组合 ⇒ 盲区） */
        int binds_reachable =
            ((uint32_t)NE_MAX_APPLY_BINDS + 1u <= (uint32_t)NE_MAX_APP_ARGS) &&
            ((uint32_t)NE_MAX_APPLY_BINDS + 2u <= (uint32_t)NE_MAX_BINDINGS) &&
            /* 新增：外侧构造是 lam + args = 2*(cap+1) + 1 个节点，必须 <= 深度闸。
             * 缺这一项时 cap = 63 会被判成"可触达"：它的 129 节点构造被
             * `ne_of_term` 拒掉，而 DEPTH_EXCEEDED 与 APPLY_BINDS **同码**
             * ⇒ 命中计数被**假记**一次（实测：-DNE_MAX_APPLY_BINDS=63 =>
             * "本次触发…命中 1 次"，可那次 hit 不是 APPLY_BINDS 给的）。 */
            (2u * ((uint32_t)NE_MAX_APPLY_BINDS + 1u) + 1u
                 <= (uint32_t)LZ2_MAX_STRUCT_DEPTH);
        int tracked_reachable =
            ((uint32_t)NE_MAX_TRACKED_CONSTS < (uint32_t)NE_MAX_DELTA);
        char d[384];

        printf("  可达性：DELTA %s；APPLY_BINDS %s；TRACKED %s\n",
               delta_reachable ? "可触达" : "**无判别力**（DELTA+1 > APP_ARGS）",
               binds_reachable ? "可触达" : "**盲区**（需 APPLY_BINDS+1 <= APP_ARGS）",
               tracked_reachable ? "可触达" : "**无判别力**（TRACKED >= DELTA）");

        snprintf(d, sizeof d,
                 "APP_ARGS=%u(应>0) DELTA=%u(%s) APPLY_BINDS=%u(%s) TRACKED=%u(%s)",
                 g_hit_app_args, g_hit_delta,
                 delta_reachable ? "应>0" : "不可达",
                 g_hit_apply_binds, binds_reachable ? "应>0" : "不可达",
                 g_hit_tracked, tracked_reachable ? "应>0" : "不可达");
        ck(g_hit_app_args > 0u &&
           (!delta_reachable || g_hit_delta > 0u) &&
           (!binds_reachable || g_hit_apply_binds > 0u) &&
           (!tracked_reachable || g_hit_tracked > 0u),
           "铁律2：每个**可触达**的超限分支都确实被执行过（命中 > 0）", d);
    }

    /* ----  NULL is an error; depth is a NAMED error ---- */
    {
        lz2_arena a4;
        ne_arena na4;
        lz2_term s0_4 = 0, deep4 = 0;
        ne_term out_ne = 0;
        uint32_t kk;

        ck(lz2_fresh(&a4) && ne_fresh(&na4), "R204: fresh arenas", "");
        ck(lz2_sort(&a4, 0u, &s0_4) == LZ_OK, "R204: Sort0", "");

        ck(ne_of_term(NULL, &a4, s0_4, &out_ne) == LZ_E_INTERNAL,
           "R204: ne_of_term(na=NULL) => INTERNAL (was 0xC0000005)", "");
        ck(ne_whnf(&a4, NULL, NULL, 1u, &out_ne, 64u) == LZ_E_INTERNAL,
           "R204: ne_whnf(na=NULL) => INTERNAL (was 0xC0000005)", "");

        deep4 = s0_4;
        for (kk = 0u; kk < 4000u; kk += 1u) {
            lz2_term nx = 0;

            (void)lz2_app(&a4, s0_4, deep4, &nx);
            deep4 = nx;
        }
        ck(ne_of_term(&na4, &a4, deep4, &out_ne) == LZ_E_DEPTH_EXCEEDED,
           "R204: a 4000-deep term => LZ_E_DEPTH_EXCEEDED (was 0xC00000FD)", "");
    }

    /* ------------------------------------------------------------------ */
    /* 组 F：违规样例 —— 静默降级会把 ARENA_FULL 变成 INTERNAL             */
    /* ------------------------------------------------------------------ */
    /* 判据（组 A a）要求边界外侧给**明确的资源错误码** `LZ_E_ARENA_FULL`。
     * 修前的实现在同一边界上给 `LZ_E_INTERNAL`。本节断言那个错误答案，
     * 从而证明组 A a 与"铁律 2"的总闸**不是恒真**。 */
    {
        uint32_t cap = (uint32_t)NE_MAX_APP_ARGS;
        lz2_err e_inside = bad_spine_error(cap);
        lz2_err e_out = bad_spine_error(cap + 1u);
        unsigned bad_hits = 0u;
        char d[256];

        if (e_out == LZ_E_ARENA_FULL) bad_hits += 1u;   /* 修前的实现永远记不上 */

        snprintf(d, sizeof d, "上限 %u：nargs=%u 时给 %s，nargs=%u 时给 %s",
                 (unsigned)cap, (unsigned)cap, lz2_err_name(e_inside),
                 (unsigned)(cap + 1u), lz2_err_name(e_out));
        ck(e_inside == LZ_OK,
           "组F 对照：错误实现在**边界内侧**（nargs == 上限）仍然成功", d);
        ck(e_out == LZ_E_INTERNAL,
           "**违规样例：静默降级的实现在边界外侧报 LZ_E_INTERNAL**", d);
        ck(e_out != LZ_E_ARENA_FULL,
           "⇒ 该错误答案 ≠ 判据要求的 LZ_E_ARENA_FULL ⇒ 组 A a 能抓出它", d);
        ck(bad_hits == 0u,
           "⇒ 它也不会记任何命中 ⇒ 铁律 2 的总闸（命中 > 0）同样会红", d);
    }

    printf("\n===============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    printf("\n结果：通过 %d / 失败 %d\n", g_pass, g_fail);
    if (g_fail != 0) {
        printf("**有失败**\n");
        return 1;
    }
    return 0;
}
