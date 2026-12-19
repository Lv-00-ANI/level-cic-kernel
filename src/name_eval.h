/* name_eval.h -- 名字求值器（对拍设施
 *
 * ## 为什么需要它
 *
 * 到目前为止所有 bug 都出在**同一个地方：de Bruijn 索引的相对性**。
 *
 *   坑 5  instantiate 漏了索引降级与 lift
 *   坑 6  参数顺序（正序 vs 倒序）
 *   旧 S-01(a)  Var(k) 无条件降 1
 *   旧 S-01(b)  只处理一层 App(Lam,_)
 *
 * 这不是巧合：**索引是相对的，而代码里所有变量都写成 Var(i)，
 * 没有类型系统能抓住它。**
 *
 * ## 这个设施做什么
 *
 * 一个**完全独立的求值路径**：
 *
 *   · 项（de Bruijn）→ 名字表示（字符串）
 *   · 在名字表示上做 β/δ/η
 *   · 名字表示 → 项
 *
 * 然后与索引求值器的结果**结构对拍**。
 *
 * 名字表示里**没有索引**，所以"相对性"这个错源不存在。
 * 两条路径做出同一个结果，才说明索引处理是对的。
 *
 * ## 边界
 *
 * · **只在测试编译**（LZ2_TEST_BUILD），不进生产路径
 * · 它自己也是"实现"，所以它也可能错 —— 但它错的方式与索引路径**不同**
 *   （这正是对拍的价值：两个不同方向的错误很难同时错成一样）
 * · 名字求值器**只支持** M0..M3 已有的构造子（六构造子 + β/δ/η）
 *   不追求覆盖全部内核，只追求覆盖"会用索引的地方"
 *
 * ## 判据（它必须能判红）
 *
 * 把 M3 的 instantiate 故意改回第一版（只替换、不降级、不 lift）
 * ⇒ 本设施对拍**必须报不一致**。
 * 若它没报 ⇒ 这个设施是假的，要重做。
 */
#ifndef LZ2_NAME_EVAL_H
#define LZ2_NAME_EVAL_H

#include "term.h"
#include "whnf.h"

#ifdef LZ2_TEST_BUILD

/* ------------------------------------------------------------------ */
/* 名字项                                                              */
/* ------------------------------------------------------------------ */

/* 名字项用 arena 上的一个旁路表表示。
 *
 * 之所以不复用 lz2_tnode：名字项需要有**字符串**字段，
 * 而 lz2_tnode 是固定 16 字节。用独立结构才能保证"不同表示"。 */
typedef enum {
    NE_SORT  = 0,
    NE_VAR   = 1,   /* 变量（带名字）。
                     *
                     * **实际用法（逐析子核对过）**：
                     *   · **绑定变量** 走这里（conv_to_ne：lookup_idx 命中栈内绑定）
                     *   · **自由变量** 走 NE_CONST（占位常量 0xF0000000+k）
                     *
                     *  原注释写成"自由变量"是**错的**（与实现相反）。
                     *   见 VERIFICATION.md 的 R-10：注释是整体印象，代码是逐构造子。
                     *   修正于 2026-11，当时 R-9（映射逐构造子验证）直接抓到了它。 */
    NE_CONST = 2,
    NE_PI    = 3,
    NE_LAM   = 4,
    NE_APP   = 5
} ne_tag;

typedef struct {
    uint8_t  tag;
    uint8_t  _pad;
    uint16_t name_len;
    uint32_t a;          /* 子项 1 / 层级 / 常量 id */
    uint32_t b;          /* 子项 2 */
    /* Sort 的完整层级值（P1：具体或带句柄；不再只存低 32 位，否则符号
     * 层级经过名字求值器会丢掉 flags/句柄）。其他 tag 为 0。 */
    lz2_lvl  lvl;
    /* P4: for NE_CONST, the original Const term handle in the source arena
     * (0 for free-variable placeholders).  Preserves universe arguments across
     * conversion and lets the name-path delta key include the level signature. */
    lz2_term orig;
    /* 绑定的名字存在 namebuf 里，由 name_off/name_len 索引 */
    uint32_t name_off;
} ne_node;

typedef struct {
    ne_node *nodes;
    uint32_t n;
    uint32_t cap;

    char    *namebuf;
    uint32_t nbuf;
    uint32_t cbuf;
} ne_arena;

typedef uint32_t ne_term;

lz2_err ne_init(ne_arena *na, ne_node *nodes, uint32_t ncap,
                char *namebuf, uint32_t cbuf);

/* 把 de Bruijn 项转成名字项。
 *
 * **转换时维护一个"名字栈"**：每进入一层绑定就压一个名字。
 * Var(i) 转成"栈顶往下第 i 个名字"。
 * 若 i 超过栈深 ⇒ 是自由变量 ⇒ 用 "__fv<i>" 表示。 */
lz2_err ne_of_term(ne_arena *na, const lz2_arena *a, lz2_term t,
                   ne_term *out);

/* 把名字项转回 de Bruijn 项。
 * Var(name) 查名字栈；找不到 ⇒ 自由变量 ⇒ 给一个固定的索引。 */
lz2_err ne_to_term(ne_arena *na, lz2_arena *a, ne_term t,
                   lz2_term *out);

/* 名字项上的弱头归约（β + δ）。
 *
 *  **NE-COV-01 ⑤（签名变更）**：本函数**必须**收 `lz2_arena *a`。
 *
 *   原因：δ 需要"常量体 → 名字项"的转换，而那一步需要 arena
 *   （`ne_const_body` ⇒ `ne_of_term(na, a, bod, &v)`）。
 *
 *   修前签名是 `ne_whnf(ne_arena *na, const lz2_env *env, …)` ——
 *   **没有 arena**，于是 `ne_ctx.a` 永远是 NULL ⇒ `ne_of_term(na, NULL, …)`
 *   返回 `LZ_E_BAD_REF` ⇒ **任何带 env 的调用都必然失败**。
 *
 *   这与本行的旧契约「env 非空时支持 δ」**直接矛盾**：契约承诺了
 *   δ，签名却拿不到 δ 所需的输入。
 *   ⇒ 补一行初始化是治不了的（没有可设的 a）；正确修法是加参数。
 *
 *   调用点：`src/` 与 `tests/` 下零个 ⇒ 无破坏。
 *
 * `env` 非空时支持 δ（需要 `env.get_body` 与 `env.is_transparent`）；
 * `a` 是**索引项所在的 arena**（常量体存在那里）。
 * 返回 `LZ_OK` 或错误码；`*out` 为归约结果。 */
lz2_err ne_whnf(lz2_arena *a, ne_arena *na, const lz2_env *env,
                ne_term t, ne_term *out, uint32_t fuel);

/* 带上下文的入口（内部机制，对拍时用） */
typedef struct ne_ctx ne_ctx;
lz2_err ne_whnf_ex(ne_ctx *c, ne_arena *na, ne_term t, ne_term *out,
                   uint32_t fuel);

/* ------------------------------------------------------------------ */
/* 对拍                                                               */
/* ------------------------------------------------------------------ */

/* 对拍：对同一批输入，索引求值器与名字求值器必须给出同一结构的结果。
 *
 * 返回三种，**语义互不重叠**：
 *   `LZ_OK`         两路一致
 *   `LZ_E_INTERNAL` **不一致** —— 测试应当判红
 *   `LZ_E_STUCK`    **该形状名字路径不支持**（如 `Ind`/`Case`/`Fix`/`LetIn`）—— **不是红**，是覆盖缺口
 */
lz2_err ne_crosscheck(lz2_arena   *a,
                      ne_arena    *na,
                      const lz2_env *env,
                      lz2_term     input,
                      lz2_term    *out_via_index);

#endif /* LZ2_TEST_BUILD */

#endif /* LZ2_NAME_EVAL_H */
