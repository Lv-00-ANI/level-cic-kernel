/* term.c -- terms, the arena that holds them, and structural equality.
 *
 * WHAT THIS MODULE DOES
 *
 *   Owns the representation. Everything else in the kernel builds on it, so the two
 *   properties below are the ones that constrain the rest of the design.
 *
 * NO RECURSION, NO ALLOCATION, NO REFERENCE COUNTING
 *
 *   Every traversal in this file uses an explicit stack whose capacity is a compile-time
 *   constant, and every allocation comes out of the caller's arena. A term therefore
 *   cannot fail for a reason the caller cannot predict: either the arena has room or it
 *   reports LZ_E_ARENA_FULL.
 *
 *   This is why the kernel can bound its own resources, and why it can be used inside a
 *   larger program without a hidden failure mode in the middle of a proof.
 *
 * THE ARENA IS MONOTONE
 *
 *   Nodes are appended and never moved, so a handle stays valid for as long as the arena
 *   exists, and two handles compare equal exactly when they denote the same node. A
 *   rewind (lz2_arena_rewind) can only give back the tail; it never relocates anything.
 *
 * STRUCTURAL EQUALITY AND ITS TWO ANSWERS
 *
 *   lz2_struct_eq answers "are these the same tree". Its 0 has two meanings that must not
 *   be confused: "compared and they differ", and "could not finish comparing". The
 *   second happens when the pending-pair stack runs out, which for a deep term is not a
 *   defect but a budget.
 *
 *   lz2_struct_eq_decided reports which of the two happened. Any caller that would act on
 *   "different" must use it: treating an exhausted comparison as a difference makes the
 *   kernel reject terms that are in fact well typed, and the mistake is silent.
 *
 *   A parallel implementation, lz2_struct_eq_slow, computes the same answer by a
 *   different route. It exists to be compared against: two independent computations
 *   agreeing is evidence, whereas one computation agreeing with itself is not. It is
 *   deliberately not merged with the fast path.
 *
 * FREE-VARIABLE BOOKKEEPING
 *
 *   Each node records the smallest free de Bruijn index in its subtree. The encoding
 *   distinguishes "no free variables" from "unknown", and the distinction is load
 *   bearing: unknown means a caller must traverse, while "none" licenses skipping the
 *   whole subtree. The value is recomputed on construction and never patched afterwards,
 *   which is what keeps it consistent with the immutable-node rule.
 */

#include "term.h"

/* 前置声明（定义在文件尾）。 */
#define LZ2_FREE_NONE ((uint16_t)0xFFFFu)
static uint16_t fm_min(uint16_t x, uint16_t y);
static uint16_t fm_under_binder(uint16_t x);

#include "stackcap.h"

#include <string.h>

/* ------------------------------------------------------------------ */
/* 错误名                                                              */
/* ------------------------------------------------------------------ */
const char *lz2_err_name(lz2_err e) {
    switch (e) {
        case LZ_OK:                  return "OK";
        case LZ_E_ARENA_FULL:        return "ARENA_FULL";
        case LZ_E_ARENA_ALIGN:       return "ARENA_ALIGN";
        case LZ_E_DEPTH_EXCEEDED:    return "DEPTH_EXCEEDED";
        case LZ_E_BAD_REF:           return "BAD_REF";
        case LZ_E_BAD_DEBRUIJN:      return "BAD_DEBRUIJN";
        case LZ_E_STUCK:             return "STUCK";
        case LZ_E_OBJ_NOT_FOUND:     return "OBJ_NOT_FOUND";
        case LZ_E_OBJ_READONLY:      return "OBJ_READONLY";
        case LZ_E_OBJ_BAD_NAME:      return "OBJ_BAD_NAME";
    case LZ_E_OBJ_WRONG_LAYER: return "E-OM-WRONG-LAYER";
        case LZ_E_NOT_INITED:        return "NOT_INITED";
        case LZ_E_ALREADY_INITED:    return "ALREADY_INITED";
        case LZ_E_REENTRANT:         return "REENTRANT";
        case LZ_E_MOD_CONFLICT:      return "MOD_CONFLICT";
        case LZ_E_REPORT_AGGREGATED: return "REPORT_AGGREGATED";
        case LZ_E_INTERNAL:          return "INTERNAL";
        default:                     return "?";
    }
}

/* ------------------------------------------------------------------ */
/* Verdict                                                            */
/* ------------------------------------------------------------------ */
lz2_verdict lz2_v_yes(void) {
    lz2_verdict v;
    v.kind = (uint8_t)LZ2_V_YES;
    v.has_err = 0u;
    v.cut = LZ2_CUT_NONE;
    v.err = LZ_OK;
    v.at = LZ2_TERM_NONE;
    return v;
}

lz2_verdict lz2_v_no(void) {
    lz2_verdict v;
    v.kind = (uint8_t)LZ2_V_NO;
    v.has_err = 0u;
    v.cut = LZ2_CUT_NONE;
    v.err = LZ_OK;
    v.at = LZ2_TERM_NONE;
    return v;
}

lz2_verdict lz2_v_inc(lz2_cut cut, lz2_term at) {
    lz2_verdict v;
    v.kind = (uint8_t)LZ2_V_INC;
    v.has_err = 0u;
    /* **K-4.3**：Cut 不得为空 —— 空 Cut 视为缺陷，升级为 CUT_UNKNOWN */
    v.cut = (cut == LZ2_CUT_NONE) ? LZ2_CUT_UNKNOWN : cut;
    v.err = LZ_OK;
    v.at = at;
    return v;
}

lz2_verdict lz2_v_err(lz2_err err, lz2_term at) {
    lz2_verdict v;
    v.kind = (uint8_t)LZ2_V_INC;
    v.has_err = 1u;
    v.err = (err == LZ_OK) ? LZ_E_INTERNAL : err;
    /* **ERR-TO-CUT（方向 ③「Cut 的数学结构」）**
     *
     * 3 条规则 + 一个 `default -> UNKNOWN`
     *
     *   实测 `LZ_E_STUCK` 真的会被传进来（`argcheck.c:230` / `:493`，
     *   语义是「类型错：实参与域不等」）—— 而它落到 `default` ⇒ `CUT_UNKNOWN`。
     *   而 `UNKNOWN` 的注释（`term.h:128`）写的是「**未分类 —— 出现即为缺陷**」
     *   ⇒ ⇒ **一个正常的类型错误被判成了"缺陷"**。
     *
     * ## Cut 的数学结构（两类 + ⊤）
     *
     *   Cut 回答的是「**判不了**，卡在哪」。按"能否靠更大预算恢复"分：
     *
     *     预算类（可恢复）：FUEL / DEPTH / RESOURCE
     *        `LZ_E_ARENA_FULL`      -> RESOURCE （arena 可加大）
     *        `LZ_E_ARENA_ALIGN`     -> RESOURCE （缓冲可重给）
     *        `LZ_E_DEPTH_EXCEEDED`  -> DEPTH    （栈可加深）
     *     信息类（不可恢复）：LOOKUP / LEVEL
     *        `LZ_E_BAD_REF`         -> LOOKUP   （引用不存在的项）
     *        `LZ_E_BAD_DEBRUIJN`    -> LOOKUP   （层号越界 = 查不到那一层）
     *        `LZ_E_OBJ_NOT_FOUND`   -> LOOKUP   （对象表里没有）
     *        `LZ_E_STUCK`           -> LEVEL    （类型/层级不匹配）
     *     ⊤：UNKNOWN —— **只**留给真正未分类的（`LZ_E_INTERNAL` 等）
     *
     * ## 为什么写满 15 个 case 而不写 `default`
     *
     *   `USER-DIRECTIVES.md:305`「不许走 default 分支」。
     *   且 `lz2_err` 的值**不连续**（1,2,16,17,18,32,64,65,66,80,81,82,96,97,255）
     *   ⇒ GCC 的 `-Wswitch` 对非连续枚举不检查覆盖（要 `-Wswitch-enum`）
     *   ⇒ 所以这里**显式写满**，靠判据守（见 `tools/check_err_to_cut.py`）。 */
    switch (v.err) {
        /* ---- 预算类（可恢复）---- */
        case LZ_E_ARENA_FULL:        v.cut = LZ2_CUT_RESOURCE; break;
        case LZ_E_ARENA_ALIGN:       v.cut = LZ2_CUT_RESOURCE; break;
        case LZ_E_DEPTH_EXCEEDED:    v.cut = LZ2_CUT_DEPTH;    break;
        /* ---- 信息类（不可恢复）---- */
        case LZ_E_BAD_REF:           v.cut = LZ2_CUT_LOOKUP;   break;
        case LZ_E_BAD_DEBRUIJN:      v.cut = LZ2_CUT_LOOKUP;   break;
        case LZ_E_OBJ_NOT_FOUND:     v.cut = LZ2_CUT_LOOKUP;   break;
        case LZ_E_STUCK:             v.cut = LZ2_CUT_LEVEL;    break;    break;
        /* ---- ⊤：真正未分类 ---- */
        case LZ_E_OBJ_READONLY:      v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_E_OBJ_BAD_NAME:      v.cut = LZ2_CUT_UNKNOWN;  break;
    case LZ_E_OM_ORPHAN_HANDLE:  v.cut = LZ2_CUT_UNKNOWN;  break;   /* R268 */
    case LZ_E_OM_KIND_FIELD:     v.cut = LZ2_CUT_UNKNOWN;  break;
    case LZ_E_OM_KIND_CONSTRAINT: v.cut = LZ2_CUT_UNKNOWN; break;
    case LZ_E_OM_KIND_RETIRED:    v.cut = LZ2_CUT_UNKNOWN; break;   /* R332 */
        /* K-7.5 的专用码：与 65/66 同档（⊤：调用者拿不到"该怎么办"的信息，
         * 但它是**调用者的用法错**，不是资源不足）。 */
        case LZ_E_OBJ_WRONG_LAYER:   v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_E_NOT_INITED:        v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_E_ALREADY_INITED:    v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_E_REENTRANT:         v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_E_MOD_CONFLICT:      v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_E_REPORT_AGGREGATED: v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_E_INTERNAL:          v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_OK:                  v.cut = LZ2_CUT_UNKNOWN;  break;
    }
    v.at = at;
    return v;
}

int lz2_v_is_yes(lz2_verdict v) { return v.kind == (uint8_t)LZ2_V_YES; }
int lz2_v_is_no(lz2_verdict v)  { return v.kind == (uint8_t)LZ2_V_NO; }
int lz2_v_is_inc(lz2_verdict v) { return v.kind == (uint8_t)LZ2_V_INC; }
int lz2_v_has_err(lz2_verdict v) { return v.has_err != 0u; }

/* ------------------------------------------------------------------ */
/* Arena                                                              */
/* ------------------------------------------------------------------ */

static int aligned8(const void *p) {
    return (((uintptr_t)p) & 7u) == 0u;
}

/* P-51.5: the arena magic is a term.c detail, not a term.h constant. */
#define LZ_ARENA_MAGIC 0x4C5A4152u   /* "LZAR" */

int lz2_arena_alive(const lz2_arena *a)
{
    return (a != NULL && a->magic == LZ_ARENA_MAGIC) ? 1 : 0;
}

uint32_t lz2_arena_gen(const lz2_arena *a)
{
    if (a == NULL || a->magic != LZ_ARENA_MAGIC) return 0u;
    return a->gen;
}

lz2_err lz2_arena_init(lz2_arena *a, void *buf, size_t cap, lz2_term term_cap) {
    size_t need_terms;
    size_t need_tbl;
    size_t ents;

    if (a == NULL || buf == NULL) return LZ_E_INTERNAL;
    if (!aligned8(buf)) return LZ_E_ARENA_ALIGN;
    if (term_cap == 0u) return LZ_E_ARENA_FULL;


    need_terms = sizeof(struct lz2_tnode) * (size_t)term_cap;

    /* ---- 表区容量：**按调用者给的缓冲区大小定**，不按 `term_cap` ----
     *
     * ## 为什么不按 `term_cap` 推算（修正了最初的写法）
     *
     * 最初写的是 `ents = LZ2_TABLE_ENTS_FOR(term_cap)` —— 表区**跟着项数走**。
     * 它有两个问题：
     *
     *   ① **已有的调用者会突然不够**：`test_whnf` 给 1 MiB / 60000 项，
     *      项区 960 KB 本来是够的；再强行要 480 KB 表区 ⇒ `ARENA_FULL`。
     *      那不是"表变贵了"，而是**一个与表无关的调用被表拖死**
     *      （P-36 的镜像：没有新增输入，却有新的失败）。
     *   ② 它是**假设**（"项多 ⇒ 数组元素也多"），不是**声明**。
     *
     * ⇒ 现在的规则：**缓冲区里除项区之外剩下的空间就是表区上限**
     *   （封顶 `LZ2_TABLE_ARENA_CAP`，底限 `LZ2_TABLE_MIN_ENTS`）。
     *   这与 G8 同形 —— **容量由调用者声明**（缓冲区大小本身就是声明），
     *   内核不自作主张。`LZ2_ARENA_MIN` 仍给出"项区 + 满表区"的**推荐值**。
     *
     * 超限方向一律 `LZ_E_ARENA_FULL`（明确错误码）。
     *  不给"0 容量的表区"兜底 —— 那会让第一次 `lz2_fill` 才失败，
     *   错误位置离原因太远（P-51.4 的"名字与语义不符"同族）。 */
    if (cap <= need_terms + 64u) return LZ_E_ARENA_FULL;
    ents = (cap - need_terms - 64u) / sizeof(struct lz2_table_ent);
    if (ents > (size_t)LZ2_TABLE_ARENA_CAP) ents = (size_t)LZ2_TABLE_ARENA_CAP;
    if (ents < (size_t)LZ2_TABLE_MIN_ENTS) return LZ_E_ARENA_FULL;
    need_tbl = sizeof(struct lz2_table_ent) * ents;

    a->base = (unsigned char *)buf;
    a->cap = cap;
    a->used = 0u;
    a->nterms = 0u;
    a->term_cap = term_cap;
    {
        unsigned char *p = a->base + (cap - need_terms);
        uintptr_t u = (uintptr_t)p;
        p = (unsigned char *)(u & ~(uintptr_t)7u);
        a->terms = (struct lz2_tnode *)p;
    }
    /* ---- 表区：项区**之前**（两者不重叠；都 8 字节对齐）---- */
    {
        unsigned char *q = (unsigned char *)a->terms - need_tbl;
        uintptr_t u = (uintptr_t)q;
        q = (unsigned char *)(u & ~(uintptr_t)7u);
        a->tbl = (struct lz2_table_ent *)q;
        a->tbl_cap = (uint32_t)ents;
    }
    a->ntbl = 0u;

    /*  **只在全部校验通过之后**才发布 `magic`/`gen`。
     *
     * 若把它们放在函数开头（容量校验之**前**），于是：
     *
     *   · 一个**首次**初始化因容量失败 ⇒ `alive=1, gen=1` —— 而契约把 `gen=1`
     *     留给"首次**成功**初始化"；从未初始化应为 `0`。
     *   · 对**已初始化** arena 的一次**失败** re-init ⇒ `gen` **+1**，而内容一个字都没动
     *     ⇒ 任何记录过 `(arena, gen)` 的消费者都会把旧句柄当陈旧。
     *     实测 对象层的 `lz2_obj_get_info_term` 从 `0(OK)` 变成 `17(BAD_REF)`（它用
     *     `(arena_id, epoch)` 判"登记时的那个世代"）—— **一次失败的 re-init 伪失效了所有已登记的 info 句柄**。
     *
     * ⇒ 发布移到这里：失败路径不再碰 `magic`/`gen`（全新对象保持 0，已初始化对象保持原值）。
     * R197 的语义不变：成功的 re-init 仍然 bump；一个不同对象（或未触碰的内存）仍从 1 开始。 */
    {
        uint32_t g = (a->magic == LZ_ARENA_MAGIC) ? (a->gen + 1u) : 1u;
        if (g == 0u) g = 1u;                /* wrap: 0 is reserved for "unknown" */
        a->magic = LZ_ARENA_MAGIC;
        a->gen = g;
    }
    return LZ_OK;
}

static lz2_err alloc_node(lz2_arena *a, struct lz2_tnode **out) {
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (a->nterms >= a->term_cap) return LZ_E_ARENA_FULL;
    *out = &a->terms[a->nterms];
    a->nterms += 1u;
    /* 句柄是 1-based 的索引 */
    return LZ_OK;
}

static int valid_term(const lz2_arena *a, lz2_term t) {
    /* 句柄在 [1, nterms] 闭区间 */
    return a != NULL && t != LZ2_TERM_NONE && t <= a->nterms;
}

/* ------------------------------------------------------------------ */
/* 数组表（CIC 扩展的"任意长度数组"，方案 ②：arena side table）       */
/* ------------------------------------------------------------------ */
/* **`config/limits.h` 里的 `LZ2_TABLE_BYTES_FOR` 用字面量 8 算表区大小**
 * （它不能知道 `struct lz2_table_ent`：那样就要 `term.h` ↔ `limits.h` 循环 include）。
 * ⇒ 用它之前先在这里**钉死** 8。断言失败时编译期红，不会静默算错容量。
 * （CB-3 的形态：断言而不是纪律。） */
_Static_assert(sizeof(struct lz2_table_ent) == 8u,
               "LZ2_TABLE_BYTES_FOR 用 8 字节/表元计算表区大小；"
               "struct lz2_table_ent 变了就必须同步改 limits.h");

static int valid_ent(const lz2_arena *a, uint32_t e) {
    /* 表句柄与项句柄同形：1-based，0 = 空 */
    return a != NULL && e != 0u && e <= a->ntbl;
}

lz2_err lz2_table_new(lz2_arena *a, lz2_table *t) {
    if (a == NULL || t == NULL) return LZ_E_INTERNAL;
    t->mark = (size_t)a->ntbl;
    t->head = 0u;
    t->owner = a;
    return LZ_OK;
}

lz2_err lz2_fill(lz2_arena *a, lz2_table *t, uint32_t v) {
    struct lz2_table_ent *e;

    if (a == NULL || t == NULL) return LZ_E_INTERNAL;
    /* `mark` 必须是"由本 arena 开出的表"。`SIZE_MAX` 是"从未 new 过"。
     *
     *  **R701\uff08\u5ba1\u6838 #699 \u7684 D-2\uff09\uff1a\u4ee5\u524d\u8fd9\u91cc\u5199\u7740\u201c\u8fd9\u662f**\u552f\u4e00**\u80fd\u9632'\u628a\u522b\u7684 arena \u7684\u8868\u62ff\u8fc7\u6765\u586b'\u7684\u68c0\u67e5\u201d\u3002
     *   **\u90a3\u53e5\u8bdd\u662f\u5047\u7684**\uff08\u5ba1\u6838\u5b9e\u6d4b\uff09\uff1a`mark` \u662f**\u6e90 arena \u5efa\u8868\u65f6\u7684 `ntbl` \u5feb\u7167**\uff0c\u4e0e**\u76ee\u6807 arena**
     *   \u7684\u5f53\u524d `ntbl` \u76f8\u6bd4 \u2014\u2014 **\u4e24\u4e2a\u65b0 arena \u90fd\u7ed9 0**\uff0c\u6240\u4ee5\u5b83\u6839\u672c\u4e0d\u643a\u5e26 arena \u8eab\u4efd\u3002
     *   `[\u5b9e\u6d4b]` \u628a Y \u5efa\u7684\u8868\uff08`mark=0, head=1`\uff09\u586b\u8fdb X \u8fd4\u56de **`LZ_OK`**\uff0c\u4e14\u65b0\u8868\u5143\u7684 `next=1`
     *   \u88ab\u5f53\u6210 **X** \u7684\u4e0b\u6807\u89e3\u91ca \u21d2 **\u6df7\u94fe**\uff0c`len_ex` \u62a5\u957f\u5ea6 2 \u5374\u8de8\u8d8a\u4e24\u4e2a arena\u3002
     *
     *   \u5b83\u771f\u6b63\u80fd\u9632\u7684\u53ea\u6709\u4e00\u4ef6\uff1a**\u9648\u65e7\u8868**\uff08`mark > a->ntbl`\uff0c\u5373\u5efa\u8868\u4e4b\u540e\u76ee\u6807 arena \u88ab\u56de\u9000\u8fc7\uff09\uff0c
     *   \u4ee5\u53ca\u201c\u4ece\u6765\u6ca1\u65b0\u5efa\u8fc7\u201d\u7684 `SIZE_MAX`\u3002\u8de8 arena \u9632\u62a4**\u9700\u8981\u8eab\u4efd\u5b57\u6bb5**\u3002
     *   D-2 \u5df2\u767b\u8bb0\uff1b\u4fee\u6cd5\uff1a\u7ed9 `lz2_table` \u52a0 `owner` arena \u6307\u9488\u5e76\u5728\u6b64\u5148\u5224\uff0816 \u2192 24 \u5b57\u8282\uff09\u3002 */
    /* 两道守卫分工明确 —— `owner` 管**身份**（这张表是哪个 arena 开的），`mark` 管**陈旧**（目标 arena
     * 是否在建表之后回退过）。跨 arena 防护现在**真的存在**了，不再依赖 `mark` 的巧合。 */
    if (t->owner != a) return LZ_E_BAD_REF;      /*  arena identity -- `mark` alone cannot tell */
    if (t->mark == (size_t)-1 || t->mark > (size_t)a->ntbl) return LZ_E_BAD_REF;
    if (a->ntbl >= a->tbl_cap) return LZ_E_ARENA_FULL;

    e = &a->tbl[a->ntbl];
    e->v = v;
    e->next = t->head;      /* 头插：读取时反转 ⇒ 看到的是 fill 顺序 */
    a->ntbl += 1u;
    t->head = a->ntbl;      /* 1-based */
    return LZ_OK;
}

void lz2_table_discard(lz2_arena *a, lz2_table *t) {
    if (a == NULL || t == NULL) return;
    /*  **DISCARD-NO-ROLLBACK（；对抗性审核 R78 的 D5）**
     *
     * *
     * 修前 L267 把**全局** `a->ntbl` 回退到 `t->mark`。而 `Ind` 的三张表存的是
     * 调用者传来的裸 `head` —— **与调用者共享同一段表区** ⇒：
     *
     *     lz2_ind(&a, tp, ti, tc, &ind);   // 合法建成
     *     lz2_table_discard(&a, &tc);      // ntbl 回退 ⇒ Ind.ctors 的槽位被"释放"
     *     lz2_fill(&a, &t2, other);        // ⇒ 复用那个槽位
     *                                      // ⇒ **Ind 的构造子表被静默改写**
     *
     * 实测 `ctors[0]` 从 `1 (Sort1)` 变成 `3 (Sort0)`。
     *
     * ## 为什么"复制表"救不了（实测否掉了 Option B）
     *
     *   复制出来的表在**更高**的槽位，而回退是**全局**的
     *   ⇒ `discard` 连复制品一起回收 ⇒ 复制只让表区翻倍，**不修缺陷**。
     *
     * **不再回退**
     *
     *   槽位**永不复用** ⇒ 已发布的表元**不可能**被改写。
     *   代价：`discard` 之后那段空间**留在 arena 里**（不回收）。
     *
     * `[为什么这个代价可接受]` arena 是**每次检查一次性分配、整体释放**的
     *   （`obj.h` / `term.h` 的池契约）；在一次检查内部"少回收几十个表元"
     *   对总量没有影响，而**静默改写已发布的类型**是不可接受的。
     *   ⇒ 用**空间**换**语义安全**，方向与这个仓一贯的取向一致。
     *
     *  `discard` 的语义现在是"**只重置调用者手上的这个视图**"，
     *   不是"回收空间"。契约写在这里，`term.h` 的声明处也应同步。 */
    t->head = 0u;
    t->mark = (size_t)-1;
}

uint32_t lz2_table_len(const lz2_arena *a, lz2_table t) {
    uint32_t n = 0u;
    uint32_t cur = t.head;

    if (a == NULL) return 0u;
    /* 环防护：链上最多走 `ntbl + 1` 步（结构上不可能成环，防御） */
    while (valid_ent(a, cur)) {
        n += 1u;
        cur = a->tbl[cur - 1u].next;
        if (n > a->ntbl) return n;
    }
    return n;
}

/* `lz2_table_len` 的**可失败的**版本（R2 的修法）。
 *
 * ## 为什么需要它（实测发现的缺陷）
 *
 *   旧版 `lz2_table_len` 在**坏链**（`next` 指向不存在的表元）上会**静默停止**
 *   并返回"数到的长度"，而 `lz2_table_get` 用它当长度 ⇒ 一次越界查询会先
 *   得到一个**偏小**的 `len`，于是 `i >= len` 提前成立 ⇒ 返回 `BAD_REF`。
 *   结果**碰巧**是对的，但原因是错的：它把"链坏了"伪装成"下标越界"。
 *
 *    这与 X-19 是同一形态：**一个把错误说成正常值的返回**。
 *     坏链必须被**指名**，否则上层无法区分"你的下标错了"与
 *     "内核的 arena 坏了"—— 两者的处置完全不同。
 *
 * ## 契约
 *   成功：返回 `LZ_OK`，`*out` = 长度（`t.head == 0` ⇒ 0）
 *   失败：`LZ_E_BAD_REF`（坏链 / 环 / 坏表句柄）或 `LZ_E_INTERNAL`（坏指针）
 *
 *  保留旧的无错误参数版本（`lz2_table_len`），因为**测试与判据**里有
 *   大量"这张表应该是 n 个元素"的就地断言；那些地方用失败版本会让
 *   每个断言多三行。新代码应当优先用 `lz2_table_len_ex`。 */
lz2_err lz2_table_len_ex(const lz2_arena *a, lz2_table t, uint32_t *out) {
    uint32_t n = 0u;
    uint32_t cur;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    cur = t.head;
    while (cur != 0u) {
        if (cur > (uint32_t)a->ntbl) return LZ_E_BAD_REF;   /* 坏链 ⇒ 指名 */
        n += 1u;
        cur = a->tbl[cur - 1u].next;
        if (n > (uint32_t)a->ntbl) return LZ_E_BAD_REF;     /* 环 ⇒ 指名 */
    }
    *out = n;
    return LZ_OK;
}


lz2_err lz2_table_get(const lz2_arena *a, lz2_table t, uint32_t i,
                      uint32_t *out) {
    uint32_t len;
    uint32_t from_tail;
    uint32_t cur;
    uint32_t k;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    if (t.head == 0u) return LZ_E_BAD_REF;      /* 空表 ⇒ 任何下标都越界 */

    /* ## 为什么是"先数长度 → 再判 → 再走"
     *
     * 链是**反序**的（头插）⇒ 正序第 `i` 个 = 从尾数起第 `len - 1 - i` 个。
     *
     * 若边减边判**：
     *
     *     if (remaining > i) remaining -= i; else return BAD_REF;
     *     while (...) { remaining -= 1u; if (remaining == 0u) return LZ_OK; ... }
     *
     * **它有一个真实缺陷（M7 变异实验发现）**：那条判定一旦被写/改成
     * `remaining = remaining - i`（无符号回绕），极大的 `i` 会绕成一个小值
     * ⇒ 循环走几步就**命中一个错元素**并返回 `LZ_OK`。
     * 也就是说"越界 ⇒ 错答案"在**单个检查被删**时就**可观察**。
     *
     * ⇒ 现在把三件事分开、每件只做一次（P-47.1）：
     *     ① `len = lz2_table_len(...)`  —— **唯一的**长度来源
     *     ② `i >= len` ⇒ BAD_REF        —— **唯一的**越界判定，无算术
     *     ③ 走 `len - 1 - i` 步，用计数器 `k` 对照 —— **不再"减到 0"**
     *
     * ⇒ 判据：越界与否**只由 `i` 与 `len` 的比较决定**，不由任何减法。
     *   `i >= len` 被删掉 ⇒ 会出现 `len - 1 - i` 的下溢 —— 而那一步
     *   **紧接着**就是 walk（`k > len` 的环检查会兜住）⇒ 测试会红。
     *
     * ## 复杂度
     *   O(n)：`lz2_table_len` 走一遍链，walk 再走一遍（**每步 O(1)**）。
     *   为什么可以接受：`lz2_table_get` 的典型用法是"构造时逐项校验"，
     *   每张表只读一遍；若要"随机下标"，调用者应当自己走一次链建索引
     *   （那是**读者的**记忆化，不是表示层的义务）。
     *   改成数组存储（O(1) 读）要求表元可寻址，而它会让 `lz2_fill` 变
     *   O(n) 追加 —— 把 O(n) 从"读"挪到"写"**不是优化，是换位置**。 */
    /*  若这里先 `len = lz2_table_len(a, t);` 走一遍链，
     * 紧接着的 `lz2_table_len_ex` **无条件覆盖** `len` ⇒ 第一遍是**纯浪费**（表链被走三遍：
     * 计数两次 + 定位一次）。删掉多余那一行，语义**逐位不变**（`_ex` 版是它的超集：
     * 坏链被指名 BAD_REF，而不是伪装成越界）。
     *
     * 实测 删前 7.51–7.58 µs/次（N=2000 的表，80000 次 get）；删后见 探针。
     * 这个函数有 52 个调用点，且 `struct_eq` / `conv` / `save` 都在热路径上用它。 */
    {
        uint32_t checked_len = 0u;
        if (lz2_table_len_ex(a, t, &checked_len) != LZ_OK) return LZ_E_BAD_REF;
        len = checked_len;
    }
    if (i >= len) return LZ_E_BAD_REF;          /* 越界（显式，无算术） */

    from_tail = len - 1u - i;                   /* 从尾数起第几个 */
    cur = t.head;
    k = 0u;
    while (cur != 0u) {
        if (cur > (uint32_t)a->ntbl) return LZ_E_BAD_REF;   /* 坏链 ⇒ 拒 */
        if (k == from_tail) {
            *out = a->tbl[cur - 1u].v;
            return LZ_OK;
        }
        cur = a->tbl[cur - 1u].next;
        k += 1u;
        if (k > len) return LZ_E_BAD_REF;       /* 环 ⇒ 拒 */
    }

    /* 不可达（`len` 已数过、`i < len` 已判过）。
     *  方向必须是**失败** —— 一个"不该到这里"的出口不能返回成功的值（X-19）。 */
    return LZ_E_BAD_REF;
}

/* ------------------------------------------------------------------ */
/* 构造                                                               */
/* ------------------------------------------------------------------ */
/*  本行曾被**矩阵锚点 `product_symbol_unlinked` 的应用/还原失败**泄漏成 "`lz2_sort` + 一个变异后缀"。
 * **全仓 248 个调用点都叫 `lz2_sort`**，而带后缀的名字只出现在这一行
 * ⇒ 它是**单点产物**（非有意重命名），但它让**整棵树在链接期失败**。
 * 恢复该名字是**修复**（语义零变化），而不是替它们重做实验。
 * （注：本段故意**不写出**那个后缀本身 —— 否则残留门福会把**这条说明**当成残留。） */
lz2_err lz2_sort(lz2_arena *a, lz2_level l, lz2_term *out) {
    /*  `out == NULL` 必须**在分配之前**拒绝。
     * 若它们只有 `if (out) *out = a->nterms;` ⇒ **先分配、再无声丢弃、且返回 OK**（泄露一个节点）。
     * 同文件另 7 处对 `a==NULL || out==NULL` 返 `LZ_E_INTERNAL`（如 `lz2_letin`）⇒ 这里与它们对齐。 */
    if (out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_SORT;
    n->flags = 0u;
    n->free_min = LZ2_FREE_NONE;    /* 无自由变量（精确） */
    n->a = (uint32_t)l;
    n->b = 0u;
    n->c = 0u;
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_var(lz2_arena *a, uint32_t idx, lz2_term *out) {
    /*  `out == NULL` 必须**在分配之前**拒绝。
     * 若它们只有 `if (out) *out = a->nterms;` ⇒ **先分配、再无声丢弃、且返回 OK**（泄露一个节点）。
     * 同文件另 7 处对 `a==NULL || out==NULL` 返 `LZ_E_INTERNAL`（如 `lz2_letin`）⇒ 这里与它们对齐。 */
    if (out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_VAR;
    n->flags = 0u;
    /* 本节点的唯一自由变量就是 `idx`（超出可表示范围则未知） */
    n->free_min = (idx < (uint32_t)0xFFFEu) ? (uint16_t)idx : 0u;
    n->a = idx;
    n->b = 0u;
    n->c = 0u;
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_const(lz2_arena *a, uint32_t obj, lz2_term *out) {
    /*  `out == NULL` 必须**在分配之前**拒绝。
     * 若它们只有 `if (out) *out = a->nterms;` ⇒ **先分配、再无声丢弃、且返回 OK**（泄露一个节点）。
     * 同文件另 7 处对 `a==NULL || out==NULL` 返 `LZ_E_INTERNAL`（如 `lz2_letin`）⇒ 这里与它们对齐。 */
    if (out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_CONST;
    n->flags = 0u;
    n->free_min = LZ2_FREE_NONE;    /* 常量引用，不含自由变量 */
    n->a = obj;
    n->b = 0u;
    n->c = 0u;
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_pi(lz2_arena *a, lz2_term dom, lz2_term cod, uint32_t name,
               lz2_term *out) {
    /* `a == NULL` 与 `out == NULL` 同一个答案 ——
     * 否则本函数因先跑 `valid_term(a, …)` 而返 `BAD_REF`，与 `sort/var/const` 的 `INTERNAL` 不一致。 */
    if (a == NULL) return LZ_E_INTERNAL;

    /*  `out == NULL` 必须**在分配之前**拒绝。
     * 若它们只有 `if (out) *out = a->nterms;` ⇒ **先分配、再无声丢弃、且返回 OK**（泄露一个节点）。
     * 同文件另 7 处对 `a==NULL || out==NULL` 返 `LZ_E_INTERNAL`（如 `lz2_letin`）⇒ 这里与它们对齐。 */
    if (out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e;
    if (!valid_term(a, dom) || !valid_term(a, cod)) return LZ_E_BAD_REF;
    e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_PI;
    n->flags = 0u;
    {
        /* 域的索引不变；**体的自由索引 +1**（多一层 binder） */
        const struct lz2_tnode *nd = lz2_get(a, dom);
        const struct lz2_tnode *nb = lz2_get(a, cod);

        n->free_min = fm_min(nd != NULL ? nd->free_min : 0u,
                             fm_under_binder(nb != NULL ? nb->free_min : 0u));
    }   /* 未知 ⇒ 保守（用处必须退回遍历） */
    n->a = dom;
    n->b = cod;
    n->c = name;
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_lam(lz2_arena *a, lz2_term dom, lz2_term bod, uint32_t name,
                lz2_term *out) {
    /* `a == NULL` 与 `out == NULL` 同一个答案 ——
     * 否则本函数因先跑 `valid_term(a, …)` 而返 `BAD_REF`，与 `sort/var/const` 的 `INTERNAL` 不一致。 */
    if (a == NULL) return LZ_E_INTERNAL;

    /*  `out == NULL` 必须**在分配之前**拒绝。
     * 若它们只有 `if (out) *out = a->nterms;` ⇒ **先分配、再无声丢弃、且返回 OK**（泄露一个节点）。
     * 同文件另 7 处对 `a==NULL || out==NULL` 返 `LZ_E_INTERNAL`（如 `lz2_letin`）⇒ 这里与它们对齐。 */
    if (out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e;
    if (!valid_term(a, dom) || !valid_term(a, bod)) return LZ_E_BAD_REF;
    e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_LAM;
    n->flags = 0u;
    {
        /* 域的索引不变；**体的自由索引 +1**（多一层 binder） */
        const struct lz2_tnode *nd = lz2_get(a, dom);
        const struct lz2_tnode *nb = lz2_get(a, bod);

        n->free_min = fm_min(nd != NULL ? nd->free_min : 0u,
                             fm_under_binder(nb != NULL ? nb->free_min : 0u));
    }   /* 未知 ⇒ 保守（用处必须退回遍历） */
    n->a = dom;
    n->b = bod;
    n->c = name;
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_app(lz2_arena *a, lz2_term fn, lz2_term arg, lz2_term *out) {
    /* `a == NULL` 与 `out == NULL` 同一个答案 ——
     * 否则本函数因先跑 `valid_term(a, …)` 而返 `BAD_REF`，与 `sort/var/const` 的 `INTERNAL` 不一致。 */
    if (a == NULL) return LZ_E_INTERNAL;

    /*  `out == NULL` 必须**在分配之前**拒绝。
     * 若它们只有 `if (out) *out = a->nterms;` ⇒ **先分配、再无声丢弃、且返回 OK**（泄露一个节点）。
     * 同文件另 7 处对 `a==NULL || out==NULL` 返 `LZ_E_INTERNAL`（如 `lz2_letin`）⇒ 这里与它们对齐。 */
    if (out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e;
    if (!valid_term(a, fn) || !valid_term(a, arg)) return LZ_E_BAD_REF;
    e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_APP;
    n->flags = 0u;
    {
        /* App 的自由变量 = 两侧的并集 ⇒ 最小值取 min（任一未知则未知） */
        const struct lz2_tnode *nf = lz2_get(a, fn);
        const struct lz2_tnode *na = lz2_get(a, arg);

        n->free_min = fm_min(nf != NULL ? nf->free_min : 0u,
                             na != NULL ? na->free_min : 0u);
    }
    n->a = fn;
    n->b = arg;
    n->c = 0u;
    if (out) *out = a->nterms;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* 新增 5 个构造子（阶段 A 第一步：**只加数据结构**）                  */
/* ------------------------------------------------------------------ */
/* ## 为什么它们共享一个"前置检查"
 *
 * 五个构造子的差别只有：(a) 哪些参数是项、(b) 哪些是表、(c) 表头节点
 * 有几个字段。**没有一条逻辑是不同的**（P-47.1）。
 * ⇒ 一个 `entry_pre` 管"句柄有效 + 严格先于本节点"，一个 `mk_hdr` 管"写表头"。
 *
 * ## "严格先于本节点"为什么在这里判、而不是只在 invariant 里判
 *
 *   `lz2_arena_invariant` 是**事后**的全量检查（O(n)），只适合测试/审计。
 *   构造时判它才是**前置条件**：违例在**发生的那个调用**上返回 `LZ_E_BAD_REF`，
 *   调用者拿到的是"你的建表顺序错了"，而不是日后某次 invariant 报 INTERNAL。
 *   （X-19 的教训：错误要显式、要在**现场**报。） */

/* 表里**每一个**元素都必须 `< 本节点句柄`（K-2.6 的无环前提）。
 * 空表（`head == 0`）恒通过。 */
/*  **BACKFILL（）**：`allow_self` 放开"表元 == self"。
 *
 * 只供 `lz2_ind_set_tables`（回填）与 `lz2_ind_wellformed`
 * 用（后者要能接受已回填的 Ind，否则
 * `posjudge.c:2211` 恒 `POS_UNKNOWN` ⇒ 递归类型永远判不了正性）。
 *
 * 安全性：允许 `== self` **不**等于允许前向引用 ——
 *   `v > self` **仍然拒绝**。self 是当前最新分配的句柄，
 *   所以"等于 self"的只能是 self 自己 ⇒ 新增的边只有自环。 */
static lz2_err table_pre_ok_ex(const lz2_arena *a, lz2_table t, lz2_term self,
                               int allow_self) {
    uint32_t cur = t.head;
    uint32_t steps = 0u;

    while (cur != 0u) {
        if (cur > a->ntbl) return LZ_E_BAD_REF;     /* 表句柄无效 */
        if (allow_self != 0) {
            if (a->tbl[cur - 1u].v > self) return LZ_E_BAD_REF;   /* 前向引用 */
        } else {
            if (a->tbl[cur - 1u].v >= self) return LZ_E_BAD_REF;  /* 前向/自引用 */
        }
        cur = a->tbl[cur - 1u].next;
        steps += 1u;
        if (steps > a->ntbl) return LZ_E_BAD_REF;   /* 环 ⇒ 拒绝 */
    }
    return LZ_OK;
}

/* 旧行为（不许自引用）—— **6 个旧调用点逐位不变**。 */
static lz2_err table_pre_ok(const lz2_arena *a, lz2_table t, lz2_term self) {
    return table_pre_ok_ex(a, t, self, 0);
}

/*  **TABLE-OK-ANY（）**：只查"表元有效"，**不查次序**。
 *
 * ## 为什么 `ctors` 需要它
 *
 * 递归归纳的构造子类型**必然**分配在 `Ind` **之后**：
 *   `S : Pi(Nat, Nat)` 的 `Pi` 节点必须在 `ind_begin` 之后建
 *   ⇒ 句柄恒 `> ind` ⇒ 旧规则（`>= ind` 或 `> ind`）必然拒绝。
 * ⇒ **不放开次序，递归归纳永远建不出来**。
 *
 * ## 为什么这是安全的（拿什么兵底）
 *
 * ```text
 * 无环性不再由本函数保证。兵底变成：
 *   ① `Ind` 是根（三张表从它出发）
 *   ② `lz2_struct_eq` / `_slow` 的步数预算*   ③ `rw_ind` 的自环检查*   ④ `` `conv` 对 "指向后分配项" 的形态**终止且结果正确**
 * ⇒ 已知遍历器全部有底。
 * ```
 *
 *  只对 **`ctors`** 放开；`params` / `indices` 仍走 `table_pre_ok`（严格）。
 *   理由：循环参数/索引类型在 `params`/`indices` 里出现自己是病态。 */
static lz2_err table_ok_any(const lz2_arena *a, lz2_table t) {
    uint32_t cur = t.head;
    uint32_t steps = 0u;

    while (cur != 0u) {
        uint32_t v;
        if (cur > a->ntbl) return LZ_E_BAD_REF;
        v = a->tbl[cur - 1u].v;
        if (v == (uint32_t)LZ2_TERM_NONE) return LZ_E_BAD_REF;
        if (v > (uint32_t)a->nterms) return LZ_E_BAD_REF;
        cur = a->tbl[cur - 1u].next;
        steps += 1u;
        if (steps > a->ntbl) return LZ_E_BAD_REF;
    }
    return LZ_OK;
}

static lz2_err mk_hdr(lz2_arena *a, lz2_tag tag, uint32_t fa, uint32_t fb,
                      uint32_t fc, lz2_term *out) {
    struct lz2_tnode *n;
    lz2_err e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)tag;
    n->flags = (uint8_t)LZ2_F_HDR;
    n->free_min = 0u;   /* 未知 ⇒ 保守（用处必须退回遍历） */
    n->a = fa;
    n->b = fb;
    n->c = fc;
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_ind(lz2_arena *a, lz2_table params, lz2_table indices,
                lz2_table ctors, lz2_term *out) {
    lz2_err e;
    uint32_t n_ctors;

    if (a == NULL) return LZ_E_INTERNAL;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;

    /* **不变量 ①**：`ctors` 不得为空。
     * 空归纳类型由 `∀(A:Type).A` 表达，不需要 `Ind`（CIC 的惯例）。
     * ⇒ 这是**构造时**的义务：进去就是非法项，不该等到 infer。
     *  用`_ex` 版本：坏链必须报 BAD_REF，而不是被数成 0 后
     *   **碰巧**落到"ctors 为空"那条分支上（错误码一样，原因不同）。 */
    e = lz2_table_len_ex(a, ctors, &n_ctors);
    if (e != LZ_OK) return e;
    if (n_ctors == 0u) return LZ_E_BAD_REF;

    /* **不变量 ②**：三个表的元素都必须先于本节点。
     *  这里**先**检查、**后**分配节点：若先分配再检查，失败时 arena 里会
     *   留下一个**孤儿表头**（arena 不回收）—— 它不破坏正确性，但会让
     *   "nterms 与构造成功的次数"不一致，测试里难以断言。
     *   检查用 `a->nterms + 1u`（本节点将得到的句柄）。 */
    e = table_pre_ok(a, params, a->nterms + 1u);
    if (e != LZ_OK) return e;
    e = table_pre_ok(a, indices, a->nterms + 1u);
    if (e != LZ_OK) return e;
    e = table_pre_ok(a, ctors, a->nterms + 1u);
    if (e != LZ_OK) return e;

    return mk_hdr(a, LZ2_T_IND, params.head, indices.head, ctors.head, out);
}

lz2_err lz2_construct(lz2_arena *a, lz2_term ind, uint32_t idx,
                      lz2_table args, lz2_term *out) {
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (!valid_term(a, ind)) return LZ_E_BAD_REF;

    e = table_pre_ok(a, args, a->nterms + 1u);
    if (e != LZ_OK) return e;

    /*  `idx` 的合法性（`idx < ctors 长度`）**不在这里判**：
     *   `ind` 可以是 `Const`（对象层引用），内核在这一层查不到构造子表。
     *   强行判会逼着调用者先解析对象层 —— 那是 infer 的事（阶段 E）。
     *   ⇒ 构造器**存**下标，**infer** 才拒绝越界。 */
    return mk_hdr(a, LZ2_T_CONSTRUCT, ind, idx, args.head, out);
}

lz2_err lz2_case(lz2_arena *a, lz2_term motive, lz2_term scrut,
                 lz2_table branches, lz2_term *out) {
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (!valid_term(a, motive) || !valid_term(a, scrut)) return LZ_E_BAD_REF;

    e = table_pre_ok(a, branches, a->nterms + 1u);
    if (e != LZ_OK) return e;

    /* `branches` **可以为空**（阶段 A 只存结构）：CIC 的消去子对零构造子的
     * 归纳类型本来就没有分支。长度与构造子数的一致性由 infer 判（阶段 E）。 */
    return mk_hdr(a, LZ2_T_CASE, motive, scrut, branches.head, out);
}

lz2_err lz2_fix(lz2_arena *a, lz2_table refs, lz2_term *out) {
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;

    /* **不变量 ①**：长度**恰为** 5（`Fix(A, R, wf, P, F)`）。
     * 多了 = 调用者把别的东西塞进来了；少了 = 不是 `Fix`。
     * ⇒ 两者都拒绝，**不截断、不补默认**（补默认会让 `wf` 变成"空的证明"，
     *   那正是 P-51.4 禁止的静默降级）。
     *  用 `_ex` 版本：坏链必须报 BAD_REF，而不是"数出 4 个 ⇒ 长度不对"。 */
    {
        uint32_t n = 0u;
        e = lz2_table_len_ex(a, refs, &n);
        if (e != LZ_OK) return e;
        if (n != (uint32_t)LZ2_FIX_NFIELDS) return LZ_E_BAD_REF;
    }
    e = table_pre_ok(a, refs, a->nterms + 1u);
    if (e != LZ_OK) return e;

    /* **S4**（`CIC-A5-FIX-WF-DESIGN.md` §2.3 / `CIC-STANDARD-CHOICE.md`
     * 附录 B 更正 3）：`refs[LZ2_FIX_R]` 与 `refs[LZ2_FIX_WF]` 必须**成对**：
     *   · 都是 `LZ2_TERM_NONE`（AUTO 档，`Fix` 不计算），或
     *   · 都是真实项（完整档，`wf` 由调用者提供）
     * ⇒ 单边哨兵 ⇒ `LZ_E_BAD_REF`（坏形状**不进 arena**）。
     *
     * ## 为什么在**构造**时就拒绝（而不是留到 `infer`）
     *   若 AUTO 档的 `R` 填一个"看起来像 subterm 的项"、而 `wf` 填哨兵：
     *     ⇒ `Fix` 的**类型**里出现了"这个 `R`"
     *     ⇒ 而 `F` 的归纳假设 `∀y, R y x → P y` 是**关于这个 `R` 的**
     *     ⇒ 若 `R` 是个**假项**（今天造不出真的 `Trans`），`F` 的类型就是错的
     *     ⇒ 而阶段 A 的内核**不检查 `F`** ⇒ **假定理可过**
     *   在构造时拒绝比在 `infer` 才拒绝更强：坏形状根本**不进 arena**。
     *
     * ## 为什么用 `lz2_table_get` 而不是"走一次链直接读第 1/2 个"
     *   `lz2_table_get` 是**唯一**的行表读法（`term.h:302`），它内含越界与
     *   坏链判定。这里**不复刻**那套判定 —— 复刻就是第二份真相（P-47.1）。
     *   `refs` 长度**已**在上一段校验恰为 5 ⇒ 下标 1 / 2 一定在范围内；
     *   但那两条 `!= LZ_OK` 仍然**照写**：让 `refs` 的前提只依赖**上次**
     *   校验，等于让 S4 的正确性靠一个"离得很远的"不变量维持。
     *
     *  判的是**哨兵**（`LZ2_TERM_NONE`），不是"是否合法句柄"：
     *   `0` 是"未填"的**唯一**标记（`term.h:107`）；任何非 0 值都是"真实项"
     *   的**声明**，它的类型对不对由 `infer` 查（阶段 C）。S4 只拒绝
     *   **形状**上的自相矛盾，不假装知道更多。 */
    {
        uint32_t rv = 0u;
        uint32_t wv = 0u;
        int r_none;
        int w_none;

        e = lz2_table_get(a, refs, (uint32_t)LZ2_FIX_R, &rv);
        if (e != LZ_OK) return e;
        e = lz2_table_get(a, refs, (uint32_t)LZ2_FIX_WF, &wv);
        if (e != LZ_OK) return e;

        r_none = (rv == (uint32_t)LZ2_TERM_NONE);
        w_none = (wv == (uint32_t)LZ2_TERM_NONE);
        if (r_none != w_none) return LZ_E_BAD_REF;
    }

    /* **`b` 与 `c` 留 0**：`Fix` 的 5 个字段**全在 `refs` 表里**（`a` 是表头）。
     *
     * 为什么不把 `R` / `P` 冗余进 `b` / `c`（曾经考虑过）：
     *   冗余副本与 `refs[1]` / `refs[3]` 必须永远一致，而 arena **不可变**
     *   只是**今天**的性质；一个"靠不变性维持的冗余"在 DUP-AUDIT 里是
     *   典型的第二份真相（P-47.1）。`Refs` 只有 5 个元素，
     *   `lz2_try_fix_r` 走一次链就能取到 —— **O(5) 换一条不变量，划算**。 */
    return mk_hdr(a, LZ2_T_FIX, refs.head, 0u, 0u, out);
}

lz2_err lz2_letin(lz2_arena *a, lz2_term ty, lz2_term val, lz2_term bod,
                  lz2_term *out) {
    struct lz2_tnode *n;
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (!valid_term(a, ty) || !valid_term(a, val) || !valid_term(a, bod)) {
        return LZ_E_BAD_REF;
    }

    e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_LETIN;
    /* **不带 `LZ2_F_HDR`**：`LetIn` 没有表（3 个字段正好）。
     * ⇒ "表头"这个标志的真实含义是"我有表" ⇒ 它同时是
     *   `lz2_arena_invariant` 的"要不要走表检查"的开关。 */
    n->flags = (uint8_t)LZ2_F_NONE;
    n->free_min = 0u;   /* 未知 ⇒ 保守（用处必须退回遍历） */
    n->a = ty;
    n->b = val;
    n->c = bod;
    if (out) *out = a->nterms;
    return LZ_OK;
}


/* ------------------------------------------------------------------ */
/* 访问                                                               */
/* ------------------------------------------------------------------ */
const struct lz2_tnode *lz2_get(const lz2_arena *a, lz2_term t) {
    if (!valid_term(a, t)) return NULL;
    return &a->terms[t - 1u];
}

static int is_tag(const lz2_arena *a, lz2_term t, lz2_tag tag) {
    const struct lz2_tnode *n = lz2_get(a, t);
    return n != NULL && n->tag == (uint8_t)tag;
}

int lz2_is_sort(const lz2_arena *a, lz2_term t)  { return is_tag(a, t, LZ2_T_SORT); }
int lz2_is_var(const lz2_arena *a, lz2_term t)   { return is_tag(a, t, LZ2_T_VAR); }
int lz2_is_const(const lz2_arena *a, lz2_term t) { return is_tag(a, t, LZ2_T_CONST); }
int lz2_is_pi(const lz2_arena *a, lz2_term t)    { return is_tag(a, t, LZ2_T_PI); }
int lz2_is_lam(const lz2_arena *a, lz2_term t)   { return is_tag(a, t, LZ2_T_LAM); }
int lz2_is_app(const lz2_arena *a, lz2_term t)   { return is_tag(a, t, LZ2_T_APP); }

int lz2_is_binding(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    return n != NULL && (n->tag == (uint8_t)LZ2_T_PI || n->tag == (uint8_t)LZ2_T_LAM);
}

int lz2_is_ind(const lz2_arena *a, lz2_term t)       { return is_tag(a, t, LZ2_T_IND); }
int lz2_is_construct(const lz2_arena *a, lz2_term t) { return is_tag(a, t, LZ2_T_CONSTRUCT); }
int lz2_is_case(const lz2_arena *a, lz2_term t)      { return is_tag(a, t, LZ2_T_CASE); }
int lz2_is_fix(const lz2_arena *a, lz2_term t)       { return is_tag(a, t, LZ2_T_FIX); }
int lz2_is_letin(const lz2_arena *a, lz2_term t)     { return is_tag(a, t, LZ2_T_LETIN); }

lz2_level lz2_sort_level(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    return (n != NULL && n->tag == (uint8_t)LZ2_T_SORT) ? (lz2_level)n->a : 0u;
}

uint32_t lz2_bvar_idx(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    return (n != NULL && n->tag == (uint8_t)LZ2_T_VAR) ? n->a : 0u;
}

uint32_t lz2_const_obj(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    return (n != NULL && n->tag == (uint8_t)LZ2_T_CONST) ? n->a : 0u;
}

lz2_term lz2_app_fn(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    return (n != NULL && n->tag == (uint8_t)LZ2_T_APP) ? n->a : LZ2_TERM_NONE;
}

lz2_term lz2_app_arg(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    return (n != NULL && n->tag == (uint8_t)LZ2_T_APP) ? n->b : LZ2_TERM_NONE;
}

lz2_term lz2_binding_dom(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    if (n == NULL) return LZ2_TERM_NONE;
    return (n->tag == (uint8_t)LZ2_T_PI || n->tag == (uint8_t)LZ2_T_LAM) ? n->a
                                                                        : LZ2_TERM_NONE;
}

lz2_term lz2_binding_bod(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    if (n == NULL) return LZ2_TERM_NONE;
    return (n->tag == (uint8_t)LZ2_T_PI || n->tag == (uint8_t)LZ2_T_LAM) ? n->b
                                                                        : LZ2_TERM_NONE;
}

uint32_t lz2_binding_name(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    if (n == NULL) return 0u;
    return (n->tag == (uint8_t)LZ2_T_PI || n->tag == (uint8_t)LZ2_T_LAM) ? n->c : 0u;
}

/* ------------------------------------------------------------------ */
/* `lz2_try_*` —— **X-19 的修法**：失败必须显式                       */
/* ------------------------------------------------------------------ */
/* 上面那 8 个访问器在"类型不符"时静默返回 0 / NONE，而那两个值都是合法的
 * ⇒ 调用者无法区分"这不是 Var"与"这是 Var 0"（台账 §4.3）。
 *
 * 这里给每一个加一个 try 版：**先判句柄有效，再判构造子**，任一不满足
 * 就返回 LZ_E_BAD_REF，**绝不返回一个看起来合法的值**。
 *
 * 为什么写成一个公共 helper 而不是 8 份：
 *   8 个的差别只有"期望的 tag"和"取哪个字段"——
 *   那是**参数**，不是**逻辑**（P-47.1）。 */

/* 公共前提：句柄 → 节点 + 期望的 tag。失败时把 *n 置 NULL。 */
static lz2_err node_of_tag(const lz2_arena *a, lz2_term t, lz2_tag tag,
                           const struct lz2_tnode **n)
{
    const struct lz2_tnode *got;
    *n = NULL;
    if (a == NULL) return LZ_E_INTERNAL;      /* 前置条件破坏，不是调用错误 */
    got = lz2_get(a, t);
    if (got == NULL) return LZ_E_BAD_REF;     /* 句柄无效 */
    if (got->tag != (uint8_t)tag) return LZ_E_BAD_REF;  /* 构造子不符 */
    *n = got;
    return LZ_OK;
}

lz2_err lz2_try_sort_level(const lz2_arena *a, lz2_term t, lz2_level *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    e = node_of_tag(a, t, LZ2_T_SORT, &n);
    if (e != LZ_OK) return e;
    *out = (lz2_level)n->a;
    return LZ_OK;
}

lz2_err lz2_try_bvar_idx(const lz2_arena *a, lz2_term t, uint32_t *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    e = node_of_tag(a, t, LZ2_T_VAR, &n);
    if (e != LZ_OK) return e;
    *out = n->a;
    return LZ_OK;
}

lz2_err lz2_try_const_obj(const lz2_arena *a, lz2_term t, uint32_t *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    e = node_of_tag(a, t, LZ2_T_CONST, &n);
    if (e != LZ_OK) return e;
    *out = n->a;
    return LZ_OK;
}

lz2_err lz2_try_app_fn(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_APP, &n);
    if (e != LZ_OK) return e;
    *out = n->a;
    return LZ_OK;
}

lz2_err lz2_try_app_arg(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_APP, &n);
    if (e != LZ_OK) return e;
    *out = n->b;
    return LZ_OK;
}

/* PI 与 LAM 共用域/余域字段 ⇒ 单独判（不能塞进 node_of_tag 的单 tag 形式）。 */
static lz2_err node_of_binding(const lz2_arena *a, lz2_term t,
                               const struct lz2_tnode **n)
{
    const struct lz2_tnode *got;
    *n = NULL;
    if (a == NULL) return LZ_E_INTERNAL;
    got = lz2_get(a, t);
    if (got == NULL) return LZ_E_BAD_REF;
    if (got->tag != (uint8_t)LZ2_T_PI && got->tag != (uint8_t)LZ2_T_LAM) {
        return LZ_E_BAD_REF;
    }
    *n = got;
    return LZ_OK;
}

lz2_err lz2_try_binding_dom(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_binding(a, t, &n);
    if (e != LZ_OK) return e;
    *out = n->a;
    return LZ_OK;
}

lz2_err lz2_try_binding_bod(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_binding(a, t, &n);
    if (e != LZ_OK) return e;
    *out = n->b;
    return LZ_OK;
}

lz2_err lz2_try_binding_name(const lz2_arena *a, lz2_term t, uint32_t *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    e = node_of_binding(a, t, &n);
    if (e != LZ_OK) return e;
    *out = n->c;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* 新增 5 个构造子的访问器                                             */
/* ------------------------------------------------------------------ */
/* ## 为什么表字段的访问器**不用** `node_of_tag` 那一套
 *
 *   `node_of_tag` 收**一个** uint32 出参；表字段要出 `lz2_table`（两个字段）。
 *   强行塞进去要加"取哪个字段"的枚举 —— 那是**参数**没错，但会让
 *   "字段 → 是项还是表"这条**类型**信息从签名里消失（P-56）。
 *   ⇒ 分开写两个 helper：`node_of_tag_tbl`（表）与 `node_of_tag`（项）。
 *
 * ## 失败时 `*out` 写什么
 *
 *   表：**空表**（`mark = SIZE_MAX`、`head = 0`）。
 *      `mark = SIZE_MAX` 是**故意的** —— 用一个"未初始化"的表去 `lz2_fill`
 *       会返回 `LZ_E_BAD_REF`，而不是静默写进 arena 的某个位置。
 *       写 `{0,0}` 会让它**恰好**是一个合法的空表（`mark = 0`）⇒ 危险。
 *   标量：`LZ2_TERM_NONE` / `0u`（与 X-19 的契约一致）。 */

/* 从已取到的节点构造一个**只读**的表视图（不分配任何东西）。
 *
 *  `mark` 取 `a->ntbl`：那是"这张表已经被开出来"的最紧的证据。
 *   它不是为了 `lz2_fill`（读者不该往别人的表里填），而是为了让
 *   `lz2_fill` 的 `mark` 检查对"偷来的表"也成立（纵深防御）。
 *
 * ##  这是**公开**的（CIC-A4：P-47.1 收敛，取代两处私有副本）
 *
 * 修前它是 `static`，于是**两个内部读者各写了一份 4 行副本**：
 *   · `rewrite.c` 的 `case_branches_view`（重建 `Case` 时把 `branches` 表头贴回）
 *   · `whnf.c` 的 `arg_at`（读 `branches[idx]` / `Construct.args`）
 * ⇒ 三份同一语义。
 *
 * ⇒ 公开它，销掉那两份。**理由不是"少写几行"**：
 *   表视图的 `mark` 选择是一条**契约**（"mark = 当前 ntbl"），三份副本里
 *   任何一份把 `mark` 写成 `0` 都会让 `lz2_fill` 的防护对"偷来的表"失效
 *   —— 而那是**静默**的（`{0,0}` 恰好是一个合法的空表，见下方访问器的注释）。
 *   ⇒ "同一契约只有一个写法"（P-47.1）。
 *
 *  **不分配、不校验**：调用者必须先从节点里取到 `head`。
 *   校验表本身（坏链 / 越界）是 `lz2_table_len_ex` / `lz2_table_get` 的事。 */
lz2_table lz2_table_view(const lz2_arena *a, uint32_t head) {
    lz2_table t;
    t.mark = (a != NULL) ? (size_t)a->ntbl : (size_t)-1;
    t.head = head;
    t.owner = (const lz2_arena *)a;
    return t;
}

lz2_err lz2_try_ind_params(const lz2_arena *a, lz2_term t, lz2_table *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    out->mark = (size_t)-1;
    out->head = 0u;
    out->owner = NULL;
    e = node_of_tag(a, t, LZ2_T_IND, &n);
    if (e != LZ_OK) return e;
    *out = lz2_table_view(a, n->a);
    return LZ_OK;
}

lz2_err lz2_try_ind_indices(const lz2_arena *a, lz2_term t, lz2_table *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    out->mark = (size_t)-1;
    out->head = 0u;
    out->owner = NULL;
    e = node_of_tag(a, t, LZ2_T_IND, &n);
    if (e != LZ_OK) return e;
    *out = lz2_table_view(a, n->b);
    return LZ_OK;
}

lz2_err lz2_try_ind_ctors(const lz2_arena *a, lz2_term t, lz2_table *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    out->mark = (size_t)-1;
    out->head = 0u;
    out->owner = NULL;
    e = node_of_tag(a, t, LZ2_T_IND, &n);
    if (e != LZ_OK) return e;
    *out = lz2_table_view(a, n->c);
    return LZ_OK;
}

lz2_err lz2_ind_is_indexed(const lz2_arena *a, lz2_term t, int *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0;
    e = node_of_tag(a, t, LZ2_T_IND, &n);
    if (e != LZ_OK) return e;
    /* **能力梯度的判据**（G2）：`indices` 非空 ⇔ MANUAL 档。
     * 这是**唯一的**档位判据 —— 不存在第二个开关，否则 AUTO/MANUAL 会分叉
     * （CAPABILITY-GRADIENT §0 的判据）。 */
    *out = (n->b != 0u) ? 1 : 0;
    return LZ_OK;
}

lz2_err lz2_ind_wellformed(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n;
    uint32_t heads[3];
    lz2_err e;
    uint32_t i;

    e = node_of_tag(a, t, LZ2_T_IND, &n);
    if (e != LZ_OK) return e;

    /* **不变量 ①**：`ctors` 非空。
     *  访问器**不**替调用者判这条（它只回答"是什么"），但**这个函数**判 ——
     *   它就是"合法性"的入口。 */
    if (n->c == 0u) return LZ_E_BAD_REF;

    /* **不变量 ②**：每张表的每个元素都严格先于本节点。 */
    heads[0] = n->a;
    heads[1] = n->b;
    heads[2] = n->c;
    for (i = 0u; i < 3u; i += 1u) {
        lz2_table tb = lz2_table_view(a, heads[i]);
        /* ⛔ **回到 strict**（）：自引用已停用 ⇒ 本处与
         * `lz2_arena_invariant`（term.c:1823）保持**同一条规则**（严格先于）。
         * 审核 D3 指出它们曾不一致 ⇒ 自检矛盾。 */
        /*  REOPEN-101：逐表标志 —— `heads[2]` 是 `ctors`，只有它放行自引用。
         *  不能给整个循环一个标志（那会让 params/indices 也放行）。 */
        /*  **RELAX-110**：`heads[2]` 是 `ctors` ⇒ **不查次序**（与 `set_tables` 同一规则）。 */
        e = (i == 2u) ? table_ok_any(a, tb) : table_pre_ok(a, tb, t);
        if (e != LZ_OK) return e;
    }
    return LZ_OK;
}

/*  **BACKFILL ①**：先分配一个**表全空**的 `Ind`，拿到句柄 `h`。
 *
 * 此时它**不** wellformed（`ctors` 空 ⇒ 不变量 ① 不满足）
 * ⇒ 判定层会拒绝它 ⇒ **半成品不会被当真**。 */
lz2_err lz2_ind_begin(lz2_arena *a, lz2_term *out) {
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    return mk_hdr(a, LZ2_T_IND, 0u, 0u, 0u, out);
}

/*  **BACKFILL ②**：填三张表，允许表元 `== ind`。
 *
 * 前置：三张表**都还是空**（否则 `BAD_REF` ⇒ 不可改）。 */
lz2_err lz2_ind_set_tables(lz2_arena *a, lz2_term ind, lz2_table params,
                           lz2_table indices, lz2_table ctors) {
    struct lz2_tnode *n;
    const struct lz2_tnode *cn;
    lz2_err e;

    if (a == NULL) return LZ_E_INTERNAL;
    e = node_of_tag(a, ind, LZ2_T_IND, &cn);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    n = (struct lz2_tnode *)cn;          /* arena 可写；与 lz2_ind 同一手法 */
    /* **不可重复设**（三张表必须全空） */
    if (n->a != 0u || n->b != 0u || n->c != 0u) return LZ_E_BAD_REF;
    /*  **BACKFILL-CTORS-NONEMPTY（；对抗性审核 R78 的 D4）**
     *
     * 实测 修前：`set_tables(empty, empty, empty)` 返回 **OK**，而且
     * 因为"三张表全空"这个判据仍然成立 ⇒ **可以反复调**、之后还能再填别的
     * ⇒ 契约"`set_tables` 只能调一次"**不成立**。
     *
     * 更根本的是：空 `ctors` 的 `Ind` **本来就不合法**（`lz2_ind` 一直拒绝它，
     * `arena_invariant` 的 L1814 也拒绝它）⇒ 本处漏了同一条检查。
     *
     * ⇒ 在这里拒绝空 `ctors`，一并把"僵尸半成品"这条路堵掉。 */
    if (ctors.head == 0u) return LZ_E_BAD_REF;
    /* ⛔ **SELF-REF DISABLED（对抗性审核）**
     *
     * `allow_self = 1` 已**停用** —— 审核实测发现，自引用的 `Ind` 会让
     * **三个没有环防护的遍历器直接崩或挂死**：
     *
     *     lz2_rewrite / lz2_lift   ⇒ 栈溢出 0xC00000FD（rewrite.c:382 表元递归）
     *     lz2_struct_eq / _slow    ⇒ **死循环**（term.c:1423-1477）：
     *            单元素自环每轮弹 1 对、压 1 对 ⇒ `sp` 不增长
     *            ⇒ `lz2_rem_short` 的 cap **永不触发**
     *     lz2_conv                 ⇒ 经 conv.c:506 调上面那个 ⇒ 挂死
     *
     * ⇒ 在那三个遍历器装上 visited/步数预算**之前**，不得允许自引用。
     * ⇒ 本路径恢复到 `table_pre_ok`（`allow_self = 0`）。
     *
     *  同时修掉两条审核发现：
     *   D3  `lz2_arena_invariant`（term.c:1823）仍用 `>= ` ⇒ 它会拒绝自引用
     *       ⇒ 与本处不一致（自检矛盾）；现在两边都不允许 ⇒ 一致。
     *   D6  `params` 里出现自己会被判 strictly-positive（params 从不被扫描）
     *       ⇒ 现在根本造不出来。 */
    /*  **REOPEN-101**：**只有 `ctors` 允许 `== ind`**（自引用）。
     *
     * 为什么不能全放（审核 D6）：
     *   `params` / `indices` 里出现自己是**循环参数类型**
     *   ⇒ 而 `lz2_check_positivity` **从不扫描 `params`**
     *     （`posjudge.c` 只读 `indices`/`ctors`）
     *   ⇒ 那会得到一个“看不见的负位置”。
     *
     * 三处必须**同时**按“只有 ctors”来改，否则三条自检会互相矛盾：
     *   本处（set_tables）/ `lz2_ind_wellformed` / `lz2_arena_invariant`。 */
    e = table_pre_ok(a, params, ind);
    if (e != LZ_OK) return e;
    e = table_pre_ok(a, indices, ind);
    if (e != LZ_OK) return e;
    /*  **RELAX-110**：`ctors` **不查次序** —— 递归构造子类型
     * 必然分配在 `ind` 之后（见 `table_ok_any` 的长注释）。 */
    e = table_ok_any(a, ctors);
    if (e != LZ_OK) return e;
    n->a = params.head;
    n->b = indices.head;
    n->c = ctors.head;
    return LZ_OK;
}

/* D5 : abandon a half-built `Ind` (see term.h).
 *
 * Retry/invariant rationale:
 *   · tables must be empty  => nobody has filled it yet   (else BUSY => BAD_REF)
 *   · `ind == a->nterms`    => it is the last node        (else something newer
 *                              exists, so the arena handle space is not a stack
 *                              top anymore => BAD_REF)
 * Neither condition can be satisfied by an already-published `Ind`, so this
 * cannot retract a live type. */
lz2_err lz2_ind_abort(lz2_arena *a, lz2_term ind) {
    struct lz2_tnode *n;
    const struct lz2_tnode *cn;
    lz2_err e;

    if (a == NULL) return LZ_E_INTERNAL;
    e = node_of_tag(a, ind, LZ2_T_IND, &cn);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    /* 只能撤未填的；已填的是已发布的类型 */
    if (cn->a != 0u || cn->b != 0u || cn->c != 0u) return LZ_E_BAD_REF;
    /* 必须是**最后一个**节点 ⇒ 不可能有人引用它 */
    if ((uint32_t)ind != (uint32_t)a->nterms) return LZ_E_BAD_REF;
    n = (struct lz2_tnode *)cn;
    n->tag = 0u;
    n->flags = 0u;
    n->a = 0u;
    n->b = 0u;
    n->c = 0u;
    a->nterms -= 1u;
    return LZ_OK;
}

lz2_err lz2_try_construct_ind(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_CONSTRUCT, &n);
    if (e != LZ_OK) return e;
    *out = n->a;
    return LZ_OK;
}

lz2_err lz2_try_construct_idx(const lz2_arena *a, lz2_term t, uint32_t *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    e = node_of_tag(a, t, LZ2_T_CONSTRUCT, &n);
    if (e != LZ_OK) return e;
    *out = n->b;      /*  0 是**合法的**下标（第 0 个构造子）——
                       *   `lz2_try_*` 的 `LZ_OK` 才是"取到了"的判据（X-19）。 */
    return LZ_OK;
}

lz2_err lz2_try_construct_args(const lz2_arena *a, lz2_term t, lz2_table *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    out->mark = (size_t)-1;
    out->head = 0u;
    out->owner = NULL;
    e = node_of_tag(a, t, LZ2_T_CONSTRUCT, &n);
    if (e != LZ_OK) return e;
    *out = lz2_table_view(a, n->c);
    return LZ_OK;
}

lz2_err lz2_try_case_motive(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_CASE, &n);
    if (e != LZ_OK) return e;
    *out = n->a;
    return LZ_OK;
}

lz2_err lz2_try_case_scrut(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_CASE, &n);
    if (e != LZ_OK) return e;
    *out = n->b;
    return LZ_OK;
}

lz2_err lz2_try_case_branches(const lz2_arena *a, lz2_term t, lz2_table *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    out->mark = (size_t)-1;
    out->head = 0u;
    out->owner = NULL;
    e = node_of_tag(a, t, LZ2_T_CASE, &n);
    if (e != LZ_OK) return e;
    *out = lz2_table_view(a, n->c);
    return LZ_OK;
}

lz2_err lz2_try_fix_refs(const lz2_arena *a, lz2_term t, lz2_table *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    out->mark = (size_t)-1;
    out->head = 0u;
    out->owner = NULL;
    e = node_of_tag(a, t, LZ2_T_FIX, &n);
    if (e != LZ_OK) return e;
    *out = lz2_table_view(a, n->a);
    return LZ_OK;
}

/* `Fix` 的第 `k` 个字段（`LZ2_FIX_*`）。
 *
 *  这里**再判一次长度**（虽然 `lz2_fix` 已经判过）：arena 是外部可构造的
 *   （测试可以直接写节点），而"越界读一个不存在的字段"必须返回错误。
 *   R2：外部不可信输入不能崩 —— `lz2_table_get` 的越界检查就是这条的实现。 */
/*  两张表的**逐元压栈**，**各走一遍链**。
 *
 * 若`for (k = 0; k < lx; k++) { lz2_table_get(a, tx, k, &vx); ... }`，
 * 而 `lz2_table_get` 本身是 **Θ(n)**（它要从链头走到第 k 个）⇒ 整体 **Θ(n²)**。
 * 而上面那段注释写的恰恰是"逐元压栈一次走完"—— 实现与它自己的声称不符。
 *
 * 实测 对比两个含表节点的结构：n=8 快 4×、n=64 快 67×、n=200 快 **208×**
 * （185 µs → 0.89 µs）。
 *
 * 为什么顺序可以变：`get(k)` 的 k 是**从尾数起**（`from_tail = len-1-i`），而本函数从链头走。
 * 两侧同长、且对每一个位置都取**相同下标**的一对 ⇒ 只是比较顺序倒过来，
 * **等于性不变**（等于关系不依赖元素顺序）。
 *
 * 返回 1 = 成功压入 lx 对；0 = 链比声称的长度短（坏链）。
 * 调用者已经比过 `lx == ly` 并做过 `lz2_rem_short`。 */
static int push_table_pairs(const lz2_arena *a, lz2_table tx, lz2_table ty, uint32_t len,
                            uint32_t *sx, uint32_t *sy, uint32_t *sp)
{
    uint32_t cx = tx.head;
    uint32_t cy = ty.head;
    uint32_t k;

    for (k = 0u; k < len; k += 1u) {
        if (cx == 0u || cy == 0u) return 0;                    /* 链短于声称长度 */
        if (cx > a->ntbl || cy > a->ntbl) return 0;            /* 坏链 */
        sx[*sp] = a->tbl[cx - 1u].v;
        sy[*sp] = a->tbl[cy - 1u].v;
        *sp += 1u;
        cx = a->tbl[cx - 1u].next;
        cy = a->tbl[cy - 1u].next;
    }
    return 1;
}

static lz2_err fix_field(const lz2_arena *a, lz2_term t, uint32_t k,
                         lz2_term *out) {
    lz2_table refs;
    lz2_err e;
    uint32_t v = 0u;

    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = lz2_try_fix_refs(a, t, &refs);
    if (e != LZ_OK) return e;
    e = lz2_table_get(a, refs, k, &v);
    if (e != LZ_OK) return e;
    /* 字段必须是**项**。`v == 0` 是"空位"——但 `lz2_fix` 已拒绝过它，
     * 所以这里只可能是被人为改坏的节点 ⇒ 用 `valid_term` 兜住。 */
    if (!valid_term(a, v)) return LZ_E_BAD_REF;
    *out = v;
    return LZ_OK;
}

lz2_err lz2_try_fix_a(const lz2_arena *a, lz2_term t, lz2_term *out) {
    return fix_field(a, t, (uint32_t)LZ2_FIX_A, out);
}
lz2_err lz2_try_fix_r(const lz2_arena *a, lz2_term t, lz2_term *out) {
    return fix_field(a, t, (uint32_t)LZ2_FIX_R, out);
}
lz2_err lz2_try_fix_wf(const lz2_arena *a, lz2_term t, lz2_term *out) {
    return fix_field(a, t, (uint32_t)LZ2_FIX_WF, out);
}
lz2_err lz2_try_fix_p(const lz2_arena *a, lz2_term t, lz2_term *out) {
    return fix_field(a, t, (uint32_t)LZ2_FIX_P, out);
}
lz2_err lz2_try_fix_f(const lz2_arena *a, lz2_term t, lz2_term *out) {
    return fix_field(a, t, (uint32_t)LZ2_FIX_F, out);
}

lz2_err lz2_try_letin_ty(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_LETIN, &n);
    if (e != LZ_OK) return e;
    *out = n->a;
    return LZ_OK;
}

lz2_err lz2_try_letin_val(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_LETIN, &n);
    if (e != LZ_OK) return e;
    *out = n->b;
    return LZ_OK;
}

lz2_err lz2_try_letin_bod(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_LETIN, &n);
    if (e != LZ_OK) return e;
    *out = n->c;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* 应用串（D-2）                                                       */
/* ------------------------------------------------------------------ */

lz2_term lz2_get_app_fn(const lz2_arena *a, lz2_term e) {
    lz2_term cur = e;
    uint32_t guard = 0u;
    for (;;) {
        const struct lz2_tnode *n = lz2_get(a, cur);
        if (n == NULL || n->tag != (uint8_t)LZ2_T_APP) return cur;
        cur = n->a;
        /* 结构上不可能成环（子项索引严格小于自身），guard 只是防御 */
        guard += 1u;
        if (guard > a->nterms) return cur;
    }
}

uint32_t lz2_get_app_args(const lz2_arena *a, lz2_term e,
                          lz2_term *fn, lz2_term *args, uint32_t cap,
                          int *overflow) {
    lz2_term cur = e;
    uint32_t n = 0u;

    if (overflow != NULL) *overflow = 0;

    /* 从外向内剥：cur = (…(f a1)…an) ⇒ 依次遇到 an, a(n-1), … */
    for (;;) {
        const struct lz2_tnode *nd = lz2_get(a, cur);
        if (nd == NULL || nd->tag != (uint8_t)LZ2_T_APP) break;
        if (n >= cap) {
            if (overflow != NULL) *overflow = 1;
            if (fn != NULL) *fn = LZ2_TERM_NONE;
            return LZ2_APP_ARGS_OVERFLOW;
        }
        /* 先放在栈式位置，稍后反转 */
        /*  a NULL `args` with cap>0 must be REFUSED, not dereferenced.
         * `overflow`, `fn` and `cap == 0` were already guarded; this was the one gap, and it was a crash. */
        if (args == NULL) {
            if (overflow != NULL) *overflow = 1;
            if (fn != NULL) *fn = LZ2_TERM_NONE;
            return LZ2_APP_ARGS_OVERFLOW;
        }
        args[n] = nd->b;
        n += 1u;
        cur = nd->a;
        if (n > a->nterms) {   /* 防御：结构上不可能 */
            if (overflow != NULL) *overflow = 1;
            if (fn != NULL) *fn = LZ2_TERM_NONE;
            return LZ2_APP_ARGS_OVERFLOW;
        }
    }

    if (fn != NULL) *fn = cur;

    /* 反转成正序 a1 … an */
    {
        uint32_t i = 0u;
        uint32_t j = (n == 0u) ? 0u : (n - 1u);
        while (i < j) {
            lz2_term tmp = args[i];
            args[i] = args[j];
            args[j] = tmp;
            i += 1u;
            j -= 1u;
        }
    }
    return n;
}

uint32_t lz2_get_app_num_args(const lz2_arena *a, lz2_term e) {
    lz2_term cur = e;
    uint32_t n = 0u;
    for (;;) {
        const struct lz2_tnode *nd = lz2_get(a, cur);
        if (nd == NULL || nd->tag != (uint8_t)LZ2_T_APP) return n;
        n += 1u;
        cur = nd->a;
        if (n > a->nterms) return n;
    }
}

/* ------------------------------------------------------------------ */
/* 结构相等                                                             */
/* ------------------------------------------------------------------ */

/* 结构相等 —— **深比较**。
 *
 * 这里曾经写错：把"逐字段比较一层"当成结构相等。
 * 因为句柄是 arena 索引，两个结构相同但分别构造的项句柄不同，
 * 浅比较会说它们不等。若（src/kernel）也有同一个错法。
 *
 * 正确语义：递归比较整棵树（子项按句柄递归）。
 * 用显式栈，不递归。
 *
 * 名字字段 c 不参与比较（P-04：名字是描述，不是身份）。 */
/*  把"比出没比出来"从
 * **尺寸代理量**换成**比较是否完成**。
 *
 * 若靠一个「可信区」常量（两侧节点数 ≤ 255）猜"这次比较能不能完成"。
 * 猜错的后果两个方向都真实发生过（本弧线修过两次：`conv.h` R720、`whnf.h` R747）。
 *
 * 现在：本函数在**真正因为资源/无效输入而放弃**的出口把 `*undecided` 置 1，
 * 其余一律是**真正比出了差异**（`*undecided` 保持 0）。
 *
 * 方向安全：默认（不置位）是"真实差异"，而**漏标**资源退出会把"判不了"
 * 说成"确定不等"—— 那是**小心地把每一个资源退出都标上**的理由。
 * 所以下面每一个 `EQ_UND()` 都对应一个真实的资源/无效输入出口。 */
#define EQ_UND() do { if (undecided != NULL) *undecided = 1; return 0; } while (0)

static int struct_eq_core(const lz2_arena *a, lz2_term x, lz2_term y, int *undecided) {
    /* **CONST-01**：这里原来是 `enum { CAP = LZ2_MAX_STRUCT_DEPTH * 2u };`
     * —— 与下面 `lz2_struct_eq_slow` 的旧 `256` 是**同一个量写了两遍**
     * （P-47.1 禁止）。两版是对拍关系，槽上限必须**同源**，
     * 否则"快慢不一致"的判据会因为**容量差异**而假红/假绿。
     * ⇒ 现在两处都用 `LZ2_MAX_TERM_STR_CAP`（理由见 `config/limits.h`）。 */
    lz2_term sx[LZ2_MAX_TERM_STR_CAP];
    lz2_term sy[LZ2_MAX_TERM_STR_CAP];
    const uint32_t cap = (uint32_t)LZ2_MAX_TERM_STR_CAP;
    uint32_t sp = 0u;
    /*  **EQ-STEPS（；对抗性审核 R78 的 D2 根因）**
     *
     * 实测 修前：一个**自引用**的 `Ind` 会让本函数**死循环**。
     *   原因：`IND` 分支每轮**弹 1 对、压 1 对**（单元素自环）⇒ `sp` **不增长**
     *   ⇒ 下面所有以 `sp` 为量的上限（`cap` / `lz2_rem_short`）**永不触发**。
     *
     * ⇒ 必须有一个**独立于 `sp`** 的步数预算。
     *
     * 方向安全性：耗尽时返回 `0`（"不相等"）⇒ 消费方（`conv.c:506`）**少证一步**
     *   ⇒ 只会**漏判相等**，不会**误判相等** —— 与本仓一贯的取向一致
     *   （见 `conv.h` 的 `[CV-RPI-SEM]`）。 */
    uint32_t steps = 0u;

    /*  **有效性必须先于 identity**。
     *
     * 若把 `x == y` 放在最前面，于是：
     *
     *   · `struct_eq(a, NONE, NONE) == 1`、`struct_eq(a, 越界, 跨界) == 1`、`struct_eq(NULL, 5, 5) == 1`
     *   · 方向是**假相等** —— 它是引擎里最危险的一个方向（本仓一贯的取向是"宁可漏判也不误判"）。
     * · 更糟：**慢版的顺序相反**（`a == NULL` 在前）⇒ 两版对 `struct_eq(NULL,5,5)` **给出相反答案**，
     *   而它们是"对拍"关系（D-6）。实测 快版 1、慢版 0。
     *
     * ⇒ 现在两版**同一个前置序列**：NULL → 越界/零 → identity。 */
    if (a == NULL) EQ_UND();
    if (x == 0u || y == 0u || x > (lz2_term)a->nterms || y > (lz2_term)a->nterms) EQ_UND();
    if (x == y) return 1;

    if (sp >= cap) return 0;
    sx[sp] = x;
    sy[sp] = y;
    sp += 1u;

    while (sp > 0u) {
        const struct lz2_tnode *nx;
        const struct lz2_tnode *ny;
        lz2_term cx, cy;

        /*  EQ-STEPS：**独立于 `sp`** 的预算（见上面的长注释）。
         * `cap * 8u` 而不是 `cap` —— 平衡比较本来就可能比 1:1 更深（例如
         * 表对表的展开），给 8 倍余量；而对**环**来说 8 倍也是有限的。 */
        steps += 1u;
        if (steps > cap * 8u) EQ_UND();

        sp -= 1u;
        cx = sx[sp];
        cy = sy[sp];

        if (cx == cy) continue;      /* 同一句柄 ⇒ 必然相等 */

        nx = lz2_get(a, cx);
        ny = lz2_get(a, cy);
        if (nx == NULL || ny == NULL) EQ_UND();
        /* **CONST-01**：判空顺序与慢版**逐字对齐**（慢版没有 `a == NULL` 的提前返回）。
         * 两版的**检查顺序**不同时，槽容量一旦不同就可能在"坏句柄 + 容量边界"
         * 这种角落上给出不同答案 —— 对拍判据就会变成对**实现细节**的断言，
         * 而不是对**语义**的断言。 */
        if (nx->tag != ny->tag) return 0;

        switch ((lz2_tag)nx->tag) {
            case LZ2_T_SORT:
            case LZ2_T_VAR:
            case LZ2_T_CONST:
                if (nx->a != ny->a) return 0;
                break;
            case LZ2_T_PI:
            case LZ2_T_LAM:
            case LZ2_T_APP:
                /* 子项按句柄入栈，稍后递归比较 */
                if (lz2_rem_short(sp, 2u, cap)) EQ_UND();
                sx[sp] = nx->a; sy[sp] = ny->a; sp += 1u;
                sx[sp] = nx->b; sy[sp] = ny->b; sp += 1u;
                break;
            case LZ2_T_LETIN:
                /* 3 个子项（ty / val / bod）。**`c` 是子项而不是名字** ——
                 * 这与 Pi/Lam 的 `c`（绑定名，P-04 不参与比较）不同，
                 * 因为 `LetIn` 的第三个字段是**体**。 */
                if (lz2_rem_short(sp, 3u, cap)) EQ_UND();
                sx[sp] = nx->a; sy[sp] = ny->a; sp += 1u;
                sx[sp] = nx->b; sy[sp] = ny->b; sp += 1u;
                sx[sp] = nx->c; sy[sp] = ny->c; sp += 1u;
                break;

            /* ---- 4 个**带表**的新构造子（CIC-B11）----
             *
             * 修前这四个 tag 一律 `return 0`（"暂不支持"）。那个"保守"方向
             * 其实**不保守**：
             *
             *   `conv.c:129` 的 `if (lz2_struct_eq(a, tw, uw)) return lz2_v_yes();`
             *   是 conv 里**唯一**的"结构相等 ⇒ YES"闸门。它对 `Ind` 恒返回 0
             *   ⇒ `conv(Ind1, Ind2)`（结构完全相同的两个 Ind）**拿不到 YES**
             *   ⇒ 落进 `conv.c` 的 `case LZ2_T_IND: return lz2_v_err(...)` ⇒ INC。
             *   所以那个 INC 不是"新构造子判不了"，而是"结构相等**从来没被问过**"。
             *
             * ⇒ 现在的规则（**逐字段**，与 Pi/Lam/App/LetIn 同一条纪律）：
             *
             *     Ind        a = params   b = indices  c = ctors   （三张表）
             *     Construct  a = 项       b = idx      c = args    （一项 + 标量 + 一张表）
             *     Case       a = motive   b = scrut    c = branches（两项 + 一张表）
             *     Fix        a = refs（5 元表）；b == c == 0（由 arena_invariant 保证）
             *
             *   ⇒ 表按 `head` 句柄比较：表是**单链表**、由 `lz2_fill` 头插构造
             *     ⇒ 两张表相等 ⟺ 链头相等且逐元相同。**逐元压栈**（与 Pi 的
             *     两个子项同一个做法），而不是先比较长度再比较元素 ——
             *     后者要两次遍历，而本函数是"快版"（慢版见 `lz2_struct_eq_slow`）。
             *
             *  **槽预算**：`Ind` 每层最多压 1(a)+1(b)+1(c)+3×表长。
             *   `cap = LZ2_MAX_TERM_STR_CAP`，`lz2_rem_short` 在不够时
             *   让**整次比较**返回 0（"不等"）—— 与修前方向相同，
             *   但**新的可达路径**是"表很长 / 嵌套很深"。
             *   ⇒ 这不是新缺陷，是 `lz2_struct_eq` 本来就有的诚实边界
             *     （CONST-01），`conv.c` 侧对它做了兜底：表压不下时不再把它
             *     当"确定不等"（见 `conv_surplus_eq` 的说明）。 */
            case LZ2_T_IND:
            {
                /* 三个字段都是**表** ⇒ 压 3 个表头，逐元展开 */
                lz2_table tx, ty;
                uint32_t lx = 0u;
                uint32_t ly = 0u;

                if (nx->a != ny->a) {
                    /* 表头相同 ⇒ 同一张链 ⇒ 必然相等；不同 ⇒ 逐元比 */
                    tx = lz2_table_view(a, nx->a);
                    ty = lz2_table_view(a, ny->a);
                    if (lz2_table_len_ex(a, tx, &lx) != LZ_OK) EQ_UND();
                    if (lz2_table_len_ex(a, ty, &ly) != LZ_OK) EQ_UND();
                    if (lx != ly) return 0;
                    if (lz2_rem_short(sp, lx, cap)) EQ_UND();
                    if (!push_table_pairs(a, tx, ty, lx, sx, sy, &sp)) EQ_UND();
                }
                if (nx->b != ny->b) {
                    tx = lz2_table_view(a, nx->b);
                    ty = lz2_table_view(a, ny->b);
                    if (lz2_table_len_ex(a, tx, &lx) != LZ_OK) EQ_UND();
                    if (lz2_table_len_ex(a, ty, &ly) != LZ_OK) EQ_UND();
                    if (lx != ly) return 0;
                    if (lz2_rem_short(sp, lx, cap)) EQ_UND();
                    if (!push_table_pairs(a, tx, ty, lx, sx, sy, &sp)) EQ_UND();
                }
                if (nx->c != ny->c) {
                    tx = lz2_table_view(a, nx->c);
                    ty = lz2_table_view(a, ny->c);
                    if (lz2_table_len_ex(a, tx, &lx) != LZ_OK) EQ_UND();
                    if (lz2_table_len_ex(a, ty, &ly) != LZ_OK) EQ_UND();
                    if (lx != ly) return 0;
                    if (lz2_rem_short(sp, lx, cap)) EQ_UND();
                    if (!push_table_pairs(a, tx, ty, lx, sx, sy, &sp)) EQ_UND();
                }
                break;
            }
            case LZ2_T_CASE: {
                /* `Case`'s `a` and `b` are TERMS (motive, scrutinee),
                 * NOT table heads -- only `c` is a table. The combined
                 * `IND`/`CASE` branch used to call `lz2_table_view` on them,
                 * so two structurally equal Case nodes compared UNEQUAL
                 * whenever their handles differed. Measured:
                 *     struct_eq(App,App) = 1   struct_eq(Ind,Ind) = 1
                 *     **struct_eq(case1,case2) = 0**   (must be 1)
                 */
                lz2_table tx, ty;
                uint32_t lx = 0u;
                uint32_t ly = 0u;

                if (lz2_rem_short(sp, 2u, cap)) EQ_UND();
                sx[sp] = nx->a; sy[sp] = ny->a; sp += 1u;
                sx[sp] = nx->b; sy[sp] = ny->b; sp += 1u;
                if (nx->c != ny->c) {
                    tx = lz2_table_view(a, nx->c);
                    ty = lz2_table_view(a, ny->c);
                    if (lz2_table_len_ex(a, tx, &lx) != LZ_OK) EQ_UND();
                    if (lz2_table_len_ex(a, ty, &ly) != LZ_OK) EQ_UND();
                    if (lx != ly) return 0;
                    if (lz2_rem_short(sp, lx, cap)) EQ_UND();
                    if (!push_table_pairs(a, tx, ty, lx, sx, sy, &sp)) EQ_UND();
                }
                break;
            }


            case LZ2_T_CONSTRUCT: {
                /* a = 项（归纳类型引用）、b = idx（**标量，不是项**）、c = args（表） */
                lz2_table tx, ty;
                uint32_t lx = 0u;
                uint32_t ly = 0u;

                if (nx->b != ny->b) return 0;    /* 下标不同 ⇒ 不同构造子 */
                if (lz2_rem_short(sp, 1u, cap)) EQ_UND();
                sx[sp] = nx->a; sy[sp] = ny->a; sp += 1u;
                if (nx->c != ny->c) {
                    tx = lz2_table_view(a, nx->c);
                    ty = lz2_table_view(a, ny->c);
                    if (lz2_table_len_ex(a, tx, &lx) != LZ_OK) EQ_UND();
                    if (lz2_table_len_ex(a, ty, &ly) != LZ_OK) EQ_UND();
                    if (lx != ly) return 0;
                    if (lz2_rem_short(sp, lx, cap)) EQ_UND();
                    if (!push_table_pairs(a, tx, ty, lx, sx, sy, &sp)) EQ_UND();
                }
                break;
            }

            case LZ2_T_FIX: {
                /* a = refs（5 元表）、b == c == 0（`arena_invariant` 保证）。
                 *  `b`/`c` 是**不变量**而不是"字段" ⇒ 它们不同说明树被写坏了，
                 *   不是"两个 Fix 不同"。⇒ 仍然返回 0（**相等**方向的错才是最坏的）。 */
                lz2_table tx, ty;
                uint32_t lx = 0u;
                uint32_t ly = 0u;

                if (nx->b != ny->b || nx->c != ny->c) return 0;
                if (nx->a != ny->a) {
                    tx = lz2_table_view(a, nx->a);
                    ty = lz2_table_view(a, ny->a);
                    if (lz2_table_len_ex(a, tx, &lx) != LZ_OK) EQ_UND();
                    if (lz2_table_len_ex(a, ty, &ly) != LZ_OK) EQ_UND();
                    if (lx != ly) return 0;
                    if (lz2_rem_short(sp, lx, cap)) EQ_UND();
                    if (!push_table_pairs(a, tx, ty, lx, sx, sy, &sp)) EQ_UND();
                }
                break;
            }

            case LZ2_TAG_COUNT:
                return 0;
        }
    }
    return 1;
}

/* 旧接口（二值）—— `undecided` 丢弃。调用者若需区分"不同"与"判不了"，用下面那个。 */
int lz2_struct_eq(const lz2_arena *a, lz2_term x, lz2_term y)
{
    return struct_eq_core(a, x, y, NULL);
}

/*  `*decided = 0` 表示"本次**没比完**"（资源耗尽 / 无效输入）。
 * 返回 0 且 `*decided == 1` 才意味着"确实不等"。 */
int lz2_struct_eq_decided(const lz2_arena *a, lz2_term x, lz2_term y, int *decided)
{
    int undecided = 0;

    if (decided == NULL) return lz2_struct_eq(a, x, y);
    *decided = 1;
    if (struct_eq_core(a, x, y, &undecided)) return 1;      /* 相等 ⇒ decided 保持 1 */
    *decided = (undecided == 0) ? 1 : 0;
    return 0;
}


#ifdef LZ2_TEST_BUILD
/* D-6 的慢版本：**独立重实现**，用显式栈完整重走两棵树。
 * 与快版语义相同但代码路径完全不同 —— 对拍时若两者不一致，快版有 bug。 */

int lz2_struct_eq_slow(const lz2_arena *a, lz2_term x, lz2_term y) {
    /* **CONST-01**：这里原来是 `enum { CAP = 256 };` —— 一个**没走
     * `config/limits.h`** 的裸字面量。它只决定"能不能算得动"，
     * 因此是**非逻辑常数**，必须能改，且改了行为仍须正确（P-51.5）。
     *
     * 为什么 256 是**错的**（不是"够用"）：本函数是 `lz2_struct_eq` 的
     * 对拍慢版本，两者必须**逐例同答案**。快版的槽上限是
     * `LZ2_MAX_STRUCT_DEPTH * 2`。把结构深度调到 2048 之后，快版还能比，
     * 慢版在 256 槽就"放弃 ⇒ 返回 0（不等）" ⇒ 两份实现**分道扬镳**。
     *
     * 现在两版共用**同一个量** `LZ2_MAX_TERM_STR_CAP`
     * （= `LZ2_MAX_STRUCT_DEPTH * 2`；理由与栈开销见 `config/limits.h`）。
     * 超限方向与快版一致：返回 0（保守，"不相等"），不会造成假 YES。 */
    lz2_term stk_x[LZ2_MAX_TERM_STR_CAP];
    lz2_term stk_y[LZ2_MAX_TERM_STR_CAP];
    const uint32_t cap = (uint32_t)LZ2_MAX_TERM_STR_CAP;
    uint32_t sp = 0u;

    /* **CONST-01**：与快版**同一个空指针语义**（快版有 `if (a == NULL) return 0;`）。
     * 慢版原来没有这一条 ⇒ 传 NULL arena 时两版行为不同（一个是确定的 0，
     * 一个是读 `lz2_get(NULL,·)` 的结果）。对拍的前提是**语义完全相同**，
     * 所以这里补上，而不是让 `lz2_get` 去兜住它。 */
    if (a == NULL) return 0;
    /* 与快版**逐字对齐** —— 有效性先于 identity（两版曾对 NULL+相等句柄给相反答案）。 */
    if (x == 0u || y == 0u || x > (lz2_term)a->nterms || y > (lz2_term)a->nterms) return 0;
    if (x == y) return 1;
    /* **CONST-01**：与快版（`lz2_struct_eq`，上面那一处）**逐字对齐**的入栈前
     * 边界检查。慢版原来**没有**这一条 —— 它是本函数**唯一**一个没走
     * `lz2_rem_short` 的 `sp` 写点，于是：
     *
     *   · 语义上不可达越界：`sp == 0` 时 `0 >= cap` 恒假（`cap >= 1`），
     *     所以**行为**与"补了检查"完全一致（对拍因此不会变红）。
     *   · 但 P-54 的判据是"**这个栈协议的每个 push 点都受同一个上限约束**"。
     *     单靠"不可达"来保证安全，等于把安全性**放在调用语境里**而不是
     *     **放在写点旁边**：将来若在这个 `while` 之前插入别的入栈，
     *     或把 `sp` 的初值改成非 0，这条边就不再是不可达的了。
     *   ⇒ 补成与快版逐字相同的形式，让两版的栈协议**结构上**同源。 */
    /*  **EQ-SLOW-STEPS**：独立于 `sp` 的步数预算（见下面 `while` 里的注释）。
     * C11 允许在语句之间声明 ⇒ 放在这里，避免动函数头的那个长声明块。 */
    uint32_t steps = 0u;
    if (lz2_rem_short(sp, 1u, cap)) return 0;
    stk_x[sp] = x;
    stk_y[sp] = y;
    sp += 1u;

    while (sp > 0u) {
        const struct lz2_tnode *nx;
        const struct lz2_tnode *ny;
        lz2_term cx, cy;

        /*  **EQ-SLOW-STEPS（；D2 的**另一半**根因）**
         *
         * 实测 只给 `lz2_struct_eq`（快版）加了步数预算，
         *   **本函数（慢版）没碰** ⇒ 探针 在自引用
         *   `Ind` 上**仍然超时**（20 秒未返回）。
         *
         *   两份实现同一个判据 ⇒ **只修一份等于没修**。
         *   ⇒ 这里是完全相同的预算（`cap * 8u`，独立于 `sp`）。 */
        steps += 1u;
        if (steps > cap * 8u) return 0;

        sp -= 1u;
        cx = stk_x[sp];
        cy = stk_y[sp];

        nx = lz2_get(a, cx);
        ny = lz2_get(a, cy);
        if (nx == NULL || ny == NULL) return 0;
        if (nx->tag != ny->tag) return 0;

        switch ((lz2_tag)nx->tag) {
            case LZ2_T_SORT:
                if (nx->a != ny->a) return 0;
                break;
            case LZ2_T_VAR:
                if (nx->a != ny->a) return 0;
                break;
            case LZ2_T_CONST:
                if (nx->a != ny->a) return 0;
                break;
            case LZ2_T_PI:
            case LZ2_T_LAM:
            case LZ2_T_APP:
                if (lz2_rem_short(sp, 2u, cap)) return 0;
                stk_x[sp] = nx->a; stk_y[sp] = ny->a; sp += 1u;
                stk_x[sp] = nx->b; stk_y[sp] = ny->b; sp += 1u;
                break;
            case LZ2_T_LETIN:
                /* **与快版逐字对齐**（CONST-01 的判据：两版必须逐例同答案）。
                 * 3 个子项、槽需求 3、方向同样是"不够就不相等"。 */
                if (lz2_rem_short(sp, 3u, cap)) return 0;
                stk_x[sp] = nx->a; stk_y[sp] = ny->a; sp += 1u;
                stk_x[sp] = nx->b; stk_y[sp] = ny->b; sp += 1u;
                stk_x[sp] = nx->c; stk_y[sp] = ny->c; sp += 1u;
                break;
            /* 4 个带表的新构造子（CIC-B11）。
             *
             *  **必须与快版逐例同答案**（CONST-01 的判据）。两版的写法
             *   **有意不同**（这是 D-6 对拍的目的）：快版在本分支里用
             *   `lz2_table_get` + 压栈，慢版在这里用"逐个元素、各自判"
             *   的直白写法 —— 若两者给出不同答案，说明其中一版有 bug。
             *
             * 语义（三张表 ⇒ 三张都必须逐元相等；构造子的 idx 是标量）：
             *   IND / CASE : a, b, c 都是表
             *   CONSTRUCT  : a 项、b 标量、c 表
             *   FIX        : a 表、b == c == 0
             */
            case LZ2_T_IND:
            {
                const uint32_t xs[3] = { nx->a, nx->b, nx->c };
                const uint32_t ys[3] = { ny->a, ny->b, ny->c };
                uint32_t f;
                for (f = 0u; f < 3u; f += 1u) {
                    lz2_table tx;
                    lz2_table ty;
                    uint32_t tx_len = 0u;
                    uint32_t ty_len = 0u;
                    uint32_t k;
                    if (xs[f] == ys[f]) continue;
                    tx = lz2_table_view(a, xs[f]);
                    ty = lz2_table_view(a, ys[f]);
                    if (lz2_table_len_ex(a, tx, &tx_len) != LZ_OK) return 0;
                    if (lz2_table_len_ex(a, ty, &ty_len) != LZ_OK) return 0;
                    if (tx_len != ty_len) return 0;
                    if (lz2_rem_short(sp, tx_len, cap)) return 0;
                    for (k = 0u; k < tx_len; k += 1u) {
                        uint32_t evx = 0u;
                        uint32_t evy = 0u;
                        if (lz2_table_get(a, tx, k, &evx) != LZ_OK) return 0;
                        if (lz2_table_get(a, ty, k, &evy) != LZ_OK) return 0;
                        stk_x[sp] = evx; stk_y[sp] = evy; sp += 1u;
                    }
                }
                break;
            }
            case LZ2_T_CASE: {
                /* same fix as the fast version: `a`/`b` are terms. */
                lz2_table tx;
                lz2_table ty;
                uint32_t tx_len = 0u;
                uint32_t ty_len = 0u;
                uint32_t k;

                if (lz2_rem_short(sp, 2u, cap)) return 0;
                stk_x[sp] = nx->a; stk_y[sp] = ny->a; sp += 1u;
                stk_x[sp] = nx->b; stk_y[sp] = ny->b; sp += 1u;
                if (nx->c == ny->c) break;
                tx = lz2_table_view(a, nx->c);
                ty = lz2_table_view(a, ny->c);
                if (lz2_table_len_ex(a, tx, &tx_len) != LZ_OK) return 0;
                if (lz2_table_len_ex(a, ty, &ty_len) != LZ_OK) return 0;
                if (tx_len != ty_len) return 0;
                if (lz2_rem_short(sp, tx_len, cap)) return 0;
                for (k = 0u; k < tx_len; k += 1u) {
                    uint32_t evx = 0u;
                    uint32_t evy = 0u;
                    if (lz2_table_get(a, tx, k, &evx) != LZ_OK) return 0;
                    if (lz2_table_get(a, ty, k, &evy) != LZ_OK) return 0;
                    stk_x[sp] = evx; stk_y[sp] = evy; sp += 1u;
                }
                break;
            }


            case LZ2_T_CONSTRUCT: {
                lz2_table tx;
                lz2_table ty;
                uint32_t tx_len = 0u;
                uint32_t ty_len = 0u;
                uint32_t k;
                if (nx->b != ny->b) return 0;
                if (lz2_rem_short(sp, 1u, cap)) return 0;
                stk_x[sp] = nx->a; stk_y[sp] = ny->a; sp += 1u;
                if (nx->c == ny->c) break;
                tx = lz2_table_view(a, nx->c);
                ty = lz2_table_view(a, ny->c);
                if (lz2_table_len_ex(a, tx, &tx_len) != LZ_OK) return 0;
                if (lz2_table_len_ex(a, ty, &ty_len) != LZ_OK) return 0;
                if (tx_len != ty_len) return 0;
                if (lz2_rem_short(sp, tx_len, cap)) return 0;
                for (k = 0u; k < tx_len; k += 1u) {
                    uint32_t evx = 0u;
                    uint32_t evy = 0u;
                    if (lz2_table_get(a, tx, k, &evx) != LZ_OK) return 0;
                    if (lz2_table_get(a, ty, k, &evy) != LZ_OK) return 0;
                    stk_x[sp] = evx; stk_y[sp] = evy; sp += 1u;
                }
                break;
            }

            case LZ2_T_FIX: {
                lz2_table tx;
                lz2_table ty;
                uint32_t tx_len = 0u;
                uint32_t ty_len = 0u;
                uint32_t k;
                if (nx->b != ny->b || nx->c != ny->c) return 0;
                if (nx->a == ny->a) break;
                tx = lz2_table_view(a, nx->a);
                ty = lz2_table_view(a, ny->a);
                if (lz2_table_len_ex(a, tx, &tx_len) != LZ_OK) return 0;
                if (lz2_table_len_ex(a, ty, &ty_len) != LZ_OK) return 0;
                if (tx_len != ty_len) return 0;
                if (lz2_rem_short(sp, tx_len, cap)) return 0;
                for (k = 0u; k < tx_len; k += 1u) {
                    uint32_t evx = 0u;
                    uint32_t evy = 0u;
                    if (lz2_table_get(a, tx, k, &evx) != LZ_OK) return 0;
                    if (lz2_table_get(a, ty, k, &evy) != LZ_OK) return 0;
                    stk_x[sp] = evx; stk_y[sp] = evy; sp += 1u;
                }
                break;
            }

            case LZ2_TAG_COUNT:
                return 0;
        }
    }
    return 1;
}
#endif /* LZ2_TEST_BUILD */

/*  see term.h. Iterative, no C recursion; `limit` bounds BOTH the node count
 * and the explicit stack, so a mis-shaped or huge term degrades to "untrusted". */
#define LZ2_STRUCT_SIZE_MAX 1024u

static int ss_push_children(const struct lz2_tnode *e, lz2_term *st, uint32_t *sp,
                            uint32_t cap)
{
    switch ((lz2_tag)e->tag) {
        case LZ2_T_SORT:
        case LZ2_T_VAR:
        case LZ2_T_CONST:
            return 1;
        case LZ2_T_PI:
        case LZ2_T_LAM:
        case LZ2_T_APP:
            if (*sp + 2u > cap) return 0;
            st[(*sp)++] = (lz2_term)e->b;
            st[(*sp)++] = (lz2_term)e->a;
            return 1;
        case LZ2_T_LETIN:
            if (*sp + 3u > cap) return 0;
            st[(*sp)++] = (lz2_term)e->c;
            st[(*sp)++] = (lz2_term)e->b;
            st[(*sp)++] = (lz2_term)e->a;
            return 1;
        case LZ2_T_CONSTRUCT:
            if (*sp + 1u > cap) return 0;
            st[(*sp)++] = (lz2_term)e->a;
            return 1;
        case LZ2_T_CASE:
            if (*sp + 2u > cap) return 0;
            st[(*sp)++] = (lz2_term)e->b;
            st[(*sp)++] = (lz2_term)e->a;
            return 1;
        case LZ2_T_IND:
        case LZ2_T_FIX:
            return 1;
        case LZ2_TAG_COUNT:
            return 0;
    }
    /* 分派对象是 `uint8_t` ⇒ 编译器不认为穷尽；哨兵保证新 tag 编译失败，本兵底保证字节不落出。 */
    return 0;
}

static int ss_push_table(const lz2_arena *a, uint32_t head, lz2_term *st,
                         uint32_t *sp, uint32_t cap)
{
    lz2_table tb;
    uint32_t len = 0u;
    uint32_t k;

    tb = lz2_table_view(a, head);
    if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return 0;
    if (*sp + len > cap) return 0;
    for (k = len; k > 0u; k -= 1u) {
        uint32_t v = 0u;

        if (lz2_table_get(a, tb, k - 1u, &v) != LZ_OK) return 0;
        st[(*sp)++] = (lz2_term)v;
    }
    return 1;
}

int lz2_struct_size_bounded(const lz2_arena *a, lz2_term t, uint32_t limit,
                            uint32_t *out_n)
{
    lz2_term st[LZ2_STRUCT_SIZE_MAX + 1u];   /* local: reentrant (P-51.1) */
    uint32_t sp = 0u;
    uint32_t cnt = 0u;
    uint32_t cap;

    if (out_n == NULL) return 0;
    *out_n = 0u;
    if (a == NULL || t == LZ2_TERM_NONE) return 0;
    /*  `limit` 是**尺寸上界**，不是**栈容量**。
     *
     * 若`if (limit == 0u || limit > LZ2_STRUCT_SIZE_MAX) return 0;`。实测 于是问"这个 **3 节点**的项
     * 是否 ≤ 5000？"得到 **0** —— 一个**未文档化的前置条件**：`limit > 1024` 时函数对**任何**项都报"不能测"。
     * 在树调用点恰好都传 1024（所以今天无害），但那是**巧合**，不是契约。
     *
     * ⇒ 现在：`limit` 仍然是尺寸上界（下面 `cnt > limit` 的那一条）；
     *   `cap` 只是**本函数的栈容量**，被钳到 `LZ2_STRUCT_SIZE_MAX`。
     *   宽/深度超过栈容量的项仍然返 0（`ss_push_children` / `ss_push_table` 失败）——
     *   那是"预算内测不了"的诚实边界，不是"项太大"的谎言。 */
    if (limit == 0u) return 0;
    cap = (limit > (uint32_t)LZ2_STRUCT_SIZE_MAX) ? (uint32_t)LZ2_STRUCT_SIZE_MAX : limit;

    st[sp++] = t;
    while (sp > 0u) {
        lz2_term cur = st[--sp];
        const struct lz2_tnode *e = lz2_get(a, cur);

        if (e == NULL) return 0;
        cnt += 1u;
        if (cnt > limit) return 0;
        if (!ss_push_children(e, st, &sp, cap)) return 0;
        if ((lz2_tag)e->tag == LZ2_T_IND) {
            if (!ss_push_table(a, e->a, st, &sp, cap)) return 0;
            if (!ss_push_table(a, e->b, st, &sp, cap)) return 0;
            if (!ss_push_table(a, e->c, st, &sp, cap)) return 0;
        } else if ((lz2_tag)e->tag == LZ2_T_FIX) {
            if (!ss_push_table(a, e->a, st, &sp, cap)) return 0;
        } else if ((lz2_tag)e->tag == LZ2_T_CONSTRUCT) {
            if (!ss_push_table(a, e->c, st, &sp, cap)) return 0;
        } else if ((lz2_tag)e->tag == LZ2_T_CASE) {
            if (!ss_push_table(a, e->c, st, &sp, cap)) return 0;
        }
    }
    *out_n = cnt;
    return 1;
}

/* ------------------------------------------------------------------ */
/* 不变量                                                              */
/* ------------------------------------------------------------------ */
lz2_err lz2_arena_invariant(const lz2_arena *a) {
    lz2_term i;

    if (a == NULL) return LZ_E_INTERNAL;
    if (a->nterms > a->term_cap) return LZ_E_INTERNAL;
    if (a->ntbl > a->tbl_cap) return LZ_E_INTERNAL;
    if (a->cap < sizeof(struct lz2_tnode) * (size_t)a->term_cap) {
        return LZ_E_INTERNAL;
    }

    /* ---- 表区自身 ---- */
    for (i = 1u; i <= (lz2_term)a->ntbl; i += 1u) {
        uint32_t nx = a->tbl[i - 1u].next;
        /* `next` 必须是**已存在**的表元（0 = 链尾）。
         *  这里**不**要求 `next < i`：链是头插的，`head` 是**最后**分配的元素，
         *   所以从 head 出发 `next` 指向的是**更早**的表元 —— 方向恰好相反。
         *   真正的无环判据是"沿链走不超过 ntbl 步"，见下面的节点检查。 */
        if (nx != 0u && nx > (uint32_t)a->ntbl) return LZ_E_INTERNAL;
    }

    for (i = 1u; i <= a->nterms; i += 1u) {
        const struct lz2_tnode *n = &a->terms[i - 1u];

        if (n->tag > (uint8_t)LZ2_T_LETIN) return LZ_E_INTERNAL;

        switch ((lz2_tag)n->tag) {
            case LZ2_T_SORT:
            case LZ2_T_VAR:
            case LZ2_T_CONST:
                break;
            case LZ2_T_PI:
            case LZ2_T_LAM:
            case LZ2_T_APP:
                /* K-2.6：子项必须已存在且**严格小于自身**（保证无环） */
                if (n->a == LZ2_TERM_NONE || n->a >= i) return LZ_E_INTERNAL;
                if (n->b == LZ2_TERM_NONE || n->b >= i) return LZ_E_INTERNAL;
                break;

            /* ---- 新构造子 ---- */
            case LZ2_T_IND:
            case LZ2_T_CONSTRUCT:
            case LZ2_T_CASE:
            case LZ2_T_FIX:
                /* 四个都**必须**带表头标志（`LetIn` 是唯一不带的新构造子）。 */
                if (n->flags != (uint8_t)LZ2_F_HDR) return LZ_E_INTERNAL;

                /* **Ind 的不变量**：`ctors`（`c`）非空。（其余三个各自的特有
                 * 不变量在下面按 tag 判。） */
                if (n->tag == (uint8_t)LZ2_T_IND && n->c == 0u) {
                    return LZ_E_INTERNAL;
                }
                /* **Fix 的不变量**：`b` / `c` 必须是 0（5 个字段全在 `a` 的表里）。 */
                if (n->tag == (uint8_t)LZ2_T_FIX &&
                    (n->b != 0u || n->c != 0u)) {
                    return LZ_E_INTERNAL;
                }
                /* **Construct 的不变量**：`a` 是**项**（归纳类型引用），
                 * 而不是表；它必须满足 K-2.6。 */
                if (n->tag == (uint8_t)LZ2_T_CONSTRUCT &&
                    (n->a == LZ2_TERM_NONE || n->a >= i)) {
                    return LZ_E_INTERNAL;
                }
                /* 表字段的**公共检查**：每个元素严格小于本节点（无环前提）。
                 * ⇒ 这就是"表元先于表头"那条不变量的**全量判据**。 */
                {
                    /* 各构造子**哪些字段是表**（`a`, `b`, `c` 的顺序）：
                     *   Ind       a = params, b = indices, c = ctors
                     *   Construct a = 项（不是表）, b = 下标（不是表）, c = args
                     *   Case      a = motive（项）, b = scrut（项）, c = branches
                     *   Fix       a = refs（5 元表）, b = c = 0
                     * ⇒ 用一个 3 位掩码表示"哪些字段是表"，**不**按 tag 写 4 份循环。 */
                    uint32_t mask;
                    uint32_t k;

                    switch ((lz2_tag)n->tag) {
                        case LZ2_T_IND:       mask = 0x7u; break;  /* a|b|c */
                        case LZ2_T_CONSTRUCT: mask = 0x4u; break;  /* c     */
                        case LZ2_T_CASE:      mask = 0x4u; break;  /* c     */
                        case LZ2_T_FIX:       mask = 0x1u; break;  /* a     */
                        /*  本 switch 只能被上面那四个 tag 命中（外层已筛过）
                         * ⇒ `case LZ2_TAG_COUNT:` 的含义是"**不可能发生**"。把它写成显式分支 + 哨兵，
                         * 新 tag 就强制重新判定"它在这里是不是也不可能发生"。 */
                        case LZ2_T_SORT:
                        case LZ2_T_VAR:
                        case LZ2_T_CONST:
                        case LZ2_T_PI:
                        case LZ2_T_LAM:
                        case LZ2_T_APP:
                        case LZ2_T_LETIN:
                        case LZ2_TAG_COUNT:
                            return LZ_E_INTERNAL;   /* 不可能：外层只放 Ind/Construct/Case/Fix 进来 */
                    }

                    for (k = 0u; k < 3u; k += 1u) {
                        uint32_t head;
                        uint32_t cur;
                        uint32_t steps;

                        if ((mask & (1u << k)) == 0u) continue;

                        head = (k == 0u) ? n->a : ((k == 1u) ? n->b : n->c);
                        cur = head;
                        steps = 0u;
                        while (cur != 0u) {
                            if (cur > (uint32_t)a->ntbl) return LZ_E_INTERNAL;
                            /* **核心判据**：元素严格先于本节点（禁前向引用）。
                             *
                             *  **REOPEN-101**：`Ind` 的 **`c`（ctors）** 对象自己时放行
                             *   （与 `lz2_ind_wellformed` / `set_tables` 同一条规则）。
                             *    这一处最易被漏：它是**自检**、不参与判定，
                             *     但漏了就会出现 "wellformed OK / invariant INTERNAL"。
                             *   *** 前向引用（`> i`）**永远**拒绝。 */
                            if ((n->tag == (uint8_t)LZ2_T_IND) && (k == 2u)) {
                                /*  **RELAX-110**：`ctors` **不查次序**，
                                 * 只要它是有效的项句柄。
                                 *  与 `set_tables` / `wellformed` **同一条规则**。 */
                                uint32_t cv = a->tbl[cur - 1u].v;
                                if (cv == (uint32_t)LZ2_TERM_NONE ||
                                    cv > (uint32_t)a->nterms) {
                                    return LZ_E_INTERNAL;
                                }
                            } else if (a->tbl[cur - 1u].v >= i) {
                                return LZ_E_INTERNAL;
                            }
                            cur = a->tbl[cur - 1u].next;
                            steps += 1u;
                            if (steps > (uint32_t)a->ntbl) return LZ_E_INTERNAL;
                        }
                    }
                }
                break;

            case LZ2_T_LETIN:
                /* 3 个字段都是**项**（非表）⇒ 与 Pi/Lam/App 同一条判据，多一个 `c`。 */
                if (n->flags != (uint8_t)LZ2_F_NONE) return LZ_E_INTERNAL;
                if (n->a == LZ2_TERM_NONE || n->a >= i) return LZ_E_INTERNAL;
                if (n->b == LZ2_TERM_NONE || n->b >= i) return LZ_E_INTERNAL;
                if (n->c == LZ2_TERM_NONE || n->c >= i) return LZ_E_INTERNAL;
                break;

            case LZ2_TAG_COUNT:
                return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

/*  `free_min` 的两个小工具（前置声明在文件头）。 */

static uint16_t fm_min(uint16_t x, uint16_t y)
{
    if (x == 0u || y == 0u) return 0u;          /* 任一未知 ⇒ 未知（保守） */
    return (x < y) ? x : y;
}

/*  下降进 Pi/Lam 的体时，子索引应 **减 1**。
 *
 * 符号原来写反了（+1）。为什么应该是减：体里的 `Var(i)`（相对于体自己的 binder）在
 * Pi 节点看来是 `Var(i-1)`（少了层数）。而 `lz2_mentions_var` 下降时用 `k+1`（目标索引上升）
 * —— 两边必须对得上。实测反例：`Pi(Sort0, Var1)`（即 `∀(_:Sort0). Var0`）真值 mentions_var(t,0)=1，
 * 而 +1 版的 free_min=2 ⇒ 快路径误答 0 ⇒ **跳过必须做的代入**（静默类型错误）。
 *
 * `x == 0` 是例外：那个出现恰好被**本 Pi** 绑住 ⇒ 它对 Pi 节点不是自由的，
 * 而次小值未知 ⇒ 必须保守地返 **0（未知）**。 */
static uint16_t fm_under_binder(uint16_t x)
{
    if (x == 0u) return 0u;                      /* 被本 binder 绑住 ⇒ 未知（保守） */
    if (x == LZ2_FREE_NONE) return LZ2_FREE_NONE;
    return (uint16_t)(x - 1u);
}

/* 只小不大。回退是一个**可选的清理**，不是一个语义操作；因此它不报错、
 * 也不会把状态弄得比调用前更差。 */
void lz2_arena_rewind(lz2_arena *a, lz2_term nterms, uint32_t ntbl) {
    if (a == NULL) return;
    if (nterms > a->nterms) return;      /* 不能“发明”已发布的节点 */
    if (ntbl > a->ntbl) return;
    a->nterms = nterms;
    a->ntbl = ntbl;
}
