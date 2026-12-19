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
#include "level.h"
#include "rewrite.h"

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
        case LZ2_E_LEVEL_OVERFLOW:   return "LEVEL_OVERFLOW";
        case LZ_E_RECURSOR_UNSUPPORTED: return "RECURSOR_UNSUPPORTED";
        case LZ_E_RECURSOR_MISMATCH:    return "RECURSOR_MISMATCH";
        case LZ_E_OBJ_NOT_FOUND:     return "OBJ_NOT_FOUND";
        case LZ_E_OBJ_READONLY:      return "OBJ_READONLY";
        case LZ_E_OBJ_BAD_NAME:      return "OBJ_BAD_NAME";
        /*  对象层的四个错误码曾经全部漏在这张表里，于是 `lz2_err_name` 对它们
         *  一律返回 "?" —— 诊断输出中最需要读懂的那几个码恰好是读不出来的。
         *
         *  判据：每个**定义**在 `term.h` 枚举里的 `LZ_E_*` 都必须在本表出现一次。
         *  （`LZ_E_BAD_ARG` / `LZ_E_WRONG_TAG` 这类名字只出现在注释中，不是枚举值。） */
        case LZ_E_OM_KIND_CONSTRAINT: return "OM_KIND_CONSTRAINT";
        case LZ_E_OM_KIND_FIELD:      return "OM_KIND_FIELD";
        case LZ_E_OM_KIND_RETIRED:    return "OM_KIND_RETIRED";
        case LZ_E_OM_ORPHAN_HANDLE:   return "OM_ORPHAN_HANDLE";
        /*  本行的返回名曾经写作 `E-OM-WRONG-LAYER`：连字符而非下划线，
         *  且带一个多余的前缀 —— 与本表其余各行体例不一致。已改为与枚举名一致。 */
        case LZ_E_OBJ_WRONG_LAYER:    return "OBJ_WRONG_LAYER";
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
    /* `Cut` 不得为空：空 `Cut` 会使"判不了的原因"与"未分类的缺陷"无法区分，
     * 因此升级为 `LZ2_CUT_UNKNOWN`。 */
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
    /* 错误码到 `Cut` 的映射按"能否靠更大预算恢复"分为两类，其余归入
     * `UNKNOWN`：
     *
     *   预算类（可恢复）：
     *     `LZ_E_ARENA_FULL` / `LZ_E_ARENA_ALIGN` → `LZ2_CUT_RESOURCE`
     *     `LZ_E_DEPTH_EXCEEDED`                  → `LZ2_CUT_DEPTH`
     *   信息类（不可恢复）：
     *     `LZ_E_BAD_REF` / `LZ_E_BAD_DEBRUIJN` / `LZ_E_OBJ_NOT_FOUND`
     *                                            → `LZ2_CUT_LOOKUP`
     *     `LZ_E_STUCK`                           → `LZ2_CUT_LEVEL`
     *
     * `UNKNOWN` 只留给确实无法归类的错误。把可判定的类型错误归入 `UNKNOWN`
     * 会使"未分类缺陷"这一含义失效：调用者无法据 `Cut` 判断是否值得加大预算。
     *
     * 这里逐项列出全部枚举值而不写 `default`。`default` 会把将来新增的错误码
     * 静默归入 `UNKNOWN`；逐项列出后，新增枚举值会触发 `-Wswitch` 警告，
     * 迫使作者显式决定它的 `Cut`。
     */
    switch (v.err) {
        /* ---- 预算类（可恢复）---- */
        case LZ_E_ARENA_FULL:        v.cut = LZ2_CUT_RESOURCE; break;
        case LZ_E_ARENA_ALIGN:       v.cut = LZ2_CUT_RESOURCE; break;
        case LZ_E_DEPTH_EXCEEDED:    v.cut = LZ2_CUT_DEPTH;    break;
        /* ---- 信息类（不可恢复）---- */
        case LZ_E_BAD_REF:           v.cut = LZ2_CUT_LOOKUP;   break;
        case LZ_E_BAD_DEBRUIJN:      v.cut = LZ2_CUT_LOOKUP;   break;
        case LZ_E_OBJ_NOT_FOUND:     v.cut = LZ2_CUT_LOOKUP;   break;
        case LZ_E_STUCK:             v.cut = LZ2_CUT_LEVEL;    break;
        case LZ2_E_LEVEL_OVERFLOW:   v.cut = LZ2_CUT_LEVEL;    break;
        /* These two are returned directly by the recursor derivation API.
         * If a caller wraps them in a verdict they are capability/consistency
         * failures, not the "unclassified defect" UNKNOWN cut. */
        case LZ_E_RECURSOR_UNSUPPORTED: v.cut = LZ2_CUT_LEVEL; break;
        case LZ_E_RECURSOR_MISMATCH:    v.cut = LZ2_CUT_LEVEL; break;
        /* ---- 未分类 ---- */
        case LZ_E_OBJ_READONLY:      v.cut = LZ2_CUT_UNKNOWN;  break;
        case LZ_E_OBJ_BAD_NAME:      v.cut = LZ2_CUT_UNKNOWN;  break;
    case LZ_E_OM_ORPHAN_HANDLE:  v.cut = LZ2_CUT_UNKNOWN;  break;
    case LZ_E_OM_KIND_FIELD:     v.cut = LZ2_CUT_UNKNOWN;  break;
    case LZ_E_OM_KIND_CONSTRAINT: v.cut = LZ2_CUT_UNKNOWN; break;
    case LZ_E_OM_KIND_RETIRED:    v.cut = LZ2_CUT_UNKNOWN; break;
        /* 层号错误是调用者的用法错误，不是资源不足；它不指示任何可恢复的
         * 处置，因此与 `OBJ_READONLY` / `OBJ_BAD_NAME` 同归 `UNKNOWN`。 */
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

/* The arena magic is private to term.c. Publishing it in term.h would make a
 * representation detail part of the public contract. */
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

/* Shared initializer.  Layout (all regions descend from the high end of the
 * caller's buffer and never overlap):
 *
 *     [levels][level lists][tables][terms]
 *
 * The three older regions keep the old arithmetic when level capacities are 0;
 * `lz2_arena_init` is a wrapper passing 0/0. */
lz2_err lz2_arena_init_ex(lz2_arena *a, void *buf, size_t cap,
                          lz2_term term_cap,
                          uint32_t level_cap, uint32_t lvl_cap) {
    size_t need_terms;
    size_t need_tbl;
    size_t need_levels = 0u;
    size_t need_lvls = 0u;
    size_t ents;
    size_t fixed;

    if (a == NULL || buf == NULL) return LZ_E_INTERNAL;
    if (!aligned8(buf)) return LZ_E_ARENA_ALIGN;
    if (term_cap == 0u) return LZ_E_ARENA_FULL;

    need_terms = sizeof(struct lz2_tnode) * (size_t)term_cap;
    if (level_cap != 0u) {
        need_levels = sizeof(struct lz2_lnode) * (size_t)level_cap;
    }
    if (lvl_cap != 0u) {
        need_lvls = sizeof(struct lz2_lvlist) * (size_t)lvl_cap;
    }
    /* Reject size_t overflow before any subtraction. */
    if (level_cap != 0u &&
        need_levels / (size_t)level_cap != sizeof(struct lz2_lnode)) {
        return LZ_E_ARENA_FULL;
    }
    if (lvl_cap != 0u &&
        need_lvls / (size_t)lvl_cap != sizeof(struct lz2_lvlist)) {
        return LZ_E_ARENA_FULL;
    }
    if (need_terms > cap || need_levels > cap - need_terms) {
        return LZ_E_ARENA_FULL;
    }
    if (need_lvls > cap - need_terms - need_levels) {
        return LZ_E_ARENA_FULL;
    }
    fixed = need_terms + need_levels + need_lvls;
    if (cap <= fixed + 64u) return LZ_E_ARENA_FULL;
    ents = (cap - fixed - 64u) / sizeof(struct lz2_table_ent);
    if (ents > (size_t)LZ2_TABLE_ARENA_CAP) ents = (size_t)LZ2_TABLE_ARENA_CAP;
    if (ents < (size_t)LZ2_TABLE_MIN_ENTS) return LZ_E_ARENA_FULL;
    need_tbl = sizeof(struct lz2_table_ent) * ents;

    a->base = (unsigned char *)buf;
    a->cap = cap;
    a->nterms = 0u;
    a->term_cap = term_cap;
    {
        unsigned char *p = a->base + (cap - need_terms);
        uintptr_t u = (uintptr_t)p;
        p = (unsigned char *)(u & ~(uintptr_t)7u);
        a->terms = (struct lz2_tnode *)p;
    }
    /* ---- 表区：位于项区之前（两者不重叠；都 8 字节对齐）---- */
    {
        unsigned char *q = (unsigned char *)a->terms - need_tbl;
        uintptr_t u = (uintptr_t)q;
        q = (unsigned char *)(u & ~(uintptr_t)7u);
        a->tbl = (struct lz2_table_ent *)q;
        a->tbl_cap = (uint32_t)ents;
    }
    a->ntbl = 0u;

    /* ---- 层级实参链表区与节点区：依次位于表区之前 ---- */
    {
        unsigned char *cur = (unsigned char *)a->tbl;
        uintptr_t u;

        cur -= need_lvls;
        u = (uintptr_t)cur;
        cur = (unsigned char *)(u & ~(uintptr_t)7u);
        a->lvls = (lvl_cap == 0u) ? NULL : (struct lz2_lvlist *)cur;
        a->lvl_cap = lvl_cap;

        cur -= need_levels;
        u = (uintptr_t)cur;
        cur = (unsigned char *)(u & ~(uintptr_t)7u);
        a->levels = (level_cap == 0u) ? NULL : (struct lz2_lnode *)cur;
        a->level_cap = level_cap;
    }
    a->nlvls = 0u;
    a->nlevels = 0u;

    /*  `magic` 与 `gen` 只在全部校验通过之后发布（见原注释）。 */
    {
        uint32_t g = (a->magic == LZ_ARENA_MAGIC) ? (a->gen + 1u) : 1u;
        if (g == 0u) g = 1u;                /* wrap: 0 is reserved for "unknown" */
        a->magic = LZ_ARENA_MAGIC;
        a->gen = g;
    }
    return LZ_OK;
}

lz2_err lz2_arena_init(lz2_arena *a, void *buf, size_t cap, lz2_term term_cap) {
    return lz2_arena_init_ex(a, buf, cap, term_cap, 0u, 0u);
}

void lz2_arena_mark_fn(const lz2_arena *a, lz2_arena_mark *m) {
    if (a == NULL || m == NULL) return;
    m->nterms = a->nterms;
    m->ntbl = a->ntbl;
    m->nlevels = a->nlevels;
    m->nlvls = a->nlvls;
}

void lz2_arena_rewind_ex(lz2_arena *a, lz2_arena_mark m) {
    if (a == NULL) return;
    if (m.nterms > a->nterms) return;
    if (m.ntbl > a->ntbl) return;
    if (m.nlevels > a->nlevels) return;
    if (m.nlvls > a->nlvls) return;
    a->nterms = m.nterms;
    a->ntbl = m.ntbl;
    a->nlevels = m.nlevels;
    a->nlvls = m.nlvls;
}

lz2_err lz2_arena_clone(lz2_arena *dst, void *buf, size_t cap,
                        const lz2_arena *src) {
    lz2_err e;
    if (dst == NULL || src == NULL || buf == NULL) return LZ_E_INTERNAL;
    if (dst == src) return LZ_E_INTERNAL;
    if (src->magic != LZ_ARENA_MAGIC) return LZ_E_INTERNAL;
    e = lz2_arena_init_ex(dst, buf, cap, src->term_cap,
                          src->level_cap, src->lvl_cap);
    if (e != LZ_OK) return e;
    /* The source may have been initialized with a larger buffer and thus a
     * larger table capacity.  Never copy a used prefix into a smaller region. */
    if (src->nterms > dst->term_cap || src->ntbl > dst->tbl_cap ||
        src->nlevels > dst->level_cap || src->nlvls > dst->lvl_cap) {
        return LZ_E_ARENA_FULL;
    }
    /* Initialization validated capacities; copy exactly the live prefixes. */
    if (src->nterms != 0u) {
        memcpy(dst->terms, src->terms,
               sizeof(struct lz2_tnode) * (size_t)src->nterms);
    }
    if (src->ntbl != 0u) {
        memcpy(dst->tbl, src->tbl,
               sizeof(struct lz2_table_ent) * (size_t)src->ntbl);
    }
    if (src->nlevels != 0u) {
        memcpy(dst->levels, src->levels,
               sizeof(struct lz2_lnode) * (size_t)src->nlevels);
    }
    if (src->nlvls != 0u) {
        memcpy(dst->lvls, src->lvls,
               sizeof(struct lz2_lvlist) * (size_t)src->nlvls);
    }
    dst->nterms = src->nterms;
    dst->ntbl = src->ntbl;
    dst->nlevels = src->nlevels;
    dst->nlvls = src->nlvls;
    return LZ_OK;
}

/* Level-node allocation: validate the shape and children first, then publish
 * one immutable node.  Children must already exist; this makes forward
 * references unrepresentable and the invariant loop finite. */
lz2_err lz2_level_node_new(lz2_arena *a, lz2_lv_tag tag,
                           lz2_lvl x, lz2_lvl y, lz2_lvl *out) {
    struct lz2_lnode *n;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (a->magic != LZ_ARENA_MAGIC) return LZ_E_NOT_INITED;
    if ((unsigned)tag >= (unsigned)LZ2_LV_TAG_COUNT) return LZ_E_BAD_REF;
    if (a->levels == NULL || a->nlevels >= a->level_cap) return LZ_E_ARENA_FULL;

    /* Validate both operands: concrete or an existing handle. */
    if (!(LZ2_LVL_IS_CONCRETE(x) ||
          (LZ2_LVL_IS_HANDLE(x) && LZ2_LVL_HANDLE(x) != 0u &&
           LZ2_LVL_HANDLE(x) <= a->nlevels))) return LZ_E_BAD_REF;
    if (!(LZ2_LVL_IS_CONCRETE(y) ||
          (LZ2_LVL_IS_HANDLE(y) && LZ2_LVL_HANDLE(y) != 0u &&
           LZ2_LVL_HANDLE(y) <= a->nlevels))) return LZ_E_BAD_REF;

    if (tag == LZ2_LV_PARAM) {
        if (!LZ2_LVL_IS_CONCRETE(x) || y != 0u) return LZ_E_BAD_REF;
    } else if (tag == LZ2_LV_SUCC) {
        if (!LZ2_LVL_IS_CONCRETE(y) || y == 0u) return LZ_E_BAD_REF;
    } else if (tag == LZ2_LV_MAX || tag == LZ2_LV_IMAX) {
        /* both operands are levels; shape already validated */
    } else {
        /* ZERO and unknown tags carry no operands. */
        if (x != 0u || y != 0u) return LZ_E_BAD_REF;
    }

    n = &a->levels[a->nlevels];
    n->tag = (uint8_t)tag;
    n->flags = 0u;
    n->reserved = 0u;
    n->hash = 0u;
    n->a = x;
    n->b = y;
    a->nlevels += 1u;
    *out = LZ2_LVL_MAKE_HANDLE(a->nlevels);
    return LZ_OK;
}

lz2_err lz2_lvlist_cons(lz2_arena *a, lz2_lvl level, uint32_t next,
                        uint32_t *out) {
    struct lz2_lvlist *n;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (a->magic != LZ_ARENA_MAGIC) return LZ_E_NOT_INITED;
    if (a->lvls == NULL || a->nlvls >= a->lvl_cap) return LZ_E_ARENA_FULL;
    if (!(LZ2_LVL_IS_CONCRETE(level) ||
          (LZ2_LVL_IS_HANDLE(level) && LZ2_LVL_HANDLE(level) != 0u &&
           LZ2_LVL_HANDLE(level) <= a->nlevels))) return LZ_E_BAD_REF;
    if (next != 0u && next > a->nlvls) return LZ_E_BAD_REF;
    n = &a->lvls[a->nlvls];
    n->level = level;
    n->next = next;
    n->reserved = 0u;
    a->nlvls += 1u;
    *out = a->nlvls;
    return LZ_OK;
}

lz2_err lz2_lvlist_get(const lz2_arena *a, uint32_t h,
                       lz2_lvl *level, uint32_t *next) {
    if (a == NULL) return LZ_E_INTERNAL;
    if (a->magic != LZ_ARENA_MAGIC) return LZ_E_NOT_INITED;
    if (h == 0u || h > a->nlvls) return LZ_E_BAD_REF;
    if (level != NULL) *level = a->lvls[h - 1u].level;
    if (next != NULL) *next = a->lvls[h - 1u].next;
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
/* 数组表：任意长度数组的 arena side table 表示                       */
/* ------------------------------------------------------------------ */
/* `config/limits.h` 的 `LZ2_TABLE_BYTES_FOR` 用字面量 8 计算表区大小：
 * 该头文件不能包含 `term.h` 取得 `struct lz2_table_ent` 的大小，否则两个
 * 头文件循环包含。这里用静态断言把"每个表元 8 字节"钉在编译期：结构体
 * 一旦变化即编译失败，而不是静默算出错误的容量。 */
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
    /* `mark` 必须是"由本 arena 开出的表"；`SIZE_MAX` 表示"从未 new 过"。
     *
     * `mark` 只是建表时 `a->ntbl` 的快照，不携带 arena 身份：两个新 arena
     * 都给出 `mark == 0`，因此只靠它无法阻止把 Y 建的表填进 X。若只靠
     * `mark`，那种调用会返回 `LZ_OK`，且新表元的 `next` 会被解释为 X 的下标，
     * 形成跨 arena 的链，长度计算随之跨越两个 arena。`mark` 真正能发现的
     * 只有陈旧表（`mark > a->ntbl`，即目标 arena 在建表之后回退过）与从未
     * `new` 的 `SIZE_MAX`。
     *
     * 两道守卫分工明确：`owner` 判定身份（这张表由哪个 arena 开出），
     * `mark` 判定陈旧（目标 arena 是否在建表之后回退过）。缺任一检查，
     * 上述两种误用中就有一种会被接受。
     */
    if (t->owner != a) return LZ_E_BAD_REF;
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
    /*  `discard` 只重置调用者手上的这个视图，不回退全局 `a->ntbl`。
     *
     * 若回退 `a->ntbl` 到 `t->mark`，`Ind` 等节点中保存的裸表头所指向的表元
     * 会被后续 `lz2_fill` 复用。调用者只要对一张仍被节点引用的表调用
     * `discard`，再建一张表，已发布的类型就会被静默改写：`ctors[0]` 可以从
     * 一个合法的构造子变成另一个项。复制表不能修复这一点，因为复制品位于
     * 更高的槽位，而回退是全局的，`discard` 会连同复制品一起回收。
     *
     * 代价是表区空间不回收。这可接受：arena 按每次检查一次性分配、整体
     * 释放，单次检查内不回收少量表元不影响总量；而静默改写已发布的类型
     * 不可接受。
     *
     * 除重新初始化外，回退表区的唯一入口是 `lz2_arena_rewind`，它按调用者
     * 声明的尾部回退，属于另一条契约；`discard` 不参与回收。
     */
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

/* `lz2_table_len` 的可失败版本。
 *
 * `lz2_table_len` 在坏链（`next` 指向不存在的表元）上会静默停止并返回已数到
 * 的长度。`lz2_table_get` 若用它作长度，越界查询会先得到一个偏小的 `len`，
 * 于是 `i >= len` 提前成立并返回 `BAD_REF`。结果碰巧正确，原因却是错的：
 * 它把"链坏了"伪装成"下标越界"，上层无法区分"调用者的下标错"与"arena 已
 * 损坏"，而两者的处置完全不同。本函数在坏链、环、坏表句柄上指名返回
 * `LZ_E_BAD_REF`。
 *
 * 契约：
 *   成功：返回 `LZ_OK`，`*out` 为长度（`t.head == 0` 时为 0）
 *   失败：`LZ_E_BAD_REF`（坏链 / 环 / 坏表句柄）或 `LZ_E_INTERNAL`（空指针）
 *
 * 保留 `lz2_table_len`，因为测试与判据中有大量"这张表应有 n 个元素"的就地
 * 断言，改用失败版本会使每个断言多出三行。新代码应优先使用本函数。
 */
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

    /* 长度、越界判定、定位三件事分开，每件只做一次。
     *
     * 链是反序的（头插），正序第 `i` 个等于从尾数起第 `len - 1 - i` 个。
     * 若边减边判（`remaining > i ? remaining - i : BAD_REF`），把该减法写成
     * `remaining - i` 时，无符号回绕会把极大的 `i` 变成一个小值，循环随即
     * 命中一个错误的元素并返回 `LZ_OK`：越界得到错误答案，而不是错误码。
     *
     * 因此：
     *   ① `lz2_table_len_ex` 是长度的唯一来源；
     *   ② `i >= len` 是越界的唯一判据，不含算术；
     *   ③ 用计数器 `k` 走 `len - 1 - i` 步，不再做递减到零的比较。
     *
     * 由此越界与否只取决于 `i` 与 `len` 的比较。删掉 ② 会暴露
     * `len - 1 - i` 的下溢，随后 walk 的环检查仍会拒绝，测试因此变红。
     *
     * 复杂度为 O(n)：`lz2_table_len_ex` 走一遍链，walk 再走一遍。典型用法是
     * 构造时逐项校验，每张表只读一遍；需要随机下标时，调用者应自行走一次链
     * 建立索引。改为数组存储可把读降为 O(1)，但会让 `lz2_fill` 变成 O(n)
     * 追加，那只是把代价从读移到写。
     *
     * 长度只由 `lz2_table_len_ex` 数一次，不再额外调用 `lz2_table_len`：
     * 后者会被无条件覆盖，等于把表链多走一遍。本函数有多个调用点，
     * `struct_eq` / `conv` / `save` 都在热路径上使用它。
     */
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
     * 出口必须是失败：一个"不该到这里"的路径不能返回成功的值。 */
    return LZ_E_BAD_REF;
}

/* ------------------------------------------------------------------ */
/* 构造                                                               */
/* ------------------------------------------------------------------ */
/* Check that every `param i` in a level is inside `sc`.  Iterative because a
 * level DAG may share subnodes; children always precede their parents, so a
 * small explicit work stack suffices for the depth the kernel can represent. */
static lz2_err level_scope_check(const lz2_arena *a, lz2_lscope sc, lz2_lvl l) {
    lz2_lvl stk[LZ2_MAX_STRUCT_DEPTH * 2u];
    uint32_t sp = 0u;
    if (LZ2_LVL_IS_CONCRETE(l)) return LZ_OK;
    if (!LZ2_LVL_IS_HANDLE(l)) return LZ_E_BAD_REF;
    if (a == NULL) return LZ_E_INTERNAL;
    stk[sp++] = l;
    while (sp > 0u) {
        lz2_lvl cur = stk[--sp];
        const struct lz2_lnode *n;
        if (LZ2_LVL_IS_CONCRETE(cur)) continue;
        if (!LZ2_LVL_IS_HANDLE(cur)) return LZ_E_BAD_REF;
        if (LZ2_LVL_HANDLE(cur) == 0u || LZ2_LVL_HANDLE(cur) > a->nlevels) {
            return LZ_E_BAD_REF;
        }
        n = &a->levels[LZ2_LVL_HANDLE(cur) - 1u];
        switch ((lz2_lv_tag)n->tag) {
            case LZ2_LV_PARAM:
                if (n->a > (lz2_lvl)UINT32_MAX) return LZ_E_BAD_REF;
                if ((uint32_t)n->a >= sc.n_params) return LZ_E_BAD_REF;
                break;
            case LZ2_LV_SUCC:
                if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                break;
            case LZ2_LV_MAX:
            case LZ2_LV_IMAX:
                if (sp + 2u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                break;
            case LZ2_LV_ZERO:
                break;
            case LZ2_LV_TAG_COUNT:
                return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

lz2_err lz2_sort(lz2_arena *a, lz2_level l, lz2_term *out) {
    /* `out == NULL` 在分配之前拒绝：否则先分配节点、再丢弃句柄、仍返回
     * `LZ_OK`，该节点永久留在 arena 中且不可达。 */
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e;

    if (LZ2_LVL_IS_HANDLE(l)) {
        uint32_t h = LZ2_LVL_HANDLE(l);
        if (h == 0u || a->magic != LZ_ARENA_MAGIC || h > a->nlevels) {
            return LZ_E_BAD_REF;
        }
    } else if (!LZ2_LVL_IS_CONCRETE(l)) {
        return LZ_E_BAD_REF;
    }

    e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_SORT;
    n->free_min = LZ2_FREE_NONE;    /* 无自由变量（精确） */
    n->b = 0u;
    n->c = 0u;
    n->d = 0u;      /* d 只属于 Ind；其他 tag 必须恒 0（arena_invariant 断言） */
    if (LZ2_LVL_IS_HANDLE(l)) {
        n->flags = (uint8_t)LZ2_F_SORT_LVL;   /* a 是层级句柄，不丢标志 */
        n->a = LZ2_LVL_HANDLE(l);
    } else {
        n->flags = (uint8_t)LZ2_F_NONE;       /* a 是具体层级 */
        n->a = (uint32_t)l;
    }
    *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_sort_scoped(lz2_arena *a, lz2_lscope sc, lz2_lvl l, lz2_term *out) {
    lz2_err e;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    e = level_scope_check(a, sc, l);
    if (e != LZ_OK) return e;
    return lz2_sort(a, l, out);
}

lz2_err lz2_var(lz2_arena *a, uint32_t idx, lz2_term *out) {
    /* `out == NULL` 在分配之前拒绝：否则先分配节点、再丢弃句柄、仍返回
     * `LZ_OK`，该节点永久留在 arena 中且不可达。 */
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
    n->d = 0u;      /* 非 Ind ⇒ 0 */
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_const(lz2_arena *a, uint32_t obj, lz2_term *out) {
    /* `out == NULL` 在分配之前拒绝：否则先分配节点、再丢弃句柄、仍返回
     * `LZ_OK`，该节点永久留在 arena 中且不可达。 */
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
    n->d = 0u;      /* 非 Ind ⇒ 0 */
    if (out) *out = a->nterms;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* P4: level arguments of a Const                                     */
/* ------------------------------------------------------------------ */

static lz2_err const_levels_count(const lz2_arena *a, lz2_term t,
                                  uint32_t *out_n, uint32_t *out_head)
{
    const struct lz2_tnode *n;
    uint32_t cur, steps = 0u;

    if (out_n != NULL) *out_n = 0u;
    if (out_head != NULL) *out_head = 0u;
    if (a == NULL) return LZ_E_INTERNAL;
    n = lz2_get(a, t);
    if (n == NULL || n->tag != (uint8_t)LZ2_T_CONST) return LZ_E_BAD_REF;
    if ((n->flags & (uint8_t)LZ2_F_CONST_LVLS) == 0u) return LZ_OK;
    cur = n->b;
    while (cur != 0u) {
        if (a->lvls == NULL || cur > a->nlvls) return LZ_E_BAD_REF;
        cur = a->lvls[cur - 1u].next;
        steps += 1u;
        if (steps > a->nlvls) return LZ_E_BAD_REF;   /* cycle */
    }
    if (out_n != NULL) *out_n = steps;
    if (out_head != NULL) *out_head = n->b;
    return LZ_OK;
}

lz2_err lz2_const_lvls(lz2_arena *a, lz2_lscope sc, uint32_t obj,
                       const lz2_lvl *args, uint32_t nargs,
                       lz2_term *out)
{
    struct lz2_tnode *n;
    uint32_t head = 0u, i;
    uint32_t saved_nlvls;
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (nargs != 0u && args == NULL) return LZ_E_INTERNAL;
    /* Validate every argument before allocating anything. */
    for (i = 0u; i < nargs; i += 1u) {
        e = level_scope_check(a, sc, args[i]);
        if (e != LZ_OK) return e;
    }
    if (nargs > (a->lvl_cap - a->nlvls)) return LZ_E_ARENA_FULL;
    saved_nlvls = a->nlvls;

    /* cons prepends; build from the last argument so the head is arg 0. */
    for (i = nargs; i > 0u; i -= 1u) {
        uint32_t h = 0u;
        e = lz2_lvlist_cons(a, args[i - 1u], head, &h);
        if (e != LZ_OK) {
            a->nlvls = saved_nlvls;
            return e;
        }
        head = h;
    }
    e = alloc_node(a, &n);
    if (e != LZ_OK) {
        a->nlvls = saved_nlvls;
        return e;
    }
    n->tag = (uint8_t)LZ2_T_CONST;
    n->flags = (uint8_t)LZ2_F_CONST_LVLS;
    n->free_min = LZ2_FREE_NONE;
    n->a = obj;
    n->b = head;
    n->c = 0u;
    n->d = 0u;
    *out = a->nterms;
    return LZ_OK;
}

uint32_t lz2_const_level_count(const lz2_arena *a, lz2_term t)
{
    uint32_t n = 0u;
    if (const_levels_count(a, t, &n, NULL) != LZ_OK) return 0u;
    return n;
}

lz2_err lz2_const_level_get(const lz2_arena *a, lz2_term t,
                            uint32_t i, lz2_lvl *out)
{
    uint32_t n = 0u, head = 0u, cur;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    {
        lz2_err e = const_levels_count(a, t, &n, &head);
        if (e != LZ_OK) return e;
    }
    if (i >= n) return LZ_E_BAD_REF;
    cur = head;
    {
        uint32_t k;
        for (k = 0u; k < i; k += 1u) {
            if (cur == 0u || cur > a->nlvls) return LZ_E_BAD_REF;
            cur = a->lvls[cur - 1u].next;
        }
    }
    if (cur == 0u || cur > a->nlvls) return LZ_E_BAD_REF;
    *out = a->lvls[cur - 1u].level;
    return LZ_OK;
}

lz2_err lz2_try_const_levels(const lz2_arena *a, lz2_term t,
                             lz2_lvl *buf, uint32_t cap,
                             uint32_t *nlevels_out)
{
    uint32_t n = 0u, head = 0u, cur, k = 0u;
    lz2_err e;

    if (nlevels_out != NULL) *nlevels_out = 0u;
    if (a == NULL) return LZ_E_INTERNAL;
    if (buf == NULL && cap != 0u) return LZ_E_INTERNAL;
    e = const_levels_count(a, t, &n, &head);
    if (e != LZ_OK) return e;
    if (nlevels_out != NULL) *nlevels_out = n;
    cur = head;
    while (k < n && k < cap) {
        if (cur == 0u || cur > a->nlvls) return LZ_E_BAD_REF;
        buf[k] = a->lvls[cur - 1u].level;
        cur = a->lvls[cur - 1u].next;
        k += 1u;
    }
    if (n > cap) return LZ_E_ARENA_FULL;
    return LZ_OK;
}

uint32_t lz2_const_level_signature(const lz2_arena *a, lz2_term t)
{
    uint32_t n = 0u, i, h = 0x811C9DC5u;
    uint32_t nchar;
    if (const_levels_count(a, t, &n, NULL) != LZ_OK || n == 0u) return 0u;
    h = (h ^ n) * 0x01000193u;
    for (i = 0u; i < n; i += 1u) {
        lz2_lvl lv = 0u;
        uint32_t lh = 0u;
        if (lz2_const_level_get(a, t, i, &lv) != LZ_OK) return 0u;
        if (!lz2_level_hash(a, lv, &lh)) {
            /* Fallback: a structural hash failure must not collapse two
             * different argument lists; mix the handle itself. */
            lh = (uint32_t)(lv & 0xFFFFFFFFu) ^ ((uint32_t)(lv >> 32u) << 1);
            lh ^= i * 0x9E3779B1u;
        }
        h = (h ^ lh) * 0x01000193u;
    }
    nchar = h;
    return (nchar == 0u) ? 0x9E3779B1u : nchar;
}

/* Does a term contain a level parameter inside any Sort or Const level list?
 * This scan allocates nothing: a template without parameters must be returned
 * as the same handle.  Ind arity (`d`) is deliberately not scanned until P5. */
static lz2_err term_level_param_scan(const lz2_arena *a, lz2_term t, int *has)
{
    lz2_term stk[LZ2_MAX_STRUCT_DEPTH * 4u];
    uint32_t sp = 0u;
    uint64_t steps = 0u, limit;
    lz2_err e;

    *has = 0;
    if (a == NULL) return LZ_E_INTERNAL;
    limit = 4u * ((uint64_t)a->nterms + 1u) + 1024u;
    stk[sp++] = t;
    while (sp > 0u) {
        lz2_term cur = stk[--sp];
        const struct lz2_tnode *n;
        if (++steps > limit) { *has = 1; return LZ_OK; }
        n = lz2_get(a, cur);
        if (n == NULL) return LZ_E_BAD_REF;
        if (n->tag == (uint8_t)LZ2_T_SORT) {
            lz2_lvl lv = 0u;
            int hp = 0;
            if (lz2_try_sort_level(a, cur, &lv) != LZ_OK) return LZ_E_BAD_REF;
            e = lz2_level_has_param(a, lv, &hp);
            if (e != LZ_OK) return e;
            if (hp) { *has = 1; return LZ_OK; }
            continue;
        }
        if (n->tag == (uint8_t)LZ2_T_CONST) {
            uint32_t cnt = 0u, head = 0u, i;
            e = const_levels_count(a, cur, &cnt, &head);
            if (e != LZ_OK) return e;
            for (i = 0u; i < cnt; i += 1u) {
                lz2_lvl lv = 0u;
                int hp = 0;
                if (lz2_const_level_get(a, cur, i, &lv) != LZ_OK) {
                    return LZ_E_BAD_REF;
                }
                e = lz2_level_has_param(a, lv, &hp);
                if (e != LZ_OK) return e;
                if (hp) { *has = 1; return LZ_OK; }
            }
            (void)head;
            continue;
        }
        if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) { *has = 1; return LZ_OK; }
        switch ((lz2_tag)n->tag) {
            case LZ2_T_SORT:
            case LZ2_T_CONST:
                break;      /* handled above */
            case LZ2_T_VAR:
                break;
            case LZ2_T_PI:
            case LZ2_T_LAM:
            case LZ2_T_APP:
                if (sp + 2u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    *has = 1; return LZ_OK;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                break;
            case LZ2_T_LETIN:
                if (sp + 3u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    *has = 1; return LZ_OK;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                stk[sp++] = n->c;
                break;
            case LZ2_T_CONSTRUCT:
                stk[sp++] = n->a;
                /* fall through to the args table */
                {
                    lz2_table tb = lz2_table_view(a, n->c);
                    uint32_t len = 0u, i, v = 0u;
                    if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ_E_BAD_REF;
                    for (i = 0u; i < len; i += 1u) {
                        if (lz2_table_get(a, tb, i, &v) != LZ_OK) return LZ_E_BAD_REF;
                        if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) { *has = 1; return LZ_OK; }
                        stk[sp++] = (lz2_term)v;
                    }
                }
                break;
            case LZ2_T_CASE:
                if (sp + 2u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    *has = 1; return LZ_OK;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                {
                    lz2_table tb = lz2_table_view(a, n->c);
                    uint32_t len = 0u, i, v = 0u;
                    if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ_E_BAD_REF;
                    for (i = 0u; i < len; i += 1u) {
                        if (lz2_table_get(a, tb, i, &v) != LZ_OK) return LZ_E_BAD_REF;
                        if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) { *has = 1; return LZ_OK; }
                        stk[sp++] = (lz2_term)v;
                    }
                }
                break;
            case LZ2_T_IND: {
                uint32_t f;
                /* P5: the arity (d) is a term template and may contain level
                 * parameters just like the constructor tables. */
                if (n->d != 0u) {
                    if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
                        *has = 1; return LZ_OK;
                    }
                    stk[sp++] = (lz2_term)n->d;
                }
                for (f = 0u; f < 3u; f += 1u) {
                    uint32_t hd = (f == 0u) ? n->a : (f == 1u) ? n->b : n->c;
                    lz2_table tb = lz2_table_view(a, hd);
                    uint32_t len = 0u, i, v = 0u;
                    if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ_E_BAD_REF;
                    for (i = 0u; i < len; i += 1u) {
                        if (lz2_table_get(a, tb, i, &v) != LZ_OK) return LZ_E_BAD_REF;
                        if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) { *has = 1; return LZ_OK; }
                        stk[sp++] = (lz2_term)v;
                    }
                }
                break;
            }
            case LZ2_T_FIX: {
                lz2_table tb = lz2_table_view(a, n->a);
                uint32_t len = 0u, i, v = 0u;
                if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ_E_BAD_REF;
                for (i = 0u; i < len; i += 1u) {
                    if (lz2_table_get(a, tb, i, &v) != LZ_OK) return LZ_E_BAD_REF;
                    if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) { *has = 1; return LZ_OK; }
                    stk[sp++] = (lz2_term)v;
                }
                break;
            }
            case LZ2_TAG_COUNT:
                return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

/* P5: check every level parameter occurrence in a template against the
 * current declaration scope.  Ind nodes are treated as leaves while walking
 * (their tables may reference themselves through constructors); the root Ind
 * itself is checked table-by-table. */
static lz2_err scope_walk_children(const lz2_arena *a, lz2_lscope sc,
                                   lz2_term t)
{
    lz2_term stk[LZ2_MAX_STRUCT_DEPTH * 4u];
    uint32_t sp = 0u;
    uint64_t steps = 0u, limit;
    lz2_err e;

    if (a == NULL) return LZ_E_INTERNAL;
    limit = 4u * ((uint64_t)a->nterms + 1u) + 1024u;
    stk[sp++] = t;
    while (sp > 0u) {
        lz2_term cur = stk[--sp];
        const struct lz2_tnode *n;
        if (++steps > limit) return LZ_E_DEPTH_EXCEEDED;
        n = lz2_get(a, cur);
        if (n == NULL) return LZ_E_BAD_REF;
        if (n->tag == (uint8_t)LZ2_T_SORT) {
            lz2_lvl lv = 0u;
            if (lz2_try_sort_level(a, cur, &lv) != LZ_OK) return LZ_E_BAD_REF;
            e = level_scope_check(a, sc, lv);
            if (e != LZ_OK) return e;
            continue;
        }
        if (n->tag == (uint8_t)LZ2_T_CONST) {
            uint32_t cnt = lz2_const_level_count(a, cur), i;
            for (i = 0u; i < cnt; i += 1u) {
                lz2_lvl lv = 0u;
                if (lz2_const_level_get(a, cur, i, &lv) != LZ_OK) {
                    return LZ_E_BAD_REF;
                }
                e = level_scope_check(a, sc, lv);
                if (e != LZ_OK) return e;
            }
            continue;
        }
        if (n->tag == (uint8_t)LZ2_T_IND) continue;   /* leaf (see above) */
        if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
            return LZ_E_DEPTH_EXCEEDED;
        }
        switch ((lz2_tag)n->tag) {
            case LZ2_T_SORT:
            case LZ2_T_CONST:
                break;
            case LZ2_T_VAR:
                break;
            case LZ2_T_PI:
            case LZ2_T_LAM:
            case LZ2_T_APP:
                if (sp + 2u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                break;
            case LZ2_T_LETIN:
                if (sp + 3u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                stk[sp++] = n->c;
                break;
            case LZ2_T_CONSTRUCT: {
                lz2_table tb = lz2_table_view(a, n->c);
                uint32_t len = 0u, i, v = 0u;
                stk[sp++] = n->a;
                if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ_E_BAD_REF;
                for (i = 0u; i < len; i += 1u) {
                    if (lz2_table_get(a, tb, i, &v) != LZ_OK) return LZ_E_BAD_REF;
                    if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
                        return LZ_E_DEPTH_EXCEEDED;
                    }
                    stk[sp++] = (lz2_term)v;
                }
                break;
            }
            case LZ2_T_CASE: {
                lz2_table tb = lz2_table_view(a, n->c);
                uint32_t len = 0u, i, v = 0u;
                if (sp + 2u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                    return LZ_E_DEPTH_EXCEEDED;
                }
                stk[sp++] = n->a;
                stk[sp++] = n->b;
                if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ_E_BAD_REF;
                for (i = 0u; i < len; i += 1u) {
                    if (lz2_table_get(a, tb, i, &v) != LZ_OK) return LZ_E_BAD_REF;
                    if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
                        return LZ_E_DEPTH_EXCEEDED;
                    }
                    stk[sp++] = (lz2_term)v;
                }
                break;
            }
            case LZ2_T_FIX: {
                lz2_table tb = lz2_table_view(a, n->a);
                uint32_t len = 0u, i, v = 0u;
                if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ_E_BAD_REF;
                for (i = 0u; i < len; i += 1u) {
                    if (lz2_table_get(a, tb, i, &v) != LZ_OK) return LZ_E_BAD_REF;
                    if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) {
                        return LZ_E_DEPTH_EXCEEDED;
                    }
                    stk[sp++] = (lz2_term)v;
                }
                break;
            }
            case LZ2_T_IND:
                break;
            case LZ2_TAG_COUNT:
                return LZ_E_INTERNAL;
        }
    }
    return LZ_OK;
}

lz2_err lz2_term_level_scope_check(const lz2_arena *a, lz2_lscope sc,
                                   lz2_term t)
{
    const struct lz2_tnode *n;
    lz2_err e;
    if (a == NULL) return LZ_E_INTERNAL;
    n = lz2_get(a, t);
    if (n == NULL) return LZ_E_BAD_REF;
    if (n->tag != (uint8_t)LZ2_T_IND) return scope_walk_children(a, sc, t);
    if (n->d != 0u) {
        e = scope_walk_children(a, sc, (lz2_term)n->d);
        if (e != LZ_OK) return e;
    }
    {
        uint32_t f;
        for (f = 0u; f < 3u; f += 1u) {
            uint32_t hd = (f == 0u) ? n->a : (f == 1u) ? n->b : n->c;
            lz2_table tb = lz2_table_view(a, hd);
            uint32_t len = 0u, i, v = 0u;
            if (lz2_table_len_ex(a, tb, &len) != LZ_OK) return LZ_E_BAD_REF;
            for (i = 0u; i < len; i += 1u) {
                if (lz2_table_get(a, tb, i, &v) != LZ_OK) return LZ_E_BAD_REF;
                e = scope_walk_children(a, sc, (lz2_term)v);
                if (e != LZ_OK) return e;
            }
        }
    }
    return LZ_OK;
}

typedef struct {
    lz2_arena      *a;
    const lz2_lvl  *args;
    uint32_t        nargs;
    lz2_err         err;
    lz2_term        self_from;   /* P5: old Ind handle to replace */
    lz2_term        self_to;     /* new Ind handle (backfilled tables) */
} inst_lvl_ctx;

static lz2_err inst_ind_levels(lz2_arena *a, lz2_lvl_ws *ws,
                               lz2_term old_ind, const lz2_lvl *args,
                               uint32_t nargs, lz2_lscope scope,
                               lz2_term *out);

static lz2_rewrite_result inst_lvl_cb(void *vctx, const lz2_arena *a,
                                      lz2_term e, uint32_t offset)
{
    inst_lvl_ctx *c = (inst_lvl_ctx *)vctx;
    lz2_rewrite_result r;
    const struct lz2_tnode *n;

    (void)offset;
    r.has_result = 0;
    r.out = e;
    if (c->err != LZ_OK) return r;
    n = lz2_get(a, e);
    if (n == NULL) { c->err = LZ_E_BAD_REF; return r; }

    /* P5: within an Ind's tables, its self-occurrences must point at the new
     * rebuilt Ind handle (otherwise an instantiated recursive constructor
     * would still mention the template with free level parameters). */
    if (n->tag == (uint8_t)LZ2_T_IND && c->self_from != LZ2_TERM_NONE &&
        e == c->self_from) {
        r.has_result = 1;
        r.out = c->self_to;
        return r;
    }

    if (n->tag == (uint8_t)LZ2_T_SORT) {
        lz2_lvl oldlv = 0u, newlv = 0u;
        int has = 0;
        lz2_err x;
        if (lz2_try_sort_level(a, e, &oldlv) != LZ_OK) {
            c->err = LZ_E_BAD_REF;
            return r;
        }
        x = lz2_level_has_param(a, oldlv, &has);
        if (x != LZ_OK) { c->err = x; return r; }
        if (!has) return r;
        x = lz2_level_subst_params(c->a, oldlv, c->args, c->nargs, &newlv);
        if (x != LZ_OK) { c->err = x; return r; }
        if (newlv == oldlv) return r;
        {
            lz2_term nt = LZ2_TERM_NONE;
            x = lz2_sort(c->a, newlv, &nt);
            if (x != LZ_OK) { c->err = x; return r; }
            r.has_result = 1;
            r.out = nt;
        }
        return r;
    }
    if (n->tag == (uint8_t)LZ2_T_CONST &&
        (n->flags & (uint8_t)LZ2_F_CONST_LVLS) != 0u) {
        uint32_t cnt = 0u, i;
        lz2_lvl newargs[LZ2_MAX_STRUCT_DEPTH];
        lz2_lscope broad;
        int changed = 0;
        lz2_err x = const_levels_count(a, e, &cnt, NULL);
        if (x != LZ_OK) { c->err = x; return r; }
        if (cnt == 0u) return r;
        if (cnt > (uint32_t)LZ2_MAX_STRUCT_DEPTH) {
            c->err = LZ_E_ARENA_FULL;
            return r;
        }
        for (i = 0u; i < cnt; i += 1u) {
            lz2_lvl lv = 0u, nv = 0u;
            int has = 0;
            if (lz2_const_level_get(a, e, i, &lv) != LZ_OK) {
                c->err = LZ_E_BAD_REF;
                return r;
            }
            x = lz2_level_has_param(a, lv, &has);
            if (x != LZ_OK) { c->err = x; return r; }
            if (has) {
                x = lz2_level_subst_params(c->a, lv, c->args, c->nargs, &nv);
                if (x != LZ_OK) { c->err = x; return r; }
                if (nv != lv) changed = 1;
                newargs[i] = nv;
            } else {
                newargs[i] = lv;
            }
        }
        if (!changed) return r;
        broad.n_params = 0xFFFFFFFFu;
        {
            lz2_term nt = LZ2_TERM_NONE;
            x = lz2_const_lvls(c->a, broad, n->a, newargs, cnt, &nt);
            if (x != LZ_OK) { c->err = x; return r; }
            r.has_result = 1;
            r.out = nt;
        }
    }
    return r;
}

/* P5: instantiate a root Ind template while rebuilding its tables with self
 * occurrences redirected to the new Ind handle.  The generic rw_ind leaves
 * table elements that mention the old Ind untouched (to avoid cycles), so
 * level instantiation needs this explicit one-level backfill. */
static lz2_err inst_ind_levels(lz2_arena *a, lz2_lvl_ws *ws,
                               lz2_term old_ind, const lz2_lvl *args,
                               uint32_t nargs, lz2_lscope scope,
                               lz2_term *out)
{
    lz2_table tin[3], tout[3];
    uint32_t len[3], s, j;
    lz2_term arity = LZ2_TERM_NONE, narity = LZ2_TERM_NONE;
    lz2_term newind = LZ2_TERM_NONE;
    lz2_err e;

    e = lz2_try_ind_params(a, old_ind, &tin[0]);
    if (e != LZ_OK) return e;
    e = lz2_try_ind_indices(a, old_ind, &tin[1]);
    if (e != LZ_OK) return e;
    e = lz2_try_ind_ctors(a, old_ind, &tin[2]);
    if (e != LZ_OK) return e;
    e = lz2_try_ind_arity(a, old_ind, &arity);
    if (e != LZ_OK) return e;

    narity = arity;
    if (arity != LZ2_TERM_NONE) {
        e = lz2_term_instantiate_levels(a, ws, arity, args, nargs, scope,
                                        &narity);
        if (e != LZ_OK) return e;
    }

    /* params / indices must be strictly older than the new Ind node. */
    for (s = 0u; s < 2u; s += 1u) {
        e = lz2_table_len_ex(a, tin[s], &len[s]);
        if (e != LZ_OK) return e;
        e = lz2_table_new(a, &tout[s]);
        if (e != LZ_OK) return e;
        for (j = 0u; j < len[s]; j += 1u) {
            uint32_t v = 0u;
            lz2_term nv = LZ2_TERM_NONE;
            inst_lvl_ctx ctx;
            if (lz2_table_get(a, tin[s], j, &v) != LZ_OK) return LZ_E_BAD_REF;
            ctx.a = a;
            ctx.args = args;
            ctx.nargs = nargs;
            ctx.err = LZ_OK;
            ctx.self_from = LZ2_TERM_NONE;
            ctx.self_to = LZ2_TERM_NONE;
            e = lz2_rewrite(a, (lz2_term)v, inst_lvl_cb, &ctx, &nv);
            if (ctx.err != LZ_OK) return ctx.err;
            if (e != LZ_OK) return e;
            if (lz2_struct_eq(a, nv, (lz2_term)v)) nv = (lz2_term)v;
            if (lz2_fill(a, &tout[s], (uint32_t)nv) != LZ_OK) {
                return LZ_E_ARENA_FULL;
            }
        }
    }

    if (arity != LZ2_TERM_NONE) {
        e = lz2_ind_decl_begin(a, narity, &newind);
        if (e != LZ_OK) return e;
    } else {
        e = lz2_ind_begin(a, &newind);
        if (e != LZ_OK) return e;
    }

    /* Constructor templates may mention the old Ind handle (recursion). */
    {
        s = 2u;
        e = lz2_table_len_ex(a, tin[2], &len[2]);
        if (e != LZ_OK) return e;
        e = lz2_table_new(a, &tout[2]);
        if (e != LZ_OK) return e;
        for (j = 0u; j < len[2]; j += 1u) {
            uint32_t v = 0u;
            lz2_term nv = LZ2_TERM_NONE;
            if (lz2_table_get(a, tin[2], j, &v) != LZ_OK) return LZ_E_BAD_REF;
            if ((lz2_term)v == old_ind) {
                nv = newind;
            } else {
                inst_lvl_ctx ctx;
                ctx.a = a;
                ctx.args = args;
                ctx.nargs = nargs;
                ctx.err = LZ_OK;
                ctx.self_from = old_ind;
                ctx.self_to = newind;
                e = lz2_rewrite(a, (lz2_term)v, inst_lvl_cb, &ctx, &nv);
                if (ctx.err != LZ_OK) return ctx.err;
                if (e != LZ_OK) return e;
                if (lz2_struct_eq(a, nv, (lz2_term)v)) nv = (lz2_term)v;
            }
            if (lz2_fill(a, &tout[2], (uint32_t)nv) != LZ_OK) {
                return LZ_E_ARENA_FULL;
            }
        }
    }
    e = lz2_ind_set_tables(a, newind, tout[0], tout[1], tout[2]);
    if (e != LZ_OK) return e;
    *out = newind;
    return LZ_OK;
}

lz2_err lz2_term_instantiate_levels(lz2_arena *a, lz2_lvl_ws *ws,
                                    lz2_term tmpl,
                                    const lz2_lvl *args, uint32_t nargs,
                                    lz2_lscope tmpl_scope,
                                    lz2_term *out)
{
    int has = 0;
    lz2_err e;
    inst_lvl_ctx ctx;
    lz2_term res = LZ2_TERM_NONE;

    (void)ws;
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    if (nargs != 0u && args == NULL) return LZ_E_INTERNAL;
    if (nargs != tmpl_scope.n_params) return LZ_E_BAD_REF;
    if (lz2_get(a, tmpl) == NULL) return LZ_E_BAD_REF;
    for (uint32_t i = 0u; i < nargs; i += 1u) {
        lz2_lvl chk = 0u;
        e = lz2_level_max_ex(a, args[i], 0u, &chk);
        if (e != LZ_OK) return e;
    }
    e = term_level_param_scan(a, tmpl, &has);
    if (e != LZ_OK) return e;
    if (!has) { *out = tmpl; return LZ_OK; }

    {
        const struct lz2_tnode *tn = lz2_get(a, tmpl);
        if (tn != NULL && tn->tag == (uint8_t)LZ2_T_IND) {
            return inst_ind_levels(a, ws, tmpl, args, nargs, tmpl_scope, out);
        }
    }

    ctx.a = a;
    ctx.args = args;
    ctx.nargs = nargs;
    ctx.err = LZ_OK;
    ctx.self_from = LZ2_TERM_NONE;
    ctx.self_to = LZ2_TERM_NONE;
    e = lz2_rewrite(a, tmpl, inst_lvl_cb, &ctx, &res);
    if (ctx.err != LZ_OK) return ctx.err;
    if (e != LZ_OK) return e;
    *out = res;
    return LZ_OK;
}

lz2_err lz2_pi(lz2_arena *a, lz2_term dom, lz2_term cod, uint32_t name,
               lz2_term *out) {
    /* `a == NULL` 与 `out == NULL` 返回同一个错误码：若 `a` 为空时先进入
     * `valid_term`，本函数会返回 `LZ_E_BAD_REF`，与其它构造子的
     * `LZ_E_INTERNAL` 不一致。 */
    if (a == NULL) return LZ_E_INTERNAL;

    /* `out == NULL` 在分配之前拒绝：否则先分配节点、再丢弃句柄、仍返回
     * `LZ_OK`，该节点永久留在 arena 中且不可达。 */
    if (out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e;
    if (!valid_term(a, dom) || !valid_term(a, cod)) return LZ_E_BAD_REF;
    e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_PI;
    n->flags = 0u;
    {
        /* 域的索引不变；体的自由索引提升到本节点时减 1（多一层 binder） */
        const struct lz2_tnode *nd = lz2_get(a, dom);
        const struct lz2_tnode *nb = lz2_get(a, cod);

        n->free_min = fm_min(nd != NULL ? nd->free_min : 0u,
                             fm_under_binder(nb != NULL ? nb->free_min : 0u));
    }   /* 未知 ⇒ 保守（用处必须退回遍历） */
    n->a = dom;
    n->b = cod;
    n->c = name;
    n->d = 0u;      /* 非 Ind ⇒ 0 */
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_lam(lz2_arena *a, lz2_term dom, lz2_term bod, uint32_t name,
                lz2_term *out) {
    /* `a == NULL` 与 `out == NULL` 返回同一个错误码：若 `a` 为空时先进入
     * `valid_term`，本函数会返回 `LZ_E_BAD_REF`，与其它构造子的
     * `LZ_E_INTERNAL` 不一致。 */
    if (a == NULL) return LZ_E_INTERNAL;

    /* `out == NULL` 在分配之前拒绝：否则先分配节点、再丢弃句柄、仍返回
     * `LZ_OK`，该节点永久留在 arena 中且不可达。 */
    if (out == NULL) return LZ_E_INTERNAL;

    struct lz2_tnode *n;
    lz2_err e;
    if (!valid_term(a, dom) || !valid_term(a, bod)) return LZ_E_BAD_REF;
    e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)LZ2_T_LAM;
    n->flags = 0u;
    {
        /* 域的索引不变；体的自由索引提升到本节点时减 1（多一层 binder） */
        const struct lz2_tnode *nd = lz2_get(a, dom);
        const struct lz2_tnode *nb = lz2_get(a, bod);

        n->free_min = fm_min(nd != NULL ? nd->free_min : 0u,
                             fm_under_binder(nb != NULL ? nb->free_min : 0u));
    }   /* 未知 ⇒ 保守（用处必须退回遍历） */
    n->a = dom;
    n->b = bod;
    n->c = name;
    n->d = 0u;      /* 非 Ind ⇒ 0 */
    if (out) *out = a->nterms;
    return LZ_OK;
}

lz2_err lz2_app(lz2_arena *a, lz2_term fn, lz2_term arg, lz2_term *out) {
    /* `a == NULL` 与 `out == NULL` 返回同一个错误码：若 `a` 为空时先进入
     * `valid_term`，本函数会返回 `LZ_E_BAD_REF`，与其它构造子的
     * `LZ_E_INTERNAL` 不一致。 */
    if (a == NULL) return LZ_E_INTERNAL;

    /* `out == NULL` 在分配之前拒绝：否则先分配节点、再丢弃句柄、仍返回
     * `LZ_OK`，该节点永久留在 arena 中且不可达。 */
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
    n->d = 0u;      /* 非 Ind ⇒ 0 */
    if (out) *out = a->nterms;
    return LZ_OK;
}

/* ------------------------------------------------------------------ */
/* Ind / Construct / Case / Fix / LetIn                               */
/* ------------------------------------------------------------------ */
/* 这些构造子共享前置检查。
 *
 * 它们的差别只有：哪些参数是项、哪些是表、表头节点有几个字段；判定逻辑
 * 相同。因此 `table_pre_ok` 负责"句柄有效且严格先于本节点"，`mk_hdr`
 * 负责写表头。
 *
 * "严格先于本节点"在构造时判，而不是只留给 `lz2_arena_invariant`：后者是
 * 事后的全量检查（O(n)），只适合测试与审计。构造时判才是前置条件，违例在
 * 发生的那个调用上返回 `LZ_E_BAD_REF`，调用者得到的是"建表顺序错了"；
 * 否则错误会推迟到日后某次 invariant 检查，报成 `LZ_E_INTERNAL`。
 */

/* 表中每个元素都必须严格先于本节点句柄；空表（`head == 0`）恒通过。
 *
 * `allow_self` 放开"表元 == self"，但只放开相等，不放开前向引用：
 * `v > self` 仍然拒绝。`self` 是当前最新分配的句柄，"等于 self"的表元
 * 只可能是 self 本身，因此新增的边只有自环。
 *
 * 当前没有调用者传 1：需要接受自环的 `ctors` 走 `table_ok_any`，
 * `params` / `indices` 仍走严格模式。 */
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

/* 严格模式：表元必须严格先于 self，不允许自引用。 */
static lz2_err table_pre_ok(const lz2_arena *a, lz2_table t, lz2_term self) {
    return table_pre_ok_ex(a, t, self, 0);
}

/*  只检查"表元是有效项句柄"，不检查次序。
 *
 * 递归归纳的构造子类型必然分配在 `Ind` 之后：`S : Pi(Nat, Nat)` 的 `Pi`
 * 节点必须在 `ind_begin` 之后建，句柄恒 `> ind`，旧规则（`>= ind` 或
 * `> ind`）必然拒绝。若不放开次序，递归归纳类型无法构造。
 *
 * 无环性不再由本函数保证，而由调用方的遍历纪律承担：`Ind` 是根（三张表
 * 从它出发）；遍历 `ctors` 的实现必须以步数预算或 visited 集合避免自环，
 * `lz2_struct_eq` / `lz2_struct_eq_slow` 的步数预算属于此类。
 *
 * 只对 `ctors` 放开；`params` / `indices` 仍走 `table_pre_ok`（严格）。
 * 循环参数或索引类型在 `params` / `indices` 中出现自己是病态。 */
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
                      uint32_t fc, uint32_t fd, lz2_term *out) {
    struct lz2_tnode *n;
    lz2_err e = alloc_node(a, &n);
    if (e != LZ_OK) return e;
    n->tag = (uint8_t)tag;
    n->flags = (uint8_t)LZ2_F_HDR;
    n->free_min = 0u;   /* 未知 ⇒ 保守（用处必须退回遍历） */
    n->a = fa;
    n->b = fb;
    n->c = fc;
    /*  `fd` 是 `Ind` 的 arity；其余四个表头 tag 一律传 0。
     *
     *  `alloc_node` 不清零 ⇒ 这一行是"其他 tag 的 d == 0"这条不变量的**唯一**
     *  来源。传参形式比"分配后按 tag 补写"强：新增调用者必须显式给出 `fd`，
     *  漏给会在编译期被 `-Werror` 之外的坐标发现（参数个数不符），而不是
     *  在运行时读到一个旧节点留下的 d。 */
    n->d = fd;
    if (out) *out = a->nterms;
    return LZ_OK;
}

/* arity 的前置条件：`NONE` 或**严格先于本节点**的合法项句柄。
 *
 *  `arity >= a->nterms + 1` 是"本节点将得到的句柄"；等价于禁止前向/自引用。
 *  两个入口（`ind_build` 与 `lz2_ind_decl_begin`）共用这一份判定。 */
static lz2_err arity_pre_ok(const lz2_arena *a, lz2_term arity) {
    if (arity == LZ2_TERM_NONE) return LZ_OK;
    if (!valid_term(a, arity)) return LZ_E_BAD_REF;
    if (arity >= a->nterms + 1u) return LZ_E_BAD_REF;
    return LZ_OK;
}

/* `lz2_ind` 与 `lz2_ind_decl` 的公共实现：两者的**唯一**差别是 `arity`。
 *
 * 若各写一遍，三张表的"先检查、后分配"（失败时 arena 里不留孤儿表头）会在两份
 * 代码里各自演化 —— 其中一份迟早会先分配再检查。 */
static lz2_err ind_build(lz2_arena *a, lz2_term arity, lz2_table params,
                         lz2_table indices, lz2_table ctors, lz2_term *out) {
    lz2_err e;

    if (a == NULL) return LZ_E_INTERNAL;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;

    /*  `ctors` **不再**要求非空：标准 CIC 的 `Inductive Empty : Type :=` 合法。
     *
     *  空 `ctors` 与 `lz2_ind_begin` 的半成品同形，区分它们的事实是 **arity**
     *  （`lz2_ind_wellformed` / `arena_invariant` 用这一条，不看本函数）。
     *  本函数只回答"形状能不能建"：地址与句柄都合法就建出来。
     *
     *  没有 `ctors` 长度检查了：表链的合法性（坏句柄 / 环）由下面的
     *  `table_pre_ok` 逐元判定，重复数一次长度只会多一个可以不同步的量。 */

    /*  三张表的元素都必须先于本节点。
     *  先检查、后分配节点：若先分配再检查，失败时 arena 里会留下一个孤儿
     *  表头（arena 不回收）。它不破坏正确性，但会使 `nterms` 与"构造成功的
     *  次数"不一致，测试难以断言。检查用 `a->nterms + 1u`（本节点将得到的
     *  句柄）。 */
    e = table_pre_ok(a, params, a->nterms + 1u);
    if (e != LZ_OK) return e;
    e = table_pre_ok(a, indices, a->nterms + 1u);
    if (e != LZ_OK) return e;
    e = table_pre_ok(a, ctors, a->nterms + 1u);
    if (e != LZ_OK) return e;

    /*  arity 与表元同一条不变量：**严格先于本节点**。
     *
     *  不在这里判"它的共域是不是 Sort"：那是判定层的事（`infer` 需要时用
     *  `lz2_whnf_typing` + `try_sort_level` 取层级）。构造器判形状，判定层判
     *  语义 —— 与 `lz2_ind` 不判签名形状、正性同一条分界。 */
    e = arity_pre_ok(a, arity);
    if (e != LZ_OK) return e;

    return mk_hdr(a, LZ2_T_IND, params.head, indices.head, ctors.head,
                  (uint32_t)arity, out);
}

lz2_err lz2_ind(lz2_arena *a, lz2_table params, lz2_table indices,
                lz2_table ctors, lz2_term *out) {
    /* "未声明 arity"：与 CIC 扩展之前的语义逐位相同（`d == LZ2_TERM_NONE`）。 */
    return ind_build(a, LZ2_TERM_NONE, params, indices, ctors, out);
}

lz2_err lz2_ind_decl(lz2_arena *a, lz2_term arity, lz2_table params,
                     lz2_table indices, lz2_table ctors, lz2_term *out) {
    return ind_build(a, arity, params, indices, ctors, out);
}

lz2_err lz2_construct(lz2_arena *a, lz2_term ind, uint32_t idx,
                      lz2_table args, lz2_term *out) {
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (!valid_term(a, ind)) return LZ_E_BAD_REF;

    e = table_pre_ok(a, args, a->nterms + 1u);
    if (e != LZ_OK) return e;

    /*  `idx` 的合法性（`idx < ctors 长度`）不在这里判：
     *   `ind` 可以是 `Const`（对象层引用），内核在这一层查不到构造子表。
     *   强行判会逼着调用者先解析对象层，而那是 infer 的职责。
     *   因此构造器只存下标，越界由 infer 拒绝。 */
    return mk_hdr(a, LZ2_T_CONSTRUCT, ind, idx, args.head, 0u, out);
}

lz2_err lz2_case(lz2_arena *a, lz2_term motive, lz2_term scrut,
                 lz2_table branches, lz2_term *out) {
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    if (!valid_term(a, motive) || !valid_term(a, scrut)) return LZ_E_BAD_REF;

    e = table_pre_ok(a, branches, a->nterms + 1u);
    if (e != LZ_OK) return e;

    /* `branches` 可以为空：CIC 的消去子对零构造子的归纳类型本来就没有
     * 分支。长度与构造子数的一致性由 infer 判。 */
    return mk_hdr(a, LZ2_T_CASE, motive, scrut, branches.head, 0u, out);
}

lz2_err lz2_fix(lz2_arena *a, lz2_table refs, lz2_term *out) {
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;

    /* 长度必须恰为 5（`Fix(A, R, wf, P, F)`）。
     * 多了表示调用者塞入了别的东西；少了表示这不是 `Fix`。两者都拒绝，
     * 不截断、不补默认：补默认会让 `wf` 变成"空的证明"，即静默降级。
     * 用 `_ex` 版本：坏链必须报 `BAD_REF`，而不是"数出 4 个 ⇒ 长度不对"。 */
    {
        uint32_t n = 0u;
        e = lz2_table_len_ex(a, refs, &n);
        if (e != LZ_OK) return e;
        if (n != (uint32_t)LZ2_FIX_NFIELDS) return LZ_E_BAD_REF;
    }
    e = table_pre_ok(a, refs, a->nterms + 1u);
    if (e != LZ_OK) return e;

    /* `refs[LZ2_FIX_R]` 与 `refs[LZ2_FIX_WF]` 必须成对：
     *   · 都是 `LZ2_TERM_NONE`（AUTO 档，`Fix` 不计算），或
     *   · 都是真实项（完整档，`wf` 由调用者提供）。
     * 单边哨兵返回 `LZ_E_BAD_REF`，坏形状不进入 arena。
     *
     * 为什么在构造时拒绝而不是留到 infer：若 AUTO 档的 `R` 填一个看起来
     * 像 subterm 的项、而 `wf` 填哨兵，`Fix` 的类型里就出现了这个 `R`，
     * 而 `F` 的归纳假设 `∀y, R y x → P y` 是关于这个 `R` 的。若 `R` 是
     * 假项，`F` 的类型就是错的，而本模块不检查 `F` 的类型，假定理可以
     * 通过。在构造时拒绝更强：坏形状根本进不了 arena。
     *
     * 为什么用 `lz2_table_get` 而不是走一次链直接读第 1 / 2 个：
     * `lz2_table_get` 是唯一的行表读法，内含越界与坏链判定。这里不复刻
     * 那套判定，否则就是第二份真相。`refs` 长度已在上一段校验恰为 5，
     * 下标 1 / 2 一定在范围内；那两条 `!= LZ_OK` 仍然照写：让 `refs` 的
     * 前提只依赖上一次校验，等于让本段的正确性靠一个离得很远的不变量维持。
     *
     * 这里判的是哨兵（`LZ2_TERM_NONE`），不是"是否合法句柄"：0 是"未填"
     * 的唯一标记，任何非 0 值都是"真实项"的声明，其类型由 infer 检查。
     * 本段只拒绝形状上的自相矛盾，不假装知道更多。 */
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

    /* `b` 与 `c` 留 0：`Fix` 的 5 个字段全在 `refs` 表里（`a` 是表头）。
     *
     * 不把 `R` / `P` 冗余进 `b` / `c`：冗余副本必须与 `refs[1]` / `refs[3]`
     * 永远一致，而 arena 不可变只是当前的性质；靠不变性维持的冗余会成为
     * 第二份真相。`refs` 只有 5 个元素，`lz2_try_fix_r` 走一次链即可取到，
     * 用 O(5) 的读取换取少一条不变量。 */
    return mk_hdr(a, LZ2_T_FIX, refs.head, 0u, 0u, 0u, out);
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
    /* `LetIn` 不带 `LZ2_F_HDR`：它没有表（3 个字段正好）。
     * "表头"标志的真实含义是"该节点有表"，它同时是
     * `lz2_arena_invariant` 决定是否走表检查的开关。 */
    n->flags = (uint8_t)LZ2_F_NONE;
    n->free_min = 0u;   /* 未知 ⇒ 保守（用处必须退回遍历） */
    n->a = ty;
    n->b = val;
    n->c = bod;
    n->d = 0u;      /* 非 Ind ⇒ 0 */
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

lz2_lvl lz2_sort_level(const lz2_arena *a, lz2_term t) {
    const struct lz2_tnode *n = lz2_get(a, t);
    if (n == NULL || n->tag != (uint8_t)LZ2_T_SORT) return 0u;
    if ((n->flags & (uint8_t)LZ2_F_SORT_LVL) != 0u) {
        return LZ2_LVL_MAKE_HANDLE(n->a);
    }
    return (lz2_lvl)n->a;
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
/* `lz2_try_*`：失败必须显式                                           */
/* ------------------------------------------------------------------ */
/* 非 try 访问器在"类型不符"时静默返回 0 / `LZ2_TERM_NONE`，而这两个值都是
 * 合法值，调用者无法区分"这不是 `Var`"与"这是 `Var 0`"。
 *
 * 每个 try 版本先判句柄有效，再判构造子，任一不满足即返回
 * `LZ_E_BAD_REF`，绝不返回一个看起来合法的值。
 *
 * 用一个公共 helper 而不是 8 份实现：各版本只差"期望的 tag"与"取哪个
 * 字段"，那是参数，不是逻辑。 */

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

lz2_err lz2_try_sort_level(const lz2_arena *a, lz2_term t, lz2_lvl *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0u;
    e = node_of_tag(a, t, LZ2_T_SORT, &n);
    if (e != LZ_OK) return e;
    if (n->b != 0u || n->c != 0u || n->d != 0u) return LZ_E_BAD_REF;
    if ((n->flags & (uint8_t)LZ2_F_SORT_LVL) != 0u) {
        if (n->flags != (uint8_t)LZ2_F_SORT_LVL) return LZ_E_BAD_REF;
        if (n->a == 0u || a->levels == NULL || n->a > a->nlevels) {
            return LZ_E_BAD_REF;
        }
        *out = LZ2_LVL_MAKE_HANDLE(n->a);
    } else {
        if (n->flags != (uint8_t)LZ2_F_NONE) return LZ_E_BAD_REF;
        *out = (lz2_lvl)n->a;
    }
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
/* 新增构造子的访问器                                                  */
/* ------------------------------------------------------------------ */
/* 表字段的访问器不复用 `node_of_tag` 的输出约定。
 *
 * `node_of_tag` 只收一个 `uint32_t` 出参，而表字段要产出 `lz2_table`（三个
 * 字段）。为此给 `node_of_tag` 增加"取哪个字段"的枚举，会把"该字段是项
 * 还是表"这条类型信息从签名里抹掉。因此表访问器用 `node_of_tag` 取节点，
 * 再用 `lz2_table_view` 构造表视图。
 *
 * 失败时出参写什么：
 *   表：空表（`mark = SIZE_MAX`、`head = 0`、`owner = NULL`）。
 *      `mark = SIZE_MAX` 是必要的：用未初始化的表调用 `lz2_fill` 会返回
 *      `LZ_E_BAD_REF`，而 `{0, 0}` 恰好是一个合法空表（`mark = 0`），
 *      可能掩盖误用。
 *   标量：`LZ2_TERM_NONE` / `0u`。 */

/* 从已取到的表头造只读表视图（不分配，不校验链）。
 *
 * `mark` 取 `a->ntbl`：这是"这张表已被开出"的最紧证据。它不是为
 * `lz2_fill` 服务的（读者不应往别人的表里填），而是让 `lz2_fill` 对
 * "偷来的表"的检查在表视图上同样成立。
 *
 * 该函数是公开的，因为表视图的构造是一条契约，只应有一个实现：若某个
 * 副本把 `mark` 写成 0，`lz2_fill` 对偷来的表的防护会失效，而 `{0, 0}`
 * 恰好是合法空表，失效是静默的。
 *
 * 不分配、不校验：调用者必须先从节点里取到 `head`。表本身的坏链 / 越界由
 * `lz2_table_len_ex` / `lz2_table_get` 拒绝。 */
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

lz2_err lz2_try_ind_arity(const lz2_arena *a, lz2_term t, lz2_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    e = node_of_tag(a, t, LZ2_T_IND, &n);
    if (e != LZ_OK) return e;
    *out = (lz2_term)n->d;
    return LZ_OK;
}

lz2_err lz2_ind_is_indexed(const lz2_arena *a, lz2_term t, int *out) {
    const struct lz2_tnode *n;
    lz2_err e;
    if (out == NULL) return LZ_E_INTERNAL;
    *out = 0;
    e = node_of_tag(a, t, LZ2_T_IND, &n);
    if (e != LZ_OK) return e;
    /* `indices` 非空 ⇔ MANUAL 档。这是唯一的档位判据：存在第二个开关会使
     * AUTO 与 MANUAL 的判定分叉。 */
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

    /*  **"非空 ctors 或已声明 arity"**。
     *
     *  标准 CIC 允许 `Inductive Empty : Type :=`，所以空 ctors 本身不是缺陷。
     *  但空 ctors 的节点与 `lz2_ind_begin` 的半成品**在形状上不可区分**：
     *  三张表都是 0。区分它们的事实只有 arity —— 一份真正的声明说得出自己
     *  住哪个宇宙（`lz2_ind_decl`），半成品说不出（`d == NONE`）。
     *
     *  ⇒ 未声明 arity 的空 `Ind` 仍判 `BAD_REF`（它是半成品）；声明了 arity
     *  的空 `Ind` 判 OK（它是 `Empty`）。这不是"多一条规则"，而是零构造子
     *  放宽之后唯一还成立的区分方式。 */
    if (n->c == 0u && n->d == 0u) return LZ_E_BAD_REF;

    /* 每张表的元素都必须先于本节点。`params` / `indices` 要求严格先于；
     * `ctors` 只要求元素是有效项句柄，不查次序（与 `lz2_ind_set_tables`、
     * `lz2_arena_invariant` 同一规则）。 */
    heads[0] = n->a;
    heads[1] = n->b;
    heads[2] = n->c;
    for (i = 0u; i < 3u; i += 1u) {
        lz2_table tb = lz2_table_view(a, heads[i]);
        e = (i == 2u) ? table_ok_any(a, tb) : table_pre_ok(a, tb, t);
        if (e != LZ_OK) return e;
    }
    return LZ_OK;
}

/*  先分配一个三张表全空的 `Ind`，取得句柄。
 *
 * 此时它不满足 wellformed（`ctors` 为空，违反 `ctors` 非空这一条），
 * 判定层会拒绝它，因此半成品不会被当作已发布的类型。 */
lz2_err lz2_ind_begin(lz2_arena *a, lz2_term *out) {
    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    /* arity = NONE：回填路径**无法声明** arity（`term.h` 的 `lz2_ind_begin`
     * 说明）。因此回填出来的空 `Ind` 不是 `Empty`，而是一个半成品。 */
    return mk_hdr(a, LZ2_T_IND, 0u, 0u, 0u, 0u, out);
}

lz2_err lz2_ind_decl_begin(lz2_arena *a, lz2_term arity, lz2_term *out) {
    lz2_err e;

    if (a == NULL || out == NULL) return LZ_E_INTERNAL;
    *out = LZ2_TERM_NONE;
    /* 与 `lz2_ind_begin` 逐位相同，**只多一个 arity**。
     *
     * 这是递归归纳唯一能带 arity 的路径：构造子的类型必须引用本节点，而
     * `lz2_ind_decl` 要求表元先于节点 ⇒ `Nat := Ind_decl(arity=Sort 1,
     * ctors=[Pi(Nat,Nat)])` 只能在节点已存在之后填表。 */
    e = arity_pre_ok(a, arity);
    if (e != LZ_OK) return e;
    return mk_hdr(a, LZ2_T_IND, 0u, 0u, 0u, (uint32_t)arity, out);
}

/*  填入三张表。前置条件：三张表都为空；否则返回 `LZ_E_BAD_REF`，
 * 即该操作不可重复执行。 */
lz2_err lz2_ind_set_tables(lz2_arena *a, lz2_term ind, lz2_table params,
                           lz2_table indices, lz2_table ctors) {
    struct lz2_tnode *n;
    const struct lz2_tnode *cn;
    lz2_err e;

    if (a == NULL) return LZ_E_INTERNAL;
    e = node_of_tag(a, ind, LZ2_T_IND, &cn);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    n = (struct lz2_tnode *)cn;          /* arena 可写；与 lz2_ind 同一手法 */
    /* 不可重复设：三张表中至少一张非空 ⇒ 已经填过。
     *
     *  **三张表全空的调用可以重复**。这是零构造子放宽的代价，且被写成事实而
     *  不是回避：空集写进空槽不改变任何字段，因此不存在可观察的"填过一次"
     *  记号；硬要造一个（新 flag 位）只为了拒绝一次幂等调用。判据
     *  `test_ind_backfill` 的 D4 现在断言这条（非空之后才锁死）。
     *
     *  半成品的区分不在这里：`lz2_ind_begin` 之后 arity 恒为 NONE，而
     *  `lz2_ind_wellformed` / `arena_invariant` 要求"ctors 非空 **或** 已声明
     *  arity" ⇒ 回填路径必须给出非空 ctors，否则节点仍是不完整声明。 */
    if (n->a != 0u || n->b != 0u || n->c != 0u) return LZ_E_BAD_REF;
    /*  `ctors` **允许为空**（`Inductive Empty : Type :=`）。因此这里不再拒绝
     *  空表 —— 拒绝它会把"零构造子"再次变成不可表示。
     *  但回填路径没有 arity 参数 ⇒ 空 ctors 的回填结果仍是不完整声明
     *  （`wellformed` 判 BAD_REF）。这一点写在 `term.h` 的 `lz2_ind_begin` 处。 */
    /* `params` / `indices` 的元素必须严格先于 `ind`；`ctors` 只检查元素是
     * 有效项句柄，不检查次序。
     *
     * 递归构造子的类型必然分配在 `Ind` 之后：`S : Pi(Nat, Nat)` 的 `Pi`
     * 节点必须在 `ind_begin` 之后建。若对 `ctors` 也要求先于本节点，递归
     * 归纳类型无法构造。
     *
     * `params` / `indices` 中出现自己则是循环参数类型，没有合法表示；
     * 因此这两张表仍按严格先于拒绝。
     *
     * 三处判定必须一致：本函数、`lz2_ind_wellformed`、`lz2_arena_invariant`；
     * 任一处放宽或收紧都会使自检互相矛盾。
     */
    e = table_pre_ok(a, params, ind);
    if (e != LZ_OK) return e;
    e = table_pre_ok(a, indices, ind);
    if (e != LZ_OK) return e;
    /* `ctors` 不查次序，理由见 `table_ok_any`。 */
    e = table_ok_any(a, ctors);
    if (e != LZ_OK) return e;
    n->a = params.head;
    n->b = indices.head;
    n->c = ctors.head;
    return LZ_OK;
}

/* Abandon a half-built `Ind` (see term.h).
 *
 * Both conditions are required:
 *   · all three tables are empty  => nobody has published it yet (else BAD_REF)
 *   · `ind == a->nterms`          => it is the last node (else a newer node
 *                                    exists, so the handle space is no longer
 *                                    a stack top => BAD_REF)
 * Neither condition holds for an already-published `Ind`, so this cannot
 * retract a live type. */
lz2_err lz2_ind_abort(lz2_arena *a, lz2_term ind) {
    struct lz2_tnode *n;
    const struct lz2_tnode *cn;
    lz2_err e;

    if (a == NULL) return LZ_E_INTERNAL;
    e = node_of_tag(a, ind, LZ2_T_IND, &cn);
    if (e != LZ_OK) return LZ_E_BAD_REF;
    /* 只能撤未填的；已填的是已发布的类型 */
    if (cn->a != 0u || cn->b != 0u || cn->c != 0u) return LZ_E_BAD_REF;
    /*  已声明 arity 的空 `Ind` 是**一条完整声明**（`Empty`），不是半成品。
     *  零构造子放宽之后，"三张表全空"不再等于"未发布" ⇒ 这一条是 abort
     *  不撤回合法 `Empty` 的唯一依据。 */
    if (cn->d != 0u) return LZ_E_BAD_REF;
    /* 必须是最后一个节点，因此不可能有人引用它。 */
    if ((uint32_t)ind != (uint32_t)a->nterms) return LZ_E_BAD_REF;
    n = (struct lz2_tnode *)cn;
    n->tag = 0u;
    n->flags = 0u;
    n->a = 0u;
    n->b = 0u;
    n->c = 0u;
    n->d = 0u;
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
    *out = n->b;      /* 0 是合法的构造子下标（第 0 个构造子）；
                       * 是否取到值由返回码 `LZ_OK` 判定。 */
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
 * 这里再判一次长度，虽然 `lz2_fix` 已经判过：arena 可被外部构造（测试可以
 * 直接写节点），越界读一个不存在的字段必须返回错误，而不能崩溃。 */
/*  两张表的逐元压栈，各走一遍链。
 *
 * 若改用 `for (k = 0; k < lx; k++) lz2_table_get(a, tx, k, &vx);`，由于
 * `lz2_table_get` 本身是 Θ(n)，整体会变成 Θ(n²)。对比两个含表节点的
 * 结构：n=8 快 4 倍、n=64 快 67 倍、n=200 快 208 倍（185 µs → 0.89 µs）。
 *
 * 顺序可以不同：`lz2_table_get` 的下标从尾数起，本函数从链头走。两侧同长，
 * 且对每个位置取相同下标的一对，等于关系不依赖比较顺序。
 *
 * 返回 1 表示压入 `len` 对；返回 0 表示链短于声称的长度（坏链）。
 * 调用者已经比较过两侧长度并做过 `lz2_rem_short`。 */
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
    /* 字段必须是项。`v == 0` 是"空位"，而 `lz2_fix` 已拒绝过它，所以这里
     * 只可能是被人为改坏的节点，用 `valid_term` 兜住。 */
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
/* 应用串                                                              */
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
        /*  `args` 为 NULL 且 `cap > 0` 时必须拒绝，不能解引用；其余前置
         * 条件（`overflow`、`fn`、`cap == 0`）已在上方判过。 */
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

/* 结构相等：按句柄递归比较整棵树，使用显式栈，不递归。
 *
 * 句柄是 arena 索引，两个结构相同但分别构造的项句柄不同，因此逐字段比较
 * 一层不是结构相等。绑定名（`Pi` / `Lam` 的 `c`）不参与比较：名字是描述，
 * 不是身份；`LetIn` 的 `c` 是体，参与比较。
 *
 * `undecided` 把"比出没比出来"从尺寸代理量改为"比较是否完成"：本函数只在
 * 真正因资源或无效输入而放弃的出口把它置 1，其余返回 0 的路径都表示确实
 * 比出了差异。
 *
 * 方向安全性：默认（不置位）表示真实差异，而漏标一个资源出口会把"判不了"
 * 说成"确定不等"，所以每个资源出口都必须置位。下面每一个 `EQ_UND()` 都
 * 对应一个真实的资源或无效输入出口。 */
#define EQ_UND() do { if (undecided != NULL) *undecided = 1; return 0; } while (0)

/* Structural equality of two levels: concrete numbers compare directly, two
 * handles compare their node trees (never the handle numbers), and a concrete
 * value is never structurally equal to a symbolic one.  Exhausting the small
 * stack reports "undecided" through `*undecided`, never "equal". */
#define LZ2_LEVEL_EQ_STACK (LZ2_MAX_STRUCT_DEPTH * 2u)
static int level_struct_eq(const lz2_arena *a, lz2_lvl x, lz2_lvl y,
                           int *undecided) {
    lz2_lvl sx[LZ2_LEVEL_EQ_STACK];
    lz2_lvl sy[LZ2_LEVEL_EQ_STACK];
    uint32_t sp = 0u;
    if (x == y) return 1;
    if (LZ2_LVL_IS_CONCRETE(x) || LZ2_LVL_IS_CONCRETE(y)) return 0;
    sx[sp] = x; sy[sp] = y; sp += 1u;
    while (sp > 0u) {
        lz2_lvl cx, cy;
        const struct lz2_lnode *nx;
        const struct lz2_lnode *ny;
        sp -= 1u;
        cx = sx[sp]; cy = sy[sp];
        if (cx == cy) continue;
        if (LZ2_LVL_IS_CONCRETE(cx) || LZ2_LVL_IS_CONCRETE(cy)) return 0;
        if (!LZ2_LVL_IS_HANDLE(cx) || !LZ2_LVL_IS_HANDLE(cy)) {
            if (undecided != NULL) *undecided = 1;
            return 0;
        }
        if (a == NULL || LZ2_LVL_HANDLE(cx) == 0u ||
            LZ2_LVL_HANDLE(cx) > a->nlevels ||
            LZ2_LVL_HANDLE(cy) == 0u || LZ2_LVL_HANDLE(cy) > a->nlevels) {
            if (undecided != NULL) *undecided = 1;
            return 0;
        }
        nx = &a->levels[LZ2_LVL_HANDLE(cx) - 1u];
        ny = &a->levels[LZ2_LVL_HANDLE(cy) - 1u];
        if (nx->tag != ny->tag) return 0;
        switch ((lz2_lv_tag)nx->tag) {
            case LZ2_LV_ZERO:
                break;
            case LZ2_LV_PARAM:
                if (nx->a != ny->a) return 0;
                break;
            case LZ2_LV_SUCC:
                if (nx->b != ny->b) return 0;
                if ((nx->a == ny->a)) break;
                if (sp >= (uint32_t)LZ2_LEVEL_EQ_STACK) {
                    if (undecided != NULL) *undecided = 1;
                    return 0;
                }
                sx[sp] = nx->a; sy[sp] = ny->a; sp += 1u;
                break;
            case LZ2_LV_MAX:
            case LZ2_LV_IMAX:
                if (sp + 2u > (uint32_t)LZ2_LEVEL_EQ_STACK) {
                    if (undecided != NULL) *undecided = 1;
                    return 0;
                }
                sx[sp] = nx->a; sy[sp] = ny->a; sp += 1u;
                sx[sp] = nx->b; sy[sp] = ny->b; sp += 1u;
                break;
            case LZ2_LV_TAG_COUNT:
                if (undecided != NULL) *undecided = 1;
                return 0;
        }
    }
    return 1;
}

static int level_list_struct_eq(const lz2_arena *a, uint32_t hx, uint32_t hy,
                                int *undecided) {
    while (hx != 0u || hy != 0u) {
        lz2_lvl lx = 0u, ly = 0u;
        uint32_t nxh = 0u, nyh = 0u;
        if (hx == 0u || hy == 0u) return 0;
        if (lz2_lvlist_get(a, hx, &lx, &nxh) != LZ_OK ||
            lz2_lvlist_get(a, hy, &ly, &nyh) != LZ_OK) {
            if (undecided != NULL) *undecided = 1;
            return 0;
        }
        if (!level_struct_eq(a, lx, ly, undecided)) return 0;
        hx = nxh; hy = nyh;
    }
    return 1;
}

int lz2_level_hash(const lz2_arena *a, lz2_lvl l, uint32_t *out) {
    struct lh_item { uint8_t close; lz2_lvl v; };
    struct lh_item stk[LZ2_MAX_STRUCT_DEPTH * 4u];
    uint32_t sp = 0u;
    uint32_t h = 0x811C9DC5u;
    if (out == NULL) return 0;
    *out = 0u;
    stk[sp].close = 0u; stk[sp].v = l; sp += 1u;
    while (sp > 0u) {
        struct lh_item it = stk[--sp];
        if (it.close != 0u) {
            h ^= 0x9E3779B1u;
            h *= 0x01000193u;
            continue;
        }
        if (LZ2_LVL_IS_CONCRETE(it.v)) {
            h ^= 0xA1u;
            h *= 0x01000193u;
            h ^= (uint32_t)it.v;
            h *= 0x01000193u;
            continue;
        }
        if (!LZ2_LVL_IS_HANDLE(it.v)) return 0;
        if (a == NULL || LZ2_LVL_HANDLE(it.v) == 0u ||
            LZ2_LVL_HANDLE(it.v) > a->nlevels || a->levels == NULL) {
            return 0;
        }
        {
            const struct lz2_lnode *n = &a->levels[LZ2_LVL_HANDLE(it.v) - 1u];
            if ((unsigned)n->tag >= (unsigned)LZ2_LV_TAG_COUNT) return 0;
            h ^= (uint32_t)n->tag * 0x9E3779B1u;
            h *= 0x01000193u;
            switch ((lz2_lv_tag)n->tag) {
                case LZ2_LV_ZERO:
                    break;
                case LZ2_LV_PARAM:
                    h ^= (uint32_t)n->a;
                    h *= 0x01000193u;
                    break;
                case LZ2_LV_SUCC:
                    if (!LZ2_LVL_IS_CONCRETE(n->b)) return 0;
                    h ^= (uint32_t)n->b;
                    h *= 0x01000193u;
                    if (sp >= (uint32_t)(sizeof stk / sizeof stk[0])) return 0;
                    stk[sp].close = 0u; stk[sp].v = n->a; sp += 1u;
                    break;
                case LZ2_LV_MAX:
                case LZ2_LV_IMAX:
                    if (sp + 3u > (uint32_t)(sizeof stk / sizeof stk[0])) {
                        return 0;
                    }
                    stk[sp].close = 1u; stk[sp].v = 0u; sp += 1u;
                    stk[sp].close = 0u; stk[sp].v = n->b; sp += 1u;
                    stk[sp].close = 0u; stk[sp].v = n->a; sp += 1u;
                    break;
                case LZ2_LV_TAG_COUNT:
                    return 0;
            }
        }
    }
    *out = h;
    return 1;
}

static int struct_eq_core(const lz2_arena *a, lz2_term x, lz2_term y, int *undecided) {
    /* 两张栈共用一个容量上限 `LZ2_MAX_TERM_STR_CAP`。本函数与
     * `lz2_struct_eq_slow` 是对拍关系，容量必须同源；否则"快慢不一致"
     * 会因容量差异而假红或假绿，而不是因为语义差异。 */
    lz2_term sx[LZ2_MAX_TERM_STR_CAP];
    lz2_term sy[LZ2_MAX_TERM_STR_CAP];
    const uint32_t cap = (uint32_t)LZ2_MAX_TERM_STR_CAP;
    uint32_t sp = 0u;
    /*  步数预算独立于 `sp`。
     *
     * 以 `sp` 为量的上限依赖每轮的净入栈量：若某种自引用结构使比较长期
     * 不产生净增长，`sp` 不会逼近上限，比较无法终止。`steps` 每次迭代
     * 递增，因此无论栈如何变化，比较都在 `cap * 8` 步内结束。
     *
     * 耗尽时返回 0（不相等）：消费方因此少证一步，只会漏判相等，
     * 不会误判相等。 */
    uint32_t steps = 0u;

    /*  有效性必须先于 identity。
     *
     * 若把 `x == y` 放在最前面，`struct_eq(a, NONE, NONE)`、越界句柄以及
     * `a == NULL` 时都会得到相等。这是假相等，是引擎里最危险的方向。
     * 慢版必须使用同一个前置序列：NULL → 零/越界 → identity；顺序不同时，
     * 两版对同一输入可能给出相反答案，对拍判据失效。
     */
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

        /*  步数预算，独立于 `sp`（见上面的长注释）。`cap * 8` 而不是
         * `cap`：平衡比较可能比 1:1 更深（例如表对表的展开），给 8 倍
         * 余量；而对环来说 8 倍仍然是有限的。 */
        steps += 1u;
        if (steps > cap * 8u) EQ_UND();

        sp -= 1u;
        cx = sx[sp];
        cy = sy[sp];

        if (cx == cy) continue;      /* 同一句柄 ⇒ 必然相等 */

        nx = lz2_get(a, cx);
        ny = lz2_get(a, cy);
        if (nx == NULL || ny == NULL) EQ_UND();
        /* 判空顺序与慢版逐字对齐。两版的检查顺序不同时，槽容量一旦不同就
         * 可能在"坏句柄 + 容量边界"上给出不同答案，对拍就会变成对实现细节
         * 的断言，而不是对语义的断言。 */
        if (nx->tag != ny->tag) return 0;

        switch ((lz2_tag)nx->tag) {
            case LZ2_T_SORT:
                if (nx->flags != ny->flags) return 0;
                if ((nx->flags & (uint8_t)LZ2_F_SORT_LVL) != 0u) {
                    if (!level_struct_eq(a, LZ2_LVL_MAKE_HANDLE(nx->a),
                                         LZ2_LVL_MAKE_HANDLE(ny->a),
                                         undecided)) return 0;
                } else if (nx->a != ny->a) {
                    return 0;
                }
                break;
            case LZ2_T_VAR:
                if (nx->flags != ny->flags) return 0;
                if (nx->a != ny->a) return 0;
                break;
            case LZ2_T_CONST:
                if (nx->flags != ny->flags) return 0;
                if (nx->a != ny->a) return 0;
                if ((nx->flags & (uint8_t)LZ2_F_CONST_LVLS) != 0u) {
                    if (!level_list_struct_eq(a, nx->b, ny->b, undecided)) {
                        return 0;
                    }
                } else if (nx->b != ny->b || nx->c != ny->c) {
                    return 0;
                }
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
                /* 3 个子项（ty / val / bod）。`c` 是体而不是名字，因此参与
                 * 比较；这与 Pi / Lam 的 `c`（绑定名，不参与比较）不同。 */
                if (lz2_rem_short(sp, 3u, cap)) EQ_UND();
                sx[sp] = nx->a; sy[sp] = ny->a; sp += 1u;
                sx[sp] = nx->b; sy[sp] = ny->b; sp += 1u;
                sx[sp] = nx->c; sy[sp] = ny->c; sp += 1u;
                break;

            /* ---- 4 个带表的构造子 ----
             *
             * 这四个 tag 曾被一律判为不相等。那个方向并不保守：`conv` 用
             * `lz2_struct_eq` 作为"结构相等 ⇒ YES"的唯一闸门，它对 `Ind`
             * 恒返回 0，于是结构完全相同的两个 `Ind` 也拿不到 YES，落进
             * `conv` 的错误分支并返回 INC。问题不是新构造子判不了，而是
             * 结构相等从未被正确地询问。
             *
             * 现在的规则是逐字段比较，与 Pi / Lam / App / LetIn 相同：
             *
             *     Ind        a = params   b = indices  c = ctors   （三张表）
             *     Construct  a = 项       b = idx      c = args    （一项 + 标量 + 一张表）
             *     Case       a = motive   b = scrut    c = branches（两项 + 一张表）
             *     Fix        a = refs（5 元表）；b == c == 0
             *
             * 表按 `head` 句柄比较：表是单链表，由 `lz2_fill` 头插构造，
             * 两张表相等当且仅当链头相等且逐元相同。逐元压栈，而不是先比
             * 长度再比元素：后者要两次遍历，而本函数是快版。
             *
             * 槽预算：`Ind` 每层最多压 1(a) + 1(b) + 1(c) + 3×表长。
             * `cap = LZ2_MAX_TERM_STR_CAP`，`lz2_rem_short` 在空间不足时让
             * 整次比较返回 0（不相等），因此可达的失败路径是"表很长"或
             * "嵌套很深"。这是 `lz2_struct_eq` 本身的边界；`conv` 对未完成
             * 的比较返回 `INC(RESOURCE)`（经 `lz2_struct_eq_decided`），
             * 不把它当作确定不等。 */
            case LZ2_T_IND:
            {
                /* 三个字段都是表，压入 3 个表头并逐元展开 */
                lz2_table tx, ty;
                uint32_t lx = 0u;
                uint32_t ly = 0u;

                /*  **`d`（arity）参与比较**：两个归纳的构造子可以逐位相同而
                 *  arity 不同（`Nat : Sort 1` 与 `Nat' : Sort 2` 是不同类型）。
                 *  arity 是**一个项**，因此按项比较（入栈递归），不是按句柄：
                 *  两个结构相同的 arity 即使分配到不同句柄也相等
                 *  （`two : Ind_decl(Sort 1, …)` 两次应当相等）。
                 *  一侧 NONE、一侧有 arity ⇒ 两侧 d 不同（0 vs 句柄）⇒ 走这条
                 *  ⇒ 0 节点与有 arity 的节点**不**结构相等。 */
                if (nx->d != ny->d) {
                    if (lz2_rem_short(sp, 1u, cap)) EQ_UND();
                    sx[sp] = (lz2_term)nx->d; sy[sp] = (lz2_term)ny->d;
                    sp += 1u;
                }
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
                /* `Case`'s `a` and `b` are TERMS (motive and scrutinee), not
                 * table heads -- only `c` is a table. Comparing them as table
                 * heads made two structurally equal `Case` nodes compare
                 * UNEQUAL whenever their handles differed. */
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
                /* a = 项（归纳类型引用）、b = idx（标量，不是项）、c = args（表） */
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
                /* a = refs（5 元表）、b == c == 0（由 `arena_invariant` 保证）。
                 * `b` / `c` 是不变量而不是字段：它们不同说明树被写坏了，不是
                 * "两个 Fix 不同"。此时返回 0（不相等）而不是相等。 */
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

/*  `*decided = 0` 表示"本次没比完"（资源耗尽 / 无效输入）。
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
/* 快版本的独立重实现：用显式栈完整重走两棵树。
 * 与快版语义相同，但代码路径完全不同；两者不一致说明其中一版有缺陷。 */

int lz2_struct_eq_slow(const lz2_arena *a, lz2_term x, lz2_term y) {
    /* 栈容量与快版共用 `LZ2_MAX_TERM_STR_CAP`。
     *
     * 本函数是 `lz2_struct_eq` 的对拍慢版本，两者必须逐例同答案。若容量取
     * 与快版无关的字面量（例如 256），在结构深度被调大时，快版仍能比较，
     * 慢版会先耗尽容量并返回 0，两份实现因此分道扬镳，对拍失去意义。
     *
     * 超限方向与快版一致：返回 0（保守，不相等），不会造成假 YES。 */
    lz2_term stk_x[LZ2_MAX_TERM_STR_CAP];
    lz2_term stk_y[LZ2_MAX_TERM_STR_CAP];
    const uint32_t cap = (uint32_t)LZ2_MAX_TERM_STR_CAP;
    uint32_t sp = 0u;

    /* 与快版同一个空指针语义：`a == NULL` 时返回 0。若缺这一条，本函数会
     * 读 `lz2_get(NULL, ·)` 的结果，两版对同一输入给出不同答案，而对拍的
     * 前提是语义完全相同。 */
    if (a == NULL) return 0;
    /* 与快版逐字对齐：有效性先于 identity。 */
    if (x == 0u || y == 0u || x > (lz2_term)a->nterms || y > (lz2_term)a->nterms) return 0;
    if (x == y) return 1;
    /* 与快版逐字对齐的入栈前边界检查。
     *
     * 这是本函数唯一一个不经过 `lz2_rem_short` 的 `sp` 写点。语义上它不可达
     * 越界（`sp == 0` 时 `0 >= cap` 恒假），所以补上检查不改变行为；但把
     * 安全性建立在"不可达"上，等于把安全性放在调用语境里，而不是放在写点
     * 旁边。将来若在循环之前插入别的入栈，或改变 `sp` 的初值，这条边就
     * 不再不可达。补成与快版相同的形式，使两版的栈协议结构同源。
     *
     * 独立的步数预算（理由见下面的循环）。C11 允许在语句之间声明，放在
     * 这里可以避免改动函数开头的声明块。 */
    uint32_t steps = 0u;
    if (lz2_rem_short(sp, 1u, cap)) return 0;
    stk_x[sp] = x;
    stk_y[sp] = y;
    sp += 1u;

    while (sp > 0u) {
        const struct lz2_tnode *nx;
        const struct lz2_tnode *ny;
        lz2_term cx, cy;

        /*  快版与慢版的步数预算必须相同。
         *
         * 只给快版加预算、慢版不加时，自引用 `Ind` 上的慢版仍不会终止。
         * 两份实现共用一个判据，只修一份等于没修。
         */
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
                if (nx->flags != ny->flags) return 0;
                if ((nx->flags & (uint8_t)LZ2_F_SORT_LVL) != 0u) {
                    if (!level_struct_eq(a, LZ2_LVL_MAKE_HANDLE(nx->a),
                                         LZ2_LVL_MAKE_HANDLE(ny->a), NULL)) {
                        return 0;
                    }
                } else if (nx->a != ny->a) {
                    return 0;
                }
                break;
            case LZ2_T_VAR:
                if (nx->flags != ny->flags) return 0;
                if (nx->a != ny->a) return 0;
                break;
            case LZ2_T_CONST:
                if (nx->flags != ny->flags) return 0;
                if (nx->a != ny->a) return 0;
                if ((nx->flags & (uint8_t)LZ2_F_CONST_LVLS) != 0u) {
                    if (!level_list_struct_eq(a, nx->b, ny->b, NULL)) return 0;
                } else if (nx->b != ny->b || nx->c != ny->c) {
                    return 0;
                }
                break;
            case LZ2_T_PI:
            case LZ2_T_LAM:
            case LZ2_T_APP:
                if (lz2_rem_short(sp, 2u, cap)) return 0;
                stk_x[sp] = nx->a; stk_y[sp] = ny->a; sp += 1u;
                stk_x[sp] = nx->b; stk_y[sp] = ny->b; sp += 1u;
                break;
            case LZ2_T_LETIN:
                /* 与快版逐字对齐：3 个子项、槽需求 3，空间不足时返回不相等。 */
                if (lz2_rem_short(sp, 3u, cap)) return 0;
                stk_x[sp] = nx->a; stk_y[sp] = ny->a; sp += 1u;
                stk_x[sp] = nx->b; stk_y[sp] = ny->b; sp += 1u;
                stk_x[sp] = nx->c; stk_y[sp] = ny->c; sp += 1u;
                break;
            /* 4 个带表的构造子。必须与快版逐例同答案。两版的写法有意不同：
             * 快版对整张表一次走链、成对压栈；慢版在这里逐元素读取后压栈。
             * 若两者给出不同答案，说明其中一版有缺陷。
             *
             * 语义：三张表都必须逐元相等；构造子的 idx 是标量。
             *   IND / CASE : a, b, c 都是表
             *   CONSTRUCT  : a 项、b 标量、c 表
             *   FIX        : a 表、b == c == 0
             */
            case LZ2_T_IND:
            {
                /* 与快版逐字对齐：`d`（arity）先比，再逐表比。
                 * arity 是项，按项入栈（不是按句柄）。 */
                const uint32_t xs[3] = { nx->a, nx->b, nx->c };
                const uint32_t ys[3] = { ny->a, ny->b, ny->c };
                uint32_t f;
                if (nx->d != ny->d) {
                    if (lz2_rem_short(sp, 1u, cap)) return 0;
                    stk_x[sp] = (lz2_term)nx->d; stk_y[sp] = (lz2_term)ny->d;
                    sp += 1u;
                }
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
    lz2_term st[LZ2_STRUCT_SIZE_MAX + 1u];   /* 在栈上分配，可重入 */
    uint32_t sp = 0u;
    uint32_t cnt = 0u;
    uint32_t cap;

    if (out_n == NULL) return 0;
    *out_n = 0u;
    if (a == NULL || t == LZ2_TERM_NONE) return 0;
    /*  `limit` 是尺寸上界，不是栈容量。
     *
     * 若要求 `limit <= LZ2_STRUCT_SIZE_MAX`，那么问"一个 3 节点的项是否
     * 不超过 5000"会得到 0：`limit > 1024` 时函数对任何项都报"不能测"，
     * 而这是未文档化的前置条件。
     *
     * 现在 `limit` 只作为尺寸上界（下面的 `cnt > limit`），`cap` 是本函数
     * 的栈容量，被钳到 `LZ2_STRUCT_SIZE_MAX`。宽或深超过栈容量的项仍返回
     * 0（`ss_push_children` / `ss_push_table` 失败），那是"预算内测不了"
     * 的诚实边界，不是"项太大"的误报。 */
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
            /*  `d`（arity）也是子项：`struct_eq` 会比较它，因此节点计数必须
             *  把它算进去。否则"两侧尺寸都 ≤ N ⇒ struct_eq 不可能耗尽预算"
             *  这条推理会在带 arity 的 `Ind` 上失效（尺寸被少算一个子树）。 */
            if (e->d != 0u) {
                if (sp >= cap) return 0;
                st[sp] = (lz2_term)e->d;
                sp += 1u;
            }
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
    if (a->nlevels > a->level_cap) return LZ_E_INTERNAL;
    if (a->nlvls > a->lvl_cap) return LZ_E_INTERNAL;
    if (a->cap < sizeof(struct lz2_tnode) * (size_t)a->term_cap) {
        return LZ_E_INTERNAL;
    }

    /* ---- 层级节点区自身的形状 ---- */
    {
        uint32_t li;
        for (li = 1u; li <= a->nlevels; li += 1u) {
            const struct lz2_lnode *n = &a->levels[li - 1u];
            lz2_lvl kids[2];
            uint32_t nk = 0u;
            uint32_t ki;
            if (n->flags != 0u || n->reserved != 0u) return LZ_E_INTERNAL;
            if ((unsigned)n->tag >= (unsigned)LZ2_LV_TAG_COUNT) {
                return LZ_E_INTERNAL;
            }
            switch ((lz2_lv_tag)n->tag) {
                case LZ2_LV_ZERO:
                    if (n->a != 0u || n->b != 0u) return LZ_E_INTERNAL;
                    break;
                case LZ2_LV_PARAM:
                    if (!LZ2_LVL_IS_CONCRETE(n->a) ||
                        n->a > LZ2_LVL_CONCRETE_MAX || n->b != 0u) {
                        return LZ_E_INTERNAL;
                    }
                    break;
                case LZ2_LV_SUCC:
                    if (!LZ2_LVL_IS_CONCRETE(n->b) || n->b == 0u ||
                        n->b > LZ2_LVL_CONCRETE_MAX) return LZ_E_INTERNAL;
                    kids[nk++] = n->a;
                    break;
                case LZ2_LV_MAX:
                case LZ2_LV_IMAX:
                    kids[nk++] = n->a;
                    kids[nk++] = n->b;
                    break;
                case LZ2_LV_TAG_COUNT:
                    return LZ_E_INTERNAL;
            }
            for (ki = 0u; ki < nk; ki += 1u) {
                lz2_lvl k = kids[ki];
                if (LZ2_LVL_IS_CONCRETE(k)) {
                    if (k > LZ2_LVL_CONCRETE_MAX) return LZ_E_INTERNAL;
                } else if (LZ2_LVL_IS_HANDLE(k)) {
                    /* 孩子必须存在且严格先于本节点（禁前向/自引用）。 */
                    if (LZ2_LVL_HANDLE(k) == 0u ||
                        LZ2_LVL_HANDLE(k) >= li) return LZ_E_INTERNAL;
                } else {
                    return LZ_E_INTERNAL;
                }
            }
        }
    }
    /* ---- level 实参链表区 ---- */
    {
        uint32_t li;
        for (li = 1u; li <= a->nlvls; li += 1u) {
            const struct lz2_lvlist *n = &a->lvls[li - 1u];
            if (n->reserved != 0u) return LZ_E_INTERNAL;
            if (n->next != 0u && n->next >= li) return LZ_E_INTERNAL;
            if (LZ2_LVL_IS_CONCRETE(n->level)) {
                if (n->level > LZ2_LVL_CONCRETE_MAX) return LZ_E_INTERNAL;
            } else if (LZ2_LVL_IS_HANDLE(n->level)) {
                if (LZ2_LVL_HANDLE(n->level) == 0u ||
                    LZ2_LVL_HANDLE(n->level) > a->nlevels) {
                    return LZ_E_INTERNAL;
                }
            } else {
                return LZ_E_INTERNAL;
            }
        }
    }

    /* ---- 表区自身 ---- */
    for (i = 1u; i <= (lz2_term)a->ntbl; i += 1u) {
        uint32_t nx = a->tbl[i - 1u].next;
        /* `next` 必须是已存在的表元（0 = 链尾）。
         *  这里不要求 `next < i`：链是头插的，`head` 是最后分配的元素，
         *   所以从 head 出发 `next` 指向的是更早的表元，方向恰好相反。
         *   真正的无环判据是"沿链走不超过 ntbl 步"，见下面的节点检查。 */
        if (nx != 0u && nx > (uint32_t)a->ntbl) return LZ_E_INTERNAL;
    }

    for (i = 1u; i <= a->nterms; i += 1u) {
        const struct lz2_tnode *n = &a->terms[i - 1u];

        if (n->tag > (uint8_t)LZ2_T_LETIN) return LZ_E_INTERNAL;

        /*  **`d` 的形状（全 tag 公共检查）**。
         *
         *  `d` 只属于 `Ind`：它的 arity 是一个项，句柄必须合法且**严格小于**
         *  本节点（与表元同一条无环依据）。其余十个 tag 的 `d` 必须为 0 ——
         *  `alloc_node` 不清零，因此这条断言真正检查的是"每个构造器都写了它"。
         *
         *  两个方向都要断言：
         *    · `Ind` 的 `d` 是前向/自引用（`>= i`）⇒ 节点坏了；
         *    · 非 `Ind` 的 `d != 0` ⇒ 有人写错了 tag 或漏了初始化。
         *  后者正是判据里"构造一个坏节点"能触发的分支。 */
        if (n->tag == (uint8_t)LZ2_T_IND) {
            if (n->d != LZ2_TERM_NONE && n->d >= i) return LZ_E_INTERNAL;
        } else if (n->d != 0u) {
            return LZ_E_INTERNAL;
        }

        switch ((lz2_tag)n->tag) {
            case LZ2_T_SORT:
                if (n->b != 0u || n->c != 0u) return LZ_E_INTERNAL;
                if (n->flags == (uint8_t)LZ2_F_SORT_LVL) {
                    if (n->a == 0u || a->levels == NULL || n->a > a->nlevels) {
                        return LZ_E_INTERNAL;
                    }
                } else if (n->flags == (uint8_t)LZ2_F_NONE) {
                    /* concrete: a is the 32-bit immediate */
                } else {
                    return LZ_E_INTERNAL;      /* flags are exclusive */
                }
                break;
            case LZ2_T_VAR:
                if (n->flags != (uint8_t)LZ2_F_NONE) return LZ_E_INTERNAL;
                break;
            case LZ2_T_CONST:
                if (n->flags == (uint8_t)LZ2_F_CONST_LVLS) {
                    uint32_t cur = n->b;
                    uint32_t steps = 0u;
                    if (a->lvls == NULL && cur != 0u) return LZ_E_INTERNAL;
                    if (cur > a->nlvls) return LZ_E_INTERNAL;
                    while (cur != 0u) {
                        if (a->lvls == NULL || cur > a->nlvls) {
                            return LZ_E_INTERNAL;
                        }
                        cur = a->lvls[cur - 1u].next;
                        steps += 1u;
                        if (steps > a->nlvls) return LZ_E_INTERNAL; /* cycle */
                    }
                } else if (n->flags != (uint8_t)LZ2_F_NONE) {
                    return LZ_E_INTERNAL;
                } else if (n->b != 0u) {
                    return LZ_E_INTERNAL;
                }
                break;
            case LZ2_T_PI:
            case LZ2_T_LAM:
            case LZ2_T_APP:
                /* 子项必须已存在且严格小于自身，以保证项图无环 */
                if (n->a == LZ2_TERM_NONE || n->a >= i) return LZ_E_INTERNAL;
                if (n->b == LZ2_TERM_NONE || n->b >= i) return LZ_E_INTERNAL;
                break;

            /* ---- 带表的构造子 ---- */
            case LZ2_T_IND:
            case LZ2_T_CONSTRUCT:
            case LZ2_T_CASE:
            case LZ2_T_FIX:
                /* 这四个 tag 都必须带表头标志（`LetIn` 是唯一不带的新构造子）。 */
                if (n->flags != (uint8_t)LZ2_F_HDR) return LZ_E_INTERNAL;

                /*  **空 ctors 只在"未声明 arity"时算坏**。
                 *
                 *  零构造子归纳（`Empty`）是合法的，它与 `lz2_ind_begin` 的
                 *  半成品同形；区分它们的事实只有 arity。断言与
                 *  `lz2_ind_wellformed` 同一口径（那两处规则必须一致）。
                 *  其余三个表头 tag 的特有不变量在下面按 tag 判。 */
                if (n->tag == (uint8_t)LZ2_T_IND && n->c == 0u &&
                    n->d == 0u) {
                    return LZ_E_INTERNAL;
                }
                /* `Fix` 的 `b` / `c` 必须是 0（5 个字段全在 `a` 的表里）。 */
                if (n->tag == (uint8_t)LZ2_T_FIX &&
                    (n->b != 0u || n->c != 0u)) {
                    return LZ_E_INTERNAL;
                }
                /* `Construct` 的 `a` 是项（归纳类型引用）而不是表，必须严格
                 * 先于本节点。 */
                if (n->tag == (uint8_t)LZ2_T_CONSTRUCT &&
                    (n->a == LZ2_TERM_NONE || n->a >= i)) {
                    return LZ_E_INTERNAL;
                }
                /* `Case` 的 `a`（motive）与 `b`（scrutinee）同样是**项**，不是表头，
                 * 因此同样必须严格先于本节点。
                 *
                 * 此前这里只对 `Construct` 判 `a`，`Case` 的 `a` / `b` 完全没有范围检查
                 * —— 同一个分支里两个 tag 的形状不同，却共用了一段判断。
                 * 审计实测：构造一个 `a` 指向自身之后节点的 `Case`，不变式仍报 OK；
                 * 而同样越界的 `Construct` 被拒。
                 *
                 * 后果不是崩溃：一个越界的项句柄会通过 `invariant`，
                 * 之后在 `struct_eq` / `whnf` 里才以"坏句柄"的形式出现，
                 * 而那时已经离写入点很远了。 */
                if (n->tag == (uint8_t)LZ2_T_CASE &&
                    (n->a == LZ2_TERM_NONE || n->a >= i ||
                     n->b == LZ2_TERM_NONE || n->b >= i)) {
                    return LZ_E_INTERNAL;
                }
                /* 表字段的公共检查：每个元素严格小于本节点（无环前提）。
                 * 这是"表元先于表头"那条不变量的全量判据。 */
                {
                    /* 各构造子哪些字段是表（按 `a`, `b`, `c` 的顺序）：
                     *   Ind       a = params, b = indices, c = ctors
                     *   Construct a = 项（不是表）, b = 下标（不是表）, c = args
                     *   Case      a = motive（项）, b = scrut（项）, c = branches
                     *   Fix       a = refs（5 元表）, b = c = 0
                     * 用 3 位掩码表示"哪些字段是表"，不按 tag 写 4 份循环。 */
                    uint32_t mask;
                    uint32_t k;

                    switch ((lz2_tag)n->tag) {
                        case LZ2_T_IND:       mask = 0x7u; break;  /* a|b|c */
                        case LZ2_T_CONSTRUCT: mask = 0x4u; break;  /* c     */
                        case LZ2_T_CASE:      mask = 0x4u; break;  /* c     */
                        case LZ2_T_FIX:       mask = 0x1u; break;  /* a     */
                        /*  本 switch 只能被上面那四个 tag 命中（外层已筛过），
                         * 因此 `case LZ2_TAG_COUNT:` 表示"不可能发生"。把它
                         * 写成显式分支并返回错误，新 tag 就会强制重新判定它
                         * 在这里是否也不可能发生。 */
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
                            /* 核心判据：`params` / `indices` 的元素严格先于
                             * 本节点（禁前向引用）。`Ind` 的 `ctors` 是例外：
                             * 只要求元素是有效项句柄，不要求次序。
                             *  这一处是自检，不参与判定；若与
                             *  `lz2_ind_wellformed` 或 `lz2_ind_set_tables`
                             *  不一致，就会出现"wellformed OK / invariant
                             *  INTERNAL"。
                             */
                            if ((n->tag == (uint8_t)LZ2_T_IND) && (k == 2u)) {
                                /* `ctors` 只校验句柄，与 `lz2_ind_set_tables`
                                 * 和 `lz2_ind_wellformed` 同一规则。 */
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
                /* 3 个字段都是项（非表），与 Pi / Lam / App 同一条判据，
                 * 多一个 `c`。 */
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

/*  从 `Pi` / `Lam` 的体回到本节点时，自由索引减 1：体在自己的 binder 下
 *  多算了一层。
 *
 * 体里的 `Var(i)`（相对于体自己的 binder）在 `Pi` 节点看来是 `Var(i-1)`，
 * 因为多了一层 binder。`lz2_mentions_var` 下降时用 `k+1`（目标索引上升），
 * 两者必须对得上。若写成加 1：`Pi(Sort0, Var1)`（即 `∀(_:Sort0). Var0`）
 * 的真值 `mentions_var(t, 0) = 1`，而 `free_min` 会算成 2，快路径因此回答
 * 0，跳过必须做的代入，产生静默的类型错误。
 *
 * `x == 0` 是例外：该出现恰好被本 binder 绑住，对 `Pi` 节点不是自由的，
 * 而次小值未知，因此保守地返回 0（未知）。 */
static uint16_t fm_under_binder(uint16_t x)
{
    if (x == 0u) return 0u;                      /* 被本 binder 绑住 ⇒ 未知（保守） */
    if (x == LZ2_FREE_NONE) return LZ2_FREE_NONE;
    return (uint16_t)(x - 1u);
}

/* 只小不大。回退是可选的清理，不是语义操作；因此它不报错，也不会把状态
 * 弄得比调用前更差。 */
void lz2_arena_rewind(lz2_arena *a, lz2_term nterms, uint32_t ntbl) {
    if (a == NULL) return;
    if (nterms > a->nterms) return;      /* 不能“发明”已发布的节点 */
    if (ntbl > a->ntbl) return;
    a->nterms = nterms;
    a->ntbl = ntbl;
}
