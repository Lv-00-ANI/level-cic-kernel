/* name_eval.c -- an independent evaluator that works in names instead of indices.
 *
 * WHAT THIS MODULE IS
 *
 *   A second way to reduce terms, used only to cross-check the first. Terms are converted
 *   from de Bruijn indices to a name-carrying form, reduced there, and converted back.
 *
 *   Its value is that it shares no code path with the kernel's own reducer. Two
 *   computations that agree are evidence; one computation that agrees with itself is not.
 *   This evaluator exists so that the comparison can be made at all.
 *
 * WHY NAMES, AND WHAT IT COSTS
 *
 *   De Bruijn indices are relative: the same variable is written differently depending on
 *   how many binders surround it. That relativity is the single most common source of
 *   bugs in substitution and shifting.
 *
 *   A name-carrying form removes that source. A variable is identified by its name, so a
 *   term does not change meaning when it moves under a binder, and no shifting arithmetic
 *   exists to be wrong.
 *
 *   The cost is that names are not canonical: two alpha-equivalent terms may be written
 *   differently, so comparison in the name world requires alpha-conversion rather than
 *   equality. That is a real cost, accepted here because this evaluator is not on the
 *   critical path -- it only has to be correct, not fast.
 *
 * WHAT IT CANNOT BE USED FOR
 *
 *   Anything in production. The whole unit is inside `LZ2_TEST_BUILD` and preprocesses to
 *   an empty translation unit otherwise.
 *
 *   It is also not a fallback. If this evaluator and the kernel disagree, the kernel is not
 *   silently replaced by this one; the disagreement is a defect to be resolved, because the
 *   kernel is the implementation whose behaviour is specified.
 *
 * WHAT A DISAGREEMENT MEANS
 *
 *   The two paths share only the term representation. So a disagreement localises the error
 *   to one of: the conversion between representations, the reduction rules, or the
 *   comparison itself. That is a much smaller search space than "the reducer is wrong
 *   somewhere".
 */

#include "name_eval.h"
#include "config.h"

#ifdef LZ2_TEST_BUILD

#include <string.h>

/* ------------------------------------------------------------------ */
/* 名字 Arena                                                          */
/* ------------------------------------------------------------------ */

lz2_err ne_init(ne_arena *na, ne_node *nodes, uint32_t ncap,
                char *namebuf, uint32_t cbuf) {
    if (na == NULL || nodes == NULL || namebuf == NULL) return LZ_E_INTERNAL;
    na->nodes = nodes;
    na->n = 0u;
    na->cap = ncap;
    na->namebuf = namebuf;
    na->nbuf = 0u;
    na->cbuf = cbuf;
    return LZ_OK;
}

static lz2_err ne_alloc(ne_arena *na, ne_tag tag, ne_term *out) {
    if (na->n >= na->cap) return LZ_E_ARENA_FULL;
    na->nodes[na->n].tag = (uint8_t)tag;
    na->nodes[na->n]._pad = 0u;
    na->nodes[na->n].name_len = 0u;
    na->nodes[na->n].a = 0u;
    na->nodes[na->n].b = 0u;
    na->nodes[na->n].lvl = 0u;
    na->nodes[na->n].orig = 0u;
    na->nodes[na->n].name_off = 0u;
    na->n += 1u;
    *out = na->n;
    return LZ_OK;
}

static ne_node *ne_get(ne_arena *na, ne_term t) {
    if (t == 0u || t > na->n) return NULL;
    return &na->nodes[t - 1u];
}

static const ne_node *ne_cget(const ne_arena *na, ne_term t) {
    if (t == 0u || t > na->n) return NULL;
    return &na->nodes[t - 1u];
}

static lz2_err ne_copy_name(ne_arena *na, ne_term dst, ne_term src) {
    ne_node *d = ne_get(na, dst);
    const ne_node *s = ne_cget(na, src);
    if (d == NULL || s == NULL) return LZ_E_INTERNAL;
    d->name_off = s->name_off;
    d->name_len = s->name_len;
    return LZ_OK;
}

static lz2_err ne_set_name(ne_arena *na, ne_term t, const char *s) {
    ne_node *n = ne_get(na, t);
    size_t len;
    if (n == NULL || s == NULL) return LZ_E_INTERNAL;
    len = strlen(s);
    if (na->nbuf + (uint32_t)len + 1u > na->cbuf) return LZ_E_ARENA_FULL;
    n->name_off = na->nbuf;
    n->name_len = (uint16_t)len;
    memcpy(na->namebuf + na->nbuf, s, len + 1u);
    na->nbuf += (uint32_t)len + 1u;
    return LZ_OK;
}

static const char *ne_name(const ne_arena *na, ne_term t) {
    const ne_node *n = ne_cget(na, t);
    if (n == NULL) return "";
    return na->namebuf + n->name_off;
}

/* ------------------------------------------------------------------ */
/* 名字栈                                                              */
/* ------------------------------------------------------------------ */

/* **所有非逻辑常量已集中到 config.h**（P-51.5）。
 * 本文件不再定义任何数值常量。 */

typedef struct {
    char     names[NE_MAX_BINDINGS][NE_MAX_NAME_LEN];
    uint32_t sp;
} ne_namestack;

static lz2_err push_name(ne_namestack *ns, const char *s) {
    size_t len;
    if (ns->sp >= NE_MAX_BINDINGS) return LZ_E_DEPTH_EXCEEDED;
    len = strlen(s);
    if (len >= NE_MAX_NAME_LEN) len = NE_MAX_NAME_LEN - 1u;
    memcpy(ns->names[ns->sp], s, len);
    ns->names[ns->sp][len] = '\0';
    ns->sp += 1u;
    return LZ_OK;
}

static const char *lookup_idx(const ne_namestack *ns, uint32_t i) {
    if (i >= ns->sp) return NULL;
    return ns->names[ns->sp - 1u - i];
}

static int lookup_name(const ne_namestack *ns, const char *nm) {
    uint32_t i;
    for (i = 0u; i < ns->sp; i += 1u) {
        if (strcmp(ns->names[ns->sp - 1u - i], nm) == 0) return (int)i;
    }
    return -1;
}

/* ------------------------------------------------------------------ */
/* de Bruijn → 名字                                                     */
/* ------------------------------------------------------------------ */

static lz2_err conv_to_ne(ne_arena *na, const lz2_arena *a, lz2_term t,
                          ne_namestack *ns, uint32_t depth, ne_term *out) {
    const struct lz2_tnode *n;
    lz2_err e;

    /*  a NULL arena/namestack used to CRASH (0xC0000005),
     * and the recursion had no depth gate (300000-deep App => 0xC00000FD). Sibling
     * modules answer INTERNAL for NULL and DEPTH_EXCEEDED for deep terms. */
    if (na == NULL || a == NULL || ns == NULL || out == NULL) return LZ_E_INTERNAL;
    if (depth > LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;

    n = lz2_get(a, t);
    if (n == NULL) return LZ_E_BAD_REF;

    switch ((lz2_tag)n->tag) {
        case LZ2_T_SORT: {
            ne_term r = 0;
            e = ne_alloc(na, NE_SORT, &r);
            if (e != LZ_OK) return e;
            /* Read through the accessor; preserve the flag-derived value. */
            ne_get(na, r)->a = n->a;
            ne_get(na, r)->lvl = lz2_sort_level(a, t);
            *out = r;
            return LZ_OK;
        }
        case LZ2_T_VAR: {
            ne_term r = 0;
            const char *nm = lookup_idx(ns, n->a);

            if (nm != NULL) {
                /* 命中栈内的绑定 ⇒ 用名字 */
                e = ne_alloc(na, NE_VAR, &r);
                if (e != LZ_OK) return e;
                e = ne_set_name(na, r, nm);
                if (e != LZ_OK) return e;
                *out = r;
                return LZ_OK;
            }

            /* **自由变量 ⇒ 占位常量**（身份与深度无关）
             *
             * 为什么不用名字：名字路径里没有"降级"概念。
             * 存 __fv<i>（相对）在归约掉一层 λ 后仍是同一个名字，
             * 而索引路径会把 Var(i) 降成 Var(i-1) —— 两者不一致。
             *
             * 用占位常量：Const 与**绑定深度无关**，
             * 归约前后是同一个 Const ⇒ 身份稳定。
             *
             * abs = i + sp 是"转换时的绝对层位置"。
             * 转回时用 abs - 当前栈深 得到正确的相对索引。 */
            e = ne_alloc(na, NE_CONST, &r);
            if (e != LZ_OK) return e;
            /* **自由变量的身份 = i - sp**（不是 i + sp）。
             *
             * de Bruijn：Var(i) 在 sp 层绑定内
             *   i <  sp  ⇒ 命中栈内第 i 个绑定
             *   i >= sp  ⇒ 越界，指向外部，外部编号 = i - sp
             *
             * 例：App(Var0, Lam(Var1))
             *   Var0 在 sp=0 ⇒ 外部第 0 个
             *   Lam 内 Var1 在 sp=1 ⇒ 外部第 0 个  ⇒ 同一个 ✓
             * ⇒ identity 与"在项里的位置"无关，是稳定的。 */
            /*  占位符区的**编码边界具名拒绝**。
             * 若直接算：`n->a < ns->sp` ⇒ **无符号下溢**落进占位符区；
             * `n->a - ns->sp ≥ 0x10000000` ⇒ 与占位符区重叠 ⇒ 解码成**另一个变量**。
             * 审核实测：`Var(0xFFFFFFFF)` ⇒ `Const(0xEFFFFFFF)`（静默换义、无错码）。 */
            {
                uint32_t ident;

                if (n->a < ns->sp) return LZ_E_BAD_DEBRUIJN;
                ident = n->a - ns->sp;
                if (ident >= 0x10000000u) return LZ_E_BAD_DEBRUIJN;
                ne_get(na, r)->a = 0xF0000000u + ident;
            }
            *out = r;
            return LZ_OK;
        }
        case LZ2_T_CONST: {
            ne_term r = 0;
            e = ne_alloc(na, NE_CONST, &r);
            if (e != LZ_OK) return e;
            /*  真常量的 id 不得落进占位符区，否则解码会把它当成**自由变量**。
             * 对象层 id 上限 0xFFFFF ⇒ 真实调用不会进来；但静默换义必须不可能。 */
            if (n->a >= 0xF0000000u) return LZ_E_BAD_REF;
            ne_get(na, r)->a = n->a;
            ne_get(na, r)->orig = t;      /* P4: keep universe args */
            *out = r;
            return LZ_OK;
        }
        case LZ2_T_PI:
        case LZ2_T_LAM: {
            ne_term dom = 0, bod = 0, r = 0;
            /* 生成唯一名字：x_<sp>
             *
             * ##  **④ NE-COV-01（本轮修复的栈溢出）**
             *
             * 修前这两行是
             *
             *     char bind[NE_MAX_NAME_LEN];
             *     char rev[NE_MAX_FV_DIGITS];
             *     ...
             *     while (v > 0u) { rev[rl] = (char)('0' + (v % 10u)); rl += 1u; ... }
             *
             * —— **两个缓冲区都没有边界检查**：
             *   · `rev` 的维度是 `NE_MAX_FV_DIGITS`，而循环按 `v` 的十进制位数
             *     写 `rev[0..位数-1]`。`sp` 到 10000 就需要 5 个字节：
             *     `-DNE_MAX_FV_DIGITS=4` 时**写越界**（栈溢出）。
             *   · `bind` 要装 `pfx` + `_` + 至多 `NE_MAX_FV_DIGITS` 位 + `NUL`
             *     ⇒ 至少需要 `NE_MAX_FV_DIGITS + 3` 字节。原来的维度只是
             *     `NE_MAX_NAME_LEN`，两者**没有任何编译期关系**
             *     （`NE_MAX_NAME_LEN=16` / `NE_MAX_FV_DIGITS=32` 时就会溢出）。
             *
             * 实测可达性：需要绑定深度 `sp >= 10000`，而 `NE_MAX_BINDINGS`
             * （256）会先拒绝 ⇒ **本仓当前不可达**。
             * 但"不可达"不是"正确"：它让 `NE_MAX_FV_DIGITS` 的实际语义
             * 变成"一个**没有守卫**的栈缓冲区大小"，而不是一个可调容量。
             *
             * ⇒ 修法（三道，防御性 + 静态保证）：
             *   1. `bind` 的维度改为**由 `NE_MAX_FV_DIGITS` 算出**
             *      （`NE_MAX_FV_DIGITS + 3`），两个量在**编译期**绑定。
             *   2. `rev` / `bind` 的写入都加**边界检查**，
             *      超限即返回 `LZ_E_DEPTH_EXCEEDED`（**不静默截断**）。
             *   3. `limits.h` 里给 `NE_MAX_FV_DIGITS` 加**静态断言**，
             *      确保它 >= `NE_MAX_BINDINGS` 的十进制位数 + 1
             *      ⇒ 真实可达的 `sp` 永远放得下 ⇒ 上面的边界检查永不触发，
             *        但它作为**断言**存在（CB-3 的形态）。
             *
             * 为什么返回错误而不是截断：截断会让两个不同的 `sp` 生成**同名**
             * 绑定 ⇒ `lookup_name` 命中错误的层 ⇒ **静默算错**。
             * 那是 P-51.4 禁止的形态。 */
            char bind[NE_MAX_FV_DIGITS + 3u];
            {
                char pfx = (n->tag == (uint8_t)LZ2_T_PI) ? 'p' : 'x';
                uint32_t v = ns->sp;
                char rev[NE_MAX_FV_DIGITS];
                size_t rl = 0u;
                size_t k = 0u;
                bind[k] = pfx; k += 1u;
                bind[k] = '_'; k += 1u;
                if (v == 0u) {
                    if (rl >= (size_t)NE_MAX_FV_DIGITS) return LZ_E_DEPTH_EXCEEDED;
                    rev[rl] = '0'; rl += 1u;
                }
                while (v > 0u) {
                    if (rl >= (size_t)NE_MAX_FV_DIGITS) return LZ_E_DEPTH_EXCEEDED;
                    rev[rl] = (char)('0' + (v % 10u)); rl += 1u; v /= 10u;
                }
                while (rl > 0u) {
                    rl -= 1u;
                    /* k 的最大值：2 + rl。`bind` 有 `NE_MAX_FV_DIGITS + 3` 格，
                     * `rl <= NE_MAX_FV_DIGITS` ⇒ `k <= NE_MAX_FV_DIGITS + 2`
                     * ⇒ 还能写 `bind[k] = '\0'`。下面这条检查把它写实。 */
                    if (k + 1u >= sizeof bind) return LZ_E_DEPTH_EXCEEDED;
                    bind[k] = rev[rl]; k += 1u;
                }
                bind[k] = '\0';
            }

            e = conv_to_ne(na, a, n->a, ns, depth + 1u, &dom);
            if (e != LZ_OK) return e;

            e = push_name(ns, bind);
            if (e != LZ_OK) return e;
            e = conv_to_ne(na, a, n->b, ns, depth + 1u, &bod);
            ns->sp -= 1u;
            if (e != LZ_OK) return e;

            e = ne_alloc(na, (n->tag == (uint8_t)LZ2_T_PI) ? NE_PI : NE_LAM, &r);
            if (e != LZ_OK) return e;
            ne_get(na, r)->a = dom;
            ne_get(na, r)->b = bod;
            e = ne_set_name(na, r, bind);   /* **记录绑定名** */
            if (e != LZ_OK) return e;
            *out = r;
            return LZ_OK;
        }
        case LZ2_T_APP: {
            ne_term fn = 0, arg = 0, r = 0;
            e = conv_to_ne(na, a, n->a, ns, depth + 1u, &fn);
            if (e != LZ_OK) return e;
            e = conv_to_ne(na, a, n->b, ns, depth + 1u, &arg);
            if (e != LZ_OK) return e;
            e = ne_alloc(na, NE_APP, &r);
            if (e != LZ_OK) return e;
            ne_get(na, r)->a = fn;
            ne_get(na, r)->b = arg;
            *out = r;
            return LZ_OK;
        }
        /* ---- CIC 扩展的 5 个构造子：**暂不支持**（阶段 A 第一步）----
         *
         *  **不是 `default`**（CIC-STANDARD-CHOICE §4 ②）。
         * 名字路径归约（X-44 对拍）需要为每个新构造子设计一个 `NE_*` 形态；
         * 在那之前返回 `LZ_E_INTERNAL` —— **明确失败**，不是静默改名。
         *
         * ## 为什么不能用 `NE_CONST` 兜底（一个诱人的"捷径"）
         *   把 `Ind` 渲染成 `Const(<名字>)` 会**改变归约语义**：
         *   名字路径会把 `Const` 当常量，去查对象层 / 走 δ
         *   ⇒ 一个不可展开的项变得可展开 ⇒ **静默算错**（P-51.4 禁止）。 */
        case LZ2_T_IND:
        case LZ2_T_CONSTRUCT:
        case LZ2_T_CASE:
        case LZ2_T_FIX:
        case LZ2_T_LETIN:
            /*  **不支持的形状 ⇒ `STUCK`**，
             * 而 `INTERNAL` **只留给"两路不一致"**。审核指出：两种语义共用一个码 ⇒
             * 测试无法区分"假红（该形状本就不支持）"与"真红（两路真的不一致）"。 */
            return LZ_E_STUCK;
        case LZ2_TAG_COUNT:
            return LZ_E_INTERNAL;   /* tag 写坏 ⇒ "不可能"，不是"不支持" */
    }
    /* 分派对象是 `uint8_t` ⇒ 编译器不认为穷尽；哨兵保证新 tag 编译失败，本兵底保证字节不落出。 */
    return LZ_E_INTERNAL;
}

lz2_err ne_of_term(ne_arena *na, const lz2_arena *a, lz2_term t,
                   ne_term *out) {
    ne_namestack ns;
    ns.sp = 0u;
    if (na == NULL || out == NULL) return LZ_E_INTERNAL;   /*  N2 */
    return conv_to_ne(na, a, t, &ns, 0u, out);
}

/* ------------------------------------------------------------------ */
/* 名字 → de Bruijn                                                     */
/* ------------------------------------------------------------------ */

static lz2_err conv_to_term(ne_arena *na, lz2_arena *a, ne_term t,
                            ne_namestack *ns, uint32_t depth, lz2_term *out) {
    const ne_node *n;
    lz2_err e;

    if (na == NULL || a == NULL || ns == NULL || out == NULL) return LZ_E_INTERNAL;
    if (depth > LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;

    n = ne_cget(na, t);
    if (n == NULL) return LZ_E_BAD_REF;

    switch ((ne_tag)n->tag) {
        case NE_SORT: {
            lz2_term r = 0;
            e = lz2_sort(a, n->lvl, &r);
            if (e != LZ_OK) return e;
            *out = r;
            return LZ_OK;
        }
        case NE_VAR: {
            lz2_term r = 0;
            const char *nm = ne_name(na, t);
            int d = lookup_name(ns, nm);
            if (d >= 0) {
                e = lz2_var(a, (uint32_t)d, &r);
            } else {
                return LZ_E_BAD_DEBRUIJN;   /* 无法解析的名字 */
            }
            if (e != LZ_OK) return e;
            *out = r;
            return LZ_OK;
        }
        case NE_CONST: {
            lz2_term r = 0;
            e = LZ_OK;
            if (n->a >= 0xF0000000u) {
                /* 自由变量占位符 ⇒ 还原成 Var(abs - 当前栈深) */
                uint32_t identity = n->a - 0xF0000000u;
                /* 还原：rel = identity + sp */
                e = lz2_var(a, identity + ns->sp, &r);
            } else if (n->orig != 0u && lz2_get(a, n->orig) != NULL) {
                r = n->orig;   /* P4: preserve Const level arguments */
            } else {
                e = lz2_const(a, n->a, &r);
            }
            if (e != LZ_OK) return e;
            *out = r;
            return LZ_OK;
        }
        case NE_PI:
        case NE_LAM: {
            lz2_term dom = 0, bod = 0, r = 0;
            e = conv_to_term(na, a, n->a, ns, depth + 1u, &dom);
            if (e != LZ_OK) return e;
            e = push_name(ns, ne_name(na, t));
            if (e != LZ_OK) return e;
            e = conv_to_term(na, a, n->b, ns, depth + 1u, &bod);
            ns->sp -= 1u;
            if (e != LZ_OK) return e;
            if (n->tag == (uint8_t)NE_PI) {
                e = lz2_pi(a, dom, bod, 0u, &r);
            } else {
                e = lz2_lam(a, dom, bod, 0u, &r);
            }
            if (e != LZ_OK) return e;
            *out = r;
            return LZ_OK;
        }
        case NE_APP: {
            lz2_term fn = 0, arg = 0, r = 0;
            e = conv_to_term(na, a, n->a, ns, depth + 1u, &fn);
            if (e != LZ_OK) return e;
            e = conv_to_term(na, a, n->b, ns, depth + 1u, &arg);
            if (e != LZ_OK) return e;
            e = lz2_app(a, fn, arg, &r);
            if (e != LZ_OK) return e;
            *out = r;
            return LZ_OK;
        }
        default:
            return LZ_E_INTERNAL;
    }
}

lz2_err ne_to_term(ne_arena *na, lz2_arena *a, ne_term t, lz2_term *out) {
    ne_namestack ns;
    ns.sp = 0u;
    return conv_to_term(na, a, t, &ns, 0u, out);
}

/* ------------------------------------------------------------------ */
/* 名字替换（**没有任何索引运算**）                                     */
/* ------------------------------------------------------------------ */

static lz2_err ne_subst(ne_arena *na, ne_term t, const char *nm,
                        ne_term arg, uint32_t depth, ne_term *out) {
    const ne_node *n;
    lz2_err e;

    /*  this substitution is a plain tree recursion.
     * A deep term used to walk it to the point of a 0xC00000FD; every other
     * recursive function in the kernel now carries a depth gate , and
     * `tools/check_recursion_gates.py` enforces that mechanically. */
    if (na == NULL || nm == NULL || out == NULL) return LZ_E_INTERNAL;
    if (depth > LZ2_MAX_STRUCT_DEPTH) return LZ_E_DEPTH_EXCEEDED;

    n = ne_cget(na, t);
    if (n == NULL) return LZ_E_BAD_REF;

    switch ((ne_tag)n->tag) {
        case NE_VAR:
            *out = (strcmp(ne_name(na, t), nm) == 0) ? arg : t;
            return LZ_OK;
        case NE_SORT:
        case NE_CONST:
            *out = t;
            return LZ_OK;
        case NE_APP: {
            ne_term f2 = 0, a2 = 0, r = 0;
            e = ne_subst(na, n->a, nm, arg, depth + 1u, &f2);
            if (e != LZ_OK) return e;
            e = ne_subst(na, n->b, nm, arg, depth + 1u, &a2);
            if (e != LZ_OK) return e;
            e = ne_alloc(na, NE_APP, &r);
            if (e != LZ_OK) return e;
            ne_get(na, r)->a = f2;
            ne_get(na, r)->b = a2;
            *out = r;
            return LZ_OK;
        }
        case NE_PI:
        case NE_LAM: {
            ne_term d2 = 0, b2 = 0, r = 0;
            int shadowed;
            e = ne_subst(na, n->a, nm, arg, depth + 1u, &d2);
            if (e != LZ_OK) return e;
            /* 绑定名与被替换名相同 ⇒ 体内被遮蔽，不替换 */
            shadowed = (strcmp(ne_name(na, t), nm) == 0);
            if (shadowed) {
                b2 = n->b;
            } else {
                e = ne_subst(na, n->b, nm, arg, depth + 1u, &b2);
                if (e != LZ_OK) return e;
            }
            e = ne_alloc(na, (n->tag == (uint8_t)NE_PI) ? NE_PI : NE_LAM, &r);
            if (e != LZ_OK) return e;
            ne_get(na, r)->a = d2;
            ne_get(na, r)->b = b2;
            e = ne_copy_name(na, r, t);
            if (e != LZ_OK) return e;
            *out = r;
            return LZ_OK;
        }
        default:
            return LZ_E_INTERNAL;
    }
}

/* ------------------------------------------------------------------ */
/* 名字项上的 whnf（只做 β）                                            */
/* ------------------------------------------------------------------ */

/* 名字项上的 whnf。
 *
 * 结构对应索引路径的 M3：
 *   剥应用串 → 头部是 Lam ⇒ 一次剥多层再批量代入 → 剩余参数贴回 → 循环
 *
 * **但代入用名字，不用索引** —— 这是对拍价值的来源。 */
/* ------------------------------------------------------------------ */
/* δ 支持：常量体的名字化                                              */
/* ------------------------------------------------------------------ */

/* 常量体是 de Bruijn 项（在 lz2_arena 里），要走名字路径必须先转成名字项。
 * ne_whnf 的签名里没有 arena ⇒ 用这个上下文把 arena 与缓存一起带着。 */
typedef struct ne_ctx {
    lz2_arena       *a;
    lz2_env          env;
    uint32_t         objs[NE_MAX_TRACKED_CONSTS];  /* 已转换的常量 */
    uint32_t         csigs[NE_MAX_TRACKED_CONSTS]; /* P4: 常量 level signature */
    ne_term          vers[NE_MAX_TRACKED_CONSTS];
    uint32_t         n;
    uint32_t         delta[NE_MAX_DELTA];   /* R-δ-ONCE */
    uint32_t         dsig[NE_MAX_DELTA];    /* P4: per-entry level signature */
    uint32_t         ndelta;
} ne_ctx;

static int ne_delta_has_sig(ne_ctx *c, uint32_t obj, uint32_t sig) {
    uint32_t i;
    for (i = 0u; i < c->ndelta; i += 1u) {
        if (c->delta[i] == obj && c->dsig[i] == sig) return 1;
    }
    return 0;
}

static lz2_err ne_delta_add_sig(ne_ctx *c, uint32_t obj, uint32_t sig) {
    if (c->ndelta >= NE_MAX_DELTA) return LZ_E_ARENA_FULL;
    c->delta[c->ndelta] = obj;
    c->dsig[c->ndelta] = sig;
    c->ndelta += 1u;
    return LZ_OK;
}

/* 取常量体，转成名字项。三态（GAP-2 的名字路径版本）。
 * P4: validate the environment arity against the Const's level arguments and
 * instantiate the body template before converting it.  The body cache key
 * includes the level signature, not just the object id. */
static lz2_err ne_const_body(ne_ctx *c, ne_arena *na, uint32_t obj,
                             lz2_term orig, uint32_t sig, ne_term *out) {
    uint32_t i;
    lz2_term bod = LZ2_TERM_NONE;
    lz2_lookup lk;
    ne_term v = 0;
    lz2_err e;
    uint32_t arity = 0u;

    for (i = 0u; i < c->n; i += 1u) {
        if (c->objs[i] == obj && c->csigs[i] == sig) {
            *out = c->vers[i];
            return LZ_OK;
        }
    }

    if (c->env.get_body == NULL) return LZ_E_STUCK;
    lk = c->env.get_body(c->env.ctx, obj, &bod);
    if (lk == LZ2_LOOKUP_MISSING) return LZ_E_BAD_REF;   /* GAP-2 */
    if (lk != LZ2_LOOKUP_OK) return LZ_E_STUCK;          /* NO_BODY */

    if (c->env.get_level_arity != NULL) {
        lz2_lookup al = c->env.get_level_arity(c->env.ctx, obj, &arity);
        if (al == LZ2_LOOKUP_MISSING) return LZ_E_BAD_REF;
        if (al != LZ2_LOOKUP_OK) return LZ_E_STUCK;
    }
    if (orig != 0u) {
        const struct lz2_tnode *cn = lz2_get(c->a, orig);
        uint32_t cnt = lz2_const_level_count(c->a, orig);
        if (cn == NULL || cn->tag != (uint8_t)LZ2_T_CONST) return LZ_E_BAD_REF;
        if (cnt != arity) return LZ_E_BAD_REF;
        if (arity != 0u ||
            (cn->flags & (uint8_t)LZ2_F_CONST_LVLS) != 0u) {
            lz2_lvl cargs[LZ2_MAX_STRUCT_DEPTH];
            lz2_lscope sc;
            lz2_term ibod = LZ2_TERM_NONE;
            if (arity > (uint32_t)LZ2_MAX_STRUCT_DEPTH) return LZ_E_ARENA_FULL;
            for (i = 0u; i < arity; i += 1u) {
                if (lz2_const_level_get(c->a, orig, i, &cargs[i]) != LZ_OK) {
                    return LZ_E_BAD_REF;
                }
            }
            sc.n_params = arity;
            e = lz2_term_instantiate_levels(c->a, NULL, bod, cargs,
                                            arity, sc, &ibod);
            if (e != LZ_OK) return e;
            bod = ibod;
        }
    } else if (arity != 0u) {
        return LZ_E_BAD_REF;
    }

    e = ne_of_term(na, c->a, bod, &v);
    if (e != LZ_OK) return e;
    /*  **② NE-COV-01（本轮的 write-out-of-bounds 修复）**：
     *   这里原来是 `if (c->n < 64u)` —— **硬编码 64**，
     *   而 `objs` / `vers` 的维度是 `[NE_MAX_TRACKED_CONSTS]`。
     *   `NE_MAX_TRACKED_CONSTS < 64` 时，守卫放到 64、数组只有 N 格
     *   ⇒ `objs[N..63]` **越界写**，把紧随其后的 `delta` / `ndelta` 一起砸掉
     *   ⇒ Δ 判重失效 / `ndelta` 变成巨大的数 ⇒ `BAD_REF` / `INTERNAL`，
     *     甚至（与 ① 叠加时）段错误。
     *
     *   实测（δ 链 c0→c1→…→cL）：
     *     NE_MAX_TRACKED_CONSTS=64 ⇒ chain 1..10 全 OK
     *     NE_MAX_TRACKED_CONSTS=8  ⇒ chain 1..8 OK，9/10 变 LZ_E_INTERNAL
     *     NE_MAX_TRACKED_CONSTS=6  ⇒ chain 1..6 OK，7   变 LZ_E_BAD_REF
     *     NE_MAX_TRACKED_CONSTS=4  ⇒ chain 1..6 OK，7   变 LZ_E_BAD_REF
     *    **注意 4 与 6 表现完全相同** —— 那就是越界写的指纹：
     *     真实生效的上限不是常数本身，而是那个 64。
     *
     *    **这推翻了 CONSTANT-INDEPENDENCE.md §4.4 的说法**
     *     （"缓存表溢出后会静默不缓存，仍返回正确值 —— 只影响性能"）。
     *     它**不是**只影响性能：它写坏内存。
     *
     *   ⇒ 容量必须**与数组维度同源**（P-47.1）。 */
    if (c->n < (uint32_t)NE_MAX_TRACKED_CONSTS) {
        c->objs[c->n] = obj;
        c->csigs[c->n] = sig;
        c->vers[c->n] = v;
        c->n += 1u;
    }
    *out = v;
    return LZ_OK;
}

/* 收集应用串的参数（正序）并返回头部。
 *
 * ## 返回值契约
 *
 *   `0..NE_MAX_APP_ARGS`  参数个数（成功）
 *   `LZ2_APP_ARGS_OVERFLOW` (`(uint32_t)-1`)  **超限**
 *
 * ##  **③ NE-COV-01（本轮修复的静默降级）**
 *
 * 这里原来写的是
 *
 *     if (k >= NE_MAX_APP_ARGS) { *head = t; return 0u; }
 *
 * —— 超限时**静默返回 0 个参数**，并把 `*head` 复位成原项。
 * 调用方（`ne_whnf_ex`）拿到 `nargs == 0` 后，径直走去查头部的 tag：
 * 头部仍是 `NE_APP`（因为 `*head` 被复位成 `t`），于是既不进 δ 也不进 β，
 * 最终以 `LZ_E_INTERNAL`（**不可恢复的内部错误**）收场。
 *
 * 实测（`-DNE_MAX_APP_ARGS=4`，输入 `(λx.x) a a a a a`）：
 *     n=1..4 ⇒ OK        （边界内侧）
 *     n=5..  ⇒ LZ_E_INTERNAL   （边界外侧：**错误码是错的**）
 *
 * 违反 `CONSTANT-INDEPENDENCE.md` §1.1 第③条：
 *   区间外应当给出**明确的资源错误码**（而不是静默的错误答案）。
 *
 * ⇒ 改用全内核已有的哨兵值 `LZ2_APP_ARGS_OVERFLOW`
 *   （先例：`term.h:265` / `term.c:464,473` / `whnf.c:182` / `posjudge.c:882`）。
 *   **P-47.1：同一个语义只用一个记号。**
 *
 *  **调用方必须检查哨兵值** —— 否则"返回 -1 但没人看"与静默降级同义。
 *   本函数只有一个调用点（`ne_whnf_ex`），已在下一行做检查。 */
static uint32_t ne_spine(ne_arena *na, ne_term t, ne_term *head,
                         ne_term *args) {
    ne_term h = t;
    uint32_t k = 0u;
    uint32_t i;

    for (;;) {
        const ne_node *hn = ne_cget(na, h);
        if (hn == NULL) { *head = t; return 0u; }
        if (hn->tag != (uint8_t)NE_APP) { *head = h; break; }
        if (k >= NE_MAX_APP_ARGS) { *head = t; return LZ2_APP_ARGS_OVERFLOW; }
        args[k] = hn->b;
        k += 1u;
        h = hn->a;
    }
    for (i = 0u; i < k / 2u; i += 1u) {
        ne_term tmp = args[i];
        args[i] = args[k - 1u - i];
        args[k - 1u - i] = tmp;
    }
    return k;
}

/* 把 body 依次应用到 args[from..to) 上 */
static lz2_err ne_apply(ne_arena *na, ne_term body, const ne_term *args,
                        uint32_t from, uint32_t to, ne_term *out) {
    ne_term r = body;
    uint32_t i;
    for (i = from; i < to; i += 1u) {
        ne_term napp = 0;
        lz2_err e = ne_alloc(na, NE_APP, &napp);
        if (e != LZ_OK) return e;
        ne_get(na, napp)->a = r;
        ne_get(na, napp)->b = args[i];
        r = napp;
    }
    *out = r;
    return LZ_OK;
}

/* 名字项上的 whnf（β + δ）。 */
lz2_err ne_whnf_ex(ne_ctx *c, ne_arena *na, ne_term t, ne_term *out,
                   uint32_t fuel) {
    ne_term cur = t;
    uint32_t steps = 0u;

    for (;;) {
        const ne_node *n = ne_cget(na, cur);
        ne_term head;
        ne_term args[NE_MAX_APP_ARGS];
        uint32_t nargs;

        if (n == NULL) return LZ_E_BAD_REF;
        if (steps >= fuel) return LZ_E_ARENA_FULL;
        /*  **裸 `NE_CONST` 也必须进 δ 块**。
         *
         * 若`!= NE_APP` ⇒ 裸常量在 `ne_spine` 之前就返回，δ 块永远到不了 ⇒
         * 名字路径与 de Bruijn 路径**不一致**（审核：`ne_crosscheck(Const4)=INTERNAL`；
         * 4000 个随机项中 228 个失配，**全部**是这个形状）。
         * `ne_spine` 对非 APP 头会 `*head=h; break;`（nargs=0），随后 δ 块照常展开。 */
        if (n->tag != (uint8_t)NE_APP && n->tag != (uint8_t)NE_CONST) { *out = cur; return LZ_OK; }

        /*  **③ 的调用点判据（`check_dup.py` 会检查这一行的存在）**：
         *   `ne_spine` 超限时返回 `LZ2_APP_ARGS_OVERFLOW`（`(uint32_t)-1`）。
         *   必须**立刻**检查并转成明确的资源错误码，否则
         *   "返回 -1 但没人看"与**静默降级**是同一个结果（那正是修复前的缺陷）。
         *
         *   为什么是 `LZ_E_ARENA_FULL` 而不是 `LZ_E_DEPTH_EXCEEDED`：
         *     应用串参数表是一个**定长数组**（`args[NE_MAX_APP_ARGS]`），
         *     符号耗尽的形态与 arena / 缓冲区相同 ⇒ 与 `ne_delta_add`
         *     超限（同为 `LZ_E_ARENA_FULL`）保持同一语义。
         *     若将来内核引入更精确的"容量"错误码，这里跟着改。 */
        nargs = ne_spine(na, cur, &head, args);
        if (nargs == LZ2_APP_ARGS_OVERFLOW) return LZ_E_ARENA_FULL;
        {
            const ne_node *hn = ne_cget(na, head);
            if (hn == NULL) return LZ_E_BAD_REF;

            /* ---------------- δ ---------------- */
            if (hn->tag == (uint8_t)NE_CONST) {
                uint32_t obj = hn->a;
                int is_ph = (obj >= 0xF0000000u);   /* 自由变量占位符 */
                uint32_t sig = (c != NULL && hn->orig != 0u)
                                   ? lz2_const_level_signature(c->a, hn->orig)
                                   : 0u;

                if (!is_ph && c != NULL &&
                    c->env.is_transparent != NULL &&
                    c->env.is_transparent(c->env.ctx, obj) &&
                    !ne_delta_has_sig(c, obj, sig)) {
                    ne_term bod = 0;
                    lz2_err e = ne_const_body(c, na, obj, hn->orig, sig, &bod);
                    if (e == LZ_E_BAD_REF) return e;   /* GAP-2 */
                    if (e == LZ_OK) {
                        /* **R-δ-ONCE**：展开后立刻记入 Δ（按对象 + 层级签名） */
                        e = ne_delta_add_sig(c, obj, sig);
                        if (e != LZ_OK) return e;
                        e = ne_apply(na, bod, args, 0u, nargs, &cur);
                        if (e != LZ_OK) return e;
                        steps += 1u;
                        continue;
                    }
                    /* NO_BODY / 其它 ⇒ 停在 whnf */
                }
                *out = cur;
                return LZ_OK;
            }

            /* ---------------- β ---------------- */
            if (hn->tag == (uint8_t)NE_LAM) {
                ne_term binds[NE_MAX_APPLY_BINDS];
                ne_term body;
                uint32_t m = 1u;
                ne_term cur_body;
                uint32_t j;
                lz2_err e;

                binds[0] = head;
                body = hn->b;
                for (;;) {
                    const ne_node *bn = ne_cget(na, body);
                    if (m >= nargs) break;
                    if (bn == NULL || bn->tag != (uint8_t)NE_LAM) break;
                    if (m >= NE_MAX_APPLY_BINDS) return LZ_E_DEPTH_EXCEEDED;
                    binds[m] = body;
                    body = bn->b;
                    m += 1u;
                }

                cur_body = body;
                j = m;
                while (j > 0u) {
                    ne_term nb = 0;
                    j -= 1u;
                    e = ne_subst(na, cur_body, ne_name(na, binds[j]),
                                 args[j], 0u, &nb);
                    if (e != LZ_OK) return e;
                    cur_body = nb;
                }
                e = ne_apply(na, cur_body, args, m, nargs, &cur);
                if (e != LZ_OK) return e;
                steps += 1u;
                continue;
            }

            *out = cur;
            return LZ_OK;
        }
    }
}

/* 兼容入口
 *
 *  **⑤ NE-COV-01（本轮修复的既有缺陷 —— 已用 git log 证实是既有的）**
 *
 * `ne_ctx` 里有一个 `const lz2_arena *a` 字段：**δ 需要它**。
 * 常量体是 de Bruijn 项（存在 `lz2_arena` 里），要转成名字项必须先有
 * arena（见 `ne_const_body` 调 `ne_of_term(na, c->a, bod, &v)`）。
 *
 * 但本函数原来只设了 `c.env`，**从没设 `c.a`** ⇒ `memset` 把它置为 NULL
 * ⇒ `ne_of_term(na, NULL, …)` 返回 `LZ_E_BAD_REF`
 * ⇒ **任何经由 `ne_whnf` 的 δ 展开都必然返回 `LZ_E_BAD_REF`**。
 *
 * ### git log 结论：**既有的，不是本轮引入的**
 *
 *   `git log -S 'memset(&c, 0, sizeof c)' -- src/kernel2/name_eval.c`
 *     ⇒ 116dd7cd（"name-path delta support …"）
 *
 *   那个提交里同一个 hunk 引入的两处代码：
 *     · `ne_whnf`（本函数）：`memset(&c, 0, …); if (env) c.env = *env;`
 *       —— **漏了 `c.a = a`**
 *     · `ne_crosscheck` 的路径 2：`memset(&c, 0, …); c.a = a;`
 *       —— **有**这一行
 *   ⇒ 同一个提交里，对拍路径设了 `c.a`，兼容入口没设。从那天起一直如此。
 *
 * ### 为什么测试没发现
 *
 *   `test_crosscheck` 的 A-10..A-12 全部走 `ne_crosscheck`（它自己设了 `c.a`），
 *   **没有一个用例直接调 `ne_whnf` 并带 env** ⇒ 又一处"全绿 = 没覆盖"。
 *
 * **加 arena 参数**，不是"补一行 c.a"
 *
 *   根因是**签名缺信息**：`ne_whnf.h` 的契约写着"env 非空时支持 δ"，
 *   但 δ 需要 arena，而签名里没有 ⇒ 契约**无法履行**。
 *   ⇒ 补一行 `c.a = 某个 a` 是做不到的（没有 a 可用）。
 *   ⇒ 正确修法是把 arena 加进签名。
 *
 *    改签名而非补初始化：这正是 P-51.4（名字/契约必须与语义一致）的
 *     要求 —— 一个头顶着"支持 δ"的契约、签名却拿不到 δ 所需的输入，
 *     那种函数**不该存在**。
 *
 *   调用点：`src/` 与 `tests/` 下**零个**（`grep -rn 'ne_whnf(' tests/`
 *   只有 `ne_whnf_ex` / `ne_crosscheck`）⇒ 改签名无破坏。
 *   `tests/kernel2/test_crosscheck.c` 用的是 `ne_crosscheck`，不受影响。 */
lz2_err ne_whnf(lz2_arena *a, ne_arena *na, const lz2_env *env, ne_term t,
                ne_term *out, uint32_t fuel) {
    ne_ctx c;
    if (na == NULL || out == NULL) return LZ_E_INTERNAL;   /*  N2 */
    memset(&c, 0, sizeof c);
    c.a = a;                    /* **⑤ 修复点**：δ 需要 arena */
    if (env != NULL) c.env = *env;
    return ne_whnf_ex(&c, na, t, out, fuel);
}

/* ------------------------------------------------------------------ */
/* 对拍                                                               */
/* ------------------------------------------------------------------ */

/* 对拍：索引路径与名字路径必须给出同一结构的结果。
 *
 * **两条路径都支持 δ**（M1c 之后）。
 * 两条路径的生命周期都受 K-3.5 约束：Δ 属于一次调用。 */
lz2_err ne_crosscheck(lz2_arena *a, ne_arena *na, const lz2_env *env,
                      lz2_term input, lz2_term *out_via_index) {
    lz2_term via_index = LZ2_TERM_NONE;
    lz2_term via_names = LZ2_TERM_NONE;
    lz2_term ne_t = 0, ne_r = 0;
    lz2_delta d;
    uint32_t dbuf[NE_MAX_DELTA];
    lz2_verdict v;
    lz2_err e;
    ne_ctx c;

    if (a == NULL || na == NULL) return LZ_E_INTERNAL;

    /* 路径 1：索引求值器
     *
     *  **① NE-COV-01（本轮的 write-out-of-bounds 修复）**：
     *   这里原来写的是 `lz2_delta_init(&d, dbuf, 16u);` —— **硬编码 16**，
     *   而 `dbuf` 的维度是 `[NE_MAX_DELTA]`。
     *   `NE_MAX_DELTA < 16` 时（如 4 / 8），Δ 被告知"有 16 个槽"，
     *   于是第 `NE_MAX_DELTA+1` 次 `lz2_delta_add` 写越界 ⇒ **段错误**。
     *
     *   实测（`-DNE_MAX_DELTA=<n>`，输入为 c0→c1→…→cL 的 δ 链）：
     *     n=16/17/64  ⇒ 全 OK
     *     n=8         ⇒ rc=3221225477（0xC0000005 访问冲突）
     *     n=4         ⇒ chain 1..3 OK，chain=4 崩溃
     *   崩溃边界恰好落在 16 上，与该硬编码完全吻合。
     *
     *   ⇒ 容量必须**与数组维度同源**（P-47.1：同一个量只写一次）。 */
    lz2_delta_init(&d, dbuf, NE_MAX_DELTA);
    /* **VIS-02 步 B：映射到 typing 而不是 conv**（原先走 lz2_whnf(KAPPA)）
     *
     *   · 这里要的是"这个项归约到什么"（**求值**），不是"两个项是否相等"（**判等**）
     *   · conv 关心判定性相等；name_eval 的索引路径关心求值
     *   ⇒ 今天两者逐位等价（test_faces_equiv 的 540 格），所以改了不会红
     *   ⇒ 但**语义归属**必须写对，否则将来两者分化时会错
     * ⇒ 这是"今天等价 ≠ 明天等价"的一个具体处置。 */
    v = lz2_whnf_typing(a, env, &d, lz2_fuel_default(),
                        input, &via_index, NULL);
    if (!lz2_v_is_yes(v)) {
        /* 索引路径本身就失败了 —— 这不是「两路不一致」，
         * 是「输入本身有问题」。返回 STUCK 让调用者区分。 */
        return LZ_E_STUCK;
    }

    /* 路径 2：名字求值器（同样支持 δ） */
    memset(&c, 0, sizeof c);
    c.a = a;
    if (env != NULL) c.env = *env;

    e = ne_of_term(na, a, input, &ne_t);
    if (e != LZ_OK) return e;
    e = ne_whnf_ex(&c, na, ne_t, &ne_r, 10000u);
    if (e != LZ_OK) return e;
    e = ne_to_term(na, a, ne_r, &via_names);
    if (e != LZ_OK) return e;

    if (!lz2_struct_eq(a, via_index, via_names)) {
        return LZ_E_INTERNAL;   /* **不一致 ⇒ 测试判红** */
    }

    if (out_via_index != NULL) *out_via_index = via_index;
    return LZ_OK;
}

#endif /* LZ2_TEST_BUILD */
