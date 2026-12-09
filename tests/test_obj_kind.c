/* test_obj_kind.c - kinds are OBJECTS (OBJECT-MODEL.md §16, R266)
 *
 * ## 为什么这是"对象系统完整性"的核心
 *
 * 归档设计 §16 的主体：十二个 kind（theorem/def/abbrev/inductive/ctor/rec/assume/
 * prob_model/extern/proc/effect/coeffect/component）**不是内核的分支**，而是对象层的
 * 一个类型 `KindType`（九字段）。判据 D-12.1 Q-b：**加一个 kind 不需要改内核代码**。
 * 三张表（§3.4.1 的十一行矩阵、§16.4.4 的传播表、§8.2.2 的 trust 对照）是**同一个记录的
 * 投影**（OM-18），由投影函数生成、不存储（OM-17.1）。
 *
 * ## 判据
 *
 *   1  十二个 kind 各自可注册、可按 kind 取回、字段逐项一致；`invariant` 仍成立
 *   2  S-4 的五条交叉约束**逐条**拒绝（C-a..C-e）
 *   3  重复注册 ⇒ BAD_REF；k 越界（0 / 14）⇒ BAD_REF
 *   4  投影：`mod` 只削弱**可见性**（delta_vis/conv），不动 conv/prop/trust 的其余部分
 *   5  **加第 13 个 kind 不需要改任何内核代码** —— 注册即可
 *   6  `kind_at` 对非 KIND 对象（声明）⇒ BAD_REF
 *
 * ## 违规样例（末尾 `[违规样例]` 一节，文件作用域的 `bad_*`）
 *
 *   六个"说得通的"错误实现：kind 表只有 12 行（漏掉第 13 类 component）、
 *   校验漏掉 C-e（elim 只许归纳型）、sig 投影丢掉 mod、把 mod 当成 kind 属性
 *   （opaque 连 prop 一起削弱）、trust 视图漏掉 down 列、`kind_at` 不查对象类型。
 *   每条都断言"错误实现答什么、它与实测答案不同、原判据的哪一条能抓出它"，
 *   并各配一条非恒真对照（错误实现在某一侧仍然答对）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define KCAP 64u   /*  the D2 block needs room for kinds + declarations */

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[1 << 20];
static _Alignas(8) unsigned char g_ctl[4096];
static int g_pass = 0;
static int g_fail = 0;

static void ck(int c, const char *w)
{
    if (c) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", w);
        g_fail += 1;
    }
}

static lz2_kind_type mk(lz2_kind k, int body, int sig, lz2_kind_delta_vis dv,
                        lz2_kind_conv cv, lz2_kind_prop pr, lz2_kind_down dn,
                        lz2_kind_trust tr, lz2_kind_elim el)
{
    lz2_kind_type kt;

    memset(&kt, 0, sizeof kt);
    kt.k = k;
    kt.has_body = body;
    kt.sig_visible = sig;
    kt.delta_vis = dv;
    kt.conv = cv;
    kt.prop = pr;
    kt.down = dn;
    kt.trust = tr;
    kt.elim = el;
    return kt;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：kind 表只有 12 行 —— 漏掉第 13 个 kind（component）。
 * 判据 5 要求"加一个 kind 只需注册、不改内核"；漏一行就等于把它从类型里删掉。 */
static int bad_kind_table_has(uint32_t k)
{
    return (k >= 1u && k <= 12u) ? 1 : 0;
}

/* 错误 B：校验只抄了 C-a..C-d，漏掉 C-e（elim 只对归纳型有意义）。
 * 一条"字段各自合法、组合起来没有意义"的记录会被它放行。 */
static lz2_err bad_kind_validate_no_elim(const lz2_kind_type *kt)
{
    if (kt == NULL) return LZ_E_INTERNAL;
    if (!kt->has_body && !kt->sig_visible) return LZ_E_OM_KIND_CONSTRAINT;      /* C-a */
    if ((kt->prop == LZ2_PROP_NA) != (kt->has_body == 0)) {
        return LZ_E_OM_KIND_CONSTRAINT;                                        /* C-b */
    }
    if (kt->trust == LZ2_TRUST_EVIDENCE && kt->down != LZ2_DOWN_NO_ALL) {
        return LZ_E_OM_KIND_CONSTRAINT;                                        /* C-c */
    }
    if (kt->delta_vis == LZ2_DVIS_NONE && kt->conv == LZ2_KCONV_YES) {
        return LZ_E_OM_KIND_CONSTRAINT;                                        /* C-d */
    }
    return LZ_OK;                                                              /* 漏 C-e */
}

/* 错误 C：sig 投影把 mod 丢掉 —— `sig_change` 直接读 `sig_visible`。 */
static int bad_sig_change_ignores_mod(int sig_visible, lz2_kind_mod mod)
{
    (void)mod;                         /* 缺陷：opaque 也必须隐藏签名 */
    return sig_visible;
}

/* 错误 D：把 mod 当成 kind 属性 —— opaque 连 `prop` 一起削弱。 */
static lz2_kind_prop bad_view_341_prop(lz2_kind_prop prop, lz2_kind_mod mod)
{
    return (mod == LZ2_MOD_NONE) ? prop : LZ2_PROP_NA;   /* 缺陷：prop 不随 mod 变 */
}

/* 错误 E：trust 视图把 `opaque_like` 写成常量 0（漏掉 down 字段）。 */
static int bad_opaque_like_ignores_down(lz2_kind_down down)
{
    (void)down;
    return 0;                          /* 缺陷：应为 (down != LZ2_DOWN_YES) */
}

/* 错误 F：`kind_at` 不查对象类型 —— 只要条目存在就把它当 KIND。 */
static lz2_err bad_kind_at_accepts_any(int entry_exists)
{
    return (entry_exists != 0) ? LZ_OK : LZ_E_BAD_REF;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty = 0;
    uint32_t i;
    int all_reg = 1, all_get = 1;

    printf("kinds are objects (OBJECT-MODEL.md section 16)\n");
    printf("================================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    (void)lz2_sort(&g_a, 1u, &ty);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, sizeof g_slots, KCAP) == LZ_OK,
       "setup: pool");

    /* ---- 1: the twelve kinds of D-12, each with a legal field combination ---- */
    {
        const lz2_kind_type kt[13] = {
            mk(LZ2_KIND_THEOREM,    1, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,       LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_DEF,        1, 0, LZ2_DVIS_FULL, LZ2_KCONV_YES,      LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_ABBREV,     1, 1, LZ2_DVIS_SIGV, LZ2_KCONV_SIG_ONLY, LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_INDUCTIVE,  1, 0, LZ2_DVIS_FULL, LZ2_KCONV_YES,      LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_PRESENT),
            mk(LZ2_KIND_CTOR,       0, 1, LZ2_DVIS_FULL, LZ2_KCONV_SIG_ONLY, LZ2_PROP_NA,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_REC,        0, 1, LZ2_DVIS_FULL, LZ2_KCONV_SIG_ONLY, LZ2_PROP_NA,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_ASSUME,     0, 1, LZ2_DVIS_NONE, LZ2_KCONV_NO,       LZ2_PROP_NA,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_PROB_MODEL, 1, 0, LZ2_DVIS_FULL, LZ2_KCONV_YES,      LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_EXTERN,     0, 1, LZ2_DVIS_NONE, LZ2_KCONV_NO,       LZ2_PROP_NA,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_PROC,       1, 0, LZ2_DVIS_SIG,  LZ2_KCONV_YES,      LZ2_PROP_NO,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_EFFECT,     1, 0, LZ2_DVIS_SIG,  LZ2_KCONV_YES,      LZ2_PROP_NO,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_COEFFECT,   1, 0, LZ2_DVIS_SIG,  LZ2_KCONV_YES,      LZ2_PROP_NO,  LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA),
            mk(LZ2_KIND_COMPONENT,  1, 0, LZ2_DVIS_FULL, LZ2_KCONV_YES,      LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA)
        };

        for (i = 0u; i < 13u; i += 1u) {
            lz2_handle h = LZ2_HANDLE_NONE;
            lz2_kind_type back;

            if (lz2_obj_kind_register(p, &kt[i], &h) != LZ_OK) all_reg = 0;
            if (h == LZ2_HANDLE_NONE) all_reg = 0;
            if (lz2_obj_kind_get(p, kt[i].k, &back) != LZ_OK) {
                all_get = 0;
            } else if (memcmp(&back, &kt[i], sizeof back) != 0) {
                all_get = 0;
            }
        }
        ck(all_reg, "1: **all twelve kinds register** (and the 13th, component, too)");
        ck(all_get, "1: **each reads back field-for-field**");
        ck(lz2_obj_invariant(p) == LZ_OK, "1: and the pool invariant holds");
    }

    /* ---- 2: the five cross constraints of S-4, one at a time ---- */
    {
        lz2_handle h = LZ2_HANDLE_NONE;

        /* C-a: no body => sig_visible must be 1 */
        {
            lz2_kind_type bad = mk(LZ2_KIND_DEF, 0, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,
                                   LZ2_PROP_NA, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA);

            ck(lz2_obj_kind_register(p, &bad, &h) == LZ_E_OM_KIND_CONSTRAINT,
               "2: **C-a** no body but sig not visible => E-OM-KIND-CONSTRAINT");
        }
        /* C-b: prop == NA must agree with "no body" */
        {
            lz2_kind_type bad = mk(LZ2_KIND_DEF, 1, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,
                                   LZ2_PROP_NA, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA);

            ck(lz2_obj_kind_register(p, &bad, &h) == LZ_E_OM_KIND_CONSTRAINT,
               "2: **C-b** body but prop == NA => refused");
        }
        /* C-c: trust evidence => down must be no_all */
        {
            lz2_kind_type bad = mk(LZ2_KIND_DEF, 1, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,
                                   LZ2_PROP_NO, LZ2_DOWN_YES, LZ2_TRUST_EVIDENCE, LZ2_ELIM_NA);

            ck(lz2_obj_kind_register(p, &bad, &h) == LZ_E_OM_KIND_CONSTRAINT,
               "2: **C-c** trust evidence but downtoools => refused");
        }
        /* C-d: delta_vis none => conv must not be yes */
        {
            lz2_kind_type bad = mk(LZ2_KIND_DEF, 1, 0, LZ2_DVIS_NONE, LZ2_KCONV_YES,
                                   LZ2_PROP_NO, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA);

            ck(lz2_obj_kind_register(p, &bad, &h) == LZ_E_OM_KIND_CONSTRAINT,
               "2: **C-d** delta-vis none but conv == yes => refused");
        }
        /* C-e: elim present only for inductive */
        {
            lz2_kind_type bad = mk(LZ2_KIND_DEF, 1, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,
                                   LZ2_PROP_NO, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_PRESENT);

            ck(lz2_obj_kind_register(p, &bad, &h) == LZ_E_OM_KIND_CONSTRAINT,
               "2: **C-e** elim present on a non-inductive => refused");
        }
    }

    /* ---- 3: duplicates and out-of-range ---- */
    {
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_kind_type dup = mk(LZ2_KIND_THEOREM, 1, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,
                               LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA);
        lz2_kind_type k0 = mk(LZ2_KIND_NONE, 1, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,
                              LZ2_PROP_YES, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA);

        ck(lz2_obj_kind_register(p, &dup, &h) == LZ_E_OM_KIND_FIELD,
           "3: **re-registering a kind is refused** (S-5 => E-OM-KIND-FIELD)");
        ck(lz2_obj_kind_register(p, &k0, &h) == LZ_E_OM_KIND_FIELD, "3: k == 0 => KIND_FIELD");
        k0.k = (lz2_kind)200;
        ck(lz2_obj_kind_register(p, &k0, &h) == LZ_E_OM_KIND_FIELD,
           "3: k out of range => KIND_FIELD");
    }

    /* ---- 4: the projections are derived, and `mod` only weakens VISIBILITY ---- */
    {
        lz2_kind_type ind;
        lz2_kind_row_341 r0, r1;
        lz2_kind_row_sig s0, s1;

        ck(lz2_obj_kind_get(p, LZ2_KIND_INDUCTIVE, &ind) == LZ_OK, "4: get inductive");
        lz2_obj_kind_view_341(&ind, LZ2_MOD_NONE, &r0);
        lz2_obj_kind_view_341(&ind, LZ2_MOD_OPAQUE, &r1);
        ck(r0.delta_vis == LZ2_DVIS_FULL && r0.conv == LZ2_KCONV_YES,
           "4: without a modifier the record's own columns are projected");
        ck(r1.delta_vis == LZ2_DVIS_NONE && r1.conv == LZ2_KCONV_SIG_ONLY,
           "4: **with opaque, visibility drops** (delta none, conv sig-only)");
        ck(r1.prop == r0.prop && r1.trust == r0.trust && r1.down == r0.down,
           "4: **but prop/trust/down are untouched** (mod is not a kind attribute)");
        lz2_obj_kind_view_sig(&ind, LZ2_MOD_NONE, &s0);
        lz2_obj_kind_view_sig(&ind, LZ2_MOD_OPAQUE, &s1);
        ck(s0.sig_change == 0 && s1.sig_change == 0,
           "4: sig_visible is read from the record (inductive hides its body)");
    }

    /* ---- 6: kind_at refuses a non-KIND object ---- */
    {
        lz2_handle d = LZ2_HANDLE_NONE;
        lz2_kind_type kt;

        ck(lz2_obj_declare(&g_a, p, 900u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &d) == LZ_OK,
           "6: a plain declaration");
        ck(lz2_obj_kind_at(p, d, &kt) == LZ_E_BAD_REF,
           "6: **kind_at on a declaration is refused** (type mismatch)");
    }

    /* ---- 5: the layer is DATA-DRIVEN: every k in 1..LZ2_KIND_LAST is registered,
     *          and nothing in the judgment layer mentions a kind (D-12.1 Q-b:
     *          adding a kind = one enum value + one table row, never a kernel branch). ---- */
    {
        int all_range = 1;
        uint32_t kk;

        for (kk = 1u; kk <= (uint32_t)LZ2_KIND_LAST; kk += 1u) {
            lz2_kind_type back;

            if (lz2_obj_kind_get(p, (lz2_kind)kk, &back) != LZ_OK) all_range = 0;
            if ((uint32_t)back.k != kk) all_range = 0;
        }
        ck(all_range, "5: **every k in 1..LZ2_KIND_LAST is an object** (the layer is data-driven)");
        ck(LZ2_KIND_LAST == 13u, "5: the enum covers the twelve kinds plus component");
    }

    /* ---- 7: kind + mod live on the DECLARATION (D-13.2), and the views follow ---- */
    {
        lz2_handle d = LZ2_HANDLE_NONE;
        lz2_kind k = LZ2_KIND_NONE;
        lz2_kind_mod mod = LZ2_MOD_NONE;
        lz2_kind_row_341 r;
        lz2_kind_row_sig sg;
        lz2_kind_row_trust tr;

        ck(lz2_obj_declare(&g_a, p, 800u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &d) == LZ_OK,
           "7: a declaration");
        ck(lz2_obj_decl_kind(p, 800u, &k) == LZ_OK && k == LZ2_KIND_NONE,
           "7: a fresh declaration has no kind");
        ck(lz2_obj_decl_view_341(p, 800u, &r) == LZ_E_OBJ_NOT_FOUND,
           "7: **without a kind there is no projection** (OBJ_NOT_FOUND)");
        ck(lz2_obj_set_decl_kind(p, 800u, LZ2_KIND_INDUCTIVE) == LZ_OK,
           "7: set_kind(inductive)");
        ck(lz2_obj_decl_kind(p, 800u, &k) == LZ_OK && k == LZ2_KIND_INDUCTIVE,
           "7: and it reads back");
        ck(lz2_obj_decl_mod(p, 800u, &mod) == LZ_OK && mod == LZ2_MOD_NONE,
           "7: mod defaults to none");
        ck(lz2_obj_decl_view_341(p, 800u, &r) == LZ_OK && r.delta_vis == LZ2_DVIS_FULL &&
           r.conv == LZ2_KCONV_YES,
           "7: **the view is the KindType's own row** (no modifier yet)");
        /* 行上的两列现在是 `sig_change` 与 `body_change`（= `prop`）。
     * `has_body` 不在行上了 —— 它是**记录**的字段，已由 `test_obj_kind_defaults` 钉住。
     * 这里钉的是"归纳型隐藏它的体"在行上的两个可观测侧面。 */
    ck(lz2_obj_decl_view_sig(p, 800u, &sg) == LZ_OK && sg.sig_change == 0 &&
           sg.body_change == LZ2_PROP_YES, "7: sig view: inductive hides its body");
        /* 三列都是**派生量** —— trust 为 NONE ⇒ assume_like，且不是 trusted_base。 */
        ck(lz2_obj_decl_view_trust(p, 800u, &tr) == LZ_OK && tr.assume_like == 1 &&
           tr.trusted_base == 0,
           "7: trust view: no evidence => assume_like, not trusted_base");

        /* the modifier weakens VISIBILITY only (D-13.2: it is not a kind attribute) */
        ck(lz2_obj_set_decl_mod(p, 800u, LZ2_MOD_OPAQUE) == LZ_OK, "7: set_mod(opaque)");
        ck(lz2_obj_decl_view_341(p, 800u, &r) == LZ_OK && r.delta_vis == LZ2_DVIS_NONE &&
           r.conv == LZ2_KCONV_SIG_ONLY && r.prop == LZ2_PROP_YES && r.trust == LZ2_TRUST_NONE,
           "7: **opaque drops visibility, keeps prop/trust** (the mod is not a kind field)");

        /* a declaration may not name an unregistered kind -- kinds are OBJECTS */
        ck(lz2_obj_set_decl_kind(p, 800u, (lz2_kind)14) == LZ_E_OBJ_NOT_FOUND,
           "7: **set_kind of an unregistered kind => OBJ_NOT_FOUND**");

        /* kind 0 clears it, and the projection goes away again */
        ck(lz2_obj_set_decl_kind(p, 800u, LZ2_KIND_NONE) == LZ_OK, "7: kind 0 clears");
        ck(lz2_obj_decl_view_341(p, 800u, &r) == LZ_E_OBJ_NOT_FOUND,
           "7: and the projection is gone again");

        /* mod is a declaration attribute: a KIND object is not a declaration */
        {
            lz2_handle kh = LZ2_HANDLE_NONE;
            lz2_kind_type kt = mk(LZ2_KIND_REC, 0, 1, LZ2_DVIS_FULL, LZ2_KCONV_SIG_ONLY,
                                  LZ2_PROP_NA, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA);

            ck(lz2_obj_kind_register(p, &kt, &kh) == LZ_E_OM_KIND_FIELD,
               "7: (rec is already registered => refused)");
            ck(lz2_obj_decl_mod(p, 5u, &mod) == LZ_E_BAD_REF,
               "7: **decl_mod on a kind object => BAD_REF** (not a declaration)");
        }
        ck(lz2_obj_invariant(p) == LZ_OK, "7: the invariant still holds");
    }

    /* ---- 8 (D2, audit #21): the declaration -> kind link is REFERENCE-COUNTED ----
     *
     * Before R275 a kind number was 4 bits on the declaration with nothing keeping the
     * KindType alive, so `undeclare(cid = k)` could kill a kind a declaration still named,
     * and re-registering the same number with different fields silently changed the
     * declaration's type without any write. */
    {
        lz2_kind kk8 = LZ2_KIND_NONE;
        lz2_kind_type kt8;
        lz2_handle d8 = LZ2_HANDLE_NONE;
        lz2_handle kh8 = LZ2_HANDLE_NONE;
        lz2_kind_row_341 before, after;

        lz2_err d8e = lz2_obj_declare(&g_a, p, 950u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &d8);

        printf("  [dbg] declare(900) rc=%d used=%u live=%u room=%u\n", (int)d8e,
               (unsigned)lz2_obj_used(p), (unsigned)lz2_obj_count(p),
               (unsigned)lz2_obj_room(p));
        ck(d8e == LZ_OK, "8: a declaration");
        ck(lz2_obj_set_decl_kind(p, 950u, LZ2_KIND_ABBREV) == LZ_OK, "8: name kind abbrev");
        ck(lz2_obj_decl_view_341(p, 950u, &before) == LZ_OK, "8: its view");

        /* the kind is now referenced by the declaration */
        ck(lz2_obj_find(p, (uint32_t)LZ2_KIND_ABBREV, &kh8) == LZ_OK, "8: the kind object");
        /*  旧断言写的是**引用**契约（refcount 2）——那个契约正是
         * 缺陷本身：声明的持有与调用者的引用不可区分 ⇒ 两次 `unref` 就能杀死一个活声明
         * 仍指名的 kind（实测 `invariant=255`）。现在声明持有的是 **pin**：refcount 仍为 1。 */
        ck(lz2_obj_refcount(p, kh8) == 1u,
           "8: **the declaration PINS its kind** (refcount stays 1 — ownership is separate)");
        ck(lz2_obj_undeclare(p, (uint32_t)LZ2_KIND_ABBREV) == LZ_E_BAD_REF,
           "8: **undeclare on a KIND is refused** (a kind is not a declaration)");
        ck(lz2_obj_refcount(p, kh8) == 1u && lz2_obj_type(p, kh8) != 0u,
           "8: and the kind is untouched by the refused call");

        /* the declaration still answers, and the kind is still alive */
        ck(lz2_obj_decl_kind(p, 950u, &kk8) == LZ_OK && kk8 == LZ2_KIND_ABBREV,
           "8: the declaration still names abbrev");
        ck(lz2_obj_decl_view_341(p, 950u, &after) == LZ_OK &&
           memcmp(&before, &after, sizeof before) == 0,
           "8: and its view did not change");

        /* clearing the kind releases the reference; only then can it die */
        ck(lz2_obj_set_decl_kind(p, 950u, LZ2_KIND_NONE) == LZ_OK, "8: clear the kind");
        ck(lz2_obj_find(p, (uint32_t)LZ2_KIND_ABBREV, &kh8) == LZ_OK &&
           lz2_obj_unref(p, kh8) == LZ_OK, "8: now the kind can be released");
        ck(lz2_obj_kind_get(p, LZ2_KIND_ABBREV, &kt8) == LZ_E_OBJ_NOT_FOUND,
           "8: **and it is really gone**");
        ck(lz2_obj_invariant(p) == LZ_OK, "8: the invariant holds (nothing names a dead kind)");
    }

    /*  对**全部 13 个默认**逐一验证三列是**派生量**而非任意值：
     * `assume_like + trusted_base == 1`（trust 只有两个取值）、`opaque_like == (down != YES)`、
     * 三列都只能是 0/1。`opaque_like` 在此以前**一条行为判据都没有**。 */
    {
        uint32_t n;
        int all_ok = 1;
        int seen = 0;

        for (n = 1u; n <= 13u; n += 1u) {
            lz2_kind_type kk;
            lz2_kind_row_trust tk;

            if (lz2_obj_kind_get(p, (lz2_kind)n, &kk) != LZ_OK) continue;
            seen += 1;
            lz2_obj_kind_view_trust(&kk, LZ2_MOD_NONE, &tk);
            if (tk.assume_like + tk.trusted_base != 1) all_ok = 0;
            if (tk.opaque_like != ((kk.down != LZ2_DOWN_YES) ? 1 : 0)) all_ok = 0;
            if ((tk.assume_like | tk.opaque_like | tk.trusted_base) > 1) all_ok = 0;
        }
        ck(seen > 0, "9 setup: at least one default kind is readable");
        ck(all_ok, "**9: the three trust columns are DERIVED, for every kind**");
    }

    /*  上面那条对 13 个默认**没有鉴别力**（它们在 trust
     * 三列上完全同值）。这里用一条**不同**的合法记录（`trust=EVIDENCE`、`down=NO_ALL`）
     * 把映射钉住：期望 `(assume_like, opaque_like, trusted_base) == (0, 1, 1)`。
     * 若 `opaque_like` 或 `trusted_base` 被改成常量，这一条会红。 */
    {
        lz2_obj_pool *cq = NULL;
        static _Alignas(8) unsigned char slots_q[1 << 15];
        static _Alignas(8) unsigned char ctl_q[4096];
        lz2_kind_type kq;
        lz2_kind_row_trust tq;
        lz2_handle hq = LZ2_HANDLE_NONE;

        cq = lz2_obj_pool_placement_new(ctl_q);
        ck(cq != NULL && lz2_obj_pool_init(cq, slots_q, sizeof slots_q, 16u) == LZ_OK,
           "10 setup: a clean pool");
        ck(lz2_obj_kind_get(p, LZ2_KIND_THEOREM, &kq) == LZ_OK,
           "10 setup: read a legal record");
        kq.k = LZ2_KIND_THEOREM;
        kq.trust = LZ2_TRUST_EVIDENCE;
        kq.down = LZ2_DOWN_NO_ALL;
        if (lz2_obj_kind_register(cq, &kq, &hq) == LZ_OK) {
            lz2_obj_kind_view_trust(&kq, LZ2_MOD_NONE, &tq);
            ck(tq.assume_like == 0 && tq.opaque_like == 1 && tq.trusted_base == 1,
               "**10: trust = EVIDENCE, down = NO_ALL => (0, 1, 1)** (the mapping, not a constant)");
        } else {
            ck(0, "10 setup: a legal (EVIDENCE, NO_ALL) record must register");
        }
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_kind_type c13, ctor, def, thm;
        lz2_kind_type elim_def, ca_bad;
        lz2_kind_row_sig sg_none, sg_opa;
        lz2_kind_row_341 r_def_opa;
        lz2_kind_row_trust tq_ev, tq_thm;
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_handle d900 = LZ2_HANDLE_NONE;

        memset(&c13, 0, sizeof c13);
        memset(&ctor, 0, sizeof ctor);
        memset(&def, 0, sizeof def);
        memset(&thm, 0, sizeof thm);
        {
            lz2_err g13, gc, gd, gt;

            g13 = lz2_obj_kind_get(p, (lz2_kind)13, &c13);
            gc = lz2_obj_kind_get(p, LZ2_KIND_CTOR, &ctor);
            gd = lz2_obj_kind_get(p, LZ2_KIND_DEF, &def);
            gt = lz2_obj_kind_get(p, LZ2_KIND_THEOREM, &thm);
            ck(g13 == LZ_OK && gc == LZ_OK && gd == LZ_OK && gt == LZ_OK,
               "违规样例 setup：component(13)/ctor/def/theorem 四条记录都可读");
        }

        /* A 对应判据 1/5：第 13 个 kind 是池里的对象，12 行的表却说它不存在。 */
        ck(bad_kind_table_has(13u) == 0,
           "**违规样例 A：12 行的 kind 表把第 13 类（component）答成\"不存在\"**"
           "（判据 5 \"every k in 1..LZ2_KIND_LAST is an object\" 抓它）");
        ck((uint32_t)c13.k == 13u && bad_kind_table_has(12u) == 1,
           "违规样例 A：实测池里确有 k=13；而 12 行表仍覆盖前 12 类（非恒真）");

        /* B 对应判据 2 的 C-e。 */
        elim_def = mk(LZ2_KIND_DEF, 1, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,
                      LZ2_PROP_NO, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_PRESENT);
        ca_bad = mk(LZ2_KIND_DEF, 0, 0, LZ2_DVIS_FULL, LZ2_KCONV_NO,
                    LZ2_PROP_NA, LZ2_DOWN_YES, LZ2_TRUST_NONE, LZ2_ELIM_NA);
        ck(bad_kind_validate_no_elim(&elim_def) == LZ_OK,
           "**违规样例 B：漏掉 C-e 的校验把\"elim 出现在非归纳型上\"答成合法**"
           "（判据 2 的 C-e 断言抓它）");
        ck(lz2_obj_kind_register(p, &elim_def, &h) == LZ_E_OM_KIND_CONSTRAINT &&
           bad_kind_validate_no_elim(&ca_bad) == LZ_E_OM_KIND_CONSTRAINT,
           "违规样例 B：真实校验拒绝它（与\"合法\"不同）；且该漏项实现仍拒绝 C-a（非恒真）");

        /* C 对应判据 4：投影是 (KindType, mod) 的函数。 */
        lz2_obj_kind_view_sig(&ctor, LZ2_MOD_NONE, &sg_none);
        lz2_obj_kind_view_sig(&ctor, LZ2_MOD_OPAQUE, &sg_opa);
        ck(bad_sig_change_ignores_mod(ctor.sig_visible, LZ2_MOD_OPAQUE) == 1 &&
           sg_opa.sig_change == 0 && sg_none.sig_change == 1,
           "**违规样例 C：丢掉 mod 的 sig 投影把 opaque 下的 sig_change 答成 1，"
           "实测是 0**；无 mod 时实测 1（非恒真）⇒ 判据 4 抓它");

        /* D 对应判据 4/7：mod 只削弱可见性，不是 kind 属性。 */
        lz2_obj_kind_view_341(&def, LZ2_MOD_OPAQUE, &r_def_opa);
        ck(bad_view_341_prop(LZ2_PROP_YES, LZ2_MOD_OPAQUE) == LZ2_PROP_NA &&
           r_def_opa.prop == LZ2_PROP_YES &&
           bad_view_341_prop(LZ2_PROP_YES, LZ2_MOD_NONE) == LZ2_PROP_YES,
           "**违规样例 D：把 mod 当 kind 属性的实现把 opaque 下的 prop 答成 NA，"
           "实测仍是 YES**；无 mod 时两者都为 YES（非恒真）⇒ 判据 4/7 抓它");

        /* E 对应判据 9/10：三列是派生量，opaque_like 由 down 派生。 */
        {
            lz2_kind_type ev = thm;

            ev.trust = LZ2_TRUST_EVIDENCE;
            ev.down = LZ2_DOWN_NO_ALL;
            lz2_obj_kind_view_trust(&ev, LZ2_MOD_NONE, &tq_ev);
            lz2_obj_kind_view_trust(&thm, LZ2_MOD_NONE, &tq_thm);
            ck(bad_opaque_like_ignores_down(ev.down) == 0 && tq_ev.opaque_like == 1 &&
               tq_ev.trusted_base == 1 && bad_opaque_like_ignores_down(thm.down) == 0 &&
               tq_thm.opaque_like == 0,
               "**违规样例 E：漏掉 down 的 trust 视图把 EVIDENCE/NO_ALL 的 opaque_like "
               "答成 0，实测是 1**；DOWN_YES 时两者都为 0（非恒真）⇒ 判据 10 抓它");
        }

        /* F 对应判据 6：kind_at 必须先看对象是不是 KIND。 */
        ck(lz2_obj_find(p, 900u, &d900) == LZ_OK &&
           lz2_obj_kind_at(p, d900, &c13) == LZ_E_BAD_REF &&
           bad_kind_at_accepts_any(1) == LZ_OK,
           "**违规样例 F：不查类型的 kind_at 只要条目存在就答 OK，实测对声明答 "
           "BAD_REF** ⇒ 判据 6 抓它");
    }

    printf("\n================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}