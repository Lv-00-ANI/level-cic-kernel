/* test_obj_info.c - K-7.1/K-7.2 optional-header VALUES + K-7.4 locate (kernel level)
 *
 * ## Why this exists (the architectural ruling: object system is kernel-level)
 *
 * Before R181 the kernel could only ask "does object X HAVE a NAME header"
 * (`info_mask`). It could not ask "what IS the name". That half was still a
 * frontend job. Same for K-7.4: `locate` -- arbitration of rename conflicts --
 * is specified as KERNEL work ("locate 在内核裁决重名冲突 ... 属于判定").
 *
 * ## Representation
 *
 *   scalar headers (CREATOR/HANDLE/QUOTA/PROCESS/AUDIT/PADDING) : uint64_t
 *   term headers   (NAME/EXTENDED)                             : lz2_term
 *
 *  One slot per header. `` a shared slot failed immediately:
 *     set NAME = nm1 ; set EXTENDED = nm3   => nm1 was OVERWRITTEN
 *   (one slot can express only one fact, P-51.4's converse).
 *
 * ## What is pinned
 *
 *   1  scalar round-trip on TWO headers of one object (no overwrite)
 *   2  term round-trip on NAME and EXTENDED (no overwrite)
 *   3  header NOT in the mask                => LZ_E_OBJ_NOT_FOUND
 *   4  bit == 0 or a composite mask          => LZ_E_BAD_REF
 *   5  scalar on NAME / term on QUOTA        => LZ_E_BAD_REF (kind mismatch)
 *   6  term = LZ2_TERM_NONE                  => LZ_E_BAD_REF
 *   7  bad / freed handle                    => LZ_E_BAD_REF
 *   8  locate finds the OTHER object with that name
 *   9  locate compares STRUCTURALLY: two structurally equal names with
 *      DIFFERENT handles still conflict      (the R178 lesson)
 *   10 a value that lives only in EXTENDED does NOT take part in arbitration
 *   11 `self` is excluded from the search
 *   12 a released object is not reported
 *   13 name == NONE => BAD_REF ; p == NULL => OK and 0 ; out == NULL => INTERNAL
 *   14 the pool invariant holds after all value writes
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节的 `bad_*`）
 *
 *   六个"说得通的错误实现"，每个给出一个有据可查的错答案；它们的正确值正是上面
 *   这些判据断言的实测值，所以判据不是恒真式：
 *     · `bad_scalar_pos_shared`   六个标量头共用一个槽（文件头记的失败形态）
 *                                 ⇒ 判据 1 读到 CREATOR == 1048576（写的是 42）；
 *     · `bad_term_pos_shared`     NAME/EXTENDED 共用一个槽 ⇒ 判据 2 读 NAME 得 nm3；
 *     · `bad_get_scalar_absent_default` 把"缺头"答成"值 0 且 OK" ⇒ 判据 3；
 *     · `bad_is_single_bit`       只查"非 0" ⇒ 判据 4 的复合掩码被放行；
 *     · `bad_locate_handle_eq`    用句柄相等代替结构相等 ⇒ 判据 9（R178 的教训）；
 *     · `bad_locate_sees_extended` 把两个项槽都当名字 ⇒ 判据 10（EXTENDED 不仲裁）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 21];
static _Alignas(8) unsigned char g_ctlbuf[4096];
static _Alignas(8) unsigned char g_slots[4096];
static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

static lz2_term srt(lz2_level l)
{
    lz2_term t = 0;
    (void)lz2_sort(&g_a, l, &t);
    return t;
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：标量头**共用一个槽**（`scalar_pos` 退化成 0）。文件头记的正是这一形态：
 * "共用槽立刻失败 —— set NAME = nm1 ; set EXTENDED = nm3 => nm1 被覆盖"。
 * 判据 1 要求两个标量同时存活（"get CREATOR still 42"），所以它能抓出它。 */
static uint32_t bad_scalar_pos_shared(uint8_t bit)
{
    (void)bit;                          /* 缺陷：所有标量落到同一个位置 */
    return 0u;
}

/* 错误 B：项头**共用一个槽**（`term_pos` 退化成 0）⇒ NAME 与 EXTENDED 互相覆盖。
 * 判据 2 要求 "get NAME still nm1"（EXTENDED 没有覆盖它）。 */
static uint32_t bad_term_pos_shared(uint8_t bit)
{
    (void)bit;                          /* 缺陷：两个项头落到同一个位置 */
    return 0u;
}

/* 错误 C：把"对象没有这个头"当成"值为 0"——给默认值比报错更"友好"。
 * 判据 3 要求 OBJ_NOT_FOUND：缺头与值 0 是两件事。 */
static lz2_err bad_get_scalar_absent_default(int present, uint64_t stored, uint64_t *out)
{
    if (out == NULL) return LZ_E_INTERNAL;
    *out = (present != 0) ? stored : (uint64_t)0u;
    return LZ_OK;                       /* 缺陷：缺头也报成功 */
}

/* 错误 D：`is_single_bit` 只要求"非 0"（把复合掩码当成"多选"顺手支持）。
 * 判据 4 要求复合掩码 => BAD_REF：8 个位各有含义，任何组合都不是"一个头"。 */
static int bad_is_single_bit(uint8_t bit)
{
    return (bit != 0u) ? 1 : 0;         /* 缺陷：复合掩码也被接受 */
}

/* 错误 E：`locate` 用**句柄相等**代替结构相等。R178 的教训是：结构相同的两个名字
 * （不同的项句柄）必须冲突；判据 9 把它钉住。 */
static int bad_locate_handle_eq(int is_self, uint32_t stored, uint32_t query)
{
    if (is_self != 0) return 0;
    return (stored == query) ? 1 : 0;   /* 缺陷：比句柄，不比结构 */
}

/* 错误 F：`locate` 把**两个项槽都**当成名字来比对 ⇒ 只存在 EXTENDED 里的值也被判为
 * 重名冲突。判据 10：EXTENDED 不是名字，不参与仲裁。 */
static int bad_locate_sees_extended(uint32_t name_slot, uint32_t ext_slot, uint32_t query)
{
    return (name_slot == query || ext_slot == query) ? 1 : 0;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_handle h = 0, h2 = 0, conf = 0;
    lz2_term nm1 = 0, nm2 = 0, nm3 = 0, got = 0, sra_ = 0;
    uint64_t v = 0;
    uint8_t M = (uint8_t)(LZ2_OBJ_INFO_CREATOR | LZ2_OBJ_INFO_NAME |
                          LZ2_OBJ_INFO_QUOTA | LZ2_OBJ_INFO_EXTENDED);

    printf("optional-header values + K-7.4 locate\n");
    printf("===========================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u) == LZ_OK, "setup: arena");
    p = lz2_obj_pool_placement_new(g_ctlbuf);
    ck(p != NULL, "setup: pool placement");
    if (p == NULL) { printf("PASS 0/1\n"); return 1; }
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, 8u) == LZ_OK, "setup: pool init");

    nm1 = srt(0u);
    sra_ = nm1;
    nm2 = srt(0u);          /* structurally equal, DIFFERENT handle */
    nm3 = srt(1u);          /* genuinely different */

    ck(lz2_obj_create(p, 20u, M, &h) == LZ_OK, "1: create(mask = C|N|Q|E)");

    /* ---- 1: scalar headers, two of them on one object ---- */
    ck(lz2_obj_set_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_CREATOR, 42u) == LZ_OK,
       "1: set CREATOR = 42");
    ck(lz2_obj_set_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_QUOTA, 1048576u) == LZ_OK,
       "1: set QUOTA = 1048576");
    ck(lz2_obj_get_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_CREATOR, &v) == LZ_OK &&
       v == 42u, "1: **get CREATOR still 42** (QUOTA did not overwrite it)");
    ck(lz2_obj_get_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_QUOTA, &v) == LZ_OK &&
       v == 1048576u, "1: **get QUOTA == 1048576**");

    /* ---- 2: term headers, two of them ---- */
    ck(lz2_obj_set_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, nm1) == LZ_OK,
       "2: set NAME = nm1");
    ck(lz2_obj_set_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_EXTENDED, nm3) == LZ_OK,
       "2: set EXTENDED = nm3");
    ck(lz2_obj_get_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got) == LZ_OK &&
       got == nm1, "2: **get NAME still nm1** (EXTENDED did not overwrite it)");
    ck(lz2_obj_get_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_EXTENDED, &got) == LZ_OK &&
       got == nm3, "2: **get EXTENDED == nm3**");

    /* ---- 3: header absent from the mask ---- */
    ck(lz2_obj_get_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_HANDLE, &v) ==
       LZ_E_OBJ_NOT_FOUND, "3: **absent header => OBJ_NOT_FOUND** (read)");
    /*  标量存储是 32 位 ⇒ 超 32 位的值**拒绝**，
     * 而不是截断。此前它们是 `uint64_t[6]`（48 字节）；现在 24 字节。 */
    ck(lz2_obj_set_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_CREATOR,
                               (uint64_t)0xFFFFFFFFu) == LZ_OK,
       "3c: a 32-bit value is accepted");
    ck(lz2_obj_set_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_CREATOR,
                               (uint64_t)0x100000000ull) == LZ_E_BAD_REF,
       "3c: **0x1_0000_0000 is REFUSED** (32-bit storage, an error not a truncation)");
    ck(lz2_obj_get_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_CREATOR, &v) == LZ_OK &&
       v == (uint64_t)0xFFFFFFFFu, "3c: and the stored value is the full 32 bits");

    ck(lz2_obj_set_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_HANDLE, 7u) ==
       LZ_E_OBJ_NOT_FOUND, "3: **absent header => OBJ_NOT_FOUND** (write)");

    /* ---- 4: invalid bit ---- */
    ck(lz2_obj_get_info_scalar(p, h, 0u, &v) == LZ_E_BAD_REF, "4: bit == 0 => BAD_REF");
    ck(lz2_obj_get_info_scalar(p, h,
                               (uint8_t)(LZ2_OBJ_INFO_CREATOR | LZ2_OBJ_INFO_QUOTA),
                               &v) == LZ_E_BAD_REF,
       "4: composite mask => BAD_REF");

    /* ---- 5: kind mismatch ---- */
    ck(lz2_obj_set_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_NAME, 1u) == LZ_E_BAD_REF,
       "5: scalar on NAME => BAD_REF");
    ck(lz2_obj_set_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_QUOTA, nm1) == LZ_E_BAD_REF,
       "5: term on QUOTA => BAD_REF");

    /* ---- 6: empty term value ---- */
    ck(lz2_obj_set_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, LZ2_TERM_NONE) ==
       LZ_E_BAD_REF, "6: NAME = NONE => BAD_REF");

    /* ---- 8 / 11: locate ---- */
    ck(lz2_obj_create(p, 21u, (uint8_t)LZ2_OBJ_INFO_NAME, &h2) == LZ_OK,
       "8: create second object");
    ck(lz2_obj_set_info_term(&g_a, p, h2, (uint8_t)LZ2_OBJ_INFO_NAME, nm1) == LZ_OK,
       "8: h2.NAME = nm1 (same name as h)");
    conf = 0;
    ck(lz2_obj_locate(&g_a, p, nm1, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf != LZ2_HANDLE_NONE, "8: **locate reports a rename conflict**");
    conf = 0;
    ck(lz2_obj_locate(&g_a, p, nm1, h2, &conf) == LZ_OK && conf == h,
       "11: **self = h2 => the conflict is h**");

    /* ---- 9: structural equality, different handles ---- */
    conf = 0;
    ck(lz2_obj_locate(&g_a, p, nm2, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf != LZ2_HANDLE_NONE,
       "9: **structurally equal names with DIFFERENT handles still conflict**");

    /* ---- 10: a value only in EXTENDED is not a name ---- */
    conf = 0;
    ck(lz2_obj_locate(&g_a, p, nm3, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf == LZ2_HANDLE_NONE,
       "10: **EXTENDED-only value does not take part in arbitration**");

    /* ---- 12: released object is not reported ---- */
    ck(lz2_obj_unref(p, h2) == LZ_OK, "12: release h2");
    conf = 0;
    ck(lz2_obj_locate(&g_a, p, nm1, LZ2_HANDLE_NONE, &conf) == LZ_OK && conf == h,
       "12: **after release only h remains as the conflict**");
    /*  now h is the ONLY holder of nm1, so the `self` exclusion
     * becomes discriminating: excluding h must yield NO conflict. */
    conf = 0;
    ck(lz2_obj_locate(&g_a, p, nm1, h, &conf) == LZ_OK && conf == LZ2_HANDLE_NONE,
       "12: **self exclusion is real**: the sole holder is not a conflict with itself");

    /* ---- 13: boundaries ---- */
    conf = 0;
    ck(lz2_obj_locate(&g_a, p, LZ2_TERM_NONE, LZ2_HANDLE_NONE, &conf) ==
       LZ_E_BAD_REF, "13: name == NONE => BAD_REF");
    conf = 0;
    ck(lz2_obj_locate(&g_a, NULL, nm1, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
       conf == LZ2_HANDLE_NONE, "13: **empty object layer => OK and 0** (no crash)");
    ck(lz2_obj_locate(&g_a, p, nm1, LZ2_HANDLE_NONE, NULL) == LZ_E_INTERNAL,
       "13: out_conflict == NULL => INTERNAL");

    /* ---- 7: bad handles ---- */
    ck(lz2_obj_set_info_scalar(p, 9999u, (uint8_t)LZ2_OBJ_INFO_CREATOR, 1u) ==
       LZ_E_BAD_REF, "7: out-of-range handle => BAD_REF");
    ck(lz2_obj_unref(p, 9999u) == LZ_E_BAD_REF,
       "7: unref of an out-of-range handle => BAD_REF");

    /* ---- 14: invariant ---- */
    ck(lz2_obj_invariant(p) == LZ_OK, "14: invariant holds after value writes");

    
    /* ---- D5 : a name too big for struct_eq's budget must NOT be
     * silently treated as "no conflict". 8200 nested Apps > LZ2_OBJ_LOCATE_NODES
     * (8192), so the comparison cannot be trusted. ---- */
    {
        lz2_handle big = 0, big2 = 0;
        lz2_term b1 = 0, b2 = 0, b3 = 0;
        uint32_t k2;

        b1 = srt(0u);
        for (k2 = 0u; k2 < 8200u; k2 += 1u) {
            lz2_term nx = 0;
            (void)lz2_app(&g_a, sra_, b1, &nx);
            b1 = nx;
        }
        b2 = srt(0u);
        for (k2 = 0u; k2 < 8200u; k2 += 1u) {
            lz2_term nx = 0;
            (void)lz2_app(&g_a, sra_, b2, &nx);
            b2 = nx;
        }
        ck(lz2_obj_create(p, 30u, (uint8_t)LZ2_OBJ_INFO_NAME, &big) == LZ_OK,
           "D5: create an object with a huge NAME");
        ck(lz2_obj_set_info_term(&g_a, p, big, (uint8_t)LZ2_OBJ_INFO_NAME, b1) == LZ_OK,
           "D5: store the huge name");
        conf = 0;
        ck(lz2_obj_locate(&g_a, p, b2, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
           conf != LZ2_HANDLE_NONE,
           "D5: **a huge name that is too big to compare is reported as a CONFLICT**"
           " (before: silently 'no conflict' => the rename went through)");

        ck(lz2_obj_create(p, 31u, (uint8_t)LZ2_OBJ_INFO_NAME, &big2) == LZ_OK,
           "D5: second huge-name object");
        b3 = srt(1u);
        for (k2 = 0u; k2 < 8200u; k2 += 1u) {
            lz2_term nx = 0;
            (void)lz2_app(&g_a, sra_, b3, &nx);
            b3 = nx;
        }
        ck(lz2_obj_set_info_term(&g_a, p, big2, (uint8_t)LZ2_OBJ_INFO_NAME, b3) == LZ_OK,
           "D5: store a huge but DIFFERENT name");
        conf = 0;
        ck(lz2_obj_locate(&g_a, p, b3, big2, &conf) == LZ_OK && conf != LZ2_HANDLE_NONE,
           "D5: conservative => an undecidable comparison counts as a conflict");
    }


    /* ----  a name whose comparison overflows struct_eq's
     * SLOT STACK (2048) -- not just its step budget -- must be reported as a
     * conflict. Before: the node count ignored table elements, so "both small"
     * was believed and the duplicate sailed through. ---- */
    {
        lz2_handle big3 = 0;
        lz2_term v0 = 0, i1 = 0, i2 = 0;
        lz2_table pt1, pt2, ct1, ct2, emp2;
        uint32_t k3;

        emp2.mark = (size_t)-1;
        emp2.head = 0u;
        (void)lz2_table_new(&g_a, &emp2);
        (void)lz2_var(&g_a, 0u, &v0);

        pt1.mark = (size_t)-1; pt1.head = 0u;
        (void)lz2_table_new(&g_a, &pt1);
        for (k3 = 0u; k3 < 2100u; k3 += 1u) {
            (void)lz2_fill(&g_a, &pt1, (uint32_t)v0);
        }
        pt2.mark = (size_t)-1; pt2.head = 0u;
        (void)lz2_table_new(&g_a, &pt2);
        for (k3 = 0u; k3 < 2100u; k3 += 1u) {
            (void)lz2_fill(&g_a, &pt2, (uint32_t)v0);
        }
        ct1.mark = (size_t)-1; ct1.head = 0u;
        (void)lz2_table_new(&g_a, &ct1);
        (void)lz2_fill(&g_a, &ct1, (uint32_t)v0);
        ct2.mark = (size_t)-1; ct2.head = 0u;
        (void)lz2_table_new(&g_a, &ct2);
        (void)lz2_fill(&g_a, &ct2, (uint32_t)v0);

        ck(lz2_ind(&g_a, pt1, emp2, ct1, &i1) == LZ_OK, "D1: build a wide Ind (2100 params)");
        ck(lz2_ind(&g_a, pt2, emp2, ct2, &i2) == LZ_OK, "D1: build an identical second one");
        ck(i1 != i2, "D1: different handles");

        ck(lz2_obj_create(p, 40u, (uint8_t)LZ2_OBJ_INFO_NAME, &big3) == LZ_OK,
           "D1: object with a wide NAME");
        ck(lz2_obj_set_info_term(&g_a, p, big3, (uint8_t)LZ2_OBJ_INFO_NAME, i1) == LZ_OK,
           "D1: store it");
        conf = 0;
        ck(lz2_obj_locate(&g_a, p, i2, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
           conf != LZ2_HANDLE_NONE,
           "D1: **an UNDECIDABLE comparison counts as a conflict**"
           " (before: struct_eq returns 0 on slot-stack overflow => silent release)");
    }


    /* ----  a term-valued header must carry a REAL handle ---- */
    {
        lz2_handle hm = 0;
        lz2_term dummy = 0;

        ck(lz2_obj_create(p, 50u, (uint8_t)LZ2_OBJ_INFO_NAME, &hm) == LZ_OK,
           "D7: object with a NAME header");
        ck(lz2_obj_set_info_term(&g_a, p, hm, (uint8_t)LZ2_OBJ_INFO_NAME,
                                 (lz2_term)0x7FFFFFFFu) == LZ_E_BAD_REF,
           "D7: **set_info_term with a NON-EXISTENT handle => BAD_REF**");
        ck(lz2_obj_set_info_term(NULL, p, hm, (uint8_t)LZ2_OBJ_INFO_NAME, nm1) ==
           LZ_E_INTERNAL,
           "D7: set_info_term with no arena => INTERNAL");
        ck(lz2_obj_get_info_term(NULL, p, hm, (uint8_t)LZ2_OBJ_INFO_NAME, &dummy) ==
           LZ_E_INTERNAL,
           "D7: get_info_term with no arena => INTERNAL");
        ck(lz2_obj_set_info_term(&g_a, p, hm, (uint8_t)LZ2_OBJ_INFO_NAME, nm1) ==
           LZ_OK, "D7: a real handle is accepted");
        dummy = 0;
        ck(lz2_obj_get_info_term(&g_a, p, hm, (uint8_t)LZ2_OBJ_INFO_NAME, &dummy) ==
           LZ_OK && dummy == nm1, "D7: and round-trips");
        ck(lz2_obj_unref(p, hm) == LZ_OK, "D7: cleanup");
    }


    /* ----  the counter is ITERATIVE, so depth is not a
     * stack risk. A 900-deep name must go through locate without a blow-up. ---- */
    {
        lz2_handle hdeep = 0;
        lz2_term deep = 0;
        uint32_t kd;

        deep = srt(0u);
        for (kd = 0u; kd < 900u; kd += 1u) {
            lz2_term nx = 0;

            (void)lz2_app(&g_a, srt(0u), deep, &nx);
            deep = nx;
        }
        ck(lz2_obj_create(p, 70u, (uint8_t)LZ2_OBJ_INFO_NAME, &hdeep) == LZ_OK,
           "R198: object with a deep NAME");
        ck(lz2_obj_set_info_term(&g_a, p, hdeep, (uint8_t)LZ2_OBJ_INFO_NAME, deep) ==
           LZ_OK, "R198: store a 900-deep name");
        conf = 0;
        /* NOTE: this pool already holds a huge NAME from the R185 block, so a
         * conflict answer is EXPECTED (an untrusted comparison is conservative).
         * The claim here is only that the call COMPLETES -- no stack blow-up. */
        ck(lz2_obj_locate(&g_a, p, deep, hdeep, &conf) == LZ_OK,
           "R198: **locate completes on a 900-deep name** (iterative, no stack risk)");
        ck(lz2_obj_unref(p, hdeep) == LZ_OK, "R198: cleanup");
    }

/* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**（于是本判据能被证伪）    */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");

    /* A 对应判据 1：CREATOR 与 QUOTA 都是标量头。正确实现两个值同时存活；
     * "共用一个槽"的实现让后写的 QUOTA 覆盖 CREATOR。 */
    {
        uint32_t shared_slots[6];
        uint64_t bad_creator;
        uint32_t i;

        for (i = 0u; i < 6u; i += 1u) shared_slots[i] = 0u;
        shared_slots[bad_scalar_pos_shared((uint8_t)LZ2_OBJ_INFO_CREATOR)] = 42u;
        shared_slots[bad_scalar_pos_shared((uint8_t)LZ2_OBJ_INFO_QUOTA)] = 1048576u;
        bad_creator =
            (uint64_t)shared_slots[bad_scalar_pos_shared((uint8_t)LZ2_OBJ_INFO_CREATOR)];
        ck(bad_creator == 1048576u,
           "**违规样例 A（共用标量槽）：读 CREATOR 得到 1048576**（写进去的是 42）——"
           "判据 1 的 \"get CREATOR still 42\" 抓它");
        v = 0u;
        ck(bad_creator != 42u &&
           lz2_obj_get_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_CREATOR, &v) == LZ_OK &&
           v == (uint64_t)0xFFFFFFFFu,
           "违规样例 A：与实测**不同** —— 实测 CREATOR 仍是 3c 写入的 0xFFFFFFFF"
           "（QUOTA 没有覆盖它）⇒ 判据 1 会红");
        printf("  违规样例 A：CREATOR 读到 %llu（42 被 QUOTA 覆盖）\n",
               (unsigned long long)bad_creator);
    }

    /* B 对应判据 2：NAME 与 EXTENDED 都是项头。 */
    {
        uint32_t tv[2];
        uint32_t bad_name;
        uint32_t bi;

        for (bi = 0u; bi < 2u; bi += 1u) tv[bi] = 0u;
        tv[bad_term_pos_shared((uint8_t)LZ2_OBJ_INFO_NAME)] = (uint32_t)nm1;
        tv[bad_term_pos_shared((uint8_t)LZ2_OBJ_INFO_EXTENDED)] = (uint32_t)nm3;
        bad_name = tv[bad_term_pos_shared((uint8_t)LZ2_OBJ_INFO_NAME)];
        ck(bad_name == (uint32_t)nm3,
           "**违规样例 B（共用项槽）：读 NAME 得到 nm3 的句柄**（写进去的是 nm1）——"
           "判据 2 的 \"get NAME still nm1\" 抓它");
        got = 0;
        ck(bad_name != (uint32_t)nm1 &&
           lz2_obj_get_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got) == LZ_OK &&
           got == nm1,
           "违规样例 B：与实测**不同** —— 实测 NAME 仍是 nm1（EXTENDED 没有覆盖它）"
           "⇒ 判据 2 会红");
        printf("  违规样例 B：NAME 读到 %u（nm1 被 EXTENDED 覆盖）\n", (unsigned)bad_name);
    }

    /* C 对应判据 3：这个对象的 mask 是 C|N|Q|E，没有 HANDLE 位。 */
    {
        uint64_t bad_default = 12345u;
        lz2_err e_bad = bad_get_scalar_absent_default(0, 0u, &bad_default);

        ck(e_bad == LZ_OK && bad_default == 0u,
           "**违规样例 C（缺头当 0）：没有 HANDLE 头的对象被答成 OK 且值 0**——"
           "判据 3 要求 OBJ_NOT_FOUND（读到 0 会让调用者以为头存在）");
        v = 12345u;
        ck(e_bad != LZ_E_OBJ_NOT_FOUND &&
           lz2_obj_get_info_scalar(p, h, (uint8_t)LZ2_OBJ_INFO_HANDLE, &v) ==
           LZ_E_OBJ_NOT_FOUND && v == 12345u,
           "违规样例 C：与实测**不同** —— 实测返回 OBJ_NOT_FOUND 且不改写 *out"
           "（12345 原样保留）⇒ 判据 3 会红");
    }

    /* D 对应判据 4：复合掩码不是"多选"，它是用法错误。 */
    {
        uint8_t comp = (uint8_t)(LZ2_OBJ_INFO_CREATOR | LZ2_OBJ_INFO_QUOTA);

        ck(bad_is_single_bit(comp) == 1,
           "**违规样例 D（只查非 0）：复合掩码 CREATOR|QUOTA 被放行**——"
           "判据 4 要求 BAD_REF（位的位置不是位图容器）");
        ck(bad_is_single_bit(comp) == 1 &&
           lz2_obj_get_info_scalar(p, h, comp, &v) == LZ_E_BAD_REF &&
           bad_is_single_bit(0u) == 0,
           "违规样例 D：与实测**不同** —— 实测复合掩码是 BAD_REF；"
           "非恒真的是 bit == 0 两边都拒 ⇒ 判据 4 会红");
    }

    /* E 对应判据 9：nm1 与 nm2 结构相同、句柄不同。 */
    {
        conf = 0;
        ck(bad_locate_handle_eq(0, (uint32_t)nm1, (uint32_t)nm2) == 0,
           "**违规样例 E（句柄相等）：nm1/nm2 结构相同、句柄不同 ⇒ 答\"无冲突\"**——"
           "判据 9（R178 的教训）抓它");
        ck(lz2_obj_locate(&g_a, p, nm2, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
           conf != LZ2_HANDLE_NONE && bad_locate_handle_eq(0, (uint32_t)nm1,
                                                           (uint32_t)nm1) == 1,
           "违规样例 E：与实测**不同** —— 实测 locate(nm2) 与 h 的 nm1 结构相等，"
           "报冲突；非恒真的是同句柄仍判冲突 ⇒ 判据 9 会红");
    }

    /* F 对应判据 10：h.EXTENDED == nm3，但 EXTENDED 不是名字。 */
    {
        conf = 0;
        got = 0;
        ck(lz2_obj_get_info_term(&g_a, p, h, (uint8_t)LZ2_OBJ_INFO_EXTENDED, &got) ==
           LZ_OK && got == nm3 &&
           bad_locate_sees_extended((uint32_t)nm1, (uint32_t)nm3, (uint32_t)nm3) == 1,
           "**违规样例 F（两个项槽都当名字）：把 h 报成 nm3 的重名冲突**——"
           "前提是 h.EXTENDED == nm3；判据 10（EXTENDED 不参与仲裁）抓它");
        ck(lz2_obj_locate(&g_a, p, nm3, LZ2_HANDLE_NONE, &conf) == LZ_OK &&
           conf == LZ2_HANDLE_NONE,
           "违规样例 F：与实测**不同** —— 实测 locate(nm3) 无冲突"
           "（没有任何活对象的 NAME 是 Sort 1）⇒ 判据 10 会红");
    }

printf("\n===========================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}