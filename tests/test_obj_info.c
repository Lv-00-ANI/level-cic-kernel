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
 * ⚠ One slot per header. `[R181]` a shared slot failed immediately:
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

int main(void)
{
    lz2_obj_pool *p;
    lz2_handle h = 0, h2 = 0, conf = 0;
    lz2_term nm1 = 0, nm2 = 0, nm3 = 0, got = 0, sra_ = 0;
    uint64_t v = 0;
    uint8_t M = (uint8_t)(LZ2_OBJ_INFO_CREATOR | LZ2_OBJ_INFO_NAME |
                          LZ2_OBJ_INFO_QUOTA | LZ2_OBJ_INFO_EXTENDED);

    printf("LevelZero kernel v2 - optional-header values + K-7.4 locate\n");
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
    /* ★ **R263（OBJ-SCALAR32）**：标量存储是 32 位 ⇒ 超 32 位的值**拒绝**，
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
    /* R186: now h is the ONLY holder of nm1, so the `self` exclusion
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

    
    /* ---- D5 (R184): a name too big for struct_eq's budget must NOT be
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


    /* ---- R190 (audit #10 D1): a name whose comparison overflows struct_eq's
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


    /* ---- R192 (audit #10 D7): a term-valued header must carry a REAL handle ---- */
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


    /* ---- R198 (audit #11 D6): the counter is ITERATIVE, so depth is not a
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

printf("\n===========================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}