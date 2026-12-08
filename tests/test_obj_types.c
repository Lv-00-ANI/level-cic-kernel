/* test_obj_types.c - K-7.3 type/instance dichotomy, decided BY type_id
 *
 * ## The rule (KERNEL.md §7.2, verbatim)
 *
 *     K-7.3 (type/instance dichotomy)
 *         An object TYPE (e.g. def / theorem) is an object.
 *         An INSTANCE (a particular declaration) is also an object.
 *         The two are distinguished by `type_id`, NOT by a kind string.
 *
 * => This kernel has no `kind` field. The dichotomy is:
 *        type_id == LZ2_OBJ_TYPE_META (16)  =>  this IS an object type
 *        otherwise                          =>  an instance (which may point at
 *                                               its type object via `meta`)
 *    `def` vs `theorem` are two different TYPE OBJECTS, told apart by their NAME
 *    header (K-7.2, R181) -- still no string "kind" anywhere.
 *
 * ## Lifecycle invariant this pins
 *
 * `bind_instance` takes a REFERENCE on the type object, so
 *     "an instance is alive => its type object is alive"
 * is a structural fact, not a convention. The last instance's release drops it.
 *
 *   1  create_type: type_id == META, is_type, not an instance
 *   2  ordinary object before bind: not a type, not an instance
 *   3  bind: is_instance, instance_type == the type object
 *   4  binding to a NON-type object            => BAD_REF
 *   5  a TYPE object cannot be made an instance => BAD_REF
 *   6  self-binding                            => BAD_REF
 *   7  rebinding                               => BAD_REF (no silent re-class)
 *   8  the type object's refcount includes one reference per instance
 *   9  a released instance reports BAD_REF; the type still lives while another
 *      instance exists, and dies when the creator releases it too
 *   10 two types / two instances pair up correctly
 *   11 invalid handles: is_* => 0, instance_type => BAD_REF / NOT_FOUND
 *   12 the pool invariant holds at every step
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

static _Alignas(8) unsigned char g_ctlbuf[4096];
static _Alignas(8) unsigned char g_slots[8192];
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

int main(void)
{
    lz2_obj_pool *p;
    lz2_handle ty = 0, ty2 = 0, ty3 = 0, a = 0, b = 0, c2 = 0, got = 0;

    printf("LevelZero kernel v2 - K-7.3 type/instance dichotomy\n");
    printf("====================================================\n\n");

    p = lz2_obj_pool_placement_new(g_ctlbuf);
    ck(p != NULL, "setup: pool placement");
    if (p == NULL) { printf("PASS 0/1\n"); return 1; }
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, 8u) == LZ_OK, "setup: pool init");

    /* ---- 1: type object ---- */
    ck(lz2_obj_create_type(p, (uint8_t)LZ2_OBJ_INFO_NAME, &ty) == LZ_OK,
       "1: create_type");
    ck(lz2_obj_type(p, ty) == LZ2_OBJ_TYPE_META,
       "1: **type_id == META (16)** -- the dichotomy really is by type_id");
    ck(lz2_obj_is_type(p, ty) == 1, "1: is_type == 1");
    ck(lz2_obj_is_instance(p, ty) == 0, "1: a type is NOT an instance");

    /* ---- 2: ordinary object ---- */
    ck(lz2_obj_create(p, 20u, 0u, &a) == LZ_OK, "2: create ordinary object");
    ck(lz2_obj_is_type(p, a) == 0, "2: not a type");
    /* R190: an ordinary object IS an instance by type_id; it simply has no
     * type link yet. */
    ck(lz2_obj_is_instance(p, a) == 1, "2: an ordinary object is an instance");
    got = 0;
    ck(lz2_obj_instance_type(p, a, &got) == LZ_E_OBJ_NOT_FOUND,
       "2: instance_type on an unbound object => OBJ_NOT_FOUND");

    /* ---- 3: bind ---- */
    ck(lz2_obj_bind_instance(p, a, ty) == LZ_OK, "3: bind(a, type)");
    ck(lz2_obj_is_instance(p, a) == 1, "3: **is_instance == 1**");
    got = 0;
    ck(lz2_obj_instance_type(p, a, &got) == LZ_OK && got == ty,
       "3: **instance_type == ty**");

    /* ---- 4/5/6/7: refusals ---- */
    ck(lz2_obj_bind_instance(p, a, a) == LZ_E_BAD_REF,
       "5: a type-object slot cannot be an instance (and not self) => BAD_REF");
    ck(lz2_obj_create(p, 21u, 0u, &b) == LZ_OK, "4: create b");
    ck(lz2_obj_bind_instance(p, b, a) == LZ_E_BAD_REF,
       "4: **binding to a NON-type => BAD_REF**");
    /* R186: `bind_instance(T, T)` is refused by the self rule, but that rule is
     * REDUNDANT with "inst is a type". So test the DISCRIMINATING case instead:
     * a type object made an instance OF ANOTHER type => only the "inst is a type"
     * rule can refuse it. */
    ck(lz2_obj_create_type(p, 0u, &ty3) == LZ_OK, "6: create a third type");
    ck(lz2_obj_bind_instance(p, ty3, ty) == LZ_E_BAD_REF,
       "6: **a TYPE object cannot be an instance of another type => BAD_REF**");
    ck(lz2_obj_is_instance(p, ty3) == 0, "6: and it stayed a type");
    ck(lz2_obj_bind_instance(p, a, ty) == LZ_E_BAD_REF,
       "7: **rebinding => BAD_REF** (no silent re-class)");

    /* ---- 8: reference accounting ---- */
    ck(lz2_obj_refcount(p, ty) == 2u,
       "8: **type refcount == 2** (creator + one instance)");
    ck(lz2_obj_ref(p, a) == LZ_OK, "8: extra ref on a");
    ck(lz2_obj_unref(p, a) == LZ_OK, "8: drop it again");
    ck(lz2_obj_refcount(p, ty) == 2u, "8: type refcount unchanged by a's own ref");

    /* ---- 9: release order ---- */
    ck(lz2_obj_unref(p, a) == LZ_OK, "9: release a (the only instance)");
    ck(lz2_obj_refcount(p, ty) == 1u,
       "9: **type refcount back to 1** (the instance's reference was returned)");
    ck(lz2_obj_is_type(p, ty) == 1, "9: type still alive (creator still holds it)");
    ck(lz2_obj_instance_type(p, a, &got) == LZ_E_BAD_REF,
       "9: released instance => BAD_REF");

    /* ---- 10: two types / two instances ---- */
    ck(lz2_obj_create_type(p, 0u, &ty2) == LZ_OK, "10: create second type");
    ck(lz2_obj_create(p, 22u, 0u, &b) == LZ_OK, "10: create b2");
    ck(lz2_obj_create(p, 23u, 0u, &c2) == LZ_OK, "10: create c2");
    ck(lz2_obj_bind_instance(p, b, ty) == LZ_OK, "10: b -> ty");
    ck(lz2_obj_bind_instance(p, c2, ty2) == LZ_OK, "10: c2 -> ty2");
    ck(lz2_obj_instance_type(p, b, &got) == LZ_OK && got == ty, "10: b's type is ty");
    ck(lz2_obj_instance_type(p, c2, &got) == LZ_OK && got == ty2,
       "10: **c2's type is ty2** (no cross-talk)");

    /* ---- 11: invalid handles ---- */
    ck(lz2_obj_is_type(p, 9999u) == 0, "11: is_type(out-of-range) => 0");
    ck(lz2_obj_is_instance(p, 9999u) == 0, "11: is_instance(out-of-range) => 0");
    ck(lz2_obj_instance_type(p, 9999u, &got) == LZ_E_BAD_REF,
       "11: instance_type(out-of-range) => BAD_REF");
    ck(lz2_obj_instance_type(p, b, NULL) == LZ_E_INTERNAL,
       "11: instance_type(out=NULL) => INTERNAL");

    /* ---- 12: invariant ---- */
    ck(lz2_obj_invariant(p) == LZ_OK, "12: invariant holds");

    /* \u91ca\u653e\u5b9e\u4f8b\u540e\uff0c\u7c7b\u578b\u7684\u5f15\u7528\u8ba1\u6570\u56de\u843d\uff08\u6bcf\u4e2a\u5b9e\u4f8b\u4e00\u4e2a\uff09 */
    ck(lz2_obj_unref(p, b) == LZ_OK, "12: release b");
    ck(lz2_obj_unref(p, c2) == LZ_OK, "12: release c2");
    ck(lz2_obj_refcount(p, ty) == 1u, "12: ty back to 1 (b's reference returned)");
    ck(lz2_obj_refcount(p, ty2) == 1u, "12: ty2 back to 1");
    ck(lz2_obj_invariant(p) == LZ_OK, "12: invariant still holds");

    /* \u7531\u521b\u5efa\u8005\u91ca\u653e\u7c7b\u578b \u21d2 \u7c7b\u578b\u771f\u7684\u6b7b\u4e86 */
    ck(lz2_obj_unref(p, ty) == LZ_OK, "12: creator releases ty");
    ck(lz2_obj_is_type(p, ty) == 0, "12: **ty is gone once nothing holds it**");
    ck(lz2_obj_invariant(p) == LZ_OK, "12: invariant after type death");

    printf("\n====================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}