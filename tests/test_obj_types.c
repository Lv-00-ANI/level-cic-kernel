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
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   四个错误实现，对应"二分读错了字段 / 漏了一条守卫"这一类缺陷：
 *     · `bad_is_instance_by_type` 只看 `type_id != META` ⇒ 有 cid 的登记记录也成了实例；
 *     · `bad_instance_type_verdict` 只查"绑没绑"，不验类型是否还活着（判据 9 红）；
 *     · `bad_bind_allowed` 只验目标是不是类型 ⇒ 判据 6/7 的两条拒绝都被放行；
 *     · `bad_type_refcount` 不把实例的引用记到类型上 ⇒ 判据 8/12 的 2 变成 1。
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：二分只看 `type_id != META` ⇒ 有 cid 的登记/声明记录（DECL/BIND）也被当成
 * "可绑定的实例"。判据 1 的"类型不是实例"它答对，判据 2/10 的二分那一半错。 */
static int bad_is_instance_by_type(uint32_t type_id, uint32_t cid)
{
    (void)cid;                                   /* 缺陷：cid 那条规则丢了 */
    return (type_id != LZ2_OBJ_TYPE_META) ? 1 : 0;
}

/* 错误 B：`instance_type` 只查"绑没绑"，不验 `meta` 是否还指向一个活着的类型对象
 * ⇒ 判据 9 的"已释放实例 ⇒ BAD_REF"与判据 5 的"死类型 ⇒ BAD_REF"都答 OK。 */
static lz2_err bad_instance_type_verdict(int bound, int type_alive)
{
    (void)type_alive;                            /* 缺陷：不做活性检查 */
    return (bound != 0) ? LZ_OK : LZ_E_OBJ_NOT_FOUND;
}

/* 错误 C：`bind_instance` 只验"目标是不是类型"，漏掉"实例自己不能是类型"与
 * "不能重复绑定" ⇒ 判据 6/7 的两条拒绝都被放行。 */
static int bad_bind_allowed(int target_is_type, int inst_is_type, int already_bound)
{
    (void)inst_is_type;                          /* 缺陷：漏了一条守卫 */
    (void)already_bound;                         /* 缺陷：又漏了一条 */
    return (target_is_type != 0) ? 1 : 0;
}

/* 错误 D：每个实例一份的类型引用被记在实例上，没有记到类型对象上 ⇒ 类型的
 * refcount 永远是 1。判据 8/12 要求 2。 */
static uint32_t bad_type_refcount(uint32_t creator_refs, uint32_t instances)
{
    (void)instances;                             /* 缺陷：实例的引用没记到类型上 */
    return creator_refs;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_handle ty = 0, ty2 = 0, ty3 = 0, a = 0, b = 0, c2 = 0, got = 0;

    printf("K-7.3 type/instance dichotomy\n");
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
    /*  an ordinary object IS an instance by type_id; it simply has no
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
    /*  `bind_instance(T, T)` is refused by the self rule, but that rule is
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

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：判据 2 —— 有 cid 的记录不是实例。 */
        ck(bad_is_instance_by_type(LZ2_OBJ_TYPE_DECL, 100u) == 1,
           "**违规样例 A：丢掉 cid 规则后，一条声明记录被答成\"实例\"**"
           "（判据 2/10 的二分要求 0）");
        ck(bad_is_instance_by_type(LZ2_OBJ_TYPE_DECL, 100u) != 0,
           "违规样例 A：即与 `lz2_obj_is_instance(声明记录) == 0` 不同");
        ck(bad_is_instance_by_type(LZ2_OBJ_TYPE_META, 0u) == 0,
           "违规样例 A 非恒真：类型对象仍不是实例（判据 1 那一半是对的）");

        /* B：判据 9 —— 死类型上的实例必须 BAD_REF。 */
        ck(bad_instance_type_verdict(1, 0) == LZ_OK,
           "**违规样例 B：绑在死类型上的实例仍答 OK**"
           "（判据 9 要求 BAD_REF，且得返回一个活句柄）");
        ck(bad_instance_type_verdict(1, 0) != LZ_E_BAD_REF,
           "违规样例 B：即与判据 9 的拒绝不同 ⇒ 调用者会拿到一个已死的类型句柄");
        ck(bad_instance_type_verdict(0, 1) == LZ_E_OBJ_NOT_FOUND,
           "违规样例 B 非恒真：未绑定对象仍答 OBJ_NOT_FOUND（判据 2 那一半是对的）");

        /* C：判据 6/7 —— 两条拒绝。 */
        ck(bad_bind_allowed(1, 1, 0) == 1,
           "**违规样例 C：一个类型对象被绑成另一个类型的实例，放行**（判据 6 要求 BAD_REF）");
        ck(bad_bind_allowed(1, 1, 0) != 0,
           "违规样例 C：即与判据 6 的拒绝不同");
        ck(bad_bind_allowed(1, 0, 1) == 1,
           "**违规样例 C：重复绑定被放行（静默重新分类）**（判据 7 要求 BAD_REF）");
        ck(bad_bind_allowed(1, 0, 1) != 0,
           "违规样例 C：即与判据 7 的拒绝不同");
        ck(bad_bind_allowed(0, 0, 0) == 0,
           "违规样例 C 非恒真：绑到非类型对象仍被拒（判据 4 那一半是对的）");

        /* D：判据 8/12 —— 类型的引用计数包含每个实例一份。 */
        ck(bad_type_refcount(1u, 1u) == 1u,
           "**违规样例 D：有 1 个实例时类型的 refcount 仍是 1**（判据 8 要求 2）");
        ck(bad_type_refcount(1u, 1u) != 2u,
           "违规样例 D：即与实测的 2 不同 ⇒ \"实例活着 ⇒ 类型活着\"失效");
        ck(bad_type_refcount(1u, 0u) == 1u,
           "违规样例 D 非恒真：没有实例时答 1（这一半是对的）");
    }

    printf("\n====================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}