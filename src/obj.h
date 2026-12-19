/* obj.h -- the object layer: object headers, the pool, naming, and serialisation.
 *
 * WHAT THIS MODULE DOES
 *
 *   L0  Object header layout. A unified header carrying type, reference count, an
 *       information mask, and a closed set of optional header fields.
 *
 *   L1  An object pool over a caller-supplied buffer. No allocation: pool_init either
 *       accepts the buffer or reports a named error. This is the same discipline as the
 *       term arena, for the same reason: a kernel that allocates cannot bound its own
 *       resources.
 *
 *   L2  Object operations: create, destroy, reference counting, the information mask,
 *       declaration and its kind constraints, name binding and lookup, and
 *       serialisation with a version field.
 *
 *   L3  Handles. A handle encodes a generation and a slot index. A retired slot may be
 *       reused; the generation is incremented on release, so a handle to a destroyed
 *       object is detected instead of silently aliasing the new object that took the
 *       slot. The bit split is defined in obj_limits.h and nowhere else.
 *
 * THE ONE INVARIANT THAT MATTERS
 *
 *   The object layer reaches the decision layer through exactly one channel, and the
 *   direction is fixed: the object layer SUPPLIES CONSTANTS; it never observes or
 *   influences how those constants are judged.
 *
 *   This is enforced structurally rather than by convention, which is the difference
 *   that matters: this header includes no decision-layer header (conv.h, infer.h and
 *   whnf.h are all absent), and exports no symbol that a judge could call. Decision code
 *   therefore cannot reach into the object layer even if someone tries.
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   Declarations verify the terms they store. A declared type must be a handle that
 *   exists in the arena, and a declared body, when present, must exist as well. Without
 *   that check a declaration could name a nonexistent type and inference would accept a
 *   constant whose type is a dangling handle.
 *
 *   A declaration records the identity of the arena at the moment of declaration: the
 *   arena address and its generation. The environment adapter compares that identity
 *   with the arena it is asked to serve, and reports a missing constant when they
 *   differ, rather than returning a handle that now denotes a different term. The caller
 *   does not supply a generation number; it is read from the arena itself, because two
 *   arenas could otherwise present the same number.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   That a pool never becomes full. Slots are recycled, but a slot is retired after its
 *   generation space is exhausted, and the total number of create-and-release cycles is
 *   bounded by capacity times the per-slot reuse count. When the pool is exhausted,
 *   creation reports `LZ_E_ARENA_FULL` until the caller supplies a larger buffer.
 *
 *   That a name is unique unless the caller asks. `set_info_term` writes a name without
 *   a check; `lz2_obj_set_name` performs the check through `locate` and refuses the
 *   write on a conflict. A caller that writes names through the low-level setter can
 *   create duplicates.
 *
 *   Any property of a payload beyond its presence. The optional headers record that a
 *   property exists; their values live in payload unions, and interpreting a payload is
 *   the caller's responsibility.
 *
 *   Concurrency. The pool is owned by the caller and is not synchronised. Several
 *   `const` readers build a cid index lazily, so they do write; a `const` pool is not a
 *   read-only pool, and concurrent calls race.
 *
 * LAYOUT OF THIS HEADER
 *
 *   Header constants and limits       obj_limits.h (the sole authority for bit widths)
 *   Error codes                       term.h (one closed enumeration for the kernel)
 *   Pool lifetime                     pool_init, placement_new, reset
 *   Object creation and destruction   create, destroy, ref, unref, close
 *   Reference counting                ref, unref, count
 *   Information mask                  has_info, set_info_*, get_info_*
 *   Declarations and kinds            declare, kind_*, bind_const
 *   Names                             set_name, locate, name lookup
 *   Serialisation                     save, load
 */
#ifndef LZ2_OBJ_H
#define LZ2_OBJ_H

#include <stddef.h>
#include <stdint.h>

#include "term.h"
#include "recursor.h"
#include "obj_limits.h"

/* ------------------------------------------------------------------ */
/* Eight optional headers: a closed set, not an extensible one         */
/* ------------------------------------------------------------------ */
/* The mask is the natural representation because a header that is not in the mask does
 * not occupy space: presence and storage are the same fact, so they cannot disagree.
 *
 * Eight is a closed number rather than a starting point. An extensible set of optional
 * headers means "anyone may add one", and a boundary that anyone may move is not a
 * boundary. Here the boundary is held by a check that fails: a mask bit outside
 * `LZ2_OBJ_INFO_ALL` would be rejected, except that the parameter is eight bits wide, so
 * the closed set is enforced by the type. */
enum {
    LZ2_OBJ_INFO_CREATOR  = 0x01u,
    LZ2_OBJ_INFO_NAME     = 0x02u,
    LZ2_OBJ_INFO_HANDLE   = 0x04u,
    LZ2_OBJ_INFO_QUOTA    = 0x08u,
    LZ2_OBJ_INFO_PROCESS  = 0x10u,
    LZ2_OBJ_INFO_AUDIT    = 0x20u,
    LZ2_OBJ_INFO_EXTENDED = 0x40u,
    LZ2_OBJ_INFO_PADDING  = 0x80u,
    LZ2_OBJ_INFO_ALL      = 0xFFu
};

/* ------------------------------------------------------------------ */
/* The base layer cannot be objectified                                */
/* ------------------------------------------------------------------ */
/* Reserved range for object types: `type_id` must be at least this value, otherwise a
 * number below `LZ2_OBJ_TYPE_MIN` (the range occupied by the term constructors) would be
 * read as an object type.
 *
 * This is a semantic lower bound, not a statement that object types stop at 15.
 * `lz2_obj_layer_ok(type_id)` answers 0 for every `type_id < 16`; the range above it is
 * open to user-defined object types. */
#define LZ2_OBJ_TYPE_MIN 16u

/* A handle is 32 bits and one-based; 0 means "no handle". It has the same shape as
 * `lz2_term`: the same discipline of a one-based index and a zero sentinel, so a reader
 * does not have to remember two conventions. The bit split between generation and index
 * is defined in obj_limits.h only. */
typedef uint32_t lz2_handle;
#define LZ2_HANDLE_NONE ((lz2_handle)0)

/* ------------------------------------------------------------------ */
/* L1: the object pool, opaque                                        */
/* ------------------------------------------------------------------ */
/* A handle stores `idx+1` in `LZ2_OBJ_IDX_BITS` bits, so `lz2_obj_pool_init` refuses a
 * capacity above `LZ2_OBJ_MAX_CAP` with `LZ_E_BAD_REF`. Without that bound the index
 * would be silently truncated: two live objects would share a handle, and a stale
 * `unref` would release the wrong one.
 *
 * The bound is derived from obj_limits.h; the index mask, the generation shift and the
 * retirement threshold are read from the same header, so the four quantities cannot
 * drift apart. */
_Static_assert(LZ2_OBJ_MAX_CAP > 0u, "cap must be positive");

/* The layout of a stored handle, and the reserved type ids, are described further down.
 *
 * A live object is exactly one of three kinds: an object type, an instance, or a registry
 * record. The distinction is carried by `type_id` and by the presence of a `cid`, and it
 * is observable through the `is_*` queries. There is no fourth kind, and a dead handle is
 * none of the three.
 *
 * There is exactly one reference count and one handle count, both per object. The
 * reference count answers "is this object still needed"; the handle count answers "is it
 * currently addressable through a handle". Only a single-threaded caller is assumed: the
 * pool has no locks and no atomics. */

typedef struct lz2_obj_pool lz2_obj_pool;

/* The minimum number of bytes needed to hold `cap` objects.
 *
 * Callers must not compute this themselves: a size written as a formula elsewhere is a
 * copy that will drift from the pool's layout. This function and `lz2_obj_pool_sizeof`
 * are the only authorities. On a 32-bit `size_t`, an impossible request saturates to
 * `SIZE_MAX` so that the initialisation check fails rather than wrapping to a small
 * number and permitting an out-of-bounds write. */
size_t lz2_obj_pool_bytes(uint32_t cap);

/* The size of the pool control block itself.
 *
 * This is a different quantity from `lz2_obj_pool_bytes(cap)`: the control block is
 * allocated once, the slot area holds `cap` objects. The intended sequence is to obtain
 * the control block from `lz2_obj_pool_sizeof`, the slot area from
 * `lz2_obj_pool_bytes(cap)`, then call `lz2_obj_pool_init` or `placement_new`. */
size_t lz2_obj_pool_sizeof(void);

/* Construct the pool control block in caller-provided memory, in place.
 *
 * The slot area is not touched here; `lz2_obj_pool_init` initialises it. `buf` must be
 * 8-byte aligned; a NULL or misaligned buffer returns NULL without writing anything.
 *
 * `placement_new` constructs a NEW pool identity: the header is zeroed, including the
 * allocation high-water mark, the free list and the retirement bitmap, and every slot
 * generation starts over at zero. Any handle obtained from a previous identity is
 * therefore suspect: the reset generation can make an old handle match a new object.
 * Reading the high-water mark before and after lets a caller notice the change in most
 * cases, but that is a diagnostic, not a test for a stale handle. */
lz2_obj_pool *lz2_obj_pool_placement_new(void *buf);

/* Initialise a pool in a caller-provided buffer.
 *
 * `buf` is the slot area; it must be 8-byte aligned and must not overlap the control
 * block. `len` must be at least `lz2_obj_pool_bytes(cap)`. The mature contract is:
 *
 *   success                                       LZ_OK
 *   NULL control block, NULL buffer, cap == 0,
 *   overlapping regions, unrepresentable geometry  LZ_E_INTERNAL
 *   misaligned control block or slot area          LZ_E_ARENA_ALIGN
 *   slot area too small, or the pool is exhausted  LZ_E_ARENA_FULL
 *   cap above the index space, or reuse with live
 *   objects or with an inconsistent high-water mark LZ_E_BAD_REF
 *
 * Calling `init` on a pool that already has the pool's identity reuses it: the high-water
 * mark, the free list and the retirement bitmap are retained, and live objects must have
 * been released first. Reuse keeps the generation of each slot inside the slot area,
 * which is why the slot buffer must be the same buffer: a different buffer starts with
 * generation zero, and an old handle can then name a new object. A caller that wants a
 * clean identity uses `placement_new`, which resets those fields.
 *
 * On success the pool's identity marker is written last, after every check, so a rejected
 * call does not leave a pool that claims to be initialised. */
lz2_err lz2_obj_pool_init(lz2_obj_pool *p, void *buf, size_t len, uint32_t cap);
/* Clone a pool into a fresh buffer, rebinding every entry's ownership to
 * dst_arena.
 *
 * The slots, the two index arrays and every entry are copied byte for byte. rena_id
 * and epoch are then rewritten to the destination arena, because those two fields are
 * what every payload write validates against: a pool belongs to exactly one arena, and a
 * byte copy that kept the old pointer would be rejected on first use.
 *
 * PRECONDITION the kernel cannot check: the term handles stored in payload / 	y /
 * meta must exist in an arena structurally identical to dst_arena -- normally the
 * caller clones the arena too, in which case indices stay valid.
 *
 * On failure dst is left uninitialised (magic is written last), so a failed clone can
 * never be mistaken for a usable pool. */
lz2_err lz2_obj_pool_clone(lz2_obj_pool *dst, void *buf, size_t len,
                           const lz2_obj_pool *src, const lz2_arena *dst_arena);


/* The number of objects currently alive (allocated and not released). Diagnostic. */
uint32_t lz2_obj_count(const lz2_obj_pool *p);

/* ------------------------------------------------------------------ */
/* L2: object operations                                              */
/* ------------------------------------------------------------------ */

/* Create an object.
 *
 *   `type_id` below `LZ2_OBJ_TYPE_MIN`        `LZ_E_OBJ_WRONG_LAYER`; a value that
 *                                             denotes a lower-layer term cannot name an
 *                                             object type
 *   reserved type ids DECL / BIND / KIND      `LZ_E_BAD_REF`; those shapes are produced
 *                                             only by `declare`, `bind_const` and
 *                                             `kind_register`, which attach the fields
 *                                             that make them readable
 *   pool full                                 `LZ_E_ARENA_FULL`
 *
 * `info_mask` is an eight-bit value and every value is in the closed set; presence of a
 * header is recorded by the bit, and its value is unset. Bits outside the eight are not
 * representable in the parameter type, so no separate validation is performed here; the
 * invariant checks the stored mask.
 *
 * The new object starts with `refcount = 1`: the caller that receives the handle owns one
 * reference. */
lz2_err lz2_obj_create(lz2_obj_pool *p, uint32_t type_id, uint8_t info_mask,
                       lz2_handle *out);

/* The read accessors answer safe defaults for an invalid handle instead of crashing:
 * two inaccessible numbers for `type` and `refcount` are both 0, and `has_info` answers
 * 0. The reason is the layer boundary: an object-layer read must not change a decision,
 * and the strongest way to change one is to abort the process. `has_info` also answers 0
 * unless `bit` is a single bit, because a combined mask asks a question this function has
 * no basis to answer. */
uint32_t    lz2_obj_type(const lz2_obj_pool *p, lz2_handle h);
uint32_t    lz2_obj_refcount(const lz2_obj_pool *p, lz2_handle h);
int         lz2_obj_has_info(const lz2_obj_pool *p, lz2_handle h, uint8_t bit);

/* Reference counting.
 *
 *   ref    increments the count; at the maximum it reports `LZ_E_ARENA_FULL` rather than
 *          wrapping silently
 *   unref  decrements; at zero the slot is released and the handle becomes invalid
 *
 * An invalid or retired handle is `LZ_E_BAD_REF` for both operations. `unref` refuses to
 * reach zero while handles are open (`LZ_E_OM_ORPHAN_HANDLE`) or while a declaration pins
 * the object as its kind (`LZ_E_OM_KIND_CONSTRAINT`), so the illegal state "no references
 * but addressable" is not reachable through the API. */
lz2_err lz2_obj_ref(lz2_obj_pool *p, lz2_handle h);
lz2_err lz2_obj_unref(lz2_obj_pool *p, lz2_handle h);

/* ------------------------------------------------------------------ */
/* Term payload                                                       */
/* ------------------------------------------------------------------ */
/* A term payload lets an object store one term handle, which is what the environment
 * adapter needs in order to answer a constant's type or body from the object layer.
 *
 * The value is an `lz2_term` (a handle into the term arena), not an `lz2_handle`; the two
 * are both 32-bit integers and must not be confused. Zero means "no payload", the same
 * value as `LZ2_TERM_NONE`.
 *
 * The module does not manage the payload's lifetime. The arena is released as a whole,
 * while a pool can outlive several arenas, so the caller must ensure that a stored term
 * still belongs to the current arena generation.
 *
 * A payload on a reserved shape is written by the operation that owns that shape, never
 * by this setter: a slot with a `cid` is a registry record, and its payload is the
 * registered value (the inductive handle for BIND, the declaration body for DECL, the
 * packed kind fields for KIND). The setter refuses such a slot with `LZ_E_OBJ_READONLY`;
 * otherwise a generic write could erase a registration while both calls report success.
 *
 * An object type (META) does not use a payload. The setter does not reject a write there,
 * but no consumer reads it. */
lz2_err lz2_obj_set_payload(lz2_obj_pool *p, lz2_handle h, lz2_term payload);

/* Read the payload. An invalid handle is `LZ_E_BAD_REF`; `*out` is written only on
 * success. */
lz2_err lz2_obj_payload(const lz2_obj_pool *p, lz2_handle h, lz2_term *out);

/* ------------------------------------------------------------------ */
/* The constant-to-inductive registry                                  */
/* ------------------------------------------------------------------ */
/* A binding records that a constructor head of the form `Const(id)` belongs to a
 * particular inductive. The case rule needs the head of the scrutinee's type to be an
 * `Ind` node, while the signature layer permits a constructor head to be a constant
 * reference; a binding is the bridge between the two, and it is looked up only when a
 * caller that owns the registry asks for it.
 *
 * A binding is a declared object in its own right: it has a `cid`, it participates in
 * reuse and generation, and it is checked by the invariant. Lookup is linear in the
 * registry, which is acceptable because binding happens during declaration, not in a
 * judgement's inner loop.
 *
 * The value `0` is the "unbound" sentinel and is refused. Binding the same `cid` twice is
 * `LZ_E_BAD_REF`: the second value would replace the first while the first handle has
 * already been handed out. The inductive handle must exist in the arena; only existence
 * is checked here, not the tag, because a stronger contract would have to be stated at
 * the consumer, and it is. */
lz2_err lz2_obj_bind_const(const lz2_arena *a, lz2_obj_pool *p, uint32_t const_id,
                           lz2_term ind, lz2_handle *out);

/* Resolve a constant id to the registered inductive handle.
 *
 * Not found is `LZ_E_OBJ_NOT_FOUND`, not `LZ_E_BAD_REF`: the distinction is exactly
 * "should the caller fall back to structural comparison" against "a handle is broken". */
lz2_err lz2_obj_resolve_const(const lz2_obj_pool *p, uint32_t const_id,
                               lz2_term *out_ind);

/* ------------------------------------------------------------------ */
/* Constant declarations: type, body, opacity, height                 */
/* ------------------------------------------------------------------ */
/* A declaration gives a constant its kernel-level meaning: the environment callbacks
 * read it, so the object layer, and not the front end, owns those four facts.
 *
 * Contract:
 *
 *   - `type` must be an existing term handle; a NONE type is `LZ_E_BAD_REF`, because a
 *     constant without a type cannot enter the kernel;
 *   - `body` may be NONE, which means opaque, assumed, or declared by signature only;
 *   - `transparent` and an absent body may not contradict each other: claiming unfoldable
 *     without a body is `LZ_E_BAD_REF`;
 *   - `const_id == 0` is the unbound sentinel and is refused;
 *   - declaring the same `const_id` twice is `LZ_E_BAD_REF`, never a silent overwrite;
 *   - `info_mask` is recorded as for any other object, so a declaration can carry the
 *     NAME header and participate in name lookup.
 *
 * The declaration's identity is recorded as the arena address and the arena's generation
 * at the moment of declaration. It is NOT a number supplied by the caller: two different
 * arenas must not present the same identity, and a reused arena must not keep the old
 * one. The adapter rejects the entry when asked through a different arena, or after
 * `lz2_arena_init`, instead of returning a handle that now denotes a different term.
 *
 * A binding (`bind_const`) and a declaration both use `cid`, for different purposes; the
 * same `cid` may not be live in both, and `declare` rejects a `cid` that is already taken. */

/* Whether the declaration is unfoldable. Stored in the low bit of the flag byte; no
 * other meaning is attached to it. */
#define LZ2_OBJ_FLAG_TRANSPARENT 0x01u
/* A declaration carrying recursor metadata.  The metadata term lives in the
 * EXTENDED optional term header; the bit distinguishes it from an unrelated
 * use of that generic header.  Such a declaration has no body, is not
 * transparent, and its get_type/get_level_arity answers are the recursor's
 * type template / universe arity.  This bit was closed before P1.5, hence
 * object I/O version 6 is required to carry it. */
#define LZ2_OBJ_FLAG_RECURSOR    0x80u

/* Validate a proposed declaration without allocating anything.
 *
 * This is the same validation `declare` performs, followed by a room check. Sharing one
 * validator is what makes "the precheck said yes, the declaration then refused" impossible
 * for the validation part; the room check is separate because it belongs to capacity, and
 * folding it into the shared validator would change the error precedence of `declare`.
 *
 * Capacity can refuse a single declaration, but not a batch as a whole: a front end
 * checks that `room` covers the batch before declaring, and because `declare` is atomic
 * per entry, the batch then succeeds or fails as a whole without rollback.
 *
 * `LZ_E_INTERNAL` for a NULL arena or pool; the other errors are those of `declare`'s
 * validation; `LZ_E_ARENA_FULL` when no slot remains. */
lz2_err lz2_obj_declare_check(const lz2_arena *a, const lz2_obj_pool *p,
                              uint32_t const_id, lz2_term type, lz2_term body,
                              int transparent);

/* Capacity, consumption and remaining room.
 *
 * `capacity` is the number of slots the buffer was built with. `used` is a high-water
 * mark: it counts slots ever taken, never decreases, and does not fall when an object is
 * released. The number that answers "how many more objects fit" is `room`, which adds the
 * slots currently on the free list to the unused tail. Testing `used == cap` for
 * "full" is therefore wrong once freeing exists.
 *
 * A NULL pool, or a pool without its identity, answers 0 for all three. */
lz2_err lz2_obj_find(const lz2_obj_pool *p, uint32_t const_id, lz2_handle *out);
lz2_err lz2_obj_undeclare(lz2_obj_pool *p, uint32_t const_id);
lz2_err lz2_obj_next(const lz2_obj_pool *p, lz2_handle from, lz2_handle *out);

/* The cid-to-handle accessors exist because a handle appears only once, at declaration,
 * while a front end's stable key is the cid.
 *
 *   find         cid to a live handle; absent is `LZ_E_OBJ_NOT_FOUND`
 *   undeclare    find then unref; only a declaration can be undeclared, because a kind or
 *                a binding that happens to own the cid must not be removable here. This
 *                does not raise the high-water mark back, and it is an ordinary release:
 *                a caller that took an extra reference keeps the object alive
 *   next         the next live object in ascending handle order, starting at
 *                `LZ2_HANDLE_NONE`; end of the table is `LZ_E_OBJ_NOT_FOUND`
 *
 * The const-qualified lookups build the cid index lazily: a `const` pool is not a
 * read-only pool, and concurrent lookups race. */

uint32_t lz2_obj_room(const lz2_obj_pool *p);

uint32_t lz2_obj_capacity(const lz2_obj_pool *p);
uint32_t lz2_obj_used(const lz2_obj_pool *p);

/* Declare a constant. Validation is `lz2_obj_declare_check`'s validation; the remaining
 * fields are stored as given, with the declaration flag, the arena identity, and an index
 * entry inserted so that later lookups do not have to scan.
 *
 * Capacity exhaustion is `LZ_E_ARENA_FULL`. A pool whose identity was lost (a failed load
 * clears it) is `LZ_E_INTERNAL`, not "full", because the two conditions call for different
 * reactions. */
lz2_err lz2_obj_declare(const lz2_arena *a, lz2_obj_pool *p, uint32_t const_id,
                        lz2_term type, lz2_term body, int transparent,
                        uint32_t height, uint8_t info_mask, lz2_handle *out);

/* The identity recorded for a declaration: the arena address and the arena generation.
 * Not found is `LZ_E_OBJ_NOT_FOUND`. A generation of 0 means the arena was never
 * initialised and never matches a live declaration. */
lz2_err lz2_obj_decl_origin(const lz2_obj_pool *p, uint32_t const_id,
                            const lz2_arena **out_arena, uint32_t *out_gen);

/* The four declared fields, as separate accessors rather than one structure.
 *
 * The reason is structural: this header must not include the environment header, and the
 * environment type lives there, so the adapter that turns these accessors into callbacks
 * has to be a separate module. Returning a structure would not change that, but it would
 * hide which fields the adapter actually reads.
 *
 * `type` and `body` report `LZ_E_OBJ_NOT_FOUND` when the cid is not declared. The other
 * two cannot fail: `transparent` answers 0 and `height` answers 0 for an absent
 * declaration, both of which are legal values. */
lz2_err  lz2_obj_decl_type(const lz2_obj_pool *p, uint32_t const_id, lz2_term *out);
lz2_err  lz2_obj_decl_body(const lz2_obj_pool *p, uint32_t const_id, lz2_term *out,
                           int *has_body);
int      lz2_obj_decl_transparent(const lz2_obj_pool *p, uint32_t const_id);
uint32_t lz2_obj_decl_height(const lz2_obj_pool *p, uint32_t const_id);

/* P4 universe metadata of a declaration.
 *
 * `level_arity` is the number of universe parameters of the declaration
 * (default 0 for declarations that never set it).  `level_names` is an opaque
 * front-end term handle (a name table/list) and is never interpreted by the
 * kernel decision.  Setting metadata after `declare` keeps the existing
 * declaration signature source-compatible. */
lz2_err lz2_obj_set_decl_level_arity(lz2_obj_pool *p, uint32_t const_id,
                                     uint32_t arity);
lz2_err lz2_obj_decl_level_arity(const lz2_obj_pool *p, uint32_t const_id,
                                 uint32_t *out_arity);
lz2_err lz2_obj_set_decl_level_names(lz2_obj_pool *p, uint32_t const_id,
                                     lz2_term names);
lz2_err lz2_obj_decl_level_names(const lz2_obj_pool *p, uint32_t const_id,
                                 lz2_term *out_names);
/* Singular alias for the optional parameter-name table. */
lz2_err lz2_obj_decl_level_name(const lz2_obj_pool *p, uint32_t const_id,
                                lz2_term *out_name);

/* Recursor metadata attached to a declaration.
 *
 * The declaration must already exist (by cid), have a type and no body, and
 * must not be transparent.  shape and rules must describe the same table:
 * shape.n_rules == n_rules, rules[i].ctor_index < shape.nctors, the ctor
 * indices are strictly increasing, and every rhs is a live term in arena a.
 * A recursor may be installed at most once; an unrelated EXTENDED header on
 * the declaration makes the operation fail rather than overwrite it.
 *
 * The metadata (shape plus rhss and the ctor indices/nfields) is encoded as an
 * arena term and kept in the declaration's EXTENDED term header.  This is the
 * deliberate compatibility choice: no per-entry byte is added (the object
 * scale criterion), no control-block growth is needed (callers allocate a
 * fixed lz2_obj_pool control block), and the existing term-id path already
 * keeps the RHS handles valid across I/O and arena clones.  The cost is that
 * reading metadata decodes a small term and is O(number of rules).
 *
 * Lifecycle: the encoded term and every rhs belong to arena a.  After
 * lz2_obj_pool_clone the caller must clone the arena too, as with every other
 * term payload of the object layer; handles are arena-relative.
 *
 * Errors: LZ_E_OBJ_NOT_FOUND if const_id is not a declaration; LZ_E_BAD_REF
 * for a bad shape/rule table, a declaration with a body or transparency, a
 * duplicate attachment, an occupied EXTENDED header, or an invalid RHS term;
 * LZ_E_ARENA_FULL if building the metadata term exhausts the arena.
 */
lz2_err lz2_obj_set_recursor(const lz2_arena *a, lz2_obj_pool *p,
                             uint32_t const_id,
                             const lz2_recursor_shape *shape,
                             const lz2_recursor_rule *rules, uint32_t n_rules);

/* Read the shape / one rule back.  LZ2_E_OBJ_NOT_FOUND means the declaration
 * has no recursor metadata (or the requested ctor has no rule);
 * LZ2_E_BAD_REF means stored metadata is malformed (a corrupted pool cannot
 * silently pass as recursor-free).  Outputs are written only on success. */
lz2_err lz2_obj_decl_recursor(const lz2_arena *a, const lz2_obj_pool *p,
                              uint32_t const_id, lz2_recursor_shape *out_shape);
lz2_err lz2_obj_decl_recursor_rule(const lz2_arena *a, const lz2_obj_pool *p,
                                   uint32_t const_id, uint32_t ctor_index,
                                   uint32_t *nfields_out, lz2_term *rhs_out);

/* ------------------------------------------------------------------ */
/* Values of the eight optional headers                                */
/* ------------------------------------------------------------------ */
/* The mask answers whether a header exists; these accessors answer what it holds. Both
 * are needed: a mask alone would push the values to the front end, which is the half of
 * the capability this block returns to the kernel.
 *
 * The eight heads split into two classes:
 *
 *   scalar (`uint64_t` at the API)   CREATOR, HANDLE, QUOTA, PROCESS, AUDIT, PADDING
 *   term   (`lz2_term`)              NAME, EXTENDED
 *
 * NAME and EXTENDED hold term handles because a name and an extension are terms; storing
 * them as integers would erase the fact that they are terms, and a reader could then
 * mistake a table handle for a term.
 *
 * Rejection paths, shared by both families:
 *
 *   `bit` is not a single bit            `LZ_E_BAD_REF`
 *   the head is absent from the mask     `LZ_E_OBJ_NOT_FOUND`
 *   the family is wrong for the head     `LZ_E_BAD_REF`
 *   the handle is invalid or retired     `LZ_E_BAD_REF`
 *   a term head is written with NONE     `LZ_E_BAD_REF`
 */

/* The scalar heads are stored in 32 bits. The setter takes 64 bits but refuses anything
 * above `0xFFFFFFFF` with `LZ_E_BAD_REF`; an error, never a silent truncation. The getter
 * returns the stored value zero-extended. Six metadata fields fit in 32 bits, and the
 * narrower field keeps the pool entry small. */
lz2_err lz2_obj_set_info_scalar(lz2_obj_pool *p, lz2_handle h, uint8_t bit,
                                uint64_t v);
lz2_err lz2_obj_get_info_scalar(const lz2_obj_pool *p, lz2_handle h, uint8_t bit,
                                uint64_t *out);
/* A term-valued head must name a term that exists.
 *
 * The setter needs an arena to check that the handle exists: without one, any nonzero
 * handle could be stored, and a dangling name would compare unequal to every real name
 * and be invisible to the invariant. The getter also needs an arena: it reports
 * `LZ_E_BAD_REF` when the stored handle no longer exists, because "the header points at
 * nothing" and "the header is absent" are different facts. A stale arena generation is
 * `LZ_E_BAD_REF` in both directions, since the handle could now denote a different term.
 *
 * A NULL arena is `LZ_E_INTERNAL`. */
lz2_err lz2_obj_set_info_term(const lz2_arena *a, lz2_obj_pool *p, lz2_handle h,
                              uint8_t bit, lz2_term t);
lz2_err lz2_obj_get_info_term(const lz2_arena *a, const lz2_obj_pool *p,
                              lz2_handle h, uint8_t bit, lz2_term *out);

/* ------------------------------------------------------------------ */
/* Name lookup and rename conflicts                                   */
/* ------------------------------------------------------------------ */
/* Name uniqueness is decided by the kernel, not by the front end, because a name is a
 * term and structural equality needs the arena. The lookup finds another live object
 * whose NAME header is structurally equal to `name`.
 *
 *   `self` is the object requesting the name (NONE for a new object); it is not a
 *   conflict with itself
 *   a conflict is reported as `LZ_OK` with a nonzero `*out_conflict`
 *   no conflict is `LZ_OK` with `LZ2_HANDLE_NONE`
 *   `name == LZ2_TERM_NONE` is `LZ_E_BAD_REF`; a NULL output is `LZ_E_INTERNAL`
 *   a NULL pool answers `LZ_OK` with no conflict, and needs no arena
 *
 * Only two names with the same hash are compared, so the cost is the length of that hash
 * chain, not the number of live objects; a name that cannot be hashed falls back to
 * scanning. Structural equality decides the answer, never handle equality: two objects
 * holding the same name under different handles must conflict.
 *
 * The comparison can run out of internal capacity. A name whose size can be counted
 * within `LZ2_OBJ_LOCATE_NODES` cannot exhaust the comparison's slot stack, so its
 * negative answer is trustworthy. When the probe name itself cannot be counted, a
 * candidate that also cannot be counted is treated as a conflict: "could not compare"
 * must not become "not equal", because that direction silently accepts duplicate names.
 * When the probe name can be counted, a candidate that cannot be has already been shown
 * to differ in size, so skipping it is sound.
 *
 * The invariant holding this together: a nonzero stored name hash implies the NAME header
 * is present and holds a nonzero term. The lookup keys off that hash and the invariant
 * checks the implication; neither direction is written twice. */
lz2_err lz2_obj_set_name(const lz2_arena *a, lz2_obj_pool *p, lz2_handle h,
                         lz2_term name);

lz2_err lz2_obj_locate(const lz2_arena *a, const lz2_obj_pool *p, lz2_term name,
                       lz2_handle self, lz2_handle *out_conflict);

/* ------------------------------------------------------------------ */
/* The type/instance split                                            */
/* ------------------------------------------------------------------ */
/* A `type_id` alone distinguishes a type object from an instance; no kind string is
 * introduced, which is what keeps that split structural.
 *
 *   `LZ2_OBJ_TYPE_META`  an object type (for example `def` or `theorem`)
 *   any other declared value  an instance, which may point at a type object
 *
 * Two type objects of different kinds differ by their names, not by `type_id`.
 *
 * `lz2_obj_bind_instance(inst, type_obj)` records the relation and adds one reference to
 * the type object, so a live instance implies a live type without a verbal convention.
 * Releasing the instance releases that reference, and the type dies with its last
 * instance. Rejection paths: the type object must be live and of type META; the instance
 * must be an ordinary object (not a reservation, not already bound), and self-binding is
 * `LZ_E_BAD_REF`. */

/* The reserved type ids are three distinct values, one meaning each:
 *
 *   META  16   an object type
 *   BIND  17   one `Const(cid)`-to-`Ind` binding
 *   DECL  18   a constant declaration
 *   KIND  19   a registered kind record
 *
 * Sharing one value among them would make a declaration look like an object type, let a
 * declaration be bound as an instance, and let the constant resolver return a body from
 * a declaration. All four are at or above the layer lower bound, so all four are legal
 * under `lz2_obj_layer_ok`. */

/* The node bound below which a name is small enough that the structural comparison
 * cannot exhaust its slot stack. It is derived from the comparison's capacity, not
 * written as a literal: a literal would be a second statement of the same quantity, and
 * when the capacity changes the two disagree without any check failing. One slot of
 * headroom is left because the root pair is pushed first. */
#define LZ2_OBJ_LOCATE_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))
_Static_assert((LZ2_MAX_TERM_STR_CAP) >= 2u,
               "LZ2_OBJ_LOCATE_NODES must leave at least one slot of headroom");

#define LZ2_OBJ_TYPE_META LZ2_OBJ_TYPE_MIN        /* 16 */
#define LZ2_OBJ_TYPE_BIND (LZ2_OBJ_TYPE_MIN + 1u) /* 17 */
#define LZ2_OBJ_TYPE_DECL (LZ2_OBJ_TYPE_MIN + 2u) /* 18 */

#define LZ2_OBJ_TYPE_KIND (LZ2_OBJ_TYPE_MIN + 3u) /* 19 -- a kind is an object */

/* A kind is itself an object: `type_id = KIND`, `cid` = the kind number, and the payload
 * holds the nine fields in a packed word:
 *
 *     bit 0      has_body       1 = the declaration may have a body
 *     bit 1      sig_visible    1 = the body enters the public signature hash
 *     bit 2-3    delta_vis      {full, sig, sigv, none}
 *     bit 4-5    conv           {yes, sig_only, no}
 *     bit 6-7    prop           {yes, no, na}
 *     bit 8-9    down           {yes, no_kernel, no_all}
 *     bit 10     trust          0 = none, 1 = evidence
 *     bit 11     elim           0 = na, 1 = present (inductive kinds only)
 *     bit 12-31  reserved; they must be zero, and the invariant rejects a stored record
 *                with any of them set
 *
 * `mod` is not a field of the record: it is an attribute of the instance, and the
 * projections take it as a second argument. The signature visibility affects only the
 * input set of the signature hash. The edge-visibility criterion is not part of the type.
 *
 * Registering a record checks every field against its domain and then five cross-field
 * constraints; a violation is a named error (`LZ_E_OM_KIND_FIELD`,
 * `LZ_E_OM_KIND_CONSTRAINT`, `LZ_E_OM_KIND_RETIRED`), never a silent acceptance. */

typedef enum lz2_kind {
    LZ2_KIND_NONE = 0,
    LZ2_KIND_THEOREM = 1,
    LZ2_KIND_DEF = 2,
    LZ2_KIND_ABBREV = 3,
    LZ2_KIND_INDUCTIVE = 4,
    LZ2_KIND_CTOR = 5,
    LZ2_KIND_REC = 6,
    LZ2_KIND_ASSUME = 7,
    LZ2_KIND_PROB_MODEL = 8,
    LZ2_KIND_EXTERN = 9,
    LZ2_KIND_PROC = 10,
    LZ2_KIND_EFFECT = 11,
    LZ2_KIND_COEFFECT = 12,
    LZ2_KIND_COMPONENT = 13
} lz2_kind;
#define LZ2_KIND_COUNT 13u   /* number of enumerators other than NONE: 1..13 */
#define LZ2_KIND_LAST  LZ2_KIND_COMPONENT

typedef enum lz2_kind_delta_vis {
    LZ2_DVIS_FULL = 0, LZ2_DVIS_SIG = 1, LZ2_DVIS_SIGV = 2, LZ2_DVIS_NONE = 3
} lz2_kind_delta_vis;

typedef enum lz2_kind_conv {
    LZ2_KCONV_YES = 0, LZ2_KCONV_SIG_ONLY = 1, LZ2_KCONV_NO = 2
} lz2_kind_conv;

typedef enum lz2_kind_prop {
    LZ2_PROP_YES = 0, LZ2_PROP_NO = 1, LZ2_PROP_NA = 2
} lz2_kind_prop;

typedef enum lz2_kind_down {
    LZ2_DOWN_YES = 0, LZ2_DOWN_NO_KERNEL = 1, LZ2_DOWN_NO_ALL = 2
} lz2_kind_down;

typedef enum lz2_kind_trust {
    LZ2_TRUST_NONE = 0, LZ2_TRUST_EVIDENCE = 1
} lz2_kind_trust;

typedef enum lz2_kind_elim {
    LZ2_ELIM_NA = 0, LZ2_ELIM_PRESENT = 1
} lz2_kind_elim;

typedef struct lz2_kind_type {
    lz2_kind           k;
    int                has_body;      /* 0 / 1 */
    int                sig_visible;   /* 0 / 1 */
    lz2_kind_delta_vis delta_vis;
    lz2_kind_conv      conv;
    lz2_kind_prop      prop;
    lz2_kind_down      down;
    lz2_kind_trust     trust;
    lz2_kind_elim      elim;
} lz2_kind_type;

/* Two counters per object.
 *
 *   ref_count      how many roots need the object; it exists because it is needed
 *   handle_count   how many opens have not been closed; 0..65535
 *
 * Legal: ref>0 with handle=0 (being audited), ref>0 with handle>0 (normal), both zero
 * (reclaimable). Illegal: ref=0 with handle>0. `unref` refuses to reach that state while
 * an open remains, so the state is unreachable through the API; the invariant still
 * checks it, in case someone writes the table directly. */

lz2_err lz2_obj_open(lz2_obj_pool *p, lz2_handle h);
lz2_err lz2_obj_close(lz2_obj_pool *p, lz2_handle h);
uint32_t lz2_obj_handle_count(const lz2_obj_pool *p, lz2_handle h);

/* Register one kind record. Validation as described above; a duplicate kind number or a
 * retired one is refused. On success `*out` is the handle of the kind object. */
lz2_err lz2_obj_kind_register(lz2_obj_pool *p, const lz2_kind_type *kt, lz2_handle *out);
/* Read a record by kind number (`find(k)`) or by handle. The first answers
 * `LZ_E_OBJ_NOT_FOUND` when the cid is absent or owned by a non-kind object; the second
 * answers `LZ_E_BAD_REF` for a handle that is not a kind. */
lz2_err lz2_obj_kind_get(const lz2_obj_pool *p, lz2_kind k, lz2_kind_type *out);

lz2_err lz2_obj_kind_at(const lz2_obj_pool *p, lz2_handle h, lz2_kind_type *out);
/* Install the kernel's own thirteen kind records.
 *
 * The three view tables are projections of this one record set; they are generated, not
 * hand-written, so a table cannot disagree with its source. The default table is
 * therefore the single storage of the thirteen records.
 *
 * Installation is all-or-nothing: the room and every cid are checked before the first
 * record is written, because a partial install cannot later be completed (the rows that
 * did land now collide on their cids). Exhausted room is `LZ_E_ARENA_FULL`; a colliding
 * or retired cid is `LZ_E_OM_KIND_FIELD`.
 *
 * Defining `LZ2_OM_NO_KIND_DEFAULTS` at build time installs nothing and returns `LZ_OK`.
 * That switch exists to demonstrate that no judgement reads a kind record: it changes
 * only whether the default table is installed, never any decision.
 *
 * `lz2_obj_kind_default_count` reports the number of records in the table (13). */
lz2_err lz2_obj_kind_register_defaults(lz2_obj_pool *p);
uint32_t lz2_obj_kind_default_count(void);

/* The three projections are derived from a record and a modifier; nothing about them is
 * stored, because a stored copy could disagree with its source and no check would see
 * the disagreement. They are functions of `(KindType, mod)`, with `mod` one of none,
 * opaque or mod. */
typedef enum lz2_kind_mod { LZ2_MOD_NONE = 0, LZ2_MOD_OPAQUE = 1, LZ2_MOD_MOD = 2 } lz2_kind_mod;

typedef struct lz2_kind_row_341 {   /* the five fields of one row */
    lz2_kind_delta_vis delta_vis;
    lz2_kind_conv      conv;
    lz2_kind_prop      prop;
    lz2_kind_down      down;
    lz2_kind_trust     trust;
} lz2_kind_row_341;

/* The signature row: `sig_change` is the record's `sig_visible` when the modifier is
 * none and 0 otherwise; `body_change` is the record's `prop` itself, not a second
 * derivation of it. */
typedef struct lz2_kind_row_sig {
    int           sig_change;
    lz2_kind_prop body_change;
} lz2_kind_row_sig;

/* The trust row:
 *
 *   trusted_base  trust == evidence
 *   assume_like   trust == none
 *   opaque_like   down is not yes: not visible to the kernel, or to anyone
 *
 * `mod` does not participate: trust is a property of the declaration, not of its
 * modifier. */
typedef struct lz2_kind_row_trust {
    int assume_like;
    int opaque_like;
    int trusted_base;
} lz2_kind_row_trust;

void lz2_obj_kind_view_341(const lz2_kind_type *kt, lz2_kind_mod mod,
                           lz2_kind_row_341 *out);
void lz2_obj_kind_view_sig(const lz2_kind_type *kt, lz2_kind_mod mod,
                           lz2_kind_row_sig *out);
void lz2_obj_kind_view_trust(const lz2_kind_type *kt, lz2_kind_mod mod,
                             lz2_kind_row_trust *out);

/* `kind` and `mod` are attributes of a declaration, stored in the flag byte:
 *
 *     bit 0     transparent flag
 *     bit 1-2   modifier
 *     bit 3-6   kind number (four bits)
 *     bit 7     closed; a stored value with it set is refused
 *
 * Setting a kind requires that the kind is registered: a kind is an object, and a
 * declaration may not name one that does not exist. The registration is pinned rather
 * than referenced, so no caller's `unref` can remove a record that declarations still
 * point at. Any half of a projection that is missing (kind or modifier from the
 * declaration, record from the table) is `LZ_E_OBJ_NOT_FOUND`; a default value is never
 * substituted to make a view. */
lz2_err lz2_obj_set_decl_mod(lz2_obj_pool *p, uint32_t cid, lz2_kind_mod mod);
lz2_err lz2_obj_decl_mod(const lz2_obj_pool *p, uint32_t cid, lz2_kind_mod *out);
lz2_err lz2_obj_set_decl_kind(lz2_obj_pool *p, uint32_t cid, lz2_kind k);
lz2_err lz2_obj_decl_kind(const lz2_obj_pool *p, uint32_t cid, lz2_kind *out);
lz2_err lz2_obj_decl_view_341(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_341 *out);
lz2_err lz2_obj_decl_view_sig(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_sig *out);
lz2_err lz2_obj_decl_view_trust(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_trust *out);

/* Create an object type: a plain object whose `type_id` is META. Its name is expressed
 * through the NAME header, not through a separate field. */
lz2_err lz2_obj_create_type(lz2_obj_pool *p, uint8_t info_mask, lz2_handle *out);

/* Mark `inst` as an instance of `type_obj` and add one reference to the type object. */
lz2_err lz2_obj_bind_instance(lz2_obj_pool *p, lz2_handle inst,
                               lz2_handle type_obj);

/* Every live handle is exactly one of three:
 *
 *   type (META)          is_type=1  is_instance=0  is_record=0
 *   ordinary instance    is_type=0  is_instance=1  is_record=0
 *   registry record      is_type=0  is_instance=0  is_record=1   (cid != 0)
 *   dead handle          all three 0
 *
 * Before the registry records were distinguished, a record and a dead handle were both
 * (0,0): the classification was incomplete at the observable level.
 *
 * `is_record` asks whether the object is a REGISTRY record, not whether it is a CIC
 * record type. A CIC record is expressed at the term layer; this layer neither provides
 * nor should provide access to its fields. `is_registry_record` is the same predicate
 * under the clearer name.
 *
 * For an invalid handle the three predicates answer 0, while `instance_type` answers
 * `LZ_E_BAD_REF`; an unbound instance answers `LZ_E_OBJ_NOT_FOUND`. */
int      lz2_obj_is_type(const lz2_obj_pool *p, lz2_handle h);
int      lz2_obj_is_registry_record(const lz2_obj_pool *p, lz2_handle h);

int      lz2_obj_is_record(const lz2_obj_pool *p, lz2_handle h);
int      lz2_obj_is_instance(const lz2_obj_pool *p, lz2_handle h);
lz2_err  lz2_obj_instance_type(const lz2_obj_pool *p, lz2_handle h,
                               lz2_handle *out);

/* The syntactic layer criterion: a `type_id` at or above the lower bound. No pool is
 * needed, because the question is about the number. */
int lz2_obj_layer_ok(uint32_t type_id);

/* The pool's internal invariant, for diagnostics and for the criteria.
 *
 *   `LZ_OK`         the invariant holds
 *   `LZ_E_INTERNAL` a violation: the high-water mark above capacity, the live count
 *                   inconsistent, a live object with an illegal shape (bad layer, an
 *                   instance whose type is dead or not a type, a reserved record without
 *                   its required fields, a kind record whose packed payload fails
 *                   validation or carries reserved bits), or a free slot with residue
 *
 * It changes no verdict. Calling it is diagnosis, not a gate that makes later use legal.
 * A free slot is defined once, by the same predicate the dump uses; two definitions would
 * describe two different pools. */
lz2_err lz2_obj_invariant(const lz2_obj_pool *p);

/* Stage E: serialisation of the object table. Term identity is supplied by the caller.
 *
 * The table is portable (cid to type, body, height, name); terms live in an arena and do
 * not belong to this module. The stream therefore carries term IDs, mapped on each side
 * by the caller, and never arena handles or pointers. A handle written into a stream
 * would bind the wrong term on load into another arena.
 *
 * The loader treats the stream as untrusted input and checks every field: magic,
 * version, counts, cid uniqueness, that every term ID resolves to an existing term in the
 * loading arena, and that every optional value lies inside its mask. A failure part-way
 * through invalidates the pool (its identity is cleared); a rejection of the parameters
 * or of the precondition happens before a byte is read and leaves the pool intact.
 *
 * Two semantics that are not obvious:
 *
 *  1  The `epoch` in the stream is information, not a gate. It records the generation of
 *     the source arena; comparing it against the loading arena would make a stream from a
 *     reused source arena impossible to load. Entries are stamped with the generating
 *     identity of the LOADING arena, because the terms they refer to were translated into
 *     that arena and belong to its current generation.
 *  2  `refcount` is not transported. The handle itself is not serialised, so restoring a
 *     count above one would describe references that have no handle; every loaded
 *     declaration therefore holds exactly one reference, and a caller that needs more
 *     takes them after loading.
 *
 * The stream is version 6 when any declaration carries recursor metadata
 * (LZ2_OBJ_FLAG_RECURSOR), version 5 when only P4 level metadata is present,
 * and version 4 otherwise.  Version 5 appends the declaration's `level_arity`
 * and optional `level_names` term ID to each entry; version 6 has the same
 * layout and additionally permits the recursor flag, whose metadata term is
 * already carried by the EXTENDED optional header (an ordinary term ID).
 * Version 4 yields default (arity 0, no names) metadata.  Version 4 and 5
 * streams with recursor flags are refused, as are all other versions; the
 * loader never silently reinterprets a stream. */
typedef struct lz2_obj_io {
    int (*write)(void *ctx, const void *buf, size_t n);   /* returns bytes written */
    int (*read)(void *ctx, void *buf, size_t n);         /* returns bytes read */
    int (*term_id)(void *ctx, lz2_term t, uint32_t *out_id);  /* 0 = success, id nonzero */
    int (*term_of)(void *ctx, uint32_t id, lz2_term *out);    /* 0 = success */
    const lz2_arena *arena;   /* load only: validates that term_of returned a live term */
    void *ctx;
} lz2_obj_io;

/* A read-only dump of the object table.
 *
 * It exists because the invariant wants the difference between the two counters to be
 * reportable, while the ordinary API exposes only per-object queries; nothing could
 * answer "what does the table look like now".
 *
 * It changes nothing (a const pool and caller callbacks), allocates nothing, and reports
 * `anomalous` as a defensive flag for `refcount == 0` together with a nonzero handle
 * count: that state is unreachable through the API, but a dump should not pretend it
 * cannot happen. Every live slot is visited; free slots and tombstones are not. */
typedef struct lz2_obj_survey_rec {
    uint32_t slot;          /* 1-based slot index */
    uint32_t cid;           /* 0 = no cid */
    uint32_t type_id;
    uint32_t refcount;
    uint32_t handle_count;
    uint32_t meta;
    uint8_t  info_mask;
    uint8_t  flags;
    int      anomalous;     /* 1 = refcount==0 && handle_count>0 */
} lz2_obj_survey_rec;

typedef void (*lz2_obj_survey_cb)(void *ctx, const lz2_obj_survey_rec *rec);

/* Returns `LZ_OK`; `*out_live` and `*out_anomalies` may be NULL. */
lz2_err lz2_obj_survey(const lz2_obj_pool *p, lz2_obj_survey_cb cb, void *ctx,
                       uint32_t *out_live, uint32_t *out_anomalies);

/* Whole-pool serialisation.
 *
 * ## What is serialised
 *
 * The declarations: for each object, its slot, cid, type id, refcount, handle count,
 * meta word, info mask and flags. The stream carries **no inter-object references**,
 * so loading it reconstructs the same table without needing to resolve anything.
 *
 * ## The boundary that matters
 *
 * **A pool that contains a type object (`KIND`) cannot be saved.**
 *
 * `lz2_obj_save` scans first and returns `LZ_E_BAD_REF` if any live object is a kind.
 * This is a deliberate simplification -- the stream format has no way to carry a
 * kind's field layout -- and the refusal is loud (nothing is written).
 *
 * The consequence is worth stating plainly, because it is not obvious from the API:
 * **once the kernel's own type objects have been registered, the pool is no longer
 * serialisable.** A caller who registers kinds and later calls `lz2_obj_save` gets
 * `LZ_E_BAD_REF` and has no in-band way to learn why.
 *
 * ## The load side
 *
 * `lz2_obj_save` never emits a kind-shaped record, so a stream this kernel writes cannot
 * contain one. A stream produced elsewhere can, and `lz2_obj_load` rejects it with
 * `LZ_E_BAD_REF`. It does not reconstruct kinds.
 *
 * This paragraph used to say the rejection was `LZ_E_OBJ_NOT_FOUND`. It is not, and a
 * documented error code that the implementation never returns sends a caller looking for
 * the wrong failure. Measured, not inferred: a hand-built stream with one record
 * tampered to `type_id = KIND` returns `LZ_E_BAD_REF`.
 *
 * (An earlier comment claimed the round trip worked. It did not, and the failure was
 * reachable in the documented configuration. The branch is now described for what it
 * is: a rejection path, not a reconstruction path.) */
lz2_err lz2_obj_save(const lz2_obj_pool *p, const lz2_obj_io *io);
lz2_err lz2_obj_load(lz2_obj_pool *p, const lz2_obj_io *io);

#endif /* LZ2_OBJ_H */
