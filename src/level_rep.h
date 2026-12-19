/* level_rep.h -- the value representation of a universe level.
 *
 * A level is a 64-bit value.  The low 32 bits hold either a complete concrete
 * level or the 1-based index of a level node in the owning arena; the high 32
 * bits are the tag.  Keeping the concrete number in the low half is what lets
 * `0..LZ2_LVL_MAX` survive the move from `unsigned int`: every old concrete
 * value is still a valid `lz2_lvl` with the high half zero.
 *
 * The invariant is exactly two shapes:
 *
 *     (v >> 32) == 0   concrete, v <= LZ2_LVL_CONCRETE_MAX
 *     (v >> 32) == 1   handle, low half is a 1-based level-node handle
 *
 * A handle is meaningful only in the arena that allocated it.  Tiering the
 * header this way keeps `term.h` free of `theta.h` while still giving the term
 * layer one definition of the value type.
 */
#ifndef LZ2_LEVEL_REP_H
#define LZ2_LEVEL_REP_H

#include <stddef.h>
#include <stdint.h>

typedef uint64_t lz2_lvl;

#define LZ2_LVL_TAG_SHIFT       32u
#define LZ2_LVL_HANDLE_TAG      ((lz2_lvl)1u << 32u)
#define LZ2_LVL_CONCRETE_MAX    ((lz2_lvl)0xFFFFFFFFu)

#define LZ2_LVL_IS_CONCRETE(v)  (((v) >> 32u) == 0u)
#define LZ2_LVL_IS_HANDLE(v)    (((v) >> 32u) == 1u)
#define LZ2_LVL_HANDLE(v)       ((uint32_t)((v) & 0xFFFFFFFFu))
#define LZ2_LVL_MAKE_HANDLE(h)  ((lz2_lvl)(LZ2_LVL_HANDLE_TAG | (lz2_lvl)(h)))

/* The kind of a level node.  `LZ2_LV_ZERO` is kept so the tag set is closed;
 * concrete zero is normally represented by the immediate value 0. */
typedef enum {
    LZ2_LV_ZERO = 0,
    LZ2_LV_PARAM,      /* a = parameter index */
    LZ2_LV_SUCC,       /* a = base, b = concrete successor count */
    LZ2_LV_MAX,        /* a, b are lz2_lvl */
    LZ2_LV_IMAX,       /* a, b are lz2_lvl */
    LZ2_LV_TAG_COUNT
} lz2_lv_tag;

/* A declaration/context scope: parameters 0 .. n_params-1 are in range.
 * Names are deliberately not part of this type; the kernel compares levels by
 * 0-based parameter index only. */
typedef struct lz2_lscope { uint32_t n_params; } lz2_lscope;

/* Scratch workspace shared by the level decision and term-instantiation
 * entry points.  It is defined here (not in level.h) so that term.h can name
 * it without including the decision header. */
typedef struct lz2_lvl_ws {
    unsigned char *mem;
    size_t cap;
    size_t used;
} lz2_lvl_ws;

#endif /* LZ2_LEVEL_REP_H */
