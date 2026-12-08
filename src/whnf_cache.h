/* whnf_cache.h -- memoisation for weak head normalisation.
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   A lookup returns either a previously inserted normal form, or "not present". It
 *   never returns a result that was not inserted.
 *
 *   The cache is keyed on three things, and all three are load-bearing:
 *
 *     term        the handle being normalised
 *     allow_delta whether delta-unfolding is permitted
 *     delta_n     the length of the delta set at the time of insertion
 *
 *   Dropping any one of them produces wrong answers, not merely fewer hits. The
 *   criteria include a mutation control for each: remove a component from the key and
 *   the criterion must fail.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   That a hit is faster than recomputing. For a small term the lookup may cost more
 *   than the work it saves. The caller decides whether to use a cache at all.
 *
 *   Any behaviour across environment callbacks. Two different get_body callbacks may
 *   disagree about a constant's body, and the cache cannot detect this. A cache must
 *   therefore not outlive the environment it was filled under. This is a precondition,
 *   not a check.
 *
 *   Thread safety. The cache is a plain mutable struct; sharing one across threads
 *   requires external synchronisation.
 *
 * WHY THE DELTA LENGTH IS PART OF THE KEY
 *
 *   The delta set records which constants have already been unfolded, so that the
 *   reducer does not unfold the same constant twice. Unfolding more is therefore not
 *   "more reduction": it is a different reduction. A result computed when the delta
 *   set had n entries is only valid while the set still has n entries.
 *
 *   The cache enforces this directly: an entry is stored with the delta length at
 *   insertion, and is only found when the querying length is equal. Insertion is
 *   additionally refused when the length changed during the computation -- see
 *   whnf_cache_should_insert.
 *
 * STORAGE
 *
 *   The caller supplies the buffer; this module never allocates. Open addressing with
 *   linear probing, capacity a power of two, load factor kept at or below one half.
 */
#ifndef LZ2_WHNF_CACHE_H
#define LZ2_WHNF_CACHE_H

#include <stdint.h>

#include "term.h"

typedef struct lz2_whnf_cache {
    uint32_t *term;      /* key: term handle + 1 (0 = empty slot) */
    uint32_t *val;       /* the normal form */
    uint32_t *delta_n;   /* key: delta length at insertion */
    uint8_t  *allow;     /* key: whether delta-unfolding was permitted */
    uint32_t  cap;       /* slot count, a power of two */
    uint32_t  n;         /* entries present */
} lz2_whnf_cache;

/* Initialise over caller storage. `cap` must be a power of two and at least 2.
 * Returns LZ_E_ARENA_FULL when any buffer is too small for `cap` slots, LZ_E_INTERNAL
 * for a null pointer or a non-power-of-two capacity. */
lz2_err lz2_whnf_cache_init(lz2_whnf_cache *c, uint32_t *term_buf, uint32_t *val_buf,
                            uint32_t *delta_buf, uint8_t *allow_buf, uint32_t cap);

/* Remove every entry. Does not free storage. Null is a no-op. */
void lz2_whnf_cache_clear(lz2_whnf_cache *c);

/* Look up (t, allow_delta, delta_n). Returns 1 and writes *out on a hit, 0 on a miss.
 * A null cache is a miss. */
int lz2_whnf_cache_get(const lz2_whnf_cache *c, lz2_term t, int allow_delta,
                       uint32_t delta_n, lz2_term *out);

/* Insert (t, allow_delta, delta_n) -> v. Re-inserting an existing key overwrites.
 * Returns LZ_OK, or LZ_E_ARENA_FULL when the table is full (the cache then behaves as
 * if the insertion had not happened -- it never evicts an unrelated entry). */
lz2_err lz2_whnf_cache_put(lz2_whnf_cache *c, lz2_term t, int allow_delta,
                           uint32_t delta_n, lz2_term v);

/* Whether a result obtained after the delta set grew from `before` to `after` may be
 * cached. It may not: the result is valid only for the set it was computed under.
 *
 * This function exists so that the rule is stated once, in one place, rather than being
 * spelled out at each call site. */
int lz2_whnf_cache_should_insert(uint32_t before, uint32_t after);

#endif /* LZ2_WHNF_CACHE_H */
