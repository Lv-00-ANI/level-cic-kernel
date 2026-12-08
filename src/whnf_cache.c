/* whnf_cache.c -- open-addressing memo table for weak head normal forms.
 *
 * See whnf_cache.h for the contract. Two implementation points are worth stating here
 * because they are where a memo table usually goes wrong:
 *
 *   1  The key is hashed over all three components. Hashing only the term handle would
 *      make the table a source of wrong answers rather than a cache -- two entries for
 *      the same term under different delta lengths would collide.
 *
 *   2  The term handle is stored as `t + 1` so that 0 can mark an empty slot. Term 0
 *      is never normalised (it is LZ2_TERM_NONE and every entry point rejects it), so
 *      the encoding is free.
 */
#include "whnf_cache.h"

#include <stddef.h>

#define EMPTY 0u

/* A power-of-two check that does not rely on implementation-defined behaviour. */
static int is_pow2(uint32_t v)
{
    return v != 0u && (v & (v - 1u)) == 0u;
}

/* FNV-1a over the three key components. Chosen over a multiply-xor because the three
 * components have very different distributions: a handle is dense and small, a delta
 * length is usually 0, and allow_delta is a single bit. */
static uint32_t hash_key(lz2_term t, int allow_delta, uint32_t delta_n)
{
    uint32_t h = 2166136261u;

    h = (h ^ (uint32_t)t) * 16777619u;
    h = (h ^ (uint32_t)((allow_delta != 0) ? 1u : 0u)) * 16777619u;
    h = (h ^ delta_n) * 16777619u;
    return h;
}

lz2_err lz2_whnf_cache_init(lz2_whnf_cache *c, uint32_t *term_buf, uint32_t *val_buf,
                            uint32_t *delta_buf, uint8_t *allow_buf, uint32_t cap)
{
    uint32_t i;

    if (c == NULL || term_buf == NULL || val_buf == NULL || delta_buf == NULL ||
        allow_buf == NULL) {
        return LZ_E_INTERNAL;
    }
    if (!is_pow2(cap) || cap < 2u) {
        return LZ_E_INTERNAL;
    }

    c->term = term_buf;
    c->val = val_buf;
    c->delta_n = delta_buf;
    c->allow = allow_buf;
    c->cap = cap;
    c->n = 0u;

    for (i = 0u; i < cap; i += 1u) {
        c->term[i] = EMPTY;
        c->val[i] = EMPTY;
        c->delta_n[i] = 0u;
        c->allow[i] = 0u;
    }
    return LZ_OK;
}

void lz2_whnf_cache_clear(lz2_whnf_cache *c)
{
    uint32_t i;

    if (c == NULL || c->term == NULL) {
        return;
    }
    for (i = 0u; i < c->cap; i += 1u) {
        c->term[i] = EMPTY;
        c->val[i] = EMPTY;
        c->delta_n[i] = 0u;
        c->allow[i] = 0u;
    }
    c->n = 0u;
}

int lz2_whnf_cache_get(const lz2_whnf_cache *c, lz2_term t, int allow_delta,
                       uint32_t delta_n, lz2_term *out)
{
    uint32_t i;
    uint8_t a;

    if (c == NULL || c->term == NULL || out == NULL) {
        return 0;
    }
    a = (uint8_t)((allow_delta != 0) ? 1u : 0u);

    i = hash_key(t, allow_delta, delta_n) & (c->cap - 1u);
    for (;;) {
        if (c->term[i] == EMPTY) {
            return 0;                                   /* the probe chain ends here */
        }
        if (c->term[i] == (uint32_t)t + 1u && c->delta_n[i] == delta_n && c->allow[i] == a) {
            *out = (lz2_term)c->val[i];
            return 1;
        }
        i = (i + 1u) & (c->cap - 1u);
    }
}

lz2_err lz2_whnf_cache_put(lz2_whnf_cache *c, lz2_term t, int allow_delta,
                           uint32_t delta_n, lz2_term v)
{
    uint32_t i;
    uint8_t a;

    if (c == NULL || c->term == NULL) {
        return LZ_E_INTERNAL;
    }
    /* Keep the load factor at or below one half: with linear probing, a full table
     * degenerates to a linear scan, and the failure mode is a slowdown rather than a
     * wrong answer -- but a slowdown at the exact size where the caller hoped for a
     * speedup is not acceptable either. */
    if ((c->n + 1u) * 2u > c->cap) {
        return LZ_E_ARENA_FULL;
    }
    a = (uint8_t)((allow_delta != 0) ? 1u : 0u);

    i = hash_key(t, allow_delta, delta_n) & (c->cap - 1u);
    for (;;) {
        if (c->term[i] == EMPTY) {
            c->term[i] = (uint32_t)t + 1u;
            c->val[i] = (uint32_t)v;
            c->delta_n[i] = delta_n;
            c->allow[i] = a;
            c->n += 1u;
            return LZ_OK;
        }
        if (c->term[i] == (uint32_t)t + 1u && c->delta_n[i] == delta_n && c->allow[i] == a) {
            c->val[i] = (uint32_t)v;                   /* overwrite in place */
            return LZ_OK;
        }
        i = (i + 1u) & (c->cap - 1u);
    }
}

int lz2_whnf_cache_should_insert(uint32_t before, uint32_t after)
{
    return before == after;
}
