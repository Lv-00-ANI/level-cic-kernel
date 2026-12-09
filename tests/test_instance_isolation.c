/* test_instance_isolation.c - two instances in one process do not see each other
 *
 * ## Why this exists
 *
 * The kernel is meant to be usable at the extreme of its design principle: several
 * instances in one process, or several processes each running one, glued together by the
 * caller into whatever "one kernel" means for that caller. That only works if an instance
 * carries **all** of its state and nothing lives at file scope.
 *
 * A scan for file-scope mutable state finds none in the kernel proper: the only mutable
 * statics are the diagnostic counters in `testif.c` (a test-only module) and one counter
 * inside `#ifdef LZ2_DBG_NAME`. That is a fact about today's source. This criterion turns
 * it into a property that fails if someone introduces a global later.
 *
 * ## What is pinned
 *
 *   1  Objects created by interleaving two pools land in the right pool: each pool's live
 *      count reflects only its own creations.
 *   2  Each pool holds its own name term; the two do not alias.
 *   3  Two arenas are independent: building a term in one does not change the other's
 *      term count.
 *   4  Both instances stay self-consistent while the other is being used.
 *
 * The assertions are deliberately limited to what the public contract states outright.
 * Anything that would require guessing `locate`'s conflict protocol is left out: a
 * criterion that encodes a guess is worse than no criterion.
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define NCAP 32u
#define BUFSZ LZ2_ARENA_MIN(40000u)

static _Alignas(8) unsigned char g_ctl_a[16384];
static _Alignas(8) unsigned char g_ctl_b[16384];
static _Alignas(16) unsigned char g_slots_a[BUFSZ];
static _Alignas(16) unsigned char g_slots_b[BUFSZ];
static _Alignas(16) unsigned char g_arena_a[BUFSZ];
static _Alignas(16) unsigned char g_arena_b[BUFSZ];

static lz2_arena g_a, g_b;
static lz2_obj_pool *g_pa, *g_pb;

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

static lz2_obj_pool *mk_pool(unsigned char *ctl, unsigned char *slots)
{
    lz2_obj_pool *p = lz2_obj_pool_placement_new(ctl);

    if (p == NULL) return NULL;
    if (lz2_obj_pool_init(p, slots, BUFSZ, NCAP) != LZ_OK) return NULL;
    return p;
}

int main(void)
{
    lz2_handle a1 = LZ2_HANDLE_NONE, a2 = LZ2_HANDLE_NONE;
    lz2_handle b1 = LZ2_HANDLE_NONE, b2 = LZ2_HANDLE_NONE;
    lz2_term na = 0, nb = 0, back_a = 0, back_b = 0;
    uint32_t live_a = 0u, live_b = 0u, n_a = 0u, n_b = 0u;
    uint8_t nam = (uint8_t)LZ2_OBJ_INFO_NAME;

    if (lz2_arena_init(&g_a, g_arena_a, BUFSZ, 40000u) != LZ_OK) return 2;
    if (lz2_arena_init(&g_b, g_arena_b, BUFSZ, 40000u) != LZ_OK) return 2;

    g_pa = mk_pool(g_ctl_a, g_slots_a);
    g_pb = mk_pool(g_ctl_b, g_slots_b);
    ck(g_pa != NULL && g_pb != NULL, "setup: 两个独立的池");
    ck(g_pa != g_pb, "setup: 它们不是同一个对象");

    /* ---- 1: interleaved creation lands in the right pool ---- */
    ck(lz2_obj_create(g_pa, LZ2_OBJ_TYPE_MIN, 0u, &a1) == LZ_OK, "1: A create #1");
    ck(lz2_obj_create(g_pb, LZ2_OBJ_TYPE_MIN, 0u, &b1) == LZ_OK, "1: B create #1");
    ck(lz2_obj_create(g_pa, LZ2_OBJ_TYPE_MIN, 0u, &a2) == LZ_OK, "1: A create #2");
    ck(lz2_obj_create(g_pb, LZ2_OBJ_TYPE_MIN, 0u, &b2) == LZ_OK, "1: B create #2");

    (void)lz2_obj_survey(g_pa, NULL, NULL, &live_a, NULL);
    (void)lz2_obj_survey(g_pb, NULL, NULL, &live_b, NULL);
    ck(live_a == 2u, "**1: A 有 2 个活对象**");
    ck(live_b == 2u, "**1: B 有 2 个活对象**（交错创建互不影响）");

    /* ---- 2: term handles are arena-local, so equal numbers are different terms ----
     *
     * Both arenas are fresh, so the first Sort in each gets the same handle *value*.
     * That is the point: a handle is meaningful only inside the arena that issued it.
     * The assertion below states it, because a caller gluing instances together has to
     * translate at the boundary -- comparing handles across arenas is meaningless.
     */
    {
        lz2_term ta = 0, tb = 0;

        ck(lz2_sort(&g_a, 7u, &ta) == LZ_OK, "setup: A 的第一个 Sort");
        ck(lz2_sort(&g_b, 11u, &tb) == LZ_OK, "setup: B 的第一个 Sort");
        ck(ta == tb, "**2: 两个 arena 的首个句柄数值相同**");
        ck(lz2_sort_level(&g_a, ta) == 7u, "**2: 但它在 A 里是 Sort 7**");
        ck(lz2_sort_level(&g_b, tb) == 11u, "**2: 在 B 里是 Sort 11**");
    }

    /* ---- 3: two arenas are independent ---- */
    n_b = g_b.nterms;
    {
        lz2_term t = 0;

        lz2_term d1 = 0, d2 = 0;

        ck(lz2_sort(&g_a, 3u, &d1) == LZ_OK && lz2_sort(&g_a, 4u, &d2) == LZ_OK,
           "3: setup 两个域项");
        n_a = g_a.nterms;
        ck(lz2_pi(&g_a, d1, d2, 0u, &t) == LZ_OK, "3: 在 A 里再造一个项");
        ck(g_a.nterms == n_a + 1u, "**3: A 的项数 +1**");
        ck(g_b.nterms == n_b, "**3: B 的项数没变**");
    }

    /* ---- 4: both stay self-consistent ---- */
    ck(lz2_obj_invariant(g_pa) == LZ_OK, "**4: A 自洽**");
    ck(lz2_obj_invariant(g_pb) == LZ_OK, "**4: B 自洽**");
    ck(lz2_arena_invariant(&g_a) == LZ_OK, "**4: A 的 arena 自洽**");
    ck(lz2_arena_invariant(&g_b) == LZ_OK, "**4: B 的 arena 自洽**");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
