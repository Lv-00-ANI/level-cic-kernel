/* test_whnf_cache.c - the memo table's contract, and two mutation controls.
 *
 * ## 判据
 *
 *   1  空缓存查不到任何键
 *   2  插入后能查到，且值相同
 *   3  同一句柄在 allow_delta 不同时是**两个不同的键**
 *   4  同一句柄在 delta 长度不同时是**两个不同的键**
 *   5  重复插入同一键是覆盖，不是新增（n 不增长）
 *   6  clear 之后全部查不到
 *   7  负载因子上限：容量 4 的表只接受 2 条，第 3 条报 ARENA_FULL
 *   8  **should_insert**：Δ 长度变化时拒绝插入；未变化时允许
 *   9  非 2 的幂的容量被拒
 *   10 空指针被拒（init / get / put 三处）
 *   11 **反向控制 A**：若键忽略 allow_delta，判据 3 必须变红
 *   12 **反向控制 B**：若键忽略 delta_n，判据 4 必须变红
 *
 * 第 11/12 条的做法是**真的构造那两种错误实现**并断言它们给出错误答案，
 * 而不是仅声明"去掉就会错"。这样这两条判据本身是能被证伪的。
 */
#include "term.h"
#include "whnf_cache.h"

#include <stdio.h>
#include <string.h>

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

/* --- the two WRONG implementations, used only by the mutation controls --- */

typedef struct bad_cache {
    uint32_t key[4];
    uint32_t val[4];
    int      n;
} bad_cache;

/* Wrong A: key ignores allow_delta. */
static void bad_put_a(bad_cache *b, uint32_t t, int allow, uint32_t dn, uint32_t v)
{
    (void)allow;
    (void)dn;
    b->key[b->n] = t;
    b->val[b->n] = v;
    b->n += 1;
}

static int bad_get_a(const bad_cache *b, uint32_t t, int allow, uint32_t dn, uint32_t *out)
{
    int i;

    (void)allow;
    (void)dn;
    for (i = 0; i < b->n; i += 1) {
        if (b->key[i] == t) {
            *out = b->val[i];
            return 1;
        }
    }
    return 0;
}

/* Wrong B: key ignores delta_n. */
static void bad_put_b(bad_cache *b, uint32_t t, int allow, uint32_t dn, uint32_t v)
{
    (void)dn;
    b->key[b->n] = t * 2u + (uint32_t)((allow != 0) ? 1u : 0u);
    b->val[b->n] = v;
    b->n += 1;
}

static int bad_get_b(const bad_cache *b, uint32_t t, int allow, uint32_t dn, uint32_t *out)
{
    int i;
    uint32_t k = t * 2u + (uint32_t)((allow != 0) ? 1u : 0u);

    (void)dn;
    for (i = 0; i < b->n; i += 1) {
        if (b->key[i] == k) {
            *out = b->val[i];
            return 1;
        }
    }
    return 0;
}

int main(void)
{
    static uint32_t tk[8], vk[8], dk[8];
    static uint8_t ak[8];
    lz2_whnf_cache c;
    lz2_term out = 0;

    ck(lz2_whnf_cache_init(&c, tk, vk, dk, ak, 8u) == LZ_OK, "setup: 容量 8 初始化");
    ck(lz2_whnf_cache_get(&c, 5u, 1, 0u, &out) == 0, "**1: 空缓存查不到任何键**");

    ck(lz2_whnf_cache_put(&c, 5u, 1, 0u, 100u) == LZ_OK, "setup: 插入 (5,1,0)->100");
    ck(lz2_whnf_cache_get(&c, 5u, 1, 0u, &out) == 1 && out == 100u, "**2: 插入后能查到且值相同**");

    ck(lz2_whnf_cache_put(&c, 5u, 0, 0u, 200u) == LZ_OK, "setup: 插入 (5,0,0)->200");
    out = 0;
    ck(lz2_whnf_cache_get(&c, 5u, 1, 0u, &out) == 1 && out == 100u,
       "**3: allow_delta 不同是两个键**（查 allow=1 得到 100，不是 200）");
    out = 0;
    ck(lz2_whnf_cache_get(&c, 5u, 0, 0u, &out) == 1 && out == 200u,
       "3: 反向同样成立（查 allow=0 得到 200）");

    ck(lz2_whnf_cache_put(&c, 5u, 1, 3u, 300u) == LZ_OK, "setup: 插入 (5,1,3)->300");
    out = 0;
    ck(lz2_whnf_cache_get(&c, 5u, 1, 0u, &out) == 1 && out == 100u,
       "**4: delta_n 不同是两个键**（查 n=0 得到 100，不是 300）");
    out = 0;
    ck(lz2_whnf_cache_get(&c, 5u, 1, 3u, &out) == 1 && out == 300u, "4: 反向同样成立");

    {
        uint32_t n0 = c.n;

        ck(lz2_whnf_cache_put(&c, 5u, 1, 0u, 999u) == LZ_OK, "setup: 覆盖 (5,1,0)");
        out = 0;
        (void)lz2_whnf_cache_get(&c, 5u, 1, 0u, &out);
        ck(out == 999u && c.n == n0, "**5: 重复插入是覆盖，不是新增**");
    }

    ck(lz2_whnf_cache_should_insert(0u, 0u) == 1, "**8: Δ 未变化 ⇒ 允许插入**");
    ck(lz2_whnf_cache_should_insert(0u, 1u) == 0, "**8: Δ 变化 ⇒ 拒绝插入**");

    lz2_whnf_cache_clear(&c);
    out = 0;
    ck(lz2_whnf_cache_get(&c, 5u, 1, 0u, &out) == 0 && c.n == 0u,
       "**6: clear 之后全部查不到**");

    {
        static uint32_t t4[4], v4[4], d4[4];
        static uint8_t a4[4];
        lz2_whnf_cache small;

        ck(lz2_whnf_cache_init(&small, t4, v4, d4, a4, 4u) == LZ_OK, "setup: 容量 4");
        ck(lz2_whnf_cache_put(&small, 1u, 1, 0u, 10u) == LZ_OK, "setup: 第 1 条");
        ck(lz2_whnf_cache_put(&small, 2u, 1, 0u, 20u) == LZ_OK, "setup: 第 2 条");
        ck(lz2_whnf_cache_put(&small, 3u, 1, 0u, 30u) == LZ_E_ARENA_FULL,
           "**7: 负载因子上限 —— 容量 4 只接受 2 条**");
    }

    ck(lz2_whnf_cache_init(&c, tk, vk, dk, ak, 6u) == LZ_E_INTERNAL,
       "**9: 非 2 的幂的容量被拒**");
    ck(lz2_whnf_cache_init(NULL, tk, vk, dk, ak, 8u) == LZ_E_INTERNAL,
       "**10: init 空指针被拒**");
    out = 0;
    ck(lz2_whnf_cache_get(NULL, 5u, 1, 0u, &out) == 0, "**10: get 空缓存返回未命中**");
    ck(lz2_whnf_cache_put(NULL, 5u, 1, 0u, 1u) == LZ_E_INTERNAL, "**10: put 空指针被拒**");

    /* ---- mutation controls: the WRONG implementations must actually be wrong ---- */
    {
        bad_cache b;

        memset(&b, 0, sizeof b);
        bad_put_a(&b, 5u, 1, 0u, 100u);
        bad_put_a(&b, 5u, 0, 0u, 200u);
        {
            uint32_t v = 0;

            /* Wrong A returns the FIRST match regardless of allow_delta: that is the
             * bug criterion 3 exists to catch. If this ever returns 0 the control is void. */
            ck(bad_get_a(&b, 5u, 0, 0u, &v) == 1 && v == 100u,
               "**11: 反向控制 A —— 忽略 allow_delta 的错误实现会返回 100 而非 200**");
            ck(v != 200u, "**11: 即该错误实现确实是错的**（判据 3 能抓出它）");
        }
    }
    {
        bad_cache b;

        memset(&b, 0, sizeof b);
        bad_put_b(&b, 5u, 1, 0u, 100u);
        bad_put_b(&b, 5u, 1, 3u, 300u);
        {
            uint32_t v = 0;

            /* Wrong B returns the first match regardless of delta length. */
            ck(bad_get_b(&b, 5u, 1, 3u, &v) == 1 && v == 100u,
               "**12: 反向控制 B —— 忽略 delta_n 的错误实现会返回 100 而非 300**");
            ck(v != 300u, "**12: 即该错误实现确实是错的**（判据 4 能抓出它）");
        }
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
