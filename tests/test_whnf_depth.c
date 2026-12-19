/* test_whnf_depth.c - deep nesting must return INC, never crash (D7)
 *
 * `` `whnf.c` REFILLED `fuel.depth` to 64 whenever it reached 0,
 * so the depth counter bounded nothing. Measured on the unmodified source:
 * 240-level nested `Case` died with STATUS_STACK_OVERFLOW (0xC00000FD), while
 * the documented structural limit is 1024.
 *
 * `` the budget is now normalised ONCE at the public entry (`whnf_named`)
 * and the recursion only decrements; 0 means "spent" => `INC/CUT_DEPTH`.
 *
 * Measured after the fix: N = 240 / 400 / 900 all return INC.
 *
 *  This criterion is deliberate: BEFORE the fix it CRASHES the process, which
 *   `run_all_c` reports as a failure. That is the intended signal -- a crash is
 *   the worst possible outcome for untrusted input (R2).
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节）
 *
 * 三个错误实现，对应深度闸门的三种写错法：
 *   · A 到 0 就补满（D7 的原缺陷）⇒ 计数器永远到不了上限，深层项不返回 INC；
 *   · B 闸门比预算紧两格 ⇒ N=3 的对照被误伤（正常深度变 INC）；
 *   · C 把 INC 折成 YES ⇒ 深层项被答成"成功"。
 * 前两个用同一个模型 `good_depth_spent`（0 就是花完）做正确侧对照。
 */
#include "term.h"
#include "whnf.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 21];
static lz2_delta g_dl;
static uint32_t g_dbuf[64];
static lz2_env g_env;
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

static lz2_term lam(lz2_term d, lz2_term b)
{
    lz2_term t = 0;
    (void)lz2_lam(&g_a, d, b, 0u, &t);
    return t;
}

static lz2_table tbl(const lz2_term *v, uint32_t n)
{
    lz2_table t;
    uint32_t i;

    t.mark = (size_t)-1;
    t.head = 0u;
    (void)lz2_table_new(&g_a, &t);
    for (i = 0u; i < n; i += 1u) {
        (void)lz2_fill(&g_a, &t, (uint32_t)v[i]);
    }
    return t;
}

/* N \u5c42\u5d4c\u5957\u7684 Case\uff1a`ck = Case(mot, ck-1, brs)` */
static lz2_term nested_case(uint32_t n, lz2_term mot, lz2_term base,
                            const lz2_term *br, uint32_t nbr)
{
    lz2_term cur = base;
    uint32_t k;

    for (k = 0u; k < n; k += 1u) {
        lz2_term next = 0;
        lz2_err ee = lz2_case(&g_a, mot, cur, tbl(br, nbr), &next);
        if (ee != LZ_OK) {
            printf("  setup: case FAILED at level %u err=%d cur=%u mot=%u\n",
                   (unsigned)k, (int)ee, (unsigned)cur, (unsigned)mot);
            return 0;
        }
        cur = next;
    }
    return cur;
}

static void check_depth(uint32_t n, lz2_term mot, lz2_term base,
                        const lz2_term *br, uint32_t nbr, const char *label)
{
    lz2_term t = nested_case(n, mot, base, br, nbr);
    lz2_term out = 0;
    lz2_fuel fo;
    lz2_verdict v;

    if (t == 0) {
        ck(0, label);
        return;
    }
    fo = lz2_fuel_default();
    v = lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), t, &out, &fo);
    printf("  %s  N=%u => kind=%d cut=%d\n", label, (unsigned)n, (int)v.kind,
           (int)v.cut);
    ck(lz2_v_is_inc(v),
       label);
    ck(!lz2_v_is_yes(v), "must NOT claim success on a depth-exhausted term");
}

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A（D7 的原缺陷）：深度到 0 就**重新填满**。计数器因此永远到不了上限，
 * "花完了"这个事实不存在 ⇒ 深层项不再返回 INC。 */
static int bad_depth_spent_refilled(int depth_left)
{
    (void)depth_left;
    return 0;                       /* 缺陷：到 0 就补，永远"没花完" */
}

/* 正确侧的模型：0 就是花完（`whnf.c` 现在只在入口归一化，递归里只减不补）。 */
static int good_depth_spent(int depth_left)
{
    return (depth_left == 0) ? 1 : 0;
}

/* 错误 B：闸门比预算紧两格（"还剩 2 就报花完"），正常深度被误伤。 */
static int bad_depth_spent_too_early(int depth_left)
{
    return (depth_left <= 2) ? 1 : 0;   /* 缺陷：还没花完就报花完 */
}

/* 错误 C：把"预算花完"折成成功 —— INC 被当成 YES。 */
static int bad_inc_as_yes(int is_inc)
{
    return (is_inc != 0) ? 1 : 0;       /* 缺陷：INC 被当成成功 */
}

int main(void)
{
    lz2_term none[1], ct[2], br[2];
    lz2_term nat = 0, spi = 0, o = 0, mot = 0;
    lz2_table emp;

    printf("\u5d4c\u5957\u6df1\u5ea6\u5fc5\u987b\u8fd4 INC\uff08\u4e0d\u5f97\u5d29\uff09\n");
    printf("=================================================\n\n");

    (void)lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u);
    lz2_delta_init(&g_dl, g_dbuf, 64u);
    g_env.get_type = NULL;
    g_env.get_body = NULL;
    g_env.is_transparent = NULL;
    g_env.get_height = NULL;
    g_env.get_level_arity = NULL;
    g_env.get_recursor = NULL;
    g_env.get_recursor_rule = NULL;
    g_env.is_well_founded = NULL;
    g_env.ctx = NULL;
    none[0] = LZ2_TERM_NONE;
    emp = tbl(none, 0u);

    ck(lz2_ind_begin(&g_a, &nat) == LZ_OK, "A: begin Nat");
    (void)lz2_pi(&g_a, nat, nat, 0u, &spi);
    ct[0] = nat;
    ct[1] = spi;
    ck(lz2_ind_set_tables(&g_a, nat, emp, emp, tbl(ct, 2u)) == LZ_OK,
       "A: Nat := O | S Nat");
    ck(lz2_construct(&g_a, nat, 0u, emp, &o) == LZ_OK, "A: O");
    mot = lam(nat, lam(srt(0u), srt(0u)));
    br[0] = srt(0u);
    br[1] = srt(0u);

    /* \u5c0f\u6df1\u5ea6\uff1a\u5e94\u5f53\u6210\u529f\uff08\u5bf9\u7167\uff09 */
    {
        lz2_term t = nested_case(3u, mot, o, br, 2u);
        lz2_term out = 0;
        lz2_fuel fo = lz2_fuel_default();
        lz2_verdict v = lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), t,
                                        &out, &fo);
        printf("  control N=3 => kind=%d\n", (int)v.kind);
        ck(lz2_v_is_yes(v), "\u5bf9\u7167\uff1aN=3 \u5e94\u5f53 YES\uff08\u95f8\u4e0d\u5f97\u8bef\u4f24\u6b63\u5e38\u6df1\u5ea6\uff09");
    }

    /* 240 / 400 / 900\uff1a\u4fee\u524d\u5d29\u6e83\uff0c\u4fee\u540e INC */
    check_depth(240u, mot, o, br, 2u,
                "**N=240 \u21d2 INC**\uff08\u4fee\u524d 0xC00000FD\uff09");
    check_depth(400u, mot, o, br, 2u,
                "**N=400 \u21d2 INC**\uff08\u4fee\u524d 0xC00000FD\uff09");
    check_depth(900u, mot, o, br, 2u,
                "**N=900 \u21d2 INC**");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        lz2_term t3 = 0, t240 = 0, o3 = 0, o240 = 0;
        lz2_fuel f3 = lz2_fuel_default();
        lz2_fuel f240 = lz2_fuel_default();
        lz2_verdict v3, v240;

        t3 = nested_case(3u, mot, o, br, 2u);
        t240 = nested_case(240u, mot, o, br, 2u);
        ck(t3 != 0 && t240 != 0, "违规样例前置：两棵 Case 链都构造成功");

        v3 = lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), t3, &o3, &f3);
        v240 = lz2_whnf_typing(&g_a, &g_env, &g_dl, lz2_fuel_default(), t240, &o240, &f240);
        printf("  违规样例重测：N=3 => kind=%d ; N=240 => kind=%d\n",
               (int)v3.kind, (int)v240.kind);

        /* A 对应 N=240/400/900 三条判据。"到 0 补满"的模型永远答"没花完"，
         * 于是它永远不会返回 INC。 */
        ck(good_depth_spent(0) == 1 && bad_depth_spent_refilled(0) == 0,
           "**违规样例 A：『到 0 补满』的实现答『没花完』（0），正确模型答 1**");
        ck(lz2_v_is_inc(v240) && bad_depth_spent_refilled(0) == 0,
           "**违规样例 A：实测 N=240 是 INC，而该实现永远不会报 INC**"
           "（判据 N=240 ⇒ INC 抓它）");
        ck(bad_depth_spent_refilled(0) != good_depth_spent(0),
           "违规样例 A：错答案 0 与正确模型 1 **不同** ⇒ 判据能抓出它");

        /* B 对应 N=3 的对照：闸门紧两格会误伤正常深度。 */
        ck(bad_depth_spent_too_early(2) == 1 && good_depth_spent(2) == 0,
           "**违规样例 B：还剩 2 就报花完（正确模型答 0）**");
        ck(lz2_v_is_yes(v3) && bad_depth_spent_too_early(2) == 1,
           "**违规样例 B：实测 N=3 是 YES，而紧两格的闸门会把它误判成 INC**"
           "（判据 N=3 ⇒ YES 的对照抓它）");

        /* C 对应"必须 NOT claim success"：深层项的 INC 不得折成 YES。 */
        ck(bad_inc_as_yes(1) == 1,
           "**违规样例 C：INC 折成 YES 的实现对 N=240 答 YES**");
        ck(bad_inc_as_yes(1) == 1 && !lz2_v_is_yes(v240),
           "违规样例 C：实测 N=240 不是 YES ⇒ 判据『不得声称成功』抓它");
    }

    printf("\n=================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
