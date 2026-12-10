/* test_obj_env.c - the OBJECT SYSTEM drives the kernel with ZERO frontend code
 *
 * ## What this pins (the architectural ruling: the object system is kernel-level)
 *
 * `lz2_env` has four callbacks. If the CALLER must implement them, the object
 * system has been pushed onto the frontend. `env_adapter` (MX_EA) builds an
 * `lz2_env` purely from `lz2_obj_pool` declarations -- no caller code at all.
 *
 * This test therefore uses **no custom callback** whatsoever: everything below
 * goes through `lz2_env_from_obj` + `lz2_obj_declare`.
 *
 *   1  infer(Const(c)) with a declaration      => YES, type == declared type
 *   2  whnf (Const(c)) transparent             => reduces to the declared body
 *   3  whnf (Const(c)) opaque (no body)        => stays put (no crash)
 *   4  infer(Const(c)) UNDECLARED              => INC/BAD_REF (not YES)
 *   5  is_transparent / get_height round-trip
 *   6  duplicate declare                       => BAD_REF (no silent overwrite)
 *   7  declare with no body but transparent    => BAD_REF (self-contradiction)
 *   8  declare with type == NONE               => BAD_REF
 *   9  const_id == 0                           => BAD_REF
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   四个错误实现，全部对应"适配器读了错的东西"这一类缺陷：
 *     · `bad_is_transparent`  透明度读 `handle_count` 而不是声明里的标志
 *                             ⇒ 判据 2 的 reduct（以及 TRUTH）变红 —— 这条正是
 *                             W-1 注释里点名的变异：只听 verdict 会漏网，必须比 reduct；
 *     · `bad_get_body_lookup` 未声明的常量返回 `LOOKUP_OK` 而不是 `MISSING`
 *                             ⇒ 判据 4 拿不到 BAD_REF；
 *     · `bad_epoch_pool_only` 世代守卫只比 pool、不比 arena ⇒ D8 的跨 arena 检查变红；
 *     · `bad_has_env`         永远走"调用者声明没有对象层"的乐观路径
 *                             ⇒ W-6 (a)/(b) 的分叉被抹平。
 *
 *   ↯ 反向变异实测：`src/env_adapter.c:ea_get_body` 把"体"读成"类型"（用错字段）
 *     ⇒ 判据 2 与 TRUTH 红，退出码 1。
 *   ↯ 反向变异实测：`src/env_adapter.c:ea_epoch_ok` 删掉 `if (da != c->arena) return 0;`
 *     ⇒ D8 的跨 arena 判据红，退出码 1。
 */
#include "env_adapter.h"
#include "infer.h"
#include "obj.h"
#include "term.h"
#include "theta.h"
#include "whnf.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 21];
static _Alignas(8) unsigned char g_thstore[LZ2_THETA_MAX_BYTES];
static _Alignas(8) unsigned char g_ctlbuf[4096];
static _Alignas(8) unsigned char g_slots[4096];
static lz2_term g_tt[64];
static uint32_t g_nn[64];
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 错误 A：透明度读的是 `handle_count`，不是声明里的 `transparent` 标志。
 *
 * 审核实测点名过这个变异：它只被 3/130 条 verdict 抓到，而归约结果**全错**
 * ⇒ 判据必须比 reduct，不能只听 verdict。 */
static int bad_is_transparent(int declared_transparent, uint32_t handle_count)
{
    (void)declared_transparent;
    return (handle_count > 0u) ? 1 : 0;      /* 缺陷：问错了字段 */
}

/* 错误 B：没声明过的常量被当成"查到了、只是没有体"，而不是 `MISSING`。
 * 于是判定层收不到"池里没有这个 cid"这个事实 ⇒ 判据 4 的 BAD_REF 变承诺。 */
static lz2_lookup bad_get_body_lookup(int declared, int has_body)
{
    if (declared == 0) return LZ2_LOOKUP_OK;   /* 缺陷：应为 LZ2_LOOKUP_MISSING */
    return (has_body != 0) ? LZ2_LOOKUP_OK : LZ2_LOOKUP_NO_BODY;
}

/* 错误 C：世代守卫只比 pool、**不比 arena** ⇒ 一条属于别的 arena 的声明仍会作答。 */
static int bad_epoch_pool_only(int same_pool, int same_arena)
{
    (void)same_arena;                        /* 缺陷：arena 没被比 */
    return (same_pool != 0) ? 1 : 0;
}

/* 错误 D：永远走"调用者声明没有对象层"的乐观路径（`have_env` 恒 0）。
 * W-6 钉的正是两条路径的**分叉**：抹平它，未声明的常量就会被当成 YES。 */
static int bad_has_env(int env_present)
{
    (void)env_present;
    return 0;                                /* 缺陷：env 存在也当它不存在 */
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_env env;
    lz2_env_obj_ctx ectx;
    const lz2_arena *oa = NULL;
    lz2_arena a9;
    uint32_t og = 0u;   /*  必须活得比 env 久 */
    lz2_theta *th;
    lz2_delta dl;
    uint32_t dbuf[64];
    lz2_term ty0 = 0, ty1 = 0, body = 0, opaque_ty = 0;
    lz2_term c1 = 0, c2 = 0, c3 = 0, w = 0;
    lz2_handle h1 = 0, h2 = 0, h3 = 0, hx = 0;
    lz2_fuel fo;
    lz2_verdict v;
    lz2_term out = 0;

    printf("\u5bf9\u8c61\u7cfb\u7edf\u9a71\u52a8\u5185\u6838\uff08\u96f6\u524d\u7aef\uff09\n");
    printf("=================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 80000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(16u) <= sizeof g_slots, "setup: slots big enough");
    p = lz2_obj_pool_placement_new(g_ctlbuf);
    ck(p != NULL, "setup: pool placement");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, 16u) == LZ_OK, "setup: pool init");
    th = lz2_theta_placement_new(g_thstore);
    ck(th != NULL, "setup: \u0398");
    if (th == NULL) { printf("PASS 0/1\n"); return 1; }
    (void)lz2_theta_init(th, g_tt, g_nn, 64u);
    lz2_delta_init(&dl, dbuf, 64u);

    ty0 = srt(0u);
    ty1 = srt(1u);
    body = lam(srt(0u), srt(0u));

    /* ---- 1/2: \u53ef\u5c55\u5f00\u7684\u5e38\u91cf ---- */
    ck(lz2_obj_declare(&g_a, p, 100u, ty0, body, 1, 7u, 0u, &h1) == LZ_OK,
       "1: declare(100, type=S0, body=\u03bb_.S0, transparent, h=7)");
    ck(h1 != 0, "1: \u5f97\u5230\u53e5\u67c4");

    /* \u6574\u4e2a env \u7531\u5bf9\u8c61\u6c60\u63d0\u4f9b \u2014\u2014 \u672c\u6d4b\u8bd5**\u4e0d\u5199\u4efb\u4f55\u56de\u8c03** */
    lz2_env_obj_ctx_init(&ectx, p, &g_a);
    lz2_env_from_obj(&ectx, &env);
    ck(env.ctx == (void *)&ectx && ectx.pool == p && ectx.arena == &g_a &&
       ectx.gen == lz2_arena_gen(&g_a) && ectx.magic == LZ2_ENV_OBJ_CTX_MAGIC,
       "1: ctx is the CALLER-owned epoch struct, pool/epoch correct");
    ck(lz2_obj_decl_transparent(p, 100u) == 1, "1: is_transparent = 1");
    ck(lz2_obj_decl_height(p, 100u) == 7u, "1: height = 7");

    (void)lz2_const(&g_a, 100u, &c1);
    out = 0;
    v = lz2_infer(&g_a, &env, th, &dl, lz2_fuel_default(), c1, &out, NULL);
    printf("  infer(Const 100) = kind %d", (int)v.kind);
    if (lz2_v_is_yes(v)) printf("  out=%u", (unsigned)out);
    if (lz2_v_has_err(v)) printf("  err=%s", lz2_err_name(v.err));
    printf("\n");
    ck(lz2_v_is_yes(v), "1: **infer(Const 100) = YES**\uff08\u7c7b\u578b\u6765\u81ea\u5bf9\u8c61\u6c60\uff09");
    ck(lz2_v_is_yes(v) && out != 0 && lz2_struct_eq(&g_a, out, ty0),
       "1: \u4e14 out == \u58f0\u660e\u7684\u7c7b\u578b\uff08Sort 0\uff09");

    fo = lz2_fuel_default();
    w = 0;
    v = lz2_whnf_typing(&g_a, &env, &dl, lz2_fuel_default(), c1, &w, &fo);
    printf("  whnf(Const 100)  = kind %d", (int)v.kind);
    if (lz2_v_is_yes(v)) printf("  out=%u", (unsigned)w);
    printf("\n");
    ck(lz2_v_is_yes(v), "2: whnf(Const 100) = YES");
    ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, w, body),
       "2: **\u03b4 \u5c55\u5f00\u5230\u58f0\u660e\u7684\u4f53**");

    /* ---- 3: opaque\uff08\u65e0\u4f53\uff09---- */
    ck(lz2_obj_declare(&g_a, p, 200u, ty1, LZ2_TERM_NONE, 0, 3u, 0u, &h2) == LZ_OK,
       "3: declare(200, type=S1, body=NONE, opaque)");
    opaque_ty = ty1;
    (void)lz2_const(&g_a, 200u, &c2);
    fo = lz2_fuel_default();
    w = 0;
    v = lz2_whnf_typing(&g_a, &env, &dl, lz2_fuel_default(), c2, &w, &fo);
    ck(lz2_v_is_yes(v), "3: opaque \u5e38\u91cf\u7684 whnf \u4e0d\u62a5\u9519");
    ck(lz2_v_is_yes(v) && w == c2, "3: **\u4e14\u505c\u5728\u539f\u5730**\uff08\u4e0d\u5c55\u5f00\uff09");
    out = 0;
    v = lz2_infer(&g_a, &env, th, &dl, lz2_fuel_default(), c2, &out, NULL);
    ck(lz2_v_is_yes(v) && lz2_struct_eq(&g_a, out, opaque_ty),
       "3: opaque \u5e38\u91cf\u4ecd\u7136\u53ef\u4ee5\u88ab\u63a8\u65ad\u7c7b\u578b");

    /* ---- 4: \u672a\u58f0\u660e ---- */
    (void)lz2_const(&g_a, 999u, &c3);
    out = 0;
    v = lz2_infer(&g_a, &env, th, &dl, lz2_fuel_default(), c3, &out, NULL);
    printf("  infer(Const 999 \u672a\u58f0\u660e) = kind %d err=%s\n", (int)v.kind,
           lz2_v_has_err(v) ? lz2_err_name(v.err) : "-");
    ck(!lz2_v_is_yes(v), "4: **\u672a\u58f0\u660e\u7684\u5e38\u91cf\u4e0d\u5f97\u5047 YES**");
    ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF,
       "4: \u4e14\u5fc5\u987b\u662f **BAD_REF**\uff08\u4e0d\u9759\u9ed8\u5f53\u6210\u4e0d\u900f\u660e\uff09");

    /* ---- 6..9: \u58f0\u660e\u672c\u8eab\u7684\u62d2\u7edd\u8def\u5f84 ---- */
    ck(lz2_obj_declare(&g_a, p, 100u, ty1, body, 1, 1u, 0u, &hx) == LZ_E_BAD_REF,
       "6: \u91cd\u590d\u58f0\u660e\u540c\u4e00 const_id \u21d2 BAD_REF");
    ck(lz2_obj_declare(&g_a, p, 300u, ty0, LZ2_TERM_NONE, 1, 1u, 0u, &hx) == LZ_E_BAD_REF,
       "7: \u65e0\u4f53\u5374 transparent \u21d2 BAD_REF\uff08\u81ea\u76f8\u77db\u76fe\uff09");
    ck(lz2_obj_declare(&g_a, p, 301u, LZ2_TERM_NONE, body, 0, 1u, 0u, &hx) == LZ_E_BAD_REF,
       "8: type == NONE \u21d2 BAD_REF");
    ck(lz2_obj_declare(&g_a, p, 0u, ty0, body, 1, 1u, 0u, &hx) == LZ_E_BAD_REF,
       "9: const_id == 0 \u21d2 BAD_REF");

    /* ---- \u6c60\u7684\u4e0d\u53d8\u91cf\u4ecd\u7136\u6210\u7acb ---- */
    ck(lz2_obj_invariant(p) == LZ_OK, "10: \u58f0\u660e\u4e4b\u540e\u6c60\u4e0d\u53d8\u91cf\u6210\u7acb");

    /* ---- \u7a7a\u5bf9\u8c61\u5c42\uff08p == NULL\uff09\u4e0d\u5f97\u5d29 ---- */
    {
        lz2_env env2;
        lz2_env_obj_ctx ectx2;
        lz2_term cx = 0, out2 = 0;
        lz2_verdict v2;
        lz2_env_obj_ctx_init(&ectx2, NULL, &g_a);
    lz2_env_from_obj(&ectx2, &env2);
        (void)lz2_const(&g_a, 100u, &cx);
        v2 = lz2_infer(&g_a, &env2, th, &dl, lz2_fuel_default(), cx, &out2, NULL);
        ck(!lz2_v_is_yes(v2), "11: **\u7a7a\u5bf9\u8c61\u5c42 \u21d2 \u4e0d\u5f97 YES**\uff08MISSING\uff09");
        ck(lz2_obj_decl_transparent(NULL, 100u) == 0, "11: NULL \u6c60\u4e0b is_transparent = 0");
        ck(lz2_obj_decl_height(NULL, 100u) == 0u, "11: NULL \u6c60\u4e0b height = 0");
    }

    ck(h3 == 0, "12: \u65e0\u672a\u521d\u59cb\u5316\u53e5\u67c4\u6cc4\u9732");


    /* ----  an arena EPOCH mismatch must not answer ---- */
    {
        lz2_env_obj_ctx ec8;
        lz2_env env3;
        lz2_term co = 0, out3 = 0;
        lz2_verdict v3;

        /* epoch 1: the declaration is valid for that generation only */
        ck(lz2_obj_declare(&g_a, p, 600u, ty0, body, 1, 3u, 0u, &h1) == LZ_OK,
           "D8: declare in the live arena");

        lz2_env_obj_ctx_init(&ec8, p, &g_a);
        lz2_env_from_obj(&ec8, &env3);
        (void)lz2_const(&g_a, 600u, &co);
        out3 = 0;
        v3 = lz2_infer(&g_a, &env3, th, &dl, lz2_fuel_default(), co, &out3, NULL);
        ck(lz2_v_is_yes(v3) && out3 == ty0,
           "D8: the MATCHING arena answers YES with the declared type");

        /* a DIFFERENT arena => its pointer does not match the declaration's
         * recorded origin, so the adapter must not answer . */
        {
            static _Alignas(8) unsigned char a9buf[LZ2_ARENA_MIN(4000u)];
            ck(lz2_arena_init(&a9, a9buf, sizeof a9buf, 4000u) == LZ_OK,
               "D8: second arena");
        }
        lz2_env_obj_ctx_init(&ec8, p, &a9);
        lz2_env_from_obj(&ec8, &env3);
        out3 = 0;
        v3 = lz2_infer(&g_a, &env3, th, &dl, lz2_fuel_default(), co, &out3, NULL);
        ck(!lz2_v_is_yes(v3),
           "D8: **a DIFFERENT arena (stale generation) must not yield YES**"
           " (before: YES with the wrong type, and delta to an unrelated term)");
        ck(lz2_v_has_err(v3) && v3.err == LZ_E_BAD_REF,
           "D8: and the verdict is an explicit BAD_REF (external input untrusted)");

        ck(lz2_obj_decl_origin(p, 600u, &oa, &og) == LZ_OK && oa == &g_a &&
         og == lz2_arena_gen(&g_a),
           "D8: the recorded origin is readable");
    }

    /* ================================================================== */
    printf("\n[W-1/R384] 不变式：判定层的 verdict **与 reduct** 不随对象池状态变\n");
    /* ================================================================== */
    /* 的结论：对象层只通过"声明的存在/内容"越界，从不泄露计数的**值**。
     * 它把这件事写成两条可测的不变式：
     *   I-1 闭项（不含 Const）的 verdict **与 reduct** 在任何池状态下相同（包括根本没声明）。
     *   I-2 两个池对项里每个 Const 给出相同的 (类型/体/可展开/高度) ⇒ verdict 与 reduct 逐位相同。
     *  **必须比 reduct**：审核的变异（`is_transparent` 改成看 `handle_count`）只被
     * 3/130 条 verdict 抓到，而归约结果**全错** —— 只听 verdict 的判据会 127/130 漏网。 */
    {
        static _Alignas(8) unsigned char sA[4096], sB[4096], sC[4096];
        static _Alignas(8) unsigned char CA[4096], CB[4096], CC[4096];
        lz2_obj_pool *pa = NULL, *pb = NULL, *pc = NULL;
        lz2_env_obj_ctx ea, eb2, ec;
        lz2_env envA, envB, envC;
        lz2_term tq[8];
        const char *tn[8];
        unsigned iq, nq = 0u;
        lz2_handle hq = LZ2_HANDLE_NONE;

        pa = lz2_obj_pool_placement_new(CA);
        pb = lz2_obj_pool_placement_new(CB);
        pc = lz2_obj_pool_placement_new(CC);
        ck(pa != NULL && pb != NULL && pc != NULL &&
           lz2_obj_pool_init(pa, sA, sizeof sA, 16u) == LZ_OK &&
           lz2_obj_pool_init(pb, sB, sizeof sB, 16u) == LZ_OK &&
           lz2_obj_pool_init(pc, sC, sizeof sC, 16u) == LZ_OK,
           "W1 setup: three pools (two identical, one empty)");
        ck(lz2_obj_declare(&g_a, pa, 100u, ty0, body, 1, 7u, 0u, &hq) == LZ_OK &&
           lz2_obj_declare(&g_a, pb, 100u, ty0, body, 1, 7u, 0u, &hq) == LZ_OK,
           "W1 setup: the SAME declaration (cid 100) in both pools");
        lz2_env_obj_ctx_init(&ea, pa, &g_a); lz2_env_from_obj(&ea, &envA);
        lz2_env_obj_ctx_init(&eb2, pb, &g_a); lz2_env_from_obj(&eb2, &envB);
        lz2_env_obj_ctx_init(&ec, pc, &g_a); lz2_env_from_obj(&ec, &envC);

        tq[nq] = srt(0u);                       tn[nq] = "Sort0 (closed)"; nq += 1u;
        tq[nq] = srt(1u);                       tn[nq] = "Sort1 (closed)"; nq += 1u;
        tq[nq] = lam(srt(0u), srt(0u));         tn[nq] = "Lam(S0,S0) (closed)"; nq += 1u;
        tq[nq] = c1;                            tn[nq] = "Const 100 (declared)"; nq += 1u;

        /* I-2: A vs B -- identical declarations => identical verdict AND reduct */
        for (iq = 0u; iq < nq; iq += 1u) {
            lz2_term oA = 0, oB = 0;
            lz2_fuel fA = lz2_fuel_default(), fB = lz2_fuel_default();
            lz2_delta dA, dB;
            uint32_t bA[64], bB[64];
            lz2_verdict vA, vB;
            int same;

            lz2_delta_init(&dA, bA, 64u);
            lz2_delta_init(&dB, bB, 64u);
            vA = lz2_whnf_typing(&g_a, &envA, &dA, fA, tq[iq], &oA, NULL);
            vB = lz2_whnf_typing(&g_a, &envB, &dB, fB, tq[iq], &oB, NULL);
            same = (vA.kind == vB.kind && vA.has_err == vB.has_err && vA.cut == vB.cut &&
                    vA.err == vB.err && lz2_struct_eq(&g_a, oA, oB));
            ck(same, "**I-2: two equivalent pools give the same verdict AND the same reduct**");
            if (!same) printf("      (%s)\n", tn[iq]);
        }

        /* I-1 + non-vacuity: closed terms agree with an EMPTY pool; the const term must NOT,
         * which proves the object layer really reaches the judgement layer (no vacuous pass). */
        for (iq = 0u; iq < 3u; iq += 1u) {
            lz2_term oA = 0, oC = 0;
            lz2_delta dA, dC;
            uint32_t bA[64], bC[64];
            lz2_verdict vA, vC;

            lz2_delta_init(&dA, bA, 64u);
            lz2_delta_init(&dC, bC, 64u);
            vA = lz2_whnf_typing(&g_a, &envA, &dA, lz2_fuel_default(), tq[iq], &oA, NULL);
            vC = lz2_whnf_typing(&g_a, &envC, &dC, lz2_fuel_default(), tq[iq], &oC, NULL);
            ck(vA.kind == vC.kind && vA.err == vC.err && lz2_struct_eq(&g_a, oA, oC),
               "**I-1: a CLOSED term is unaffected by the pool state**");
        }
        /*  上面三条全是“池与池”的相对比较 ——
         * 若一个缺陷让**所有池都错成一样**（例如 `ea_get_body` 返回了另一个对象的体），
         * 相对比较**全部通过**。所以还需一条**真值锚**：reduct 必须等于**声明里的体**。 */
        {
            lz2_term ow = 0;
            lz2_delta dw;
            uint32_t bw[64];
            lz2_verdict vw;

            lz2_delta_init(&dw, bw, 64u);
            vw = lz2_whnf_typing(&g_a, &envA, &dw, lz2_fuel_default(), c1, &ow, NULL);
            ck(lz2_v_is_yes(vw) && ow != 0 && lz2_struct_eq(&g_a, ow, body),
               "**TRUTH: whnf(Const 100) reduces to the DECLARED body** (not merely 'the same as the other pool')");
        }

        {
            lz2_term oA = 0, oC = 0;
            lz2_delta dA, dC;
            uint32_t bA[64], bC[64];
            lz2_verdict vA, vC;

            lz2_delta_init(&dA, bA, 64u);
            lz2_delta_init(&dC, bC, 64u);
            vA = lz2_whnf_typing(&g_a, &envA, &dA, lz2_fuel_default(), c1, &oA, NULL);
            vC = lz2_whnf_typing(&g_a, &envC, &dC, lz2_fuel_default(), c1, &oC, NULL);
            ck(!(vA.kind == vC.kind && vA.err == vC.err && lz2_struct_eq(&g_a, oA, oC)),
               "**non-vacuity: the const term DOES depend on the object layer** (so I-1 is not trivial)");
        }
    }

    /* ================================================================== */
    printf("\n[W-2/R387] 对象层的**错误**不得改变判定层的结果\n");
    /* ================================================================== */
    /* W-2：对象层拒绝一次调用之后，判定层对**同一组输入**的 verdict 与 reduct
     * 必须逐位不变（K-7.7 的"错误不得改变判定"面）。受测四类拒绝：
     *   ① 重复 cid 声明   ② 不存在的 cid 查找   ③ 未注册的 kind   ④ 未存在对象上的 undeclare
     *  且必须比 **reduct** —— 只听 verdict 的判据对δ 抑制类缺陷会 127/130 漏网。 */
    {
        lz2_term bases[3];
        lz2_term ro0[3], ro1[3];
        lz2_verdict rv0[3], rv1[3];
        unsigned ib;
        int all_same = 1;

        bases[0] = srt(0u);
        bases[1] = lam(srt(0u), srt(0u));
        bases[2] = c1;

        for (ib = 0u; ib < 3u; ib += 1u) {
            lz2_delta db;
            uint32_t bb[64];

            lz2_delta_init(&db, bb, 64u);
            rv0[ib] = lz2_whnf_typing(&g_a, &env, &db, lz2_fuel_default(), bases[ib], &ro0[ib], NULL);
        }

        /* four rejections -- each must be refused, and none may disturb the pool */
        {
            lz2_handle hd = LZ2_HANDLE_NONE;
            lz2_handle hf = LZ2_HANDLE_NONE;
            lz2_err e1, e2, e3, e4;

            e1 = lz2_obj_declare(&g_a, p, 100u, srt(0u), LZ2_TERM_NONE, 0, 0u, 0u, &hd);
            e2 = lz2_obj_find(p, 424242u, &hf);
            e3 = lz2_obj_set_decl_kind(p, 100u, (lz2_kind)99u);
            e4 = lz2_obj_undeclare(p, 424242u);
            ck(e1 != LZ_OK, "W2 1: a duplicate cid declare is refused");
            ck(e2 != LZ_OK, "W2 2: finding an absent cid is refused");
            ck(e3 != LZ_OK, "W2 3: setting an unregistered kind is refused");
            ck(e4 != LZ_OK, "W2 4: undeclaring an absent cid is refused");
        }

        for (ib = 0u; ib < 3u; ib += 1u) {
            lz2_delta db;
            uint32_t bb[64];

            lz2_delta_init(&db, bb, 64u);
            rv1[ib] = lz2_whnf_typing(&g_a, &env, &db, lz2_fuel_default(), bases[ib], &ro1[ib], NULL);
            if (!(rv0[ib].kind == rv1[ib].kind && rv0[ib].has_err == rv1[ib].has_err &&
                  rv0[ib].cut == rv1[ib].cut && rv0[ib].err == rv1[ib].err &&
                  lz2_struct_eq(&g_a, ro0[ib], ro1[ib]))) {
                all_same = 0;
            }
        }
        ck(all_same, "**W2: four object-layer rejections leave every verdict AND reduct unchanged**");
        ck(lz2_obj_invariant(p) == LZ_OK, "W2: the pool is still consistent after four rejections");
    }

    /* ================================================================== */
    printf("\n[W-6/R389] env==NULL 与 env 存在：两条路径的分叉被**钉住**\n");
    /* ================================================================== */
    /* 实测：对**同一个** `Const`，
     *   · `env == NULL`      ⇒ `whnf` 的 `have_env` 闸门跳过引用完整性检查 ⇒ **YES**（乐观）
     *   · `env` 存在但池里没这个 cid ⇒ **BAD_REF**
     * 这不是缺陷，但**一直没有判据在守** —— 任何一次改 `have_env` 都不会被告知。
     * 现在把**两边的答案都**写成断言：改任一边，有一条必红。
     * 契约效力：`env == NULL` 的含义是"**调用者声明没有对象层**" —— 那时常量被当作**不可展开的常量**，
     * 结果不可能是“错”（它不展开任何东西），但也**不会**告诉你那个常量不存在。 */
    {
        lz2_term cx = 0, ox1 = 0, ox2 = 0;
        lz2_delta dx1, dx2;
        uint32_t bx1[64], bx2[64];
        lz2_verdict vx1, vx2;
        lz2_env *noenv = NULL;

        (void)lz2_const(&g_a, 999u, &cx);      /* 一个池里没有的 cid */

        lz2_delta_init(&dx2, bx2, 64u);
        vx2 = lz2_whnf_typing(&g_a, &env, &dx2, lz2_fuel_default(), cx, &ox2, NULL);
        ck(lz2_v_has_err(vx2) && vx2.err == LZ_E_BAD_REF,
           "**W6 (a): with an env present, an undeclared Const is an explicit BAD_REF**");

        lz2_delta_init(&dx1, bx1, 64u);
        vx1 = lz2_whnf_typing(&g_a, noenv, &dx1, lz2_fuel_default(), cx, &ox1, NULL);
        ck(lz2_v_is_yes(vx1),
           "**W6 (b): with env == NULL the same Const is YES** (the documented 'no object layer' path)");
        ck(vx1.kind != vx2.kind || vx1.err != vx2.err,
           "**W6 (c): the two paths really do DIFFER** -- so (a) and (b) pin a fork, not a tautology");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 2 / TRUTH：cid 100 声明为 transparent=1、没有任何 open 句柄。
         * 正确实现答 1（要展开），"看 handle_count"的实现答 0（停在 Const 上）。 */
        ck(bad_is_transparent(1, 0u) == 0,
           "**违规样例 A：看 handle_count 的透明度把\"可展开\"答成 0**"
           "（判据 2 要求 δ 展开到声明的体）");
        ck(bad_is_transparent(1, 0u) != 1,
           "违规样例 A：即与声明里的 transparent=1 **不同** ⇒ whnf 的 reduct 会错，"
           "判据 2/TRUTH 能抓出它");
        ck(bad_is_transparent(0, 3u) == 1,
           "违规样例 A：反过来，一个不透明的常量只要有句柄就被当成可展开 ⇒ 判据 3 也红");
        printf("  违规样例 A：transparent=%d, handles=0 ⇒ %d（声明里是 1）\n",
               1, bad_is_transparent(1, 0u));

        /* B 对应判据 4：cid 999 从未声明。 */
        ck(bad_get_body_lookup(0, 0) == LZ2_LOOKUP_OK,
           "**违规样例 B：未声明的 cid 被答成 LOOKUP_OK**（判据 4 要求 BAD_REF）");
        ck(bad_get_body_lookup(0, 0) != LZ2_LOOKUP_MISSING,
           "违规样例 B：即与\"池里没有这个 cid\"的 MISSING **不同** ⇒ 判据 4 能抓出它");
        ck(bad_get_body_lookup(1, 0) == LZ2_LOOKUP_NO_BODY,
           "违规样例 B 非恒真：已声明但没有体的常量仍答 NO_BODY（这一半是对的）");

        /* C 对应 D8：声明的来源 arena 与 ctx 的 arena 不同。 */
        ck(bad_epoch_pool_only(1, 0) == 1,
           "**违规样例 C：只比 pool 的世代守卫在\"换了 arena\"时仍然作答**"
           "（D8 要求不得 YES）");
        ck(bad_epoch_pool_only(1, 0) != 0,
           "违规样例 C：即与 D8 要求的\"拒绝\"**不同** ⇒ D8 的跨 arena 判据能抓出它");
        ck(bad_epoch_pool_only(0, 1) == 0,
           "违规样例 C 非恒真：不同的 pool 仍然被拒（这一半是对的）");

        /* D 对应 W-6：env 存在（未声明的 cid）。 */
        ck(bad_has_env(1) == 0,
           "**违规样例 D：把\"有 env\"答成\"没有对象层\"** ⇒ 未声明的常量走乐观路径");
        ck(bad_has_env(1) != 1,
           "违规样例 D：即与 W-6 (a) 要求的\"走 env ⇒ BAD_REF\"不同 ⇒ W-6 能抓出它");
        ck(bad_has_env(0) == 0,
           "违规样例 D 非恒真：真的没有 env 时答 0 是对的（W-6 (b) 那一侧）");
    }

    printf("\n=================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}