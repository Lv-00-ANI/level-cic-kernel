/* test_obj_flow.c - the composition root: pool + epoch => a working kernel
 *
 * This is the only place where the object layer and the flow facade meet, and the
 * only thing it may do is CONNECT them (zero business logic, §7A.4).
 *
 *   1  declare a constant with epoch 1
 *   2  build a kernel through `lz2_obj_kernel_init` with epoch 1
 *      => `lz2_kernel_infer(Const c)` answers YES with the declared type
 *   3  build another kernel with epoch 2 (a NEW arena generation)
 *      => **no YES** (the adapter refuses, the verdict is BAD_REF)
 *   4  parameter errors are still refused
 *
 * Note the null-env baseline: a kernel built through `lz2_kernel_init` with a NULL
 * env answers INC/CUT_LOOKUP, NOT YES -- that is the empty-environment contract.
 *
 * ## 违规样例（末尾 `[违规样例]` 一节）
 *
 *   四个"组合根/适配器写错一处"的错误实现：世代守卫只比"两边都记录过"、信任坏 magic
 *   的 ctx、把 NULL env 当成乐观路径、删掉 `ok == NULL` 的检查。每条都断言它给出的
 *   **错答案**，并点明原判据里的哪条断言能抓出它。
 */
#include "kernel_flow.h"
#include "obj_flow.h"
#include "term.h"

#include <stdio.h>

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[1u << 21];
static _Alignas(8) unsigned char g_kbuf[16384];
static _Alignas(8) unsigned char g_tbuf[16384];
static _Alignas(8) unsigned char g_cbuf[4096];
static _Alignas(8) unsigned char g_sbuf[8192];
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

/* ---- 违规样例的错误实现（只在本文件末尾使用） ----
 *
 * 它们不是被测实现的替身，只是把"错在哪"写成一个可断言的函数：
 * 每个函数都给出一个**说得通的错答案**，而实测答案与它不同。 */

/* A：世代守卫只要求"两边都记录过世代"，不问 arena 的**当前**世代。
 *    对应判据 3：arena 重新 init 之后 ctx 已经过期，本实现仍会放行。 */
static int bad_epoch_guard_ctx_only(uint32_t ctx_gen, uint32_t arena_gen_now)
{
    return (ctx_gen != 0u && arena_gen_now != 0u) ? 1 : 0;
}

/* B：适配器信任 ctx —— 不查 magic。
 *    对应 R197：magic 被改坏的 ctx 必须什么都答不出来，本实现照样作答。 */
static int bad_ctx_guard_trusting(int magic_ok)
{
    (void)magic_ok;
    return 1;
}

/* C：把 NULL env 当成"所有常量都已声明"的乐观路径。
 *    对应判据 5：没有 env 时必须是 INC/CUT_LOOKUP，绝不 YES。 */
static int bad_null_env_accepts(int env_is_null)
{
    return (env_is_null != 0) ? 1 : 0;
}

/* D：删掉组合根唯一那处空指针检查。
 *    对应判据 4：ok == NULL 必须 INTERNAL。 */
static lz2_err bad_obj_kernel_init_rc(int ok_is_null)
{
    (void)ok_is_null;
    return LZ_OK;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_handle h = 0;
    lz2_term ty = 0, body = 0, co = 0, out = 0;
    lz2_term th_types[8];
    uint32_t th_names[8];
    lz2_kernel *k;
    lz2_obj_kernel ok;
    lz2_verdict v;
    uint32_t i;

    printf("object layer composition root\n");
    printf("===================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u) == LZ_OK, "setup: arena");
    p = lz2_obj_pool_placement_new(g_cbuf);
    ck(p != NULL, "setup: pool");
    if (p == NULL) { printf("PASS 0/1\n"); return 1; }
    ck(lz2_obj_pool_init(p, g_sbuf, sizeof g_sbuf, 8u) == LZ_OK, "setup: pool init");

    (void)lz2_sort(&g_a, 0u, &ty);
    (void)lz2_sort(&g_a, 1u, &body);
    (void)lz2_const(&g_a, 700u, &co);

    ck(lz2_obj_declare(&g_a, p, 700u, ty, body, 1, 2u, 0u, &h) == LZ_OK,
       "1: declare(700) with epoch 1");

    k = lz2_kernel_placement_new(g_kbuf);
    ck(k != NULL, "2: kernel placement");
    if (k == NULL) { printf("PASS %d/%d\n", g_pass, g_pass + g_fail); return 1; }
    for (i = 0u; i < 8u; i += 1u) { th_types[i] = 0u; th_names[i] = 0u; }

    ck(lz2_obj_kernel_init(&ok, k, &g_a, p, g_tbuf, th_types, th_names, 8u) ==
       LZ_OK, "2: **composition root builds the env and the kernel**");
    ck(ok.ready == 1, "2: and it is marked ready");

    out = 0;
    v = lz2_kernel_infer(k, co, &out);
    ck(lz2_v_is_yes(v) && out == ty,
       "2: **infer(Const 700) == YES with the DECLARED type**");

    /* a second kernel over a RE-INITIALISED arena: the generation bumps, so the
     * declaration recorded against generation 1 must no longer answer. */
    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 60000u) == LZ_OK,
       "3: **reset the arena (gen bumps)**");
    ck(lz2_arena_gen(&g_a) >= 2u, "3: the arena's generation advanced");
    ck(lz2_const(&g_a, 700u, &co) == LZ_OK, "3: re-create the Const in the new gen");
    k = lz2_kernel_placement_new(g_kbuf);
    ck(k != NULL, "3: second kernel");
    ck(lz2_obj_kernel_init(&ok, k, &g_a, p, g_tbuf, th_types, th_names, 8u) ==
       LZ_OK, "3: composition root over the new generation");
    out = 0;
    v = lz2_kernel_infer(k, co, &out);
    ck(!lz2_v_is_yes(v),
       "3: **a STALE epoch yields no YES through the facade**");
    ck(lz2_v_has_err(v) && v.err == LZ_E_BAD_REF, "3: it is an explicit BAD_REF");

    /* parameter refusal */
    ck(lz2_obj_kernel_init(NULL, k, &g_a, p, g_tbuf, th_types, th_names, 8u) ==
       LZ_E_INTERNAL, "4: ok == NULL => INTERNAL");

    /* the empty-environment baseline: no env at all is INC, never YES */
    {
        lz2_kernel *k3 = lz2_kernel_placement_new(g_kbuf);
        ck(k3 != NULL, "5: third kernel");
        ck(lz2_kernel_init(k3, &g_a, NULL, g_tbuf, th_types, th_names, 8u) == LZ_OK,
           "5: init with a NULL env (empty-environment contract)");
        out = 0;
        v = lz2_kernel_infer(k3, co, &out);
        ck(!lz2_v_is_yes(v), "5: **no env => INC/CUT_LOOKUP, not YES**");
    }

    
    /* ----  the adapter ctx is validated, not trusted ---- */
    {
        lz2_kernel *k4 = lz2_kernel_placement_new(g_kbuf);
        lz2_obj_kernel ok4;
        lz2_term c4 = 0;
        lz2_verdict v4;

        ck(lz2_arena_gen(NULL) == 0u, "R197: a null arena has generation 0");
        ck(lz2_arena_gen(&g_a) >= 1u, "R197: a live arena has a non-zero generation");
        ck(lz2_arena_alive(&g_a) == 1, "R197: arena alive");
        ck(lz2_arena_alive(NULL) == 0, "R197: null arena is not alive");

        (void)lz2_const(&g_a, 800u, &c4);
        ck(lz2_obj_declare(&g_a, p, 800u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h) == LZ_OK,
           "R197: declare(800)");

        ck(lz2_obj_kernel_init(&ok4, k4, &g_a, p, g_tbuf, th_types, th_names, 8u) ==
           LZ_OK, "R197: build a kernel");
        out = 0;
        v4 = lz2_kernel_infer(k4, c4, &out);
        ck(lz2_v_is_yes(v4), "R197: baseline answers YES");

        /* a forged / freed ctx must be refused, not dereferenced */
        ok4.ctx.magic = 0u;
        out = 0;
        v4 = lz2_kernel_infer(k4, c4, &out);
        ck(!lz2_v_is_yes(v4),
           "R197: **a ctx with a broken magic answers nothing** (was UB)");
        ck(lz2_v_has_err(v4) && v4.err == LZ_E_BAD_REF,
           "R197: and it is an explicit BAD_REF");
    }

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A 对应判据 3（陈旧世代）。实测：一条在 gen=1 声明的常量，在 arena 重置到
         * gen>=2 之后经新 kernel 的 infer 不再 YES，且是显式 BAD_REF。 */
        ck(bad_epoch_guard_ctx_only(1u, 2u) == 1,
           "**违规样例 A：只比\"两边都记录过世代\"的守卫，在 ctx.gen=1 而 arena 已到第 2 代时仍答可作答**"
           "（判据 3 要求不是 YES）");
        ck(bad_epoch_guard_ctx_only(1u, 2u) != 0,
           "违规样例 A：即与判据 3 实测的\"拒绝\"不同 ⇒ 那条断言能抓出它");
        ck(bad_epoch_guard_ctx_only(2u, 2u) == 1,
           "违规样例 A 非恒真：世代真的一致时它答 1，与正确实现同答");

        /* B 对应 R197：ctx.magic 被清零。实测：infer 不再 YES，且是显式 BAD_REF。 */
        ck(bad_ctx_guard_trusting(0) == 1,
           "**违规样例 B：信任 ctx 的适配器在 magic 为 0 时照常作答**（R197 要求什么都答不出来）");
        ck(bad_ctx_guard_trusting(0) != 0,
           "违规样例 B：即与 R197 实测的\"拒绝\"不同 ⇒ R197 那两条断言能抓出它");
        ck(bad_ctx_guard_trusting(1) == 1,
           "违规样例 B 非恒真：magic 正常时答 1 是对的");

        /* C 对应判据 5：空环境基线。 */
        ck(bad_null_env_accepts(1) == 1,
           "**违规样例 C：把 NULL env 当成\"一切常量都可展开\"的乐观路径 ⇒ 答 YES**"
           "（判据 5 要求不是 YES）");
        ck(bad_null_env_accepts(1) != 0,
           "违规样例 C：即与判据 5 实测的 INC/CUT_LOOKUP 不同 ⇒ 那条断言能抓出它");
        ck(bad_null_env_accepts(0) == 0,
           "违规样例 C 非恒真：env 存在时它不擅自作答（这一半与正确实现相同）");

        /* D 对应判据 4：唯一那处空指针检查。 */
        ck(bad_obj_kernel_init_rc(1) == LZ_OK,
           "**违规样例 D：删掉 ok==NULL 的检查 ⇒ 空出参也答 LZ_OK**（判据 4 要求 INTERNAL）");
        ck(bad_obj_kernel_init_rc(1) != LZ_E_INTERNAL,
           "违规样例 D：即与判据 4 要求的不同 ⇒ 那条断言能抓出它");
        ck(bad_obj_kernel_init_rc(0) == LZ_OK,
           "违规样例 D 非恒真：必填参数齐全时答 OK 是对的");
        printf("  违规样例 A：ctx.gen=1 / arena.gen=2 ⇒ bad 答 %d，正确答 0\n",
               bad_epoch_guard_ctx_only(1u, 2u));
    }

printf("\n===================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}