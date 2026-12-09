/* test_arena_init_failure_state.c - CHARACTERISATION of audit #699 D-1: a FAILED init still publishes magic/gen
 *
 * ##  **R701 之后：它现在钉住的是契约**（本文件曾经钉住缺陷本身）
 *
 * 实测：`lz2_arena_init` 在 [term.c:183-188](src/kernel2/term.c) 就发布了 `magic`/`gen`，
 * 而**容量校验**在 [term.c:213](src/kernel2/term.c)`/`216` 才可能返回 `LZ_E_ARENA_FULL`。后果：
 *
 *   1  一个**全新** arena 首次初始化失败 ⇒ `alive=1, gen=1`，而 `term.h` 的契约是"从未初始化 ⇒ gen 0、
 *      首次成功初始化之后才是 1"
 *   2  对**已初始化**的 arena 做一次**失败**的 re-init ⇒ `gen` 被 +1，而 `base/terms/nterms` 一个字都没动
 *      ⇒ **任何记录过 `(arena, gen)` 的消费者都会把旧句柄当成陈旧的**
 *   3  第 2 条有一个**在树受害者**：对象层用 `(arena_id, epoch=lz2_arena_gen(a))` 判"登记时的那个世代"
 *      ⇒ 一次失败的 re-init 会让**所有已登记声明**的 `decl_type` 报 `LZ_E_BAD_REF`，尽管内容没变。
 *
 * ⇒ R701 把发布移到校验之后；本文件现在断言的是**契约值**，
 *   并在每条旁边写明"修好后应当变成什么"。这样：
 *
 *     · 缺陷**可见**（不是靠一个人记得）
 *     · 一旦有人修 D-1，这几条会**变红**，迫使他把期望**有意地**翻转过来
 *     · 不会有人把"现在的绿"误读成"这条契约是对的"
 *
 * ## 判据（当前行为；括号里是修好 D-1 后应变成的值）
 *
 *   1  全新 arena + 过小缓冲区 ⇒ `ARENA_FULL`，且 **`alive == 1`**（应为 0）
 *   2  同一句：**`gen == 1`**（应为 0；首次**成功** init 之后才应是 1）
 *   3  已初始化 arena 的一次**失败** re-init ⇒ `gen` **+1**（应不变）
 *   4  且内容未动：`nterms` 与回退前相同、旧句柄仍可读（这条**是**好性质，与 3 的"伪失效"无关）
 *   5  **后果**：失败的 re-init 之后，对象层已登记声明的 `decl_type` 变成 `BAD_REF`（应为仍然 OK）
 *
 * ## 违规样例（反向控制）
 *
 *   末尾用一个小结构 `bad_arena` **等价地模型化 D-1 的错误次序**：先发布
 *   `magic`/`gen`，再做容量校验。于是同一份"过小缓冲区"输入下：
 *
 *   · 首次失败 init 之后 `alive == 1, gen == 1`（判据 1/2 要 0 / 0）
 *   · 已初始化 arena 的一次失败 re-init 使 `gen` 加一（判据 3 要它不变）
 *
 *   ⇒ 两条判据断言的是"契约值"，而错误次序给出的是另一组值，两者可区分。
 *
 *   ↯ 反向变异实测：把 `src/term.c` 的 `lz2_arena_init` 里那段发布移动到容量
 *     校验之前 ⇒ 判据 2/3/5 变红（实测非 0 退出；判据 1 仍绿，因为拒绝本身没变）。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define ABUF_BYTES (1u << 20)

static unsigned char g_buf[ABUF_BYTES];
static unsigned char g_small[8u];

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
/* 违规样例：D-1 的错误次序 —— 先发布 magic/gen，后校验容量            */
/* ------------------------------------------------------------------ */

/* 用一个小结构等价地模型化 `src/term.c` 的 `lz2_arena_init`：字段与可观察量
 * 一一对应（`magic` ⇒ `lz2_arena_alive`、`gen` ⇒ `lz2_arena_gen`、`nterms` ⇒
 * 内容）。下面这个**错误实现**把发布放在容量校验之前。 */
typedef struct bad_arena {
    uint32_t magic;
    uint32_t gen;
    uint32_t nterms;
} bad_arena;

#define BAD_ARENA_MAGIC 0x4C5A4152u

static int bad_alive(const bad_arena *a)
{
    return (a != NULL && a->magic == BAD_ARENA_MAGIC) ? 1 : 0;
}

static uint32_t bad_gen(const bad_arena *a)
{
    if (a == NULL || a->magic != BAD_ARENA_MAGIC) return 0u;
    return a->gen;
}

/* 错误次序：发布 → 校验。拒绝条件与真实现同类（缓冲区不够 / 容量为 0）。 */
static lz2_err bad_arena_init_publish_first(bad_arena *a, size_t cap,
                                            lz2_term term_cap)
{
    uint32_t g;

    if (a == NULL) return LZ_E_INTERNAL;

    /*  ---- 错误就在这里：`magic` / `gen` 在容量校验**之前**发布 ----
     *  真实现把这一段放在所有校验之后，所以失败路径不碰这两个字段。 */
    g = (a->magic == BAD_ARENA_MAGIC) ? (a->gen + 1u) : 1u;
    if (g == 0u) g = 1u;
    a->magic = BAD_ARENA_MAGIC;
    a->gen = g;

    if (term_cap == 0u) return LZ_E_ARENA_FULL;
    if (cap <= 8u) return LZ_E_ARENA_FULL;   /* 过小的缓冲区 */
    a->nterms = 0u;
    return LZ_OK;
}

int main(void)
{
    lz2_arena a;
    lz2_arena f;
    lz2_err e;
    uint32_t gen_before;

    /* ---- 1/2: a first init that fails on capacity must not look initialised ---- */
    memset(&f, 0xAA, sizeof f);          /* uninitialised garbage, like a fresh stack slot */
    e = lz2_arena_init(&f, g_small, sizeof g_small, 4096u);
    printf("  [1/2] failed first init: err=%d(%s) alive=%u gen=%u\n",
           (int)e, lz2_err_name(e), (unsigned)lz2_arena_alive(&f), (unsigned)lz2_arena_gen(&f));
    ck(e == LZ_E_ARENA_FULL, "1: a too-small buffer is refused with ARENA_FULL");
    /*  失败的首次 init **不发布** `magic`/`gen` ⇒ 仍是"从未初始化" */
    ck(lz2_arena_alive(&f) == 0, "2: **a FAILED first init leaves the arena uninitialised** (alive == 0)");
    ck(lz2_arena_gen(&f) == 0u, "2: **and gen == 0** -- 1 is reserved for the first SUCCESSFUL init");

    /* ---- 3/4: a FAILED re-init bumps gen but leaves the contents untouched ---- */
    if (lz2_arena_init(&a, g_buf, sizeof g_buf, 4000u) != LZ_OK) {
        printf("  setup: arena init failed\n");
        return 2;
    }
    {
        lz2_term t = 0;

        (void)lz2_sort(&a, 0u, &t);
    }
    gen_before = lz2_arena_gen(&a);
    {
        uint32_t n_before = a.nterms;

        /* re-init with a buffer that cannot hold the term area => capacity refusal */
        e = lz2_arena_init(&a, g_small, sizeof g_small, 4096u);
        printf("  [3/4] failed re-init: err=%d(%s) gen %u -> %u  nterms %u -> %u\n",
               (int)e, lz2_err_name(e), (unsigned)gen_before, (unsigned)lz2_arena_gen(&a),
               (unsigned)n_before, (unsigned)a.nterms);
        ck(e == LZ_E_ARENA_FULL, "3: the re-init is refused with ARENA_FULL");
        ck(lz2_arena_gen(&a) == gen_before,
           "3: **a FAILED re-init leaves gen unchanged** (the contents were not replaced)");
        ck(a.nterms == n_before, "4: and the contents are untouched (nterms unchanged)");
        ck(lz2_get(&a, 1u) != NULL, "4: the old handle still resolves (nothing was actually destroyed)");
    }

    /* ---- 5: the object layer is the in-tree victim of that false generation bump ---- */
    {
        lz2_arena b;
        lz2_obj_pool *p;
        static _Alignas(8) unsigned char slots[1 << 16];
        static _Alignas(8) unsigned char ctl[4096];
        static _Alignas(8) unsigned char bbuf[LZ2_ARENA_MIN(20000u)];
        lz2_term ty = 0;
        lz2_term nm = 0;
        lz2_term got = LZ2_TERM_NONE;
        lz2_handle h = LZ2_HANDLE_NONE;
        lz2_err before_err, after_err;

        if (lz2_arena_init(&b, bbuf, sizeof bbuf, 2000u) != LZ_OK) return 2;
        (void)lz2_sort(&b, 1u, &ty);
        (void)lz2_sort(&b, 3u, &nm);
        p = lz2_obj_pool_placement_new(ctl);
        if (p == NULL || lz2_obj_pool_init(p, slots, sizeof slots, 16u) != LZ_OK) return 2;
        if (lz2_obj_declare(&b, p, 7u, ty, LZ2_TERM_NONE, 0, 0u,
                            (uint8_t)LZ2_OBJ_INFO_NAME, &h) != LZ_OK) return 2;
        if (lz2_obj_set_info_term(&b, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, nm) != LZ_OK) return 2;

        /*  受害的**不是** `decl_type`（它没有世代检查）；是**带世代检查的 info 句柄通道**
         * （`obj.c:1751-1753` 的 `(arena_id, epoch)` 判据）。我第一版断言错了 API —— 见文件末尾的说明。 */
        before_err = lz2_obj_get_info_term(&b, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got);

        /* one FAILED re-init of the same arena object */
        (void)lz2_arena_init(&b, g_small, sizeof g_small, 4096u);

        got = LZ2_TERM_NONE;
        after_err = lz2_obj_get_info_term(&b, p, h, (uint8_t)LZ2_OBJ_INFO_NAME, &got);
        printf("  [5] get_info_term before a failed re-init=%d, after=%d\n",
               (int)before_err, (int)after_err);
        ck(before_err == LZ_OK, "5: before the failed re-init the info handle reads fine");
        ck(after_err == LZ_OK,
           "5: **a FAILED re-init no longer falsely invalidates the info handle** (the in-tree victim is gone)");
    }

    /* ---- 违规样例：错误次序必须真的给出另一组可观察状态 ---- */
    {
        bad_arena bf, bg;
        uint32_t g0;

        memset(&bf, 0, sizeof bf);          /* 全新：从未初始化 */
        ck(bad_arena_init_publish_first(&bf, sizeof g_small, 4096u) == LZ_E_ARENA_FULL,
           "1 反向控制：错误次序的 init 仍然真的拒绝了这份缓冲（拒绝不是假的）");
        ck(bad_alive(&bf) == 1 && bad_gen(&bf) == 1u,
           "2 反向控制：但它留下 alive=1 / gen=1 —— 判据 1 要 alive=0，判据 2 要 gen=0");
        ck(bad_alive(&bf) != lz2_arena_alive(&f) || bad_gen(&bf) != lz2_arena_gen(&f),
           "2 即错误次序与正确实现在同一份输入上给出**不同**的可观察状态");

        memset(&bg, 0, sizeof bg);
        ck(bad_arena_init_publish_first(&bg, ABUF_BYTES, 4000u) == LZ_OK,
           "3 前置：错误次序的首次成功 init");
        g0 = bad_gen(&bg);
        (void)bad_arena_init_publish_first(&bg, sizeof g_small, 4096u);   /* 失败 */
        ck(g0 == 1u && bad_gen(&bg) == g0 + 1u,
           "3 反向控制：一次失败的 re-init 把 gen 从 1 推到 2 —— 判据 3 要它不变");
        ck(bad_gen(&bg) != g0,
           "3 即错误次序确实让世代前进（判据 3 的 gen 断言能抓出它）");
    }

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}