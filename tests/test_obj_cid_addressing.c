/* test_obj_cid_addressing.c - cid is the frontend's key; the kernel must serve it
 *
 * ## 为什么需要*
 * `declare` 把句柄返回**一次**，之后没有任何 API 能从 cid 取回它。于是"删一条声明"
 * "改一个名字""枚举所有声明做代码生成"这些前端常规操作，都必须外挂一张
 * **无法从内核重建**的表；那张表一旦丢/错，前端就再也够不到那些对象。
 *
 * 而前端真正的稳定主键是 CIC 的 **cid**（`Const(id)` 里的那个 id），不是句柄。
 *
 * ## 判据
 *
 *   1  find(cid) 返回**同一个**句柄（与 declare 返回的逐位相同）
 *   2  find(未声明的 cid) => OBJ_NOT_FOUND，且出参置 NONE
 *   3  next(NONE) => 第一个活对象；连续 next 能走遍**全部**活对象，且**不重不漏**
 *   4  next 到尾部 => OBJ_NOT_FOUND，且出参置 NONE
 *   5  undeclare(cid) 之后：find => NOT_FOUND；next 也不再返回它；**used 不变**
 *   6  undeclare 一个不存在的 cid => OBJ_NOT_FOUND（不静默成功）
 *   7  活对象数（用 next 数出来）与 `lz2_obj_count` 一致
 *   8  undeclare 是 `unref`：额外 `ref` 过之后，一次 undeclare 只减一（仍能找到）
 *
 * ## 违规样例（末尾 `bad_*`）
 *
 *   · `bad_undeclare_force` / `bad_find`  把 undeclare 做成**强制删**（refcount 直接清零）
 *     ⇒ 判据 8 要求的"仍能找到"被答成 NOT_FOUND；
 *   · `bad_next_all`  枚举时**不看 refcount** ⇒ 死槽也被列出（3 个而不是 2 个）
 *     ⇒ 判据 3/5b 的"不重不漏"被答成"多列一个"。
 *
 *   ↯ 反向变异实测：`src/obj.c:lz2_obj_next` 的 `if (p->ents[i].refcount != 0u)`
 *     改成 `if (1)`（死槽也列出）⇒ 判据 5b 红，退出码 1。
 *   ↯ 反向变异实测：`src/obj.c:lz2_obj_undeclare` 的 `return lz2_obj_unref(p, h);`
 *     改成"把 refcount 清零再 ent_release"（强制删）⇒ 判据 8 红，退出码 1。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>

#define ACAP 16u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(20000u)];
static _Alignas(8) unsigned char g_slots[32768];
static _Alignas(8) unsigned char g_ctl[4096];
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

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 [违规样例] 一节里使用）            */
/* ------------------------------------------------------------------ */

/* 一个极小的槽数组模型：`cid` 与引用计数。 */
typedef struct bad_slot {
    uint32_t cid;
    uint32_t refcount;
} bad_slot;

/* 错误 A：`undeclare` 是**强制删** —— 直接把引用计数清零，不关心调用者手里还有
 * 几个引用。判据 8 要求它等价于 `unref`：额外 ref 过之后，一次 undeclare 只减一。 */
static void bad_undeclare_force(bad_slot *s, uint32_t n, uint32_t cid)
{
    uint32_t i;

    for (i = 0u; i < n; i += 1u) {
        if (s[i].cid == cid && s[i].refcount != 0u) {
            s[i].refcount = 0u;          /* 缺陷：一次删干净 */
            return;
        }
    }
}

/* 与 `lz2_obj_find` 同义的查询：活槽才作数。 */
static int bad_find(const bad_slot *s, uint32_t n, uint32_t cid)
{
    uint32_t i;

    for (i = 0u; i < n; i += 1u) {
        if (s[i].cid == cid && s[i].refcount != 0u) return 1;
    }
    return 0;
}

/* 错误 B：枚举时**不看 refcount** —— 死槽也被列出。
 * 判据 3/5b 要求 `next()` 走遍"全部**活**对象"，且不重不漏。 */
static uint32_t bad_next_all(const bad_slot *s, uint32_t n)
{
    uint32_t i;
    uint32_t cnt = 0u;

    for (i = 0u; i < n; i += 1u) {
        if (s[i].cid != 0u) cnt += 1u;   /* 缺陷：没有 `refcount != 0` 这一半 */
    }
    return cnt;
}

int main(void)
{
    lz2_obj_pool *p;
    lz2_term ty;
    lz2_handle h7 = LZ2_HANDLE_NONE;
    lz2_handle hf = LZ2_HANDLE_NONE;
    lz2_handle it = LZ2_HANDLE_NONE;
    uint32_t used_before;
    uint32_t i;
    lz2_err e;

    printf("cid addressing: find / undeclare / next\n");
    printf("=============================================================\n\n");

    ck(lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 20000u) == LZ_OK, "setup: arena");
    ck(lz2_obj_pool_bytes(ACAP) <= sizeof g_slots, "setup: slots big enough");
    ty = srt(1u);
    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL, "setup: placement new");
    ck(lz2_obj_pool_init(p, g_slots, sizeof g_slots, ACAP) == LZ_OK, "setup: pool init");

    /* three declarations with known cids */
    {
        uint32_t cids[3] = {11u, 22u, 33u};
        lz2_handle hs[3] = {LZ2_HANDLE_NONE, LZ2_HANDLE_NONE, LZ2_HANDLE_NONE};

        for (i = 0u; i < 3u; i += 1u) {
            e = lz2_obj_declare(&g_a, p, cids[i], ty, LZ2_TERM_NONE, 0, 0u, 0u, &hs[i]);
            if (e != LZ_OK) {
                printf("  FAIL  setup: declare cid=%u\n", (unsigned)cids[i]);
                g_fail += 1;
            }
        }
        h7 = hs[0];

        /* 1: find returns exactly the handle declare returned */
        e = lz2_obj_find(p, 11u, &hf);
        ck(e == LZ_OK && hf == hs[0], "1: find(11) == the handle declare returned");
        e = lz2_obj_find(p, 33u, &hf);
        ck(e == LZ_OK && hf == hs[2], "1: find(33) == the third handle");
    }

    /* 2: absent cid */
    hf = 12345;
    e = lz2_obj_find(p, 999u, &hf);
    ck(e == LZ_E_OBJ_NOT_FOUND && hf == LZ2_HANDLE_NONE,
       "2: find(unknown) => NOT_FOUND and the out param is cleared");

    /* 3: enumerate -- must be exactly the three live objects, in ascending order */
    {
        uint32_t n = 0u;
        lz2_handle from = LZ2_HANDLE_NONE;

        for (;;) {
            e = lz2_obj_next(p, from, &it);
            if (e != LZ_OK) break;
            if (it <= from) {
                ck(0, "3: next() must be strictly increasing");
                break;
            }
            from = it;
            n += 1u;
            if (n > 100u) {
                ck(0, "3: next() did not terminate");
                break;
            }
        }
        ck(n == 3u, "3: **next() enumerates exactly the 3 live objects**");
        ck(n == lz2_obj_count(p), "3: and that matches lz2_obj_count");
    }

    /* 4: past the end */
    it = 999;
    e = lz2_obj_next(p, (lz2_handle)lz2_obj_used(p), &it);
    ck(e == LZ_E_OBJ_NOT_FOUND && it == LZ2_HANDLE_NONE,
       "4: next(past the end) => NOT_FOUND with a cleared out param");

    /* 5: undeclare removes it, and does NOT return capacity */
    used_before = lz2_obj_used(p);
    e = lz2_obj_undeclare(p, 22u);
    ck(e == LZ_OK, "5: undeclare(22) => OK");
    ck(lz2_obj_find(p, 22u, &hf) == LZ_E_OBJ_NOT_FOUND, "5: find(22) => NOT_FOUND now");
    ck(lz2_obj_used(p) == used_before,
       "5: **used() unchanged** (S-24: capacity is never recycled)");

    /* 5b: and the enumerator no longer yields it */
    {
        uint32_t n = 0u;
        lz2_handle from = LZ2_HANDLE_NONE;

        for (;;) {
            e = lz2_obj_next(p, from, &it);
            if (e != LZ_OK) break;
            from = it;
            n += 1u;
            if (n > 100u) break;
        }
        ck(n == 2u, "5b: after undeclare, next() yields 2 objects");
    }

    /* 6: undeclaring something absent must not silently succeed */
    e = lz2_obj_undeclare(p, 4242u);
    ck(e == LZ_E_OBJ_NOT_FOUND, "6: undeclare(absent) => NOT_FOUND");

    /* 8: undeclare is unref -- one extra ref means one undeclare does not remove it */
    ck(lz2_obj_ref(p, h7) == LZ_OK, "8: take an extra ref on cid=11");
    ck(lz2_obj_undeclare(p, 11u) == LZ_OK, "8: undeclare once");
    e = lz2_obj_find(p, 11u, &hf);
    ck(e == LZ_OK, "8: **still findable** (undeclare is unref, not force-delete)");
    ck(lz2_obj_undeclare(p, 11u) == LZ_OK, "8: undeclare again");
    ck(lz2_obj_find(p, 11u, &hf) == LZ_E_OBJ_NOT_FOUND, "8: now it is gone");

    /* final: invariant still holds after all the churn */
    ck(lz2_obj_invariant(p) == LZ_OK, "9: pool invariant holds");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        bad_slot s[3];

        /* 与判据 8 同一组输入：cid 11 被额外 ref 过一次（refcount = 2）。 */
        s[0].cid = 11u; s[0].refcount = 2u;
        s[1].cid = 22u; s[1].refcount = 1u;
        s[2].cid = 33u; s[2].refcount = 1u;

        ck(bad_find(s, 3u, 11u) == 1, "违规样例 A 夹具：undeclare 之前 cid=11 可查到");
        bad_undeclare_force(s, 3u, 11u);
        ck(bad_find(s, 3u, 11u) == 0,
           "**违规样例 A：强制删的 undeclare 让 cid=11 立刻查不到**"
           "（判据 8 要求\"一次 undeclare 只减一 ⇒ 仍能找到\"）");
        ck(s[0].refcount == 0u,
           "违规样例 A：即它把引用计数一次清零，与判据 8 要求的 1 **不同**");
        printf("  违规样例 A：强制删之后 refcount=%u、find=%d（判据 8 要求 refcount=1、find=1）\n",
               (unsigned)s[0].refcount, bad_find(s, 3u, 11u));

        /* 与判据 5b 同一组输入：cid=22 已 undeclare（refcount = 0，但槽还在）。 */
        s[1].refcount = 0u;
        ck(bad_next_all(s, 3u) == 3u,
           "**违规样例 B：不看 refcount 的枚举报出 3 个**（判据 5b 要求 2 个）");
        ck(bad_next_all(s, 3u) != 2u,
           "违规样例 B：即与判据 3/5b 要求的 2 **不同** ⇒ 判据 5b 能抓出它");
        printf("  违规样例 B：死槽也列出 ⇒ 枚举到 %u 个（判据 5b 要求 2 个）\n",
               (unsigned)bad_next_all(s, 3u));
    }

    printf("\n=============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}