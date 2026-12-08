/* test_obj_cid_addressing.c - cid is the frontend's key; the kernel must serve it
 *
 * ## 为什么需要（R232，审核 #15 的 O3）
 *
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

    printf("LevelZero kernel v2 - cid addressing: find / undeclare / next\n");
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

    printf("\n=============================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}