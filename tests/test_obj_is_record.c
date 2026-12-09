/* test_obj_is_record.c - the two predicates that had NO caller and NO criterion
 *
 * ## 为什么有这个文件*
 * 把 `obj.h` 的 **64** 个公开 `lz2_obj_*` 函数逐个对 `tests/` 做覆盖扫描，结果是 **62 covered / 2 uncovered**：
 *
 *     lz2_obj_is_record
 *     lz2_obj_is_registry_record
 *
 * 两者既**没有任何测试**，也**在 `src/` 里没有任何调用者** —— 也就是说它们是**零判据的公开面**。
 * 公开函数没有判据，等于把"它到底怎么判"交给下一个人去猜；而这两个的名字本身就是一次踩坑记录
 * （`is_record` 会被读成"CIC 的 record 类型"，实际问的是**登记记录** = `cid != 0`，BIND 也算）。
 *
 * ⇒ 本文件把它们的语义钉住，并额外钉住**别名与本体必须永远一致**。
 *
 * ## 判据
 *
 *   1  声明（DECL，`cid != 0`）⇒ `is_registry_record == 1` 且 `is_record == 1`
 *   2  用户对象（`create`，`cid == 0`）⇒ 两者都 **0**
 *   3  已死句柄（unref 到 0）⇒ 两者都 **0**
 *   4  `LZ2_HANDLE_NONE` 与**越界句柄** ⇒ 两者都 **0**（谓词对垃圾输入必须给安全默认，不崩）
 *   5  **别名一致**：在上面每一个形状上 `is_registry_record(h) == is_record(h)`
 *   6  谓词不改状态：调用前后 `count / used / invariant` 不变
 *
 * ## 违规样例（末尾 `[违规样例：错误实现给出的答案]` 一节的 `bad_*`）
 *
 *   四个错误实现，对应"`is_record` 到底问的是哪件事"的四种误读：
 *     · `bad_is_record_by_live`   问"池里活着吗"（`type_id != 0`）⇒ 判据 2 的用户对象答 1；
 *     · `bad_is_record_nonzero`   只问"句柄非 0"、不验范围/世代/存活 ⇒ 判据 3、4 答 1；
 *     · `bad_is_record_decl_only` 只认 DECL、忘了 BIND 也带 cid ⇒ 文件头 "BIND 也算" 面；
 *     · `bad_is_registry_record_bind_only` 把别名实现成另一个谓词 ⇒ 判据 5 的别名契约。
 */
#include "obj.h"
#include "term.h"

#include <stdio.h>
#include <string.h>

#define RCAP 16u

static lz2_arena g_a;
static _Alignas(8) unsigned char g_abuf[LZ2_ARENA_MIN(40000u)];
static _Alignas(8) unsigned char g_slots[1 << 16];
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

/* 错误 A：把"登记记录"读成"池里活着的对象"（`type_id != 0`），而不是"有 cid"。
 * 判据 2 的用户对象（type_id 24）因此答 1。 */
static int bad_is_record_by_live(uint32_t type_id)
{
    return (type_id != 0u) ? 1 : 0;     /* 缺陷：问的是"活着吗"，不是"有 cid 吗" */
}

/* 错误 B：谓词只问"句柄非 0"，把 `live_ent_c` 的范围/世代/存活三条守卫全省掉
 * ⇒ 已死句柄（判据 3）与越界句柄（判据 4）都答 1。 */
static int bad_is_record_nonzero(lz2_handle h)
{
    return (h != LZ2_HANDLE_NONE) ? 1 : 0;   /* 缺陷：不做任何存活/范围检查 */
}

/* 错误 C：记录被读成"只有 DECL"（`type_id == DECL`），忘了 BIND 也带 cid ⇒ 绑定答 0。
 * 文件头的 "BIND 也算" 此前没有判据，这里补上它的错误实现。 */
static int bad_is_record_decl_only(uint32_t type_id)
{
    return (type_id == (uint32_t)LZ2_OBJ_TYPE_DECL) ? 1 : 0;
}

/* 错误 D：`is_registry_record` 不是别名，而被"顺手实现成"另一个谓词（只看 BIND）
 * ⇒ 同一个声明上，两个名字给出不同答案（判据 5 的别名契约、判据 1）。 */
static int bad_is_registry_record_bind_only(int is_bind)
{
    return (is_bind != 0) ? 1 : 0;      /* 缺陷：别名有自己的规则 */
}

int main(void)
{
    lz2_obj_pool *p;
    size_t need = lz2_obj_pool_bytes(RCAP);
    lz2_term ty;
    lz2_handle h_decl = LZ2_HANDLE_NONE;
    lz2_handle h_obj = LZ2_HANDLE_NONE;
    lz2_handle h_dead = LZ2_HANDLE_NONE;
    uint32_t used_before, count_before;

    if (lz2_arena_init(&g_a, g_abuf, sizeof g_abuf, 40000u) != LZ_OK) return 2;
    ty = srt(1u);

    p = lz2_obj_pool_placement_new(g_ctl);
    ck(p != NULL && lz2_obj_pool_init(p, g_slots, need, RCAP) == LZ_OK, "setup: pool");
    if (p == NULL) return 1;

    /* 1: a DECL has a cid => it is a "registry record" */
    ck(lz2_obj_declare(&g_a, p, 7u, ty, LZ2_TERM_NONE, 0, 0u, 0u, &h_decl) == LZ_OK,
       "setup: declare cid=7");
    ck(lz2_obj_is_registry_record(p, h_decl) == 1,
       "1: a declaration IS a registry record (cid != 0)");
    ck(lz2_obj_is_record(p, h_decl) == 1, "1: and the legacy name agrees");

    /* 2: a created user object has cid == 0 => NOT a registry record */
    ck(lz2_obj_create(p, 24u, 0u, &h_obj) == LZ_OK,
       "setup: create a user object (type_id 24 >= LZ2_OBJ_TYPE_MIN)");
    ck(lz2_obj_is_registry_record(p, h_obj) == 0,
       "2: a user object is NOT a registry record (cid == 0)");
    ck(lz2_obj_is_record(p, h_obj) == 0, "2: and the legacy name agrees");

    /* 3: a dead handle answers 0 from both */
    ck(lz2_obj_create(p, 25u, 0u, &h_dead) == LZ_OK,
       "setup: create a second user object");
    ck(lz2_obj_unref(p, h_dead) == LZ_OK, "setup: unref it to death");
    ck(lz2_obj_is_registry_record(p, h_dead) == 0, "3: a dead handle => 0");
    ck(lz2_obj_is_record(p, h_dead) == 0, "3: legacy name agrees");

    /* 4: junk handles must answer 0, not crash */
    ck(lz2_obj_is_registry_record(p, LZ2_HANDLE_NONE) == 0, "4: HANDLE_NONE => 0");
    ck(lz2_obj_is_record(p, LZ2_HANDLE_NONE) == 0, "4: legacy name agrees");
    ck(lz2_obj_is_registry_record(p, (lz2_handle)0x00FFFFFFu) == 0, "4: out-of-range handle => 0");
    ck(lz2_obj_is_record(p, (lz2_handle)0x00FFFFFFu) == 0, "4: legacy name agrees on the oob handle");

    /* 5: the alias is the SAME predicate on every shape */
    {
        lz2_handle shapes[4];
        int same = 1;
        uint32_t i;

        shapes[0] = h_decl;
        shapes[1] = h_obj;
        shapes[2] = h_dead;
        shapes[3] = (lz2_handle)0x00FFFFFFu;
        for (i = 0u; i < 4u; i += 1u) {
            same = same && (lz2_obj_is_registry_record(p, shapes[i]) == lz2_obj_is_record(p, shapes[i]));
        }
        ck(same, "5: **is_registry_record == is_record on every shape** (the alias contract)");
    }

    /* 6: predicates do not mutate */
    used_before = lz2_obj_used(p);
    count_before = lz2_obj_count(p);
    (void)lz2_obj_is_registry_record(p, h_decl);
    (void)lz2_obj_is_record(p, h_obj);
    (void)lz2_obj_is_registry_record(p, h_dead);
    ck(lz2_obj_used(p) == used_before && lz2_obj_count(p) == count_before,
       "6: the predicates do not change used/count");
    ck(lz2_obj_invariant(p) == LZ_OK, "6: invariant still holds after the queries");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**（于是本判据能被证伪）    */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");

    /* A 对应判据 2：h_obj 是用户对象（type_id 24、cid 0）。 */
    ck(bad_is_record_by_live(24u) == 1,
       "**违规样例 A（把\"记录\"读成\"活对象\"）：用户对象 type_id 24 被答成记录**——"
       "判据 2 要求 0（记录 = 有 cid）");
    ck(bad_is_record_by_live(24u) != 0 && lz2_obj_is_record(p, h_obj) == 0 &&
       bad_is_record_by_live((uint32_t)LZ2_OBJ_TYPE_DECL) == 1,
       "违规样例 A：与实测**不同** —— 实测用户对象不是记录"
       "（非恒真的是声明确实答 1）⇒ 判据 2 会红");

    /* B 对应判据 3、4：已死句柄与越界句柄都必须给安全默认 0。 */
    ck(bad_is_record_nonzero((lz2_handle)0x00FFFFFFu) == 1,
       "**违规样例 B（不验存活/范围）：越界句柄 0x00FFFFFF 答 1**——"
       "判据 4 要求 0（谓词对垃圾输入给安全默认，不崩）");
    ck(bad_is_record_nonzero(h_dead) == 1 &&
       lz2_obj_is_record(p, h_dead) == 0 &&
       lz2_obj_is_registry_record(p, (lz2_handle)0x00FFFFFFu) == 0 &&
       bad_is_record_nonzero(LZ2_HANDLE_NONE) == 0,
       "违规样例 B：与实测**不同** —— 已死句柄与越界句柄实测都是 0"
       "（非恒真的是 HANDLE_NONE 两边都答 0）⇒ 判据 3、4 会红");

    /* C 对应文件头的 "BIND 也算"：此前没有任何判据守这一面。 */
    {
        lz2_handle hb = LZ2_HANDLE_NONE;

        ck(lz2_obj_bind_const(&g_a, p, 900u, ty, &hb) == LZ_OK,
           "对照准备：一个绑定（cid 900，BIND 形状）");
        ck(bad_is_record_decl_only((uint32_t)LZ2_OBJ_TYPE_BIND) == 0,
           "**违规样例 C（记录只算 DECL）：绑定被答成\"不是记录\"**——"
           "文件头写的 \"BIND 也算\" 此前没有判据，现在由这一条钉住");
        ck(bad_is_record_decl_only((uint32_t)LZ2_OBJ_TYPE_BIND) == 0 &&
           lz2_obj_is_record(p, hb) == 1 && lz2_obj_is_registry_record(p, hb) == 1,
           "违规样例 C：与实测**不同** —— 实测绑定上 is_record 与别名都是 1"
           "（非恒真的是声明上它答 1）⇒ 判据 1、5 会红");
    }

    /* D 对应判据 5：别名必须在每一个形状上与本体逐位相同。 */
    ck(bad_is_registry_record_bind_only(0) == 0,
       "**违规样例 D（别名不是别名）：声明上 is_registry_record 答 0**——"
       "判据 1 要求 1，判据 5 要求它与 is_record 逐位相同");
    ck(bad_is_registry_record_bind_only(0) != lz2_obj_is_record(p, h_decl) &&
       lz2_obj_is_registry_record(p, h_decl) == 1 &&
       bad_is_registry_record_bind_only(1) == 1,
       "违规样例 D：与实测**不同** —— 实测声明上两个名字都是 1"
       "（非恒真的是绑定上它答 1）⇒ 判据 5 会红");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}