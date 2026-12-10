/* test_obj.c -- 对象系统测试（K-7.1 … K-7.7
 *
 * 判据风格与其它测试一致：每条断言都计入 `g_fail`，判据行给"通过/失败"。
 *
 * ## 违规样例（末尾 `[违规样例]` 一节的 `bad_*`）
 *
 *   本文件钉住的四条性质各配一个**错误实现**，并断言它给出错误答案：
 *     A `bad_layer_ok`      分层检查被删掉（一律放行）⇒ `create(5)` 会成功；
 *     B `bad_create_refuses` 保留值检查被删掉（永不拒绝）⇒ `create(KIND)` 会成功；
 *     C `bad_create/bad_unref` 释放**不推进世代** ⇒ 槽立刻复用、旧句柄撞上新对象（ABA）；
 *     D `bad_invariant`     忘了先验魔数 ⇒ 对踩坏的池报 `LZ_OK`。
 *
 *   ↯ 反向变异实测：`src/obj.c:ent_release` 的
 *       `e->gen = (uint16_t)(e->gen + 1u);` 删掉 ⇒ 本判据退出码非 0（S-24 段红）。
 *   ↯ 反向变异实测：`src/obj.c:create_impl` 的保留值检查
 *       `if (!allow_reserved && (type_id == DECL || BIND || KIND)) return LZ_E_BAD_REF;`
 *     删掉 ⇒ 本判据退出码非 0（create 的拒绝面红）。
 */
#include "obj.h"
#include "term.h"

#include <stdint.h>
#include <stdio.h>

static int g_fail = 0;
static int g_pass = 0;

static void ck(int cond, const char *what)
{
    if (cond) { g_pass += 1; }
    else { printf("  FAIL  %s\n", what); g_fail += 1; }
}

static void ck_err(lz2_err got, lz2_err want, const char *what)
{
    if (got == want) { g_pass += 1; }
    else {
        printf("  FAIL  %s（期望 %s，实际 %s）\n", what,
               lz2_err_name(want), lz2_err_name(got));
        g_fail += 1;
    }
}

/* 池缓冲区：8 字节对齐（`lz2_obj_pool_init` 要求）。 */
static _Alignas(8) unsigned char g_buf[1u << 16];
/* `bind_const` 现在验证 `ind` 存在 ⇒ 本段需要一个**真 arena**。
 * 修前它用 `rt1` 这种**不存在的句柄**做夹具，
 * 而那正是 R187 要禁止的形态。 */
static lz2_arena g_oa;
static _Alignas(8) unsigned char g_oabuf[LZ2_ARENA_MIN(4000u)];
static _Alignas(8) unsigned char g_poolbuf[512];

/* ------------------------------------------------------------------ */
/* 违规样例用的错误实现（只在末尾的 `[违规样例]` 一节里使用）          */
/* ------------------------------------------------------------------ */

/* 错误 A：`lz2_obj_layer_ok` 的层检查被删掉 —— 一律放行。
 *
 * 后果不是"多放行了一个奇怪的号码"，而是整条 K-7.5 失去闸门：`create(p, 5)` 造出
 * 一个与 CIC 构造子同号的"对象"，此后 `type_id` 在两个语义空间之间无法区分。 */
static int bad_layer_ok(uint32_t type_id)
{
    (void)type_id;
    return 1;                                    /* 缺陷：全部落在可对象化区间 */
}

/* 错误 B：`create_impl` 的保留值检查被删掉 —— 永不拒绝。
 *
 * 这正是 audit #708 D4 的形态：`create(p, KIND, 0, &h)` 成功，造出一个没有 kind 号
 * 的 kind（`kind_at` 返 NONE，却能 `bind_instance`）。 */
static int bad_create_refuses(uint32_t type_id)
{
    (void)type_id;
    return 0;                                    /* 缺陷：一个保留值也不拒 */
}

/* 错误 C：释放**不推进世代**，槽立刻回到空闲链。
 *
 * 句柄里是有世代的（编码本身没错），错的是释放路径没把它 +1 ⇒ 刚刚用来释放的那个
 * 句柄在复用之后又"对上了"新对象。这就是 S-24 的 ABA：
 *
 *     create(20)->b1   unref(b1)   create(77)->b2   ⇒ b2 == b1
 *     unref(b1)                                    ⇒ 新对象被旧句柄杀掉
 *
 * 正确实现（本文件的 S-24 段）给的是：句柄单调、旧句柄读到 type 0、旧句柄 unref 报
 * BAD_REF。 */
typedef struct bad_pool {
    uint32_t type_id[4];
    uint32_t refcount[4];
    uint32_t gen[4];
    int      used;
    int      free_head;                          /* -1 = 空闲链空 */
} bad_pool;

/* 与 obj_limits.h 同一布局：世代在高位、槽号+1 在低位。 */
static uint32_t bad_handle(const bad_pool *b, int i)
{
    return (b->gen[i] << 24) | (uint32_t)(i + 1);
}

static int bad_h_gen(uint32_t h) { return (int)(h >> 24); }
static int bad_h_idx(uint32_t h) { return (int)(h & 0xFFFFFFu) - 1; }

static uint32_t bad_create(bad_pool *b, uint32_t ty)
{
    int i;

    if (b->free_head >= 0) {
        i = b->free_head;
        b->free_head = -1;                       /* 缺陷：复用而不换世代 */
    } else {
        i = b->used;
        b->used += 1;
        b->gen[i] = 0u;
    }
    b->type_id[i] = ty;
    b->refcount[i] = 1u;
    return bad_handle(b, i);
}

/* 1 = 成功，0 = 拒绝（与 `lz2_obj_unref` 的 LZ_OK / LZ_E_BAD_REF 一一对应）。 */
static int bad_unref(bad_pool *b, uint32_t h)
{
    int i = bad_h_idx(h);

    if (i < 0 || i >= b->used) return 0;
    if (bad_h_gen(h) != (int)b->gen[i]) return 0;
    if (b->refcount[i] == 0u) return 0;
    b->type_id[i] = 0u;
    b->refcount[i] = 0u;
    b->free_head = i;                            /* 缺陷：世代没有 +1 */
    return 1;
}

static uint32_t bad_type(const bad_pool *b, uint32_t h)
{
    int i = bad_h_idx(h);

    if (i < 0 || i >= b->used) return 0u;
    if (bad_h_gen(h) != (int)b->gen[i]) return 0u;
    if (b->refcount[i] == 0u) return 0u;
    return b->type_id[i];
}

/* 错误 D：`lz2_obj_invariant` 忘了**先验魔数**。
 *
 * 一块被踩坏的控制块（magic 不是本池的）会被当成正常池去读 `cap` / `ents` ——
 * 那不再是自检，而是第二次故障：自检本身越界读。 */
static lz2_err bad_invariant(uint32_t magic)
{
    (void)magic;
    return LZ_OK;                                /* 缺陷：踩坏的池也报一致 */
}

int main(void)
{
    lz2_term rt1 = 0, rt2 = 0;
    lz2_obj_pool *p = lz2_obj_pool_placement_new(g_poolbuf);
    lz2_handle h = LZ2_HANDLE_NONE, h2 = LZ2_HANDLE_NONE;
    enum { CAP = 64 };
    lz2_err e;

    if (lz2_arena_init(&g_oa, g_oabuf, sizeof g_oabuf, 4000u) != LZ_OK) {
        printf("  setup: term arena FAILED\n");
        return 1;
    }
    (void)lz2_sort(&g_oa, 0u, &rt1);
    (void)lz2_var(&g_oa, 0u, &rt2);

    printf("对象系统测试\n");
    printf("================================\n\n");

    /* ---------------- K-7.5：底座不可对象化 ---------------- */
    printf("[K-7.5 层检查]\n");
    /* **序关系断言**：11 个构造子必须全部落在不可对象化的区间里。
     * 这条是"两个常量之间的序关系"，构造子将来变多时**这里会红** ——
     * 而不是等到某个 Ind 被误注册成对象才发现。 */
    ck((uint32_t)LZ2_TAG_COUNT < LZ2_OBJ_TYPE_MIN,
       "LZ2_TAG_COUNT < LZ2_OBJ_TYPE_MIN（11 个构造子全在不可对象化区间内）");
    ck(lz2_obj_layer_ok(0u) == 0, "layer_ok(0) = 0（Sort 的 tag）");
    ck(lz2_obj_layer_ok(10u) == 0, "layer_ok(10) = 0（LetIn 的 tag）");
    ck(lz2_obj_layer_ok(11u) == 0, "layer_ok(11) = 0（紧邻边界内侧）");
    ck(lz2_obj_layer_ok(15u) == 0, "layer_ok(15) = 0（边界内侧）");
    ck(lz2_obj_layer_ok(16u) == 1, "layer_ok(16) = 1（边界）");
    ck(lz2_obj_layer_ok(999u) == 1, "layer_ok(999) = 1");

    /* ---------------- 池初始化 ---------------- */
    printf("\n[池初始化]\n");
    ck(p != NULL, "placement_new(对齐缓冲) 成功");
    ck(lz2_obj_pool_sizeof() > 0u, "pool_sizeof() > 0");
    ck(lz2_obj_pool_placement_new(NULL) == NULL, "placement_new(NULL) = NULL");
    e = lz2_obj_pool_init(p, g_buf, sizeof g_buf, (uint32_t)CAP);
    ck_err(e, LZ_OK, "pool_init(64) 成功");
    ck(lz2_obj_count(p) == 0u, "初始活动对象数 = 0");
    ck_err(lz2_obj_invariant(p), LZ_OK, "初始不变量成立");

    /* 缓冲区不够 ⇒ 必须报 ARENA_FULL，不得越界写 */
    {
        static _Alignas(8) unsigned char sbuf[512];
        lz2_obj_pool *small = lz2_obj_pool_placement_new(sbuf);
        lz2_err e2 = lz2_obj_pool_init(small, g_buf, 8u, (uint32_t)CAP);
        ck_err(e2, LZ_E_ARENA_FULL, "缓冲区不足 ⇒ ARENA_FULL（不越界写）");
    }
    ck_err(lz2_obj_pool_init(NULL, g_buf, sizeof g_buf, 1u), LZ_E_INTERNAL,
           "pool_init(NULL) ⇒ INTERNAL");
    ck_err(lz2_obj_pool_init(p, NULL, sizeof g_buf, 1u), LZ_E_INTERNAL,
           "pool_init(buf=NULL) ⇒ INTERNAL");

    /* 重新初始化（前面的用法错误没破坏池） */
    ck_err(lz2_obj_pool_init(p, g_buf, sizeof g_buf, (uint32_t)CAP), LZ_OK,
           "重新初始化");

    /* ---------------- K-7.5 / K-7.2：create 的两个拒绝面 ---------------- */
    printf("\n[create 的拒绝面]\n");
    /*  **K-7.5 的专用错误码（）**：v1 有 `LZ_E_OBJ_WRONG_LAYER = 67`
     * （`src/kernel/term.h:54-55`），v2 曾经丢掉 ⇒ 报成 `LZ_E_BAD_REF`
     * （把"你对象化了底座"说成"你的句柄坏了"）。
     * 而 `KERNEL.md` 的 K-8.1 闭集表与 K-7.5 都写着 `E-OM-WRONG-LAYER`。 */
    ck_err(lz2_obj_create(p, 5u, 0u, &h), LZ_E_OBJ_WRONG_LAYER,
           "create(type_id=5) ⇒ OBJ_WRONG_LAYER（CIC 构造子不是对象，K-7.5）");
    ck(h == LZ2_HANDLE_NONE, "拒绝时 *out 保持 HANDLE_NONE");
    /*  保留值（`DECL` / `BIND` / `KIND`）是**内部分配**才用的号码：kind 号只能由
     *  `kind_register` 分配（它走 `allow_reserved`），公开的 `create` 拿不到号，
     *  就不该造出"没有 kind 号的 kind"（audit #708 D4：`kind_at` 返 NONE，却能
     *  `bind_instance`）。拒绝必须发生在分配之前 ⇒ 用局部句柄，不污染下面的夹具。 */
    {
        lz2_handle hk = LZ2_HANDLE_NONE;
        uint32_t live_before = lz2_obj_count(p);

        ck_err(lz2_obj_create(p, (uint32_t)LZ2_OBJ_TYPE_KIND, 0u, &hk), LZ_E_BAD_REF,
               "create(KIND) ⇒ BAD_REF（保留值不得被公开的 create 造出）");
        ck(hk == LZ2_HANDLE_NONE && lz2_obj_count(p) == live_before,
           "create(KIND) 被拒：*out 仍是 HANDLE_NONE，且没占槽");
    }
    ck_err(lz2_obj_create(p, 20u, 0xFFu, &h), LZ_OK, "create(20, 全掩码) 成功");
    ck(h != LZ2_HANDLE_NONE, "成功时拿到有效句柄");
    ck_err(lz2_obj_create(p, 20u, 0xFFu, &h2), LZ_OK, "再建一个");
    ck(h2 != h, "两个句柄不同");

    /* ---------------- 读：type / refcount / has_info ---------------- */
    printf("\n[读]\n");
    ck(lz2_obj_type(p, h) == 20u, "type(h) = 20");
    ck(lz2_obj_refcount(p, h) == 1u, "refcount(h) = 1（创建即持有一个引用）");
    {
        uint8_t bit;
        int all = 1;
        for (bit = 1u; bit != 0u; bit = (uint8_t)(bit << 1)) {
            if (!lz2_obj_has_info(p, h, bit)) all = 0;
        }
        ck(all, "K-7.2：八个可选头全部在位（掩码 0xFF 逐位可查）");
    }
    ck(lz2_obj_has_info(p, h, 0u) == 0, "has_info(bit=0) = 0（0 不是合法位）");
    ck(lz2_obj_has_info(p, h, 0x03u) == 0, "has_info(组合掩码) = 0（只问单个位）");

    /* 无效句柄：安全默认值，不崩 */
    ck(lz2_obj_type(p, LZ2_HANDLE_NONE) == 0u, "type(NONE) = 0（不崩）");
    ck(lz2_obj_type(p, 9999u) == 0u, "type(越界句柄) = 0（不崩）");
    ck(lz2_obj_refcount(p, 9999u) == 0u, "refcount(越界句柄) = 0");

    /* ---------------- 引用计数 ---------------- */
    printf("\n[引用计数]\n");
    ck_err(lz2_obj_ref(p, h), LZ_OK, "ref(h) 成功");
    ck(lz2_obj_refcount(p, h) == 2u, "ref 后 = 2");
    ck_err(lz2_obj_ref(p, 9999u), LZ_E_BAD_REF, "ref(坏句柄) ⇒ BAD_REF");
    ck_err(lz2_obj_unref(p, h), LZ_OK, "unref(h) 成功");
    ck(lz2_obj_refcount(p, h) == 1u, "unref 后 = 1（未释放）");
    ck_err(lz2_obj_unref(p, h), LZ_OK, "unref 到 0");
    ck(lz2_obj_refcount(p, h) == 0u, "归零");
    ck(lz2_obj_type(p, h) == 0u, "**失效句柄读不到旧 type_id**（无鬼对象）");
    ck_err(lz2_obj_ref(p, h), LZ_E_BAD_REF, "对已释放句柄 ref ⇒ BAD_REF");
    ck_err(lz2_obj_unref(p, h), LZ_E_BAD_REF, "对已释放句柄 unref ⇒ BAD_REF（不静默成功）");
    ck(lz2_obj_count(p) == 1u, "活动对象数 = 1（h2 还在）");
    ck_err(lz2_obj_invariant(p), LZ_OK, "释放后不变量仍成立");

    /* ---------------- OBJ-INDREG：`Const(id) ↔ Ind` 登记表 ----------------
     *
     * `inf_case` 的 step ① 要求"被消去项类型的头部是 `Ind` 节点"，
     * 而 `sig.h` 允许构造子头部是 `Const(id)` ⇒ 需要一张映射。
     * 本段钉住那张表的语义（它今天**没有消费者** —— 是 env_adapter 的地基）。
     */
    printf("\n[OBJ-INDREG：Const(id) ↔ Ind]\n");
    {
        lz2_handle bk = LZ2_HANDLE_NONE, bk2 = LZ2_HANDLE_NONE;
        lz2_term got = 0u;

        /* 未登记 ⇒ NOT_FOUND（**不是** BAD_REF） */
        ck_err(lz2_obj_resolve_const(p, 777u, &got), LZ_E_OBJ_NOT_FOUND,
               "未登记的 Const(777) ⇒ OBJ_NOT_FOUND（不是 BAD_REF）");

        /* 登记 + 解析 */
        ck_err(lz2_obj_bind_const(&g_oa, p, 900u, rt1, &bk), LZ_OK,
               "bind_const(900) 成功");
        ck(bk != LZ2_HANDLE_NONE, "拿到有效句柄");
        ck_err(lz2_obj_resolve_const(p, 900u, &got), LZ_OK, "解析 Const(900)");
        ck(got == rt1, "解析出的 Ind 句柄与绑定值相同");

        /* 重复绑定 ⇒ BAD_REF（不静默覆盖） */
        ck_err(lz2_obj_bind_const(&g_oa, p, 900u, rt1, &bk2), LZ_E_BAD_REF,
               "重复绑定同一个 id ⇒ BAD_REF（**不静默覆盖**）");

        /* 两个 id 互不影响 */
        ck_err(lz2_obj_bind_const(&g_oa, p, 901u, rt2, &bk2), LZ_OK,
               "bind_const(901) 成功");
        ck(bk2 != bk, "两个绑定拿到不同句柄");
        got = 0u;
        ck_err(lz2_obj_resolve_const(p, 901u, &got), LZ_OK, "解析 Const(901)");
        ck(got == rt2, "901 的 Ind 句柄正确");
        got = 0u;
        ck_err(lz2_obj_resolve_const(p, 900u, &got), LZ_OK, "再解析 Const(900)");
        ck(got == rt1, "900 的 Ind 句柄未被 901 影响");

        /* 参数检查 */
        got = 0u;
        ck_err(lz2_obj_bind_const(&g_oa, p, 0u, rt1, &bk2), LZ_E_BAD_REF,
               "bind_const(id=0) ⇒ BAD_REF（0 是\"无绑定\"哨兵）");
        ck_err(lz2_obj_bind_const(&g_oa, p, 902u, LZ2_TERM_NONE, &bk2), LZ_E_BAD_REF,
               "bind_const(ind=NONE) ⇒ BAD_REF");
        ck_err(lz2_obj_bind_const(&g_oa, p, 903u, rt1, NULL), LZ_E_INTERNAL,
               "bind_const(out=NULL) ⇒ INTERNAL");
        ck_err(lz2_obj_resolve_const(p, 903u, NULL), LZ_E_INTERNAL,
               "resolve(out=NULL) ⇒ INTERNAL");
        ck_err(lz2_obj_resolve_const(p, 0u, &got), LZ_E_BAD_REF,
               "resolve(id=0) ⇒ BAD_REF");
        ck_err(lz2_obj_invariant(p), LZ_OK, "INDREG 段后不变量成立");
    }

    /* ---------------- OBJ-PAYLOAD：term 载荷（§7B.3 env_adapter 的前置） ----
     *
     * 对象池修前只能存 `type_id / refcount / info_mask` —— **装不下一个项**
     * ⇒ 对象层无法给内核提供 `Const` 的类型/体
     * ⇒ 表示层的候选 (c)（`StableId` 作自引用）走不通。
     */
    printf("\n[OBJ-PAYLOAD：term 载荷]\n");
    {
        lz2_handle pa = LZ2_HANDLE_NONE, pb = LZ2_HANDLE_NONE;
        lz2_term got = 12345u;
        lz2_term s0 = LZ2_TERM_NONE;

        /* payload 是**另一个存储**（arena）里的句柄 —— 本测试没有 arena，
         * 所以用一个任意非零值代替：本段判的是**存取语义**，不是项的有效性。 */
        s0 = (lz2_term)0xBEEFu;
        ck_err(lz2_obj_create(p, 20u, 0u, &pa), LZ_OK, "payload 夹具：建对象 pa");
        ck_err(lz2_obj_create(p, 21u, 0u, &pb), LZ_OK, "payload 夹具：建对象 pb");

        /* 新对象默认无载荷 */
        ck_err(lz2_obj_payload(p, pa, &got), LZ_OK, "读 pa 的载荷成功");
        ck(pa != LZ2_HANDLE_NONE, "payload 夹具：pa 有效");
        ck((pa != 0u) && (pb != 0u), "payload 夹具：pb 有效");

        /* 设 / 读 */
        ck_err(lz2_obj_set_payload(p, pa, s0), LZ_OK, "set_payload(pa, Sort0)");
        got = 0u;
        ck_err(lz2_obj_payload(p, pa, &got), LZ_OK, "读回 pa 的载荷");
        ck(got == s0, "载荷往返一致（句柄相同）");

        /* 对象之间互不影响 */
        got = 0u;
        ck_err(lz2_obj_payload(p, pb, &got), LZ_OK, "读 pb 的载荷");
        ck(got == LZ2_TERM_NONE, "pb 的载荷仍是 0（对象之间独立）");

        /* 无效句柄 */
        ck_err(lz2_obj_set_payload(p, 9999u, s0), LZ_E_BAD_REF,
               "set_payload(坏句柄) ⇒ BAD_REF");
        ck_err(lz2_obj_payload(p, 9999u, &got), LZ_E_BAD_REF,
               "payload(坏句柄) ⇒ BAD_REF");
        ck_err(lz2_obj_payload(p, pa, NULL), LZ_E_INTERNAL,
               "payload(out=NULL) ⇒ INTERNAL（用法错，与 create/bind/resolve 一致）");

        /* 释放清载荷（无鬼对象） */
        ck_err(lz2_obj_unref(p, pa), LZ_OK, "释放 pa");
        ck_err(lz2_obj_payload(p, pa, &got), LZ_E_BAD_REF,
               "已释放句柄读载荷 ⇒ BAD_REF");
        ck_err(lz2_obj_unref(p, pb), LZ_OK, "释放 pb");
        ck_err(lz2_obj_invariant(p), LZ_OK, "payload 段后不变量成立");
    }

    /* ---------------- OBJ-ALIAS / OBJ-ALIGN / OBJ-MAGIC ----------------
     *
     * 三条都来自对抗性的实测：
     *   · `init(p == buf, cap=4)` ⇒ **0xC0000005**（槽 0 覆盖 p 的头两个字段）
     *   · `init(p = ctl+1, ...)` ⇒ **OK**（之后每次访问都是对齐 UB）
     *   · 把 `p->cap` 改大 ⇒ `invariant` 的循环上界跟着变大 ⇒ 越界读（guard page 实测崩）
     */
    printf("\n[OBJ-ALIAS / OBJ-ALIGN / OBJ-MAGIC]\n");
    {
        static _Alignas(8) unsigned char aliasbuf[2048];
        static _Alignas(8) unsigned char ctlbuf2[512];

        /* ① p 与 buf 重叠（p == buf）⇒ 拒绝，**不崩** */
        {
            lz2_obj_pool *self = lz2_obj_pool_placement_new(aliasbuf);
            ck_err(lz2_obj_pool_init(self, aliasbuf, sizeof aliasbuf, 8u),
                   LZ_E_INTERNAL, "init(p == buf) ⇒ INTERNAL（**不静默崩溃**）");
        }
        /* ② buf 落在 p 的内部（部分重叠）⇒ 同样拒绝 */
        {
            lz2_obj_pool *self = lz2_obj_pool_placement_new(aliasbuf);
            ck_err(lz2_obj_pool_init(self, aliasbuf + 8, sizeof aliasbuf - 8u, 8u),
                   LZ_E_INTERNAL, "init(buf 落在 p 内部) ⇒ INTERNAL（判据是**区间重叠**）");
        }
        /* ③ p 未对齐 ⇒ ARENA_ALIGN */
        {
            lz2_obj_pool *bad = lz2_obj_pool_placement_new(ctlbuf2 + 1);
            ck(bad == NULL, "placement_new(未对齐) = NULL");
            /* 绕过 placement_new 直接构造一个未对齐的 p */
            {
                lz2_handle hh = LZ2_HANDLE_NONE;
                lz2_err e2 = lz2_obj_pool_init((lz2_obj_pool *)(void *)(ctlbuf2 + 1),
                                               aliasbuf, sizeof aliasbuf, 8u);
                ck_err(e2, LZ_E_ARENA_ALIGN, "init(p 未对齐) ⇒ ARENA_ALIGN");
                (void)hh;
            }
        }
        /* ④ magic 被踩坏 ⇒ invariant 报 INTERNAL（而不是崩） */
        {
            lz2_obj_pool *mm = lz2_obj_pool_placement_new(ctlbuf2);
            ck_err(lz2_obj_pool_init(mm, aliasbuf, sizeof aliasbuf, 8u), LZ_OK,
                   "magic 夹具：正常 init");
            ck_err(lz2_obj_invariant(mm), LZ_OK, "magic 夹具：不变量成立");
            /* 踩坏控制块的第一个字（magic） */
            *(uint32_t *)(void *)ctlbuf2 = 0xDEADBEEFu;
            ck_err(lz2_obj_invariant(mm), LZ_E_INTERNAL,
                   "magic 被踩坏 ⇒ invariant 报 INTERNAL（**不崩**）");
            /* 复原，避免影响后续用例 */
            ck_err(lz2_obj_pool_init(mm, aliasbuf, sizeof aliasbuf, 8u), LZ_OK,
                   "magic 夹具：复原");
        }
    }

    /* ---------------- S-24：句柄 ABA ----------------
     *
     * 实测 释放的槽**立刻可复用** ⇒ 旧句柄与新对象撞车：
     *
     *     create(20)->h1  unref(h1)  create(77)->h2   ⇒ h2 == h1
     *     unref(h1)                                   ⇒ **新对象被旧句柄杀掉**
     *
     * 而 `obj.h` 明写「对已失效句柄操作 ⇒ LZ_E_BAD_REF（不静默成功）」
     * ⇒ 那是实现与自己契约矛盾。`REVIEW-IR-01.md` 的 S-24 早就登记过同一形态。
     *
     * 修法：**槽位单调分配、永不复用** ⇒ 句柄唯一 ⇒ ABA 按构造消失。
     * 代价：`cap` 的语义从"存活对象数"变成"历史对象总数"。
     */
    printf("\n[S-24：旧句柄不得影响新对象]\n");
    {
        lz2_handle a1 = LZ2_HANDLE_NONE, a2 = LZ2_HANDLE_NONE;
        ck_err(lz2_obj_create(p, 20u, 0u, &a1), LZ_OK, "S-24 夹具：建 a1");
        ck_err(lz2_obj_unref(p, a1), LZ_OK, "S-24 夹具：释放 a1");
        ck_err(lz2_obj_create(p, 77u, 0u, &a2), LZ_OK, "S-24 夹具：建 a2");

        ck(a1 != a2, "**释放的槽**不被复用（句柄唯一 ⇒ 无 ABA）");
        ck(lz2_obj_type(p, a1) == 0u, "旧句柄读不到新对象（type = 0）");
        ck_err(lz2_obj_unref(p, a1), LZ_E_BAD_REF,
               "旧句柄的 unref ⇒ BAD_REF（**不得静默杀掉新对象**）");
        ck(lz2_obj_type(p, a2) == 77u, "新对象仍然活着（type = 77）");
        ck(lz2_obj_refcount(p, a2) == 1u, "新对象的引用计数仍是 1");
        ck_err(lz2_obj_invariant(p), LZ_OK, "S-24 之后不变量仍成立");
        ck_err(lz2_obj_unref(p, a2), LZ_OK, "清理：释放 a2");
    }

    /* 单调分配：新对象的句柄必须**单调递增** */
    {
        lz2_handle m1 = LZ2_HANDLE_NONE, m2 = LZ2_HANDLE_NONE;
        ck_err(lz2_obj_create(p, 40u, 0u, &m1), LZ_OK, "单调：建 m1");
        ck_err(lz2_obj_unref(p, m1), LZ_OK, "单调：释放 m1");
        ck_err(lz2_obj_create(p, 41u, 0u, &m2), LZ_OK, "单调：建 m2");
        ck(m2 > m1, "新句柄严格大于刚释放的那个（单调分配）");
        ck_err(lz2_obj_unref(p, m2), LZ_OK, "单调：释放 m2");
    }

    /* ---------------- 池满 ---------------- */
    printf("\n[池满]\n");
    {
        static _Alignas(8) unsigned char tctl[512];
        lz2_obj_pool *tiny = lz2_obj_pool_placement_new(tctl);
        /* 小池：4 个槽 */
        static _Alignas(8) unsigned char tbuf[1024];
        lz2_handle x = LZ2_HANDLE_NONE;
        uint32_t k;
        int ok = 1;

        ck(sizeof tbuf >= lz2_obj_pool_bytes(4u), "小池缓冲足大（不手算）");
        ck_err(lz2_obj_pool_init(tiny, tbuf, sizeof tbuf, 4u), LZ_OK, "小池 init(4)");
        for (k = 0u; ok && k < 4u; k += 1u) {
            if (lz2_obj_create(tiny, 20u, 0u, &x) != LZ_OK) ok = 0;
        }
        ck(ok, "小池能建满 4 个");
        ck_err(lz2_obj_create(tiny, 20u, 0u, &x), LZ_E_ARENA_FULL,
               "第 5 个 ⇒ ARENA_FULL（**不是**静默失败）");
        ck_err(lz2_obj_invariant(tiny), LZ_OK, "满池的不变量成立");
    }

    /* ---------------- 不变量能抓到破坏 ---------------- */
    printf("\n[不变量]\n");
    ck_err(lz2_obj_invariant(NULL), LZ_E_INTERNAL, "invariant(NULL) ⇒ INTERNAL");
    ck_err(lz2_obj_invariant(p), LZ_OK, "正常池 ⇒ LZ_OK");

    /* ================================================================== */
    /* 违规样例：错误实现必须给出**错误答案**                              */
    /* ================================================================== */
    printf("\n[违规样例：错误实现给出的答案]\n");
    {
        /* A：分层检查被删掉。判据段要求 `layer_ok(5) == 0` 且 `create(5)` ⇒
         * OBJ_WRONG_LAYER；错误实现两条都做不到。 */
        ck(bad_layer_ok(5u) == 1,
           "**违规样例 A：删掉层检查的实现在 type_id=5 上返回 1**（create(5) 会成功）");
        ck(bad_layer_ok(5u) != lz2_obj_layer_ok(5u),
           "违规样例 A：即它与判据段的答案**不同**（正确实现给 0 ⇒ OBJ_WRONG_LAYER）");
        ck(bad_layer_ok((uint32_t)LZ2_TAG_COUNT) == 1 && lz2_obj_layer_ok(10u) == 0,
           "违规样例 A：LetIn 的 tag 也被放行 ⇒ `layer_ok(10) = 0` 那条判据能抓出它");

        /* B：保留值检查被删掉。判据段要求 create(KIND) ⇒ BAD_REF。 */
        ck(bad_create_refuses((uint32_t)LZ2_OBJ_TYPE_KIND) == 0,
           "**违规样例 B：删掉保留值检查的实现放行 KIND ⇒ create(KIND) 会成功**"
           "（判据段要求 BAD_REF，且分配之前就拒绝）");
        ck(bad_create_refuses((uint32_t)LZ2_OBJ_TYPE_DECL) == 0 &&
           bad_create_refuses((uint32_t)LZ2_OBJ_TYPE_BIND) == 0,
           "违规样例 B：DECL / BIND 同样被放行 ⇒ 判据段的拒绝面能抓出它");

        /* C：释放不推进世代 ⇒ S-24 的 ABA 真的发生。 */
        {
            static bad_pool bp;
            uint32_t b1, b2;

            bp.free_head = -1;
            b1 = bad_create(&bp, 20u);
            ck(b1 != LZ2_HANDLE_NONE, "违规样例 C 夹具：错误实现建出 b1");
            ck(bad_unref(&bp, b1) == 1, "违规样例 C 夹具：错误实现释放 b1");
            b2 = bad_create(&bp, 77u);
            ck(b2 == b1,
               "**违规样例 C：释放不推进世代 ⇒ 新对象拿到**同一个句柄**（ABA）**"
               "（判据段要求 a1 != a2）");
            ck(bad_type(&bp, b1) == 77u,
               "**违规样例 C：旧句柄读到新对象的类型 77**（判据段要求 type = 0）");
            ck(bad_type(&bp, b1) != 0u,
               "违规样例 C：即与判据段要求的 0 **不同** ⇒ 那条判据能抓出它");
            ck(bad_unref(&bp, b1) == 1,
               "**违规样例 C：旧句柄的 unref 静默成功 ⇒ 新对象被旧句柄杀掉**"
               "（判据段要求 BAD_REF）");
            ck(bad_type(&bp, b2) == 0u,
               "违规样例 C：新对象确实死了（type 归 0）—— 这正是 S-24 记录的后果");
        }

        /* D：忘了先验魔数 ⇒ 踩坏的控制块也被报一致。 */
        ck(bad_invariant(0xDEADBEEFu) == LZ_OK,
           "**违规样例 D：不验魔数的 invariant 对踩坏的池报 OK**"
           "（判据段要求 INTERNAL）");
        ck(bad_invariant(0xDEADBEEFu) != LZ_E_INTERNAL,
           "违规样例 D：即与判据段要求的 INTERNAL **不同** ⇒ 那条判据能抓出它");
    }

    printf("\n================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
