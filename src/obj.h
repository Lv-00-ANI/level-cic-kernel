/* obj.h -- the object layer: object headers, the pool, naming, and serialisation.
 *
 * THE ONE INVARIANT THAT MATTERS
 *
 *   The object layer reaches the decision layer through exactly one channel, and the
 *   direction is fixed: the object layer SUPPLIES CONSTANTS; it never observes or
 *   influences how those constants are judged.
 *
 *   This is enforced structurally rather than by convention, which is the difference
 *   that matters: this header includes no decision-layer header (conv.h, infer.h and
 *   whnf.h are all absent), and exports no symbol that a judge could call. Decision
 *   code therefore cannot reach into the object layer even if someone tries. A rule of
 *   the form "do not do this" is worth far less than a structure in which it cannot be
 *   done.
 *
 * WHAT THIS MODULE GUARANTEES
 *
 *   L0  Object header layout. A unified header carrying type, reference count and an
 *       information mask, plus a closed set of optional header fields.
 *
 *   L1  An object pool over a caller-supplied buffer. No allocation: pool_init either
 *       accepts the buffer or reports LZ_E_ARENA_FULL. This is the same discipline as
 *       the term arena, for the same reason -- a kernel that allocates cannot bound its
 *       own resources.
 *
 *   L2  Object operations: create, destroy, reference counting, the information mask,
 *       declaration and its kind constraints, name binding and lookup, and
 *       serialisation with a version field.
 *
 *   L3  Handles. An object handle encodes a generation and a slot index, so that a
 *       handle to a destroyed object is detected rather than silently aliasing a new
 *       object that reused the slot. The bit split between generation and index is
 *       defined in obj_limits.h and nowhere else.
 *
 * WHAT IT DOES NOT GUARANTEE
 *
 *   That a pool never becomes full. A pool has a fixed number of slots chosen at
 *   initialisation; once every slot has been used and retired, further creation
 *   reports LZ_E_ARENA_FULL permanently. Growth requires a larger buffer.
 *
 *   That a name is unique unless the caller asks. Name binding reports a conflict
 *   through the locate operation; it does not silently resolve one.
 *
 *   Any property of a payload beyond its presence. The optional headers record that a
 *   property exists; their values live in payload unions, and interpreting a payload is
 *   the caller's responsibility.
 *
 * LAYOUT OF THIS HEADER
 *
 *   Header constants and limits       obj_limits.h (the sole authority for bit widths)
 *   Error codes                       term.h (one closed enumeration for the kernel)
 *   Pool lifetime                     pool_init, placement_new, reset
 *   Object creation and destruction   create, destroy, ref, unref, close
 *   Reference counting                ref, unref, count
 *   Information mask                  has_info, set_info_*, get_info_*
 *   Declarations and kinds            declare, kind_*, bind_const
 *   Names                             set_name, locate, name lookup
 *   Serialisation                     save, load
 */
#ifndef LZ2_OBJ_H
#define LZ2_OBJ_H

#include <stddef.h>
#include <stdint.h>

#include "term.h"
#include "obj_limits.h"

/* ------------------------------------------------------------------ *//* ------------------------------------------------------------------ */
/* K-7.2：八个可选头（**封闭集合，不多不少**）                          */
/* ------------------------------------------------------------------ */
/* 为什么是位掩码而不是枚举编号：
 *   "不在掩码里的头**不占空间**"（K-7.1）⇒ 掩码是唯一天然表达。
 * 为什么八个而不是可扩展：
 *   可扩展的可选头 = "谁都能加一个" ⇒ 那是**没有边界**的接口，
 *   而本项目的立场是"边界要靠一个会失败的检查维持"（OM-0.2）。 */
enum {
    LZ2_OBJ_INFO_CREATOR  = 0x01u,
    LZ2_OBJ_INFO_NAME     = 0x02u,
    LZ2_OBJ_INFO_HANDLE   = 0x04u,
    LZ2_OBJ_INFO_QUOTA    = 0x08u,
    LZ2_OBJ_INFO_PROCESS  = 0x10u,
    LZ2_OBJ_INFO_AUDIT    = 0x20u,
    LZ2_OBJ_INFO_EXTENDED = 0x40u,
    LZ2_OBJ_INFO_PADDING  = 0x80u,
    LZ2_OBJ_INFO_ALL      = 0xFFu
};

/* ------------------------------------------------------------------ */
/* K-7.5：底座不可对象化                                               */
/* ------------------------------------------------------------------ */
/* 对象类型的保留区间：`type_id` 必须 >= 本值，否则 `LZ2_OBJ_TYPE_MIN` 以下的
 * 编号（CIC 的 11 个构造子所在的语义区间）会被误当成对象类型。
 *
 * ⚠ 本常量是**语义下界**，不是"对象类型只有到 16 为止"。
 *   它的判据：`lz2_obj_layer_ok(type_id)` 对 `type_id < 16` 返回 0。 */
#define LZ2_OBJ_TYPE_MIN 16u

/* 句柄：32 位、1-based（0 = 无效），与 `lz2_term` 同形。
 * 理由：同一套"1-based 索引 + 0 是哨兵"的纪律，读者不用记两套。 */
typedef uint32_t lz2_handle;
#define LZ2_HANDLE_NONE ((lz2_handle)0)

/* ------------------------------------------------------------------ */
/* L1：对象池（不透明 —— K-7A.3）                                       */
/* ------------------------------------------------------------------ */
/* **OBJ-CAP-CEILING (R264)**: a handle stores `idx+1` in **20 bits**, so a pool may hold
 * at most `LZ2_OBJ_MAX_CAP` slots. `lz2_obj_pool_init` refuses a larger `cap` with
 * `LZ_E_BAD_REF` -- pre-R264 it accepted it and **silently truncated** the index, which
 * made two live objects share a handle and let a stale `unref` kill the wrong one. */
/* ★★ **R739**：上限**派生自** `obj_limits.h`（旧写是硬编码 `0xFFFFFu`）。
 * 同一个上限曾在四处各写一遍（本行 / 句柄的下标掩码 / 世代位移 / 退役阈值），
 * 而四者必须一致却没有任何检查。 */
/* R739：LZ2_OBJ_MAX_CAP **现由 `obj_limits.h` 提供**（旧写是本行的硬编码 `0xFFFFFu`）。
 * 同一个上限曾在四处各写一遍（本行 / 句柄的下标掩码 / 世代位移 / 退役阈值），
 * 而四者必须一致却没有任何东西检查它们 ⇒ 现在只有一个来源。 */
_Static_assert(LZ2_OBJ_MAX_CAP > 0u, "cap must be positive");

/* ★ **OBJ-Q12（R271）**：`design/kernel/OBJECT-MODEL.md` §12 五条待裁项在**本模型**里的处置。
 *
 * ❗ 先读契约、再映射条文（R268 的教训：直接映射一个规范术语曾破坏 38 条断言）。
 *
 *   Q-1  L1 的 NAME_INFO 恒为 1，保留还是省略？
 *        ⇒ **不适用**。本模型没有 L1/L2/L3 层，`info_mask` 是**每条记录**的属性
 *          （不是层的属性），所以"形状统一 vs 省一点空间"这个权衡不存在。
 *
 *   Q-2  INV-C3（handle_count = 0 ⇒ 名字移除）是否成立？
 *        ⇒ **不适用**。本模型的名字是**声明的一个属性**（`set_name`/`locate`），
 *          不是"可增删的命名空间条目" ⇒ 关掉句柄不会、也不应该把名字移除。
 *          tombstone 规则也不需要：本模型用**世代号**而非 id 回收来防 ABA（R253）。
 *
 *   Q-3  句柄的"间接 + 权限"是否在 L2 完整引入？
 *        ⇒ 本模型已按该条的**预期结论**实现：`handle_count` 只是**寻址**
 *          （INV-OM-4），**不是强制**；没有 capability 字段。
 *
 *   Q-4  capability 从档 C 到档 A 的执行者是什么？
 *        ⇒ **不适用**。它要求在扩展的每个产出上有一次检查 ——
 *          本模型没有扩展接口（拒绝把扩展拉进内核，见 K-7.7）。
 *
 *   Q-5  ref_count / handle_count 的**并发语义**？
 *        ⇒ 单线程模型下化为 **ACC-OM-2 的可执行形式**：
 *          `tests/kernel2/test_obj_counts.c` —— 2000 步随机序列，**每一步**都把两个
 *          计数与一个独立 oracle 重算值对照，并且**同种子在全新池上重放**
 *          得到逐对象相同的计数 —— 就是原文要的"与串行重放一致"。
 *          真正的并行仍未支持；那时需要的是锁/原子与一条并行重放判据。
 */

typedef struct lz2_obj_pool lz2_obj_pool;

/* 容纳 `cap` 个对象所需的**最小字节数**。
 *
 * ⚠ 与 `term.h` 的 `LZ2_ARENA_MIN` 同一条纪律：**调用者不得手算缓冲大小**
 *   （P-36：把输入大小写死是缺陷的来源）。本函数是唯一权威。 */
size_t lz2_obj_pool_bytes(uint32_t cap);

/* **池结构体本身**的字节数（不透明 ⇒ 调用者不知道它多大）。
 *
 * 与 `lz2_obj_pool_bytes(cap)` 是**两件事**，不要混：
 *   `lz2_obj_pool_sizeof()`      池控制块（一次）
 *   `lz2_obj_pool_bytes(cap)`    存放 `cap` 个对象的槽区
 * ⇒ 用法（与 `theta` 同形，见 `theta.h` 的 `lz2_theta_sizeof`）：
 *
 *     void *pbuf = malloc(lz2_obj_pool_sizeof());
 *     lz2_obj_pool *p = lz2_obj_pool_placement_new(pbuf);
 *     lz2_obj_pool_init(p, slots, slots_len, cap);
 */
/* ★ **OBJ-IDENTITY（R235，审核 #15 的 L）**：两扇门的**身份**语义不同，这一点必须写下来
 *
 * ```
 *   pool_init(p, buf, len, cap)   同一个身份重入   ⇒ `used` **保留**（S-24）
 *   placement_new(buf)            **新身份**          ⇒ `used` 归零
 * ```
 *
 * ## 为什么保留 `used`（pool_init）
 *
 * 若归零，一个陈旧 `unref` 会减掉**新**对象的引用计数，而 `invariant` 看不出来
 * —— 正是 S-24 在 `create` 里消灭的那个 ABA。`used` 只增 ⇒ **同一身份内
 * 句柄永不重发**。
 *
 * ## 为什么 `placement_new` 归零（以及它的**危险**）
 *
 * `placement_new` 的语义就是"在这块缓冲区里构造一个**全新**池"（它甚至拿到的
 * 可能是脏内存）。身份一变，**此前取得的一切句柄都作废** —— 而句柄是**纯下标**，
 * 不带代号 ⇒ 旧句柄会静默指向新对象。
 *
 * ⇒ **可检测性**（这是本轮的产出）：`lz2_obj_used()` 已公开。前端在重建前后各读一次
 *   —— **`used` 下降 ⇒ 身份已更换 ⇒ 手中所有句柄作废**。这条检查拐不了那个 ABA，
 *   但它让"我到底还能不能用这个句柄"从**猜**变成**问**。
 *
 * ⚠ 不要用 `placement_new` 当"重置存活对象的池"—— 那把活对象孤儿化，且不报错。
 *   重置活池 ⇒ `pool_init` 会拒绝（`live != 0`），那是**有意**的。 */

size_t lz2_obj_pool_sizeof(void);

/* 在调用者提供的缓冲区上**就地**构造池控制块（不分配、不初始化槽区 ——
 * 槽区的初始化在 `lz2_obj_pool_init` 里做）。
 * `buf` 必须 8 字节对齐；不满足 ⇒ 返回 NULL（不崩、不写越界）。 */
lz2_obj_pool *lz2_obj_pool_placement_new(void *buf);

/* 在一个调用者提供的缓冲区上初始化池。
 *
 *   成功 ⇒ LZ_OK
 *   `buf == NULL` / 未对齐 / `len < bytes(cap)` ⇒ `LZ_E_ARENA_FULL` 之外的
 *     具体错误（见实现：`LZ_E_INTERNAL` 表示参数错，`LZ_E_ARENA_FULL` 表示不够）。
 *
 * `buf` 必须 8 字节对齐（`alignof(max_align_t)` 的下界，够放 `uint32_t` 组）。 */
/* ★ **R401（审核 #398 的缺陷 2，裁定为文档）**：**复用控制块时，槽缓冲必须是同一块**。
 *
 * 反 ABA 的世代号存在**槽条目**里，而槽缓冲属于调用者。`pool_init` 复用时保留 `used`
 * （让新对象拿新句柄）。若换一块**全新**的缓冲，那些槽里的世代号也跟着归零
 * （因为他们不在控制块里）⇒ 新对象**可能拿到与陈旧句柄相同的句柄**（实测：
 * `unref` 陈旧句柄会静默杀死一个活对象，且 `invariant` 看不见）。
 *
 * ⇒ 契约：**若要保留 `used`（即保留"陈旧句柄永远 BAD_REF"），就必须用同一块缓冲**。
 * 若你要换一块缓冲（例如用擦干净的新缓冲重建），那就**不能**指望陈旧句柄失效 ——
 * 那是一次**新的池**。实测（审核 #398）：`init(p,bufA); create->h0; unref(h0); init(p,bufB); create->h1` 时 `h1 == h0`。
 *
 * （实现上一旦把身份记进控制块并拒绝不同缓冲，`test_obj_zeroinit` 的三条用例会红 ——
 * 它们正是"用擦干净的新缓冲重建"的合法用法。） */
lz2_err lz2_obj_pool_init(lz2_obj_pool *p, void *buf, size_t len, uint32_t cap);

/* ★ **OBJ-REUSE-GEN**（R191，审核 #10 D2）**：**复用池不得重发句柄**。
 *
 * `lz2_obj_pool_init` 可以对**同一个控制块**重复调用（池可复用），但：
 *
 *   · 复用**不重置** `used` ⇒ 新对象拿**新**句柄 ⇒ 陈旧句柄永远 `BAD_REF`。
 *     （修前 `used` 归零 ⇒ 陈旧 `unref` 静默减掉新对象的引用 —— ABA 复发。）
 *   · 复用的**前提**：上一代已全部释放（`lz2_obj_count(p) == 0`）；
 *     否则 `LZ_E_BAD_REF`（不静默把活对象孤儿化）。
 *   · 代价：`cap` 是**历史总数**，不是并发数 —— 与 S-24 之后 `create` 的
 *     单调分配同一条纪律，只是延伸到了 `init`。 */
/* 活动对象数（已分配且 refcount > 0）。诊断用。 */
uint32_t lz2_obj_count(const lz2_obj_pool *p);

/* ------------------------------------------------------------------ */
/* L2：对象操作                                                        */
/* ------------------------------------------------------------------ */

/* 创建一个对象。
 *
 *   `type_id`  < LZ2_OBJ_TYPE_MIN      ⇒ `LZ_E_OBJ_WRONG_LAYER`（K-7.5 的判据；R620 更正：旧写 `LZ_E_BAD_REF`，
 *                                        而 obj.c 返回 WRONG_LAYER 且 test_obj.c 如此断言 —— 代码与测试是对的，是这条注释陈旧）
 *   `info_mask & ~LZ2_OBJ_INFO_ALL` 非 0 ⇒ `LZ_E_BAD_REF`（K-7.2 封闭性）
 *   池满                            ⇒ `LZ_E_ARENA_FULL`
 *
 * 新对象的 `refcount = 1`（创建即持有一个引用 —— 与 NT 的
 * `ObReferenceObject` 语义一致：调用者拿到句柄就拥有一个引用）。
 */
lz2_err lz2_obj_create(lz2_obj_pool *p, uint32_t type_id, uint8_t info_mask,
                       lz2_handle *out);

/* 以下读取函数对**无效句柄**的行为统一为"返回安全默认值，不崩"：
 *   type / refcount ⇒ 0（0 不是合法的 type_id，见 LZ2_OBJ_TYPE_MIN）
 *   has_info        ⇒ 0
 * 理由：K-7.7 要求对象层错误**不得**改变判定；而"读一个坏句柄就崩"
 * 是最强的一种改变。 */
uint32_t    lz2_obj_type(const lz2_obj_pool *p, lz2_handle h);
uint32_t    lz2_obj_refcount(const lz2_obj_pool *p, lz2_handle h);
int         lz2_obj_has_info(const lz2_obj_pool *p, lz2_handle h, uint8_t bit);

/* 引用计数。
 *
 *   ref   ：计数 +1（溢出 ⇒ `LZ_E_ARENA_FULL`，不静默回绕）
 *   unref ：计数 -1；归零 ⇒ 槽位释放，句柄失效（之后的读/ref 都是 `LZ_E_BAD_REF`）
 *   对已失效句柄操作 ⇒ `LZ_E_BAD_REF`（**不静默成功**） */
lz2_err lz2_obj_ref(lz2_obj_pool *p, lz2_handle h);
lz2_err lz2_obj_unref(lz2_obj_pool *p, lz2_handle h);

/* ------------------------------------------------------------------ */
/* term 载荷（§7B.3 `env_adapter` 的前置，2026-11）               */
/* ------------------------------------------------------------------ */
/* ## 为什么要它
 *
 *   `env_adapter` 的职责是"对象层给内核提供 `Const` 的类型与体"。
 *   而没有载荷的对象**装不下一个项** ⇒ 那件事做不了
 *   ⇒ 表示层的候选 (c)（`StableId` 作自引用）走不通。
 *
 * ## 契约（必须读）
 *
 *   · `payload` 是 `lz2_term`（arena 里的句柄），**不是** `lz2_handle`。
 *     两者只是碰巧都是 `uint32_t` —— 不要混。
 *   · **本模块不管它的生命周期**：arena 是一次性释放的，
 *     而对象池可以重用。⇒ 调用者必须保证"载荷指向的项还活着"。
 *   · 0 表示"无载荷"（与 `LZ2_TERM_NONE` 同值）。
 *
 * ## ★ **R338（审核 #42 的 B-1）：`payload` 是**按 `type_id` 的联合**，不是"一个自由字段"
 *
 * 同一字段在四种保留形状上各有**确定含义**，且每一条都由 `lz2_obj_invariant` 检查：
 *
 *   | type_id      | payload 的含义                        | 不变量里的检查 |
 *   |--------------|---------------------------------------|----------------|
 *   | `BIND`       | 被绑定的 `Ind` 的项句柄               | 必须 **非 0**（obj.c 的 `BIND` 支） |
 *   | `DECL`       | 声明的**体**（`LZ2_TERM_NONE` = 无体） | 与 `cid`/`ty` 的形状一致 |
 *   | `KIND`       | `kind_pack` 打包的九个字段            | 无保留位、`kind_unpack` + `kind_validate` 必须通过 |
 *   | `META`       | 未用（恒 0）                          | — |
 *   | 用户类型(≥16)| **自由**：本 API 就是它的入口          | — |
 *
 * ⇒ 对**用户类型**，`set_payload`/`payload` 是唯一入口（本仓 `src/` 内没有消费者，那是正常的：
 *   它是给调用者的能力）；对四种保留形状，**不要**用这对 API 改 payload —— 它们由
 *   `declare`/`bind_*`/`kind_register` 写入，绕过它们会破坏上面那张表。
 *
 * ## 为什么不改 `lz2_obj_create` 的签名
 *   它已有调用者，而载荷可以**建好之后再设**。
 *   ⇒ 能力加在**新名字**上（与 `lz2_check_fuel` 同一条纪律）。 */
lz2_err lz2_obj_set_payload(lz2_obj_pool *p, lz2_handle h, lz2_term payload);

/* 读载荷。无效句柄 ⇒ `LZ_E_BAD_REF`；`*out` 在成功时才被写。 */
lz2_err lz2_obj_payload(const lz2_obj_pool *p, lz2_handle h, lz2_term *out);

/* ------------------------------------------------------------------ */
/* `Const(id) ↔ Ind` 登记表（§7B.3，2026-11）                            */
/* ------------------------------------------------------------------ */
/* ## 为什么需要它
 *
 *   `inf_case` 的 step ① 要求"被消去项类型的头部是 `Ind` 节点"：
 *
 *       if (!lz2_is_ind(c->a, fn)) return lz2_v_inc(LZ2_CUT_LOOKUP, fn);
 *
 *   而 `sig.h` 的约定是构造子头部**可以**是 `Const(id)`
 *   （"头部不要求是本 `Ind` 节点"）。
 *   ⇒ 若能把 `Const(id)` **解析成** `Ind`，indexed `Case` 就通了。
 *
 * ## 本片的边界（诚实登记）
 *
 *   · **今天没有消费者** —— `infer` 还没挂钩子。
 *     本片是 `env_adapter` 的**地基**，不是 `env_adapter`。
 *   · 查找是**线性扫描**：登记表是**声明期**设施，
 *     不在判定热路径上（K-7.6 / K-7.7）。
 *   · `const_id == 0` 被拒绝（它是"无绑定"哨兵）。
 *   · **重复绑定同一个 `const_id` ⇒ `LZ_E_BAD_REF`**（不静默覆盖）。 */
/* ★ **OBJ-BIND-ARENA**（R187）：绑定也必须验证 `ind` **真的存在**。
 *
 * 与 `lz2_obj_declare` 的 D2 同形：本函数的 `payload` 之后会被当作
 * **`Ind` 句柄**使用（`lz2_obj_resolve_const` → `inf_case`），
 * 而一个不存在的句柄在那里是**未定义行为**。
 *
 *   `a == NULL`                ⇒ `LZ_E_INTERNAL`（不能验 ⇒ 不绑定）
 *   `lz2_get(a, ind) == NULL`  ⇒ `LZ_E_BAD_REF`
 *
 * ⚠ 只验"存在"，不验"是不是 `Ind`"（那需要更强的契约，不在本块声明）。 */
lz2_err lz2_obj_bind_const(const lz2_arena *a, lz2_obj_pool *p, uint32_t const_id,
                           lz2_term ind, lz2_handle *out);

/* 解析：找不到 ⇒ `LZ_E_OBJ_NOT_FOUND`（**不是** `BAD_REF` ——
 * 两者的区别就是"该不该回退到结构比较"）。 */
lz2_err lz2_obj_resolve_const(const lz2_obj_pool *p, uint32_t const_id,
                               lz2_term *out_ind);

/* ------------------------------------------------------------------ */
/* 常量**声明**（内核级：类型 / 体 / 可展开 / 高度）           */
/* ------------------------------------------------------------------ */
/*
 * ## 为什么要它（架构裁定：对象系统必须在**内核里**完整）
 *
 * `lz2_env` 有四个回调（`get_type` / `get_body` / `is_transparent` /
 * `get_height`）。若它们由**调用者**实现，那就是把对象系统推给前端。
 * 本块把那四件事**存进池**⇒ `env_adapter` 只需要读，不需要前端代码。
 *
 * ## 契约
 *
 *   · `type` 必须是有效句柄（`LZ2_TERM_NONE` ⇒ `LZ_E_BAD_REF`）；
 *     —— 一个没有类型的常量不能进入内核。
 *   · `body` 可以是 `LZ2_TERM_NONE`（= opaque / 只有签名）。
 *   · `transparent` 与 "body 为空" **不得**矛盾：为空时不得声称可展开
 *     ⇒ 否则 `BAD_REF`（不静默接受一个自相矛盾的声明）。
 *   · `const_id == 0` 拒绝（它是"无绑定"哨兵）。
 *   · **重复声明同一个 `const_id`** ⇒ `LZ_E_BAD_REF`（不静默覆盖）。
 *   · `info_mask`（R184 新增）：声明也是一个普通对象，**可以**带 K-7.2 可选头
 *     —— 否则它永远拿不到 NAME，也就永远无法参与 K-7.4 重名裁决。
 *
 * ⚠ 与 `lz2_obj_bind_const` 的关系：后者是"绑定 `Const(id) ↔ Ind`"（引理目的）；
 *   本函数是"声明一个常量的**内核语义**"。两张表都用 `cid`，但**目的不同**；
 *   同一个 `const_id` 不得同时出现在两边⇒ 本函数检查已存在的 `cid`。
 */
#define LZ2_OBJ_FLAG_TRANSPARENT 0x01u

/* ★ **OBJ-DECL-ARENA**（R186 审核 D2）**：声明必须验证 `type`/`body` **真的存在**。
 *
 * `[R183 审核实测]` 修前只查 `type != NONE`：
 *
 *     declare(500, (lz2_term)0x7FFFFFFF, body, ...)  == LZ_OK
 *     infer(Const 500)                               == **YES**（型是一个不存在的句柄）
 *
 * ⇒ 本函数现在收 `a`，并用 `lz2_get` 验两个句柄。
 *   `a == NULL` ⇒ `LZ_E_INTERNAL`（不能验就不能声明 —— 宁报错不给错）。 */
/* ★ **OBJ-DECL-EPOCH**（R194，审核 #10 D8）**：声明必须记下**arena 世代**。
 *
 * `[R190 审核实测]` 池复用 + **arena 重置** ⇒ 声明仍指向旧句柄
 * ⇒ `infer(Const)` **假 YES（类型是错的）**，`whnf` δ 展开到**无关项**。
 *
 * 内核**无法自己知道** "arena 有没有被重置"（它只看到一个指针），
 * 而文件级可变状态在本仓是禁止的（P-51.1）
 * ⇒ **由调用者提供世代号**，内核负责**强制比对**。
 *   世代不符 ⇒ 适配器回 `MISSING` ⇒ 判定报 `BAD_REF`（而不是假 YES）。
 *
 * `arena_epoch` 的含义由调用者定义（通常是"每次 lz2_arena_init 加 1"）。 */
/* ★ **OBJ-PRECHECK / OBJ-CAPACITY（R231，审核 #15 的 O1+O2）**
 *
 * ## 为什么
 *
 * 一个前端装载 N 条声明，第 k 条坏了 ⇒ 前 k-1 条**已在池里**。而 `unref` 回滚
 * **不退容量**（S-24：`used` 只增）⇒ "装载→报错→修→重装" 这个最普通的前端循环
 * 会把池**永久耗尽**。`[实测，审核]` cap=6，三轮（2 成 + 1 败 + 回滚）后
 * `live = 0`，第五次的**第一条** `declare` 就是 `ARENA_FULL`。
 *
 * 而 `lz2_obj_count` 回答的是**活对象数**，不是"还能放多少" ⇒ `count()==0` 可以与
 * `ARENA_FULL` 共存，前端无法预判。
 *
 * ## 怎么用
 *
 *     ① 先把整批定义过一遍 `lz2_obj_declare_check`（不分配）
 *     ② 再看 `lz2_obj_capacity(p) - lz2_obj_used(p)` 够不够
 *     ③ 两者都过了才逐条 `lz2_obj_declare`（单条本就原子）
 *     ⇒ 得到"要么全成、要么全不成"，**不需要**槽位回滚。
 *
 * ⚠ `declare_check` 与 `declare` **共用同一份校验**（`decl_validate`）。两份写法就是
 * "预检说可以、真实声明却拒绝"的来源，而那种不一致比没有预检更坏。 */
lz2_err lz2_obj_declare_check(const lz2_arena *a, const lz2_obj_pool *p,
                              uint32_t const_id, lz2_term type, lz2_term body,
                              int transparent);

/* ★ 容量 / 已消耗槽数（只读）。`used` 是**历史总数**（S-24：只增，
 * `unref` 不回收），所以"剩余" = `capacity - used`。`p == NULL` 或魔数不对 ⇒ 0。 */
/* ★ **OBJ-CID-ADDRESSING（R232）**：句柄只在 `declare` 时出现一次、之后无法从 cid
 * 取回 ⇒ 前端被迫外挂一张表。而前端的稳定主键是 **cid**，不是句柄。
 *
 *   find(p, cid, &h)     ⇒ `LZ_OK` + 活句柄；不存在 ⇒ `LZ_E_OBJ_NOT_FOUND`
 *   undeclare(p, cid)    ⇒ find + `unref`。**不回收容量**（S-24：`used` 只增）。
 *                          ⚠ 不是"强制删"：前端若额外 `ref` 过，它只减一个引用。
 *   next(p, from, &h)    ⇒ 按句柄升序的下一个活对象；`from = LZ2_HANDLE_NONE` 从头开始；
 *                          尾部 ⇒ `LZ_E_OBJ_NOT_FOUND`。 */
/* ★ **R402（审核 #398 的第 6 项）**：**这几个 `const` 读取会隐式写索引**。
 *
 * cid 索引是**懒建**的：`find_cid_c` 在未命中时会把条目回填进索引。
 * 因此 `p` 是 `const` 并**不**意味着调用不改内存：两个线程并发调
 * `lz2_obj_find` / `decl_type` / `decl_body` / `decl_origin` 会**数据竞争**。
 * ⇒ 本库是**单线程**模型；"只读" 不能作为"可并行" 的理由。 */
lz2_err lz2_obj_find(const lz2_obj_pool *p, uint32_t const_id, lz2_handle *out);
lz2_err lz2_obj_undeclare(lz2_obj_pool *p, uint32_t const_id);
lz2_err lz2_obj_next(const lz2_obj_pool *p, lz2_handle from, lz2_handle *out);

/* ★ **R252**：还能放多少个。有 free-list 之后 used == cap 不再等于满：
 * room = (cap - used) + 回收槽数。declare_check 按它判定。 */
/* ★ **OBJ-RECYCLE（R253，Stage B）**：容量**可回收**，句柄**带世代**。
 *
 * 旧契约（S-24 / R191）：`used` 只增、槽位永不回收 ⇒ 一个 create+delete 循环会在
 * `cap` 次之后**永久耗尽**（`[R229 实测]` cap=64 ⇒ 第 65 次就死）。
 *
 * 现在：
 *
 *     · 释放的槽位进 free-list，下一次声明**优先重用**；
 *     · 句柄 = `(gen:12)|(idx+1:20)`；**释放时 `gen+1`** ⇒ 旧句柄被**检测**为陈旧（`LZ_E_BAD_REF`），
 *       不再静默指向新对象；
 *     · `gen` 轮回到 255 的槽位**退役**（不再重用）⇒ 4096 代之后不会再有世代冲突；
 *     · **容量不再看 `used`**：`lz2_obj_room(p) = (cap - used) + 回收槽数`，
 *       `lz2_obj_declare_check` 按 `room == 0` 判定（与 `declare` 同答案）。
 *
 * ⚠ `lz2_obj_used(p)` 仍是**历史分配游标**（只增）；不要把它当"已用容量"。
 * ⚠ 并发：池由调用者拥有，单线程下成立。 */

uint32_t lz2_obj_room(const lz2_obj_pool *p);

uint32_t lz2_obj_capacity(const lz2_obj_pool *p);
uint32_t lz2_obj_used(const lz2_obj_pool *p);

lz2_err lz2_obj_declare(const lz2_arena *a, lz2_obj_pool *p, uint32_t const_id,
                        lz2_term type, lz2_term body, int transparent,
                        uint32_t height, uint8_t info_mask, lz2_handle *out);

/* 读某条声明记下的世代号。未声明 ⇒ `LZ_E_OBJ_NOT_FOUND`。 */
/* R197: the recorded identity is `(arena pointer, arena->gen)` -- NOT a number the
 * caller supplies. A stale generation (the arena was re-initialised) or a different
 * arena both fail the comparison, and `gen == 0` (never initialised) never matches. */
lz2_err lz2_obj_decl_origin(const lz2_obj_pool *p, uint32_t const_id,
                            const lz2_arena **out_arena, uint32_t *out_gen);

/* 读声明的四个字段。未声明 ⇒ `LZ_E_OBJ_NOT_FOUND`。
 *
 * 为什么是四个独立函数而不是一个 `lz2_obj_decl` 结构体：
 *   本文件**不** include `whnf.h`（K-7.7 的结构性保证），
 *   而 `lz2_env` 在 `whnf.h` 里 ⇒ 适配器必须在**另一个模块**
 *   里把这四个读函数包成回调。 */
lz2_err  lz2_obj_decl_type(const lz2_obj_pool *p, uint32_t const_id, lz2_term *out);
lz2_err  lz2_obj_decl_body(const lz2_obj_pool *p, uint32_t const_id, lz2_term *out,
                           int *has_body);
int      lz2_obj_decl_transparent(const lz2_obj_pool *p, uint32_t const_id);
uint32_t lz2_obj_decl_height(const lz2_obj_pool *p, uint32_t const_id);

/* ------------------------------------------------------------------ */
/* K-7.1/K-7.2：八个可选头的**值**（R181）                          */
/* ------------------------------------------------------------------ */
/*
 * 修前只有"存在性"（`info_mask`）：能问"有没有 NAME 头"，
 * 但**问不出它的值** ⇒ 那一半能力在前端。本块把值也收回内核。
 *
 * 八个头分**两类**（闭合集，不多不少）：
 *
 *     标量类（`uint64_t`）：CREATOR / HANDLE / QUOTA / PROCESS / AUDIT / PADDING
 *     项类  （`lz2_term`）：NAME / EXTENDED
 *
 * 为什么分两类：NAME 与 EXTENDED 的值在本实现里**就是项句柄**
 * （`名字属于对象层，内核只认结构`）；把句柄压进 `uint64_t` 会丢掉
 * "它是一个项"这个类型事实（X-19）。
 *
 * ## 拒绝路径
 *
 *   · `bit` 必须是**单位**（`0x01..0x80`）；`0` 与组合掩码 ⇒ `LZ_E_BAD_REF`
 *   · 该头**不在** `info_mask` 里 ⇒ `LZ_E_OBJ_NOT_FOUND`
 *   · 类型不对（在 NAME/EXTENDED 上写标量，或反之） ⇒ `LZ_E_BAD_REF`
 *   · 对已失效句柄 ⇒ `LZ_E_BAD_REF`
 *   · 项类头写 `LZ2_TERM_NONE` ⇒ `LZ_E_BAD_REF`（"有头但值为空"自相矛盾）
 */
/* **OBJ-SCALAR32 (R263)**: the scalar heads are stored in **32 bits**.
 * `set` takes `uint64_t` but **refuses anything above 0xFFFFFFFF** with
 * `LZ_E_BAD_REF` -- an error, never a silent truncation. `get` returns
 * `uint64_t` zero-extended. The six heads are metadata, so 32 bits is ample;
 * the entry drops from 112 to 88 bytes. */

lz2_err lz2_obj_set_info_scalar(lz2_obj_pool *p, lz2_handle h, uint8_t bit,
                                uint64_t v);
lz2_err lz2_obj_get_info_scalar(const lz2_obj_pool *p, lz2_handle h, uint8_t bit,
                                uint64_t *out);
/* ★ **OBJ-INFO-ARENA**（R192，审核 #10 D7）**：项类头的值也必须**存在**。
 *
 * `[R190 审核实测]` 旧版没有 arena 参数 ⇒ **任何非 0 句柄**都能存。
 * 而一个悬空的 NAME 会让 `locate` 与**任何**名字都冲突（因为比较失败
 * 走了保守分支），而 `invariant` 看不见。
 *
 *   set：`a == NULL` ⇒ `INTERNAL`；`lz2_get(a, t) == NULL` ⇒ `BAD_REF`
 *   get：`a == NULL` ⇒ `INTERNAL`；存储的句柄已不存在 ⇒ `BAD_REF`
 *        （**不**当作“没有这个头”——那是两件事） */
lz2_err lz2_obj_set_info_term(const lz2_arena *a, lz2_obj_pool *p, lz2_handle h,
                              uint8_t bit, lz2_term t);
lz2_err lz2_obj_get_info_term(const lz2_arena *a, const lz2_obj_pool *p,
                              lz2_handle h, uint8_t bit, lz2_term *out);

/* ------------------------------------------------------------------ */
/* K-7.4：`locate` —— 重名冲突由**内核**裁决（R181）                    */
/* ------------------------------------------------------------------ */
/*
 * KERNEL.md §7.2 逐字：
 *
 *     K-7.4（RenameConflict）
 *           `locate` 在内核裁决重名冲突。
 *           这不属于"命名空间解析"（N4），属于判定。
 *
 * 语义：在活动对象里找 `NAME == name` 的**另一个**对象。
 *
 *   · `self` 是"发起改名的那个对象"（新建时传 `LZ2_HANDLE_NONE`）—— 它不算冲突。
 *   · 找到 ⇒ `LZ_OK`，`*out_conflict` = 冲突者句柄（非 0）。
 *   · 没找到 ⇒ `LZ_OK`，`*out_conflict == LZ2_HANDLE_NONE`。
 *   · `name == LZ2_TERM_NONE` ⇒ `LZ_E_BAD_REF` · `*out_conflict == NULL` ⇒ `LZ_E_INTERNAL`
 *   · 空对象层（`p == NULL`）⇒ `LZ_OK`且无冲突（不崩），
 *     **不需要 `a`**（R184：修前先判 `a == NULL` ⇒ 与本行矛盾）
 *
 * ## 不可判 ⇒ **按冲突计**（R184，安全方向）
 *
 * `lz2_struct_eq` 在**步数预算耗尽**时返回 0（"不等"，CONST-01）。
 * `[R183 审核 D5]` 本函数曾把那个 0 当成"确实不同"
 * ⇒ **超大的同名对象被静默放行**。那是危险方向。
 *
 * ⇒ 现在：先有界地数两侧的节点数。
 *   · 两侧都 ≤ `LZ2_OBJ_LOCATE_NODES` （= 8192）⇒ `struct_eq` 不可能耗尽
 *     ⇒ 它的 0 可以当"确实不同"。
 *   · 任一侧超过 ⇒ **按冲突报**（宁报错不给错）。
 *
 * `obj.h` 的契约因此多一条：**巨大的名字会被保守地当成冲突**。
 *
 * 为什么需要 `a`：名字是**项**，而项的结构相等需要 arena
 * （`lz2_struct_eq` 从 `term.h`，M0 —— 不引入新依赖）。
 * ⚠ 必须用**结构**相等而不是句柄相等：两个同名对象很可能
 *   拿着命名不同句柄的同一个名字（`[R178]` 刚经历过这个形态）。
 */
/* ★ **OBJ-SET-NAME（R233）**：写名字前**先问 `lz2_obj_locate`**。
 *
 * `lz2_obj_set_info_term` 不查重名 ⇒ 前端可以把同一个名字写到若干个对象上而
 * 永远不知道；而为此存在的 `LZ_E_OBJ_BAD_NAME`(66) 在全 `src/` 没有发射者。
 *
 *   · 冲突 ⇒ `LZ_E_OBJ_BAD_NAME`，**不写入**（不部分生效）
 *   · `name == LZ2_TERM_NONE` ⇒ `LZ_E_BAD_REF`；`a == NULL` ⇒ `LZ_E_INTERNAL`（由 `locate` 报）
 *   · `p == NULL` ⇒ `LZ_E_INTERNAL`
 *   · 它是**覆盖**语义（改名），不强制先清旧名；也不提供并发原子性 */
lz2_err lz2_obj_set_name(const lz2_arena *a, lz2_obj_pool *p, lz2_handle h,
                         lz2_term name);

lz2_err lz2_obj_locate(const lz2_arena *a, const lz2_obj_pool *p, lz2_term name,
                       lz2_handle self, lz2_handle *out_conflict);

/* ------------------------------------------------------------------ */
/* K-7.3：类型与实例二分（R182）                                */
/* ------------------------------------------------------------------ */
/*
 * KERNEL.md §7.2 逐字：
 *
 *     K-7.3（类型与实例二分）
 *             对象类型（如 def / theorem）是一个对象。
 *             实例（具体的某条声明）也是对象。
 *             二者由 `type_id` 区分，不由 kind 字符串区分。
 *
 * ⇒ 本实现**不引入 `kind` 字段**（那正是规格禁止的），而是：
 *
 *     type_id == LZ2_OBJ_TYPE_META  ⇒ 这是**一个对象类型**
 *     否则                          ⇒ 这是**一个实例**（它可以指向一个类型对象）
 *
 * `def` 与 `theorem` 两个**类型对象**的区别不在 `type_id` 上（它们同为 META），
 * 而在它们自己的**名字**上（K-7.2 的 NAME 头，R181 已实现）。
 * ⇒ 两条规则合起来完整表达了 K-7.3，而不需要"类型字符串"。
 *
 * ## 关系的管理
 *
 *   `lz2_obj_bind_instance(inst, type_obj)` 把两者绑定，并**对 type_obj 加一个引用**。
 *   ⇒ "实例活着 ⇒ 它的类型必定活着"，不靠口头约定。
 *   实例释放时自动减掉那个引用；最后一个实例死了之后类型才会死。
 *
 * ## 拒绝路径
 *
 *   · `type_obj` 不是**活**着的类型对象 ⇒ `LZ_E_BAD_REF`
 *   · `inst` 本身是类型对象 ⇒ `LZ_E_BAD_REF`（类型不做实例，否则二分歧义）
 *   · `inst == type_obj` ⇒ `LZ_E_BAD_REF`（自指）
 *   · 已绑定过 ⇒ `LZ_E_BAD_REF`（不静默改类）
 *   · 任一方已失效 ⇒ `LZ_E_BAD_REF`
 */
/* ★ **OBJ-TYPESPLIT**（R184 审核 D3/D4）**：`type_id` 的三种**保留含义必须分开**。
 *
 * `[R183 审核实测]` 三者曾经共用 `16`，于是：
 *   · `is_type(常量声明) == 1`            ⇐ 声明被当成对象类型
 *   · `bind_instance(I, 常量声明)` 被接受   ⇐ 声明可做类型
 *   · `resolve_const(声明)` 返回它的 **body**  ⇐ 声明与绑定不分
 *   · 删一个 `ty` 字段，Verdict 就从 YES 翻成 BAD_REF，而 `invariant` 说 OK
 *     （直接的 K-7.7 反例）
 *
 * ⇒ 三个**不同的**保留值，每个只表达一件事（P-51.4）：
 *
 *     META  16  对象**类型**（K-7.3：`def` / `theorem` 就是它们）
 *     BIND  17  `Const(c) ↔ Ind` 登记表的一条绑定
 *     DECL  18  常量**声明**（类型/体/可展开/高度）
 *
 * ⚠ `LZ2_OBJ_TYPE_MIN` 仍然是**层下界**（K-7.5）；三个保留值都 `>= MIN` ⇒ 都合法。 */
/* `locate` 的“小到可以相信 `struct_eq`”的节点上界（R184）。
 * 遵据 `struct_eq` 的步数预算（`cap * 8`，cap = 2048 ⇒ 16384），8192 留 2× 余量。 */
/* ★ **R190**：上限从 8192 降到 **1024**。
 * `[R189 审核 D1]` 旧值是假命题：`struct_eq` 不只在**步数**预算
 * （`cap*8 = 16384`）耗尽时返 0，它在**表压不进 2048 槽栈**时也返 0。
 * ⇒ 可信区上界必须**同时低于** 2048（槽栈）与 16384（步数）。
 * 1024 留 2× 余量，且 `node_count_bounded` 现在**递归计表元素**
 * ⇒ 两侧都 ≤ 1024 时，`struct_eq` 的步数与槽数都不可能超限。 */
/* ★★ **R709（审核 #708 的 D1）**：这个常量必须**从 `struct_eq` 的槽容量派生**。
 *
 * 旧写是硬编码 `1024u`，理由写着"两侧都 ≤ 1024 节点 ⇒ `struct_eq` 不可能耗尽预算"。
 * **那个理由是假的**：`struct_eq` 的待定对栈是 `LZ2_MAX_TERM_STR_CAP`（= 2×`LZ2_MAX_STRUCT_DEPTH`）。
 *
 * `[实测，审核 #708，cap=16]两条独立构造、结构相等、共同名字：
 *
 *     depth=255（size=511） ⇒ `struct_eq`=1 ⇒ `locate` 报冲突 ⇒ `set_name`=66（拒绝，**正确**）
 *     depth=256（size=513） ⇒ `struct_eq`=0（**槽栈耗尽**）⇒ `locate` 当成不同 ⇒ `set_name`=**0**（**重名被静默接受**）
 *     宽表同形：width=200 ⇒ 66；width=300 ⇒ **0**
 *
 * ⇒ "可信区"必须从槽容量派生，而且**留一个槽的余量**（根对先入栈）。定小了的方向是安全的：
 *   更多的名字会走"不可数 ⇒ 保守当冲突"的分支（**拒绝**，而不是静默接受）。
 *
 * ⚠ 本常量与 `node_count_bounded` 的 `limit` 参数同源；后者的栈容量也是 `LZ2_MAX_STRUCT_SIZE_MAX`。 */
#define LZ2_OBJ_LOCATE_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))
/* R709：常量与槽容量的关系必须在**编译期**成立 —— 否则 D1 会静默回来。
 * （用 `_Static_assert` 而不是 `#if`：后者无法求值强制转换。） */
_Static_assert((LZ2_MAX_TERM_STR_CAP) >= 2u,
               "LZ2_OBJ_LOCATE_NODES must leave at least one slot of headroom");

#define LZ2_OBJ_TYPE_META LZ2_OBJ_TYPE_MIN        /* 16 */
#define LZ2_OBJ_TYPE_BIND (LZ2_OBJ_TYPE_MIN + 1u) /* 17 */
#define LZ2_OBJ_TYPE_DECL (LZ2_OBJ_TYPE_MIN + 2u) /* 18 */

#define LZ2_OBJ_TYPE_KIND (LZ2_OBJ_TYPE_MIN + 3u) /* 19 -- OBJ-KIND (R266) */

/* ★ **OBJ-KIND（R266）：**kind 是对象**。来源 `design/kernel/OBJECT-MODEL.md` §16。
 *
 * D-12：两层语法。底座是 HARD-11（Sort/Var/Const/Pi/Lam/App/Ind/Construct/Case/Fix/LetIn，
 * 判据：内核的判定规则里对它取分支）；KIND-12 在**对象层**。
 * D-12.1 Q-b：加一个 kind **不需要改内核代码** —— 它只是注册一条 KindType 记录。
 *
 * D-13：九个字段，封闭。存储在条目的 `payload` 里打包为一个 u32：
 *
 *     bit 0      has_body       1 = 声明可以有体
 *     bit 1      sig_visible    1 = 体进入公开 sig-hash
 *     bit 2-3    delta_vis      {full, sig, sigv, none}
 *     bit 4-5    conv           {yes, sig_only, no}
 *     bit 6-7    prop           {yes, no, na}
 *     bit 8-9    down           {yes, no_kernel, no_all}
 *     bit 10     trust          0 = none, 1 = evidence
 *     bit 11     elim           0 = na, 1 = present（仅 inductive）
 *     bit 12-31  保留，**必须为 0**（否则 `register` 拒绝）
 *
 * D-13.2：`mod` **不在** KindType 里（它是实例的属性）；投影函数接两个参数。
 * D-14：没有 `sig_change` 字段；sig_visible 只影响 sig-hash 的**输入集合**。
 * D-15：`edge_visible` 是**边**的判据，不进类型。
 *
 * OM-17：注册五步，S-4 的五条交叉约束是**判据**（它们是新信息），
 * 违反就拒绝注册。OM-18：三个视图由**投影函数生成**，不存储。 */

typedef enum lz2_kind {
    LZ2_KIND_NONE = 0,
    LZ2_KIND_THEOREM = 1,
    LZ2_KIND_DEF = 2,
    LZ2_KIND_ABBREV = 3,
    LZ2_KIND_INDUCTIVE = 4,
    LZ2_KIND_CTOR = 5,
    LZ2_KIND_REC = 6,
    LZ2_KIND_ASSUME = 7,
    LZ2_KIND_PROB_MODEL = 8,
    LZ2_KIND_EXTERN = 9,
    LZ2_KIND_PROC = 10,
    LZ2_KIND_EFFECT = 11,
    LZ2_KIND_COEFFECT = 12,
    LZ2_KIND_COMPONENT = 13
} lz2_kind;
#define LZ2_KIND_COUNT 13u   /* 编号 1..12；13 = component，已超出 D-12 的 KIND-12，但**类型不拒绝** */
#define LZ2_KIND_LAST  LZ2_KIND_COMPONENT

typedef enum lz2_kind_delta_vis {
    LZ2_DVIS_FULL = 0, LZ2_DVIS_SIG = 1, LZ2_DVIS_SIGV = 2, LZ2_DVIS_NONE = 3
} lz2_kind_delta_vis;

typedef enum lz2_kind_conv {
    LZ2_KCONV_YES = 0, LZ2_KCONV_SIG_ONLY = 1, LZ2_KCONV_NO = 2
} lz2_kind_conv;

typedef enum lz2_kind_prop {
    LZ2_PROP_YES = 0, LZ2_PROP_NO = 1, LZ2_PROP_NA = 2
} lz2_kind_prop;

typedef enum lz2_kind_down {
    LZ2_DOWN_YES = 0, LZ2_DOWN_NO_KERNEL = 1, LZ2_DOWN_NO_ALL = 2
} lz2_kind_down;

typedef enum lz2_kind_trust {
    LZ2_TRUST_NONE = 0, LZ2_TRUST_EVIDENCE = 1
} lz2_kind_trust;

typedef enum lz2_kind_elim {
    LZ2_ELIM_NA = 0, LZ2_ELIM_PRESENT = 1
} lz2_kind_elim;

typedef struct lz2_kind_type {
    lz2_kind           k;
    int                has_body;      /* 0 / 1 */
    int                sig_visible;   /* 0 / 1 */
    lz2_kind_delta_vis delta_vis;
    lz2_kind_conv      conv;
    lz2_kind_prop      prop;
    lz2_kind_down      down;
    lz2_kind_trust     trust;
    lz2_kind_elim      elim;
} lz2_kind_type;

/* 注册（OM-17：域检查 + 五条交叉约束 + 重复/退役）。成功时 `*out` 是该 kind 对象的句柄。 */
/* ★ **OBJ-TWO-COUNTERS（R267）**：OBJECT-MODEL §4.4 / INV-OM-4 的**双计数**。
 *
 *     ref_count      被需要的根数 —— 对象因"被依赖"而活
 *     handle_count   未结束的 open 数（0..65535）—— 对象因"被寻址"而可访问
 *
 * 合法：ref>0 & handle=0（审计任务）、ref>0 & handle>0（正常）、二者皆 0（可回收）。
 * **非法：ref=0 & handle>0**（E-OM-ORPHAN-HANDLE）。`lz2_obj_unref` 在还有 open 时**拒绝**
 * 把 ref 降到 0，因此非法状态经 API **不可达**；`invariant` 仍然检查它（深度防御）。 */
lz2_err lz2_obj_open(lz2_obj_pool *p, lz2_handle h);
lz2_err lz2_obj_close(lz2_obj_pool *p, lz2_handle h);
uint32_t lz2_obj_handle_count(const lz2_obj_pool *p, lz2_handle h);

lz2_err lz2_obj_kind_register(lz2_obj_pool *p, const lz2_kind_type *kt, lz2_handle *out);
/* 按 kind 取（即 `find(k)`）。 */
lz2_err lz2_obj_kind_get(const lz2_obj_pool *p, lz2_kind k, lz2_kind_type *out);

/* 按句柄取（验类型与世代）。 */
lz2_err lz2_obj_kind_at(const lz2_obj_pool *p, lz2_handle h, lz2_kind_type *out);
/* ★ **OBJ-KIND-DEFAULTS（R276，OM-17.1）**：内核**自带**那十三条 KindType 记录。
 *
 * 三张"表"是它们的**投影**，由 `tools/gen_kind_views.py` 生成到
 * `design/kernel/generated/KIND-VIEWS.md`，并以 `--check` 做"删掉、重生、逐字节复原"的判据。
 * ⇒ 表与记录**不可能不同步**：不同步就是一次 diff。 */
lz2_err lz2_obj_kind_register_defaults(lz2_obj_pool *p);
uint32_t lz2_obj_kind_default_count(void);



/* OM-18 的三个投影：**由记录生成**，不存储。
 * D-13.2：它们是 (KindType, mod) 的函数，`mod` 取 {none, opaque, mod}。 */
typedef enum lz2_kind_mod { LZ2_MOD_NONE = 0, LZ2_MOD_OPAQUE = 1, LZ2_MOD_MOD = 2 } lz2_kind_mod;

typedef struct lz2_kind_row_341 {   /* §3.4.1 的五列 */
    lz2_kind_delta_vis delta_vis;
    lz2_kind_conv      conv;
    lz2_kind_prop      prop;
    lz2_kind_down      down;
    lz2_kind_trust     trust;
} lz2_kind_row_341;

/* ★ **R347（U-4 / OM-18）**：列名与语义按 §16.4 重建。映射在 `OBJ-V2` §15.7.1：
 *   `sig_change  := sig_visible`（mod 非 none 时归 0）
 *   `body_change := prop` —— **直接就是那个三值**，不是再派生一个 int。
 * 旧版把它写成 `{has_body, sig_visible}` ⇒ 不是 OM-18 的行。`has_body` 仍在**记录**里
 * （`lz2_kind_type.has_body`），它不属于这一行。 */
typedef struct lz2_kind_row_sig {
    int           sig_change;
    lz2_kind_prop body_change;
} lz2_kind_row_sig;

/* ★ **R347（U-4 / OM-18）**：`§8.2.2` 的三列。映射（§15.7.1）：
 *   `trusted_base := (trust == LZ2_TRUST_EVIDENCE)`   —— OM-18 逐字给出
 *   `assume_like  := (trust == LZ2_TRUST_NONE)`       —— 两值枚举的另一半
 *   `opaque_like  := (down != LZ2_DOWN_YES)`          —— 不向内核/所有人下沉 ⇒ 对观察者像 opaque */
typedef struct lz2_kind_row_trust {
    int assume_like;
    int opaque_like;
    int trusted_base;
} lz2_kind_row_trust;

void lz2_obj_kind_view_341(const lz2_kind_type *kt, lz2_kind_mod mod,
                           lz2_kind_row_341 *out);
void lz2_obj_kind_view_sig(const lz2_kind_type *kt, lz2_kind_mod mod,
                           lz2_kind_row_sig *out);
void lz2_obj_kind_view_trust(const lz2_kind_type *kt, lz2_kind_mod mod,
                             lz2_kind_row_trust *out);

/* ★ **OBJ-DECL-KIND（R269）**：`kind` 与 `mod` 是**声明**的属性（D-13.2）。
 *
 * 存储在 `flags`（条目不变）：bit0 TRANSPARENT，bit1-2 mod，bit3-6 kind，bit7 闭。
 * `set_kind` 要求该 kind **已注册**：—— kind 是对象，声明不得指向一个不存在的对象。
 * `decl_view_*` 是 OM-18 三个投影在**声明上**的取值：映射 (kind, mod) → 行。 */
lz2_err lz2_obj_set_decl_mod(lz2_obj_pool *p, uint32_t cid, lz2_kind_mod mod);
lz2_err lz2_obj_decl_mod(const lz2_obj_pool *p, uint32_t cid, lz2_kind_mod *out);
lz2_err lz2_obj_set_decl_kind(lz2_obj_pool *p, uint32_t cid, lz2_kind k);
lz2_err lz2_obj_decl_kind(const lz2_obj_pool *p, uint32_t cid, lz2_kind *out);
lz2_err lz2_obj_decl_view_341(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_341 *out);
lz2_err lz2_obj_decl_view_sig(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_sig *out);
lz2_err lz2_obj_decl_view_trust(const lz2_obj_pool *p, uint32_t cid, lz2_kind_row_trust *out);

/* 建一个**对象类型**（`type_id == LZ2_OBJ_TYPE_META`）。
 * 它的名字用 K-7.2 的 NAME 头表达（`set_info_term`）。 */
lz2_err lz2_obj_create_type(lz2_obj_pool *p, uint8_t info_mask, lz2_handle *out);

/* 把 `inst` 标为 `type_obj` 的实例（并对 `type_obj` 加一个引用）。 */
lz2_err lz2_obj_bind_instance(lz2_obj_pool *p, lz2_handle inst,
                               lz2_handle type_obj);

/* 三个查询。对无效句柄：`is_*` 返 0，`instance_type` 返 `BAD_REF`。 */
int      lz2_obj_is_type(const lz2_obj_pool *p, lz2_handle h);
/* OBJ-THREE-WAY (R196, audit #11): every LIVE handle is exactly one of three.
 *
 *   type (META)          is_type=1  is_instance=0  is_record=0
 *   instance (plain)     is_type=0  is_instance=1  is_record=0
 *   registry record      is_type=0  is_instance=0  is_record=1  (cid != 0)
 *   dead handle          all three 0
 *
 * Before this, a record and a dead handle were both (0,0) -> the classification
 * was incomplete at the observable level. */
/* ★ **命名澄清（R236）**：`lz2_obj_is_record` 问的是**"登记记录"**（`cid != 0`，BIND 也算），
 * **不是**"CIC 的 record 类型"。CIC 的记录字段属于 term 层（`Ind`/`Construct`/`Case`），
 * 对象层不提供也不应提供它们的读写。
 *
 * `lz2_obj_is_registry_record` 是同一个丼，名字正确。新代码用它。 */
int      lz2_obj_is_registry_record(const lz2_obj_pool *p, lz2_handle h);

int      lz2_obj_is_record(const lz2_obj_pool *p, lz2_handle h);
int      lz2_obj_is_instance(const lz2_obj_pool *p, lz2_handle h);
lz2_err  lz2_obj_instance_type(const lz2_obj_pool *p, lz2_handle h,
                               lz2_handle *out);

/* K-7.5 的纯函数判据（**不需要池** —— 它是类型编号的语法检查）。 */
int lz2_obj_layer_ok(uint32_t type_id);

/* 池的内部不变量自检（诊断用，不参与判定）。
 *
 *   `LZ_OK`        ⇒ 不变量成立
 *   `LZ_E_INTERNAL`⇒ 破坏（`used > cap` / 活动槽的 `refcount == 0` / 空闲槽的
 *                     `refcount != 0`）
 *
 * ⚠ 它**不**改变任何判定 —— 调用它是为了诊断，不是为了"通过检查后就能用"。 */
lz2_err lz2_obj_invariant(const lz2_obj_pool *p);


/* ★ **Stage E（R248）：对象表的序列化**。项的身份由调用者提供。
 *
 * 与 K-7A.2 "不引入序列化"的关系：那条禁令的理由是"声明绑定 `(arena 指针, gen)`"。
 * 本接口**不**序列化指针与 gen：项由 `term_id`/`term_of` 在两侧映射。
 * ⇒ 它不引入"跨进程的悬空项"，而是把**表**持久化 —— 这正是大项目需要的那一半。
 *
 * 外部不可信（R2）：`lz2_obj_load` 对每一个字段取证（魔数/版本/计数/cid 唯一/term id 可译/装得下）。
 * **错误后池处于未定义状态** ⇒ 调用者应重新 `lz2_obj_pool_init`。
 *
 * ## ★ **R687（审核 #680 的 D1 剩余半）**：两条以前**没写**的语义
 *
 *   1  **`epoch` 是信息，不是闸门。** 流里的 `epoch` 是源 arena 声明时的世代；载入不要求它相等
 *      （否则一个被复用过的源 arena 产的流永远装不进新进程）。载入条目一律盖章
 *      **载入侧 arena 的当前世代** —— 因为 `ty`/`payload`/`info_termv` 都是由 `term_of` 解析进**载入侧**
 *      arena 的项，那些项就属于它的当前世代。
 *   2  **`refcount` 不随流传输。** 条目的 `refcount`（以及 handle 计数）不在流里；载入后
 *      **每一条声明持有 1 个引用**。源端 `refcount = 3` 的条目载回来就是 1。
 *      理由：handle 本身不被序列化，把 `refcount > 1` 还原成一个没有对应 handle 的计数
 *      会造出 `invariant` 无法解释的形状。需要多重引用的调用者应在载入后自行 `ref`。 */
/* The stream is **version 4** (R684: `ty`/`payload` now travel as `term_id`s instead of arena
 * handles -- before that a load into another arena silently bound the WRONG terms, which is the one
 * thing this interface promises not to do). Version 3 (R352) added `retired_mask`; R263 narrowed the
 * scalar heads to 32 bits (one u32 each instead of two). **A stream of any other version is rejected
 * by the version check rather than misread** -- so a v3 stream is refused, not silently re-interpreted
 * (the caller must re-save with the current build). */
typedef struct lz2_obj_io {
    int (*write)(void *ctx, const void *buf, size_t n);   /* 返回写入字节数 */
    int (*read)(void *ctx, void *buf, size_t n);         /* 返回读出字节数 */
    int (*term_id)(void *ctx, lz2_term t, uint32_t *out_id);  /* 0 = 成功，id 非 0 */
    int (*term_of)(void *ctx, uint32_t id, lz2_term *out);    /* 0 = 成功 */
    const lz2_arena *arena;   /* 仅 `load` 用：校验 term_of 返回的项存在 */
    void *ctx;
} lz2_obj_io;

/* ★ **R337（U-9 / INV-OM-5 / OM-4.1a）**：对象表的**只读转储**。
 *
 * 存在的理由：`INV-OM-5` 要求"两个计数的差异可被报告"，而实现里只有**单对象查询**
 * （`lz2_obj_refcount` / `lz2_obj_handle_count`）—— 没有一个面能回答"整张表现在长什么样"。
 *
 * 它不改任何东西（`const` 池 + 回调）、不分配；`anomalous` 是**深度防御**的报告位
 * （`refcount == 0 ∧ handle_count > 0`）—— 该状态经 API 不可达，但一个转储面不应假装它不存在。 */
typedef struct lz2_obj_survey_rec {
    uint32_t slot;          /* 1-based slot index */
    uint32_t cid;           /* 0 = 无 cid */
    uint32_t type_id;
    uint32_t refcount;
    uint32_t handle_count;
    uint32_t meta;
    uint8_t  info_mask;
    uint8_t  flags;
    int      anomalous;     /* 1 = refcount==0 && handle_count>0 */
} lz2_obj_survey_rec;

typedef void (*lz2_obj_survey_cb)(void *ctx, const lz2_obj_survey_rec *rec);

/* 返回 LZ_OK；`*out_live`/…可为 NULL。遍历每个**活**槽（不包含空闲槽 / 墓碑）。 */
lz2_err lz2_obj_survey(const lz2_obj_pool *p, lz2_obj_survey_cb cb, void *ctx,
                       uint32_t *out_live, uint32_t *out_anomalies);

lz2_err lz2_obj_save(const lz2_obj_pool *p, const lz2_obj_io *io);
lz2_err lz2_obj_load(lz2_obj_pool *p, const lz2_obj_io *io);

#endif /* LZ2_OBJ_H */
