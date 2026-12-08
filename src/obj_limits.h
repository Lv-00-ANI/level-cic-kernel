/* obj_limits.h - 对象系统**位数与容量的唯一权威**（R737，现代化第 1 步）
 *
 * ============================================================================
 * 这份文件为什么存在
 * ============================================================================
 *
 * 现代化审计（`design/kernel/OBJ-MODERNIZATION.md` §2）实测：对象系统的四个上限
 * 分散在 **5 处、3 套约定**里，**没有一处互相校验**：
 *
 *     obj.h:81            #define LZ2_OBJ_MAX_CAP 0xFFFFF      <-- 20 位
 *     obj.c h_make        (gen & 0xFFFu) << 12 | idx & 0xFFFFF  <-- 12 + 20 位
 *     obj.c struct        uint16_t gen;                          <-- 字段 16 位、语义 12 位
 *     obj.h:478           标量头 uint64_t，但拒绝 > 0xFFFFFFFF    <-- 声明 64、实际 32
 *     obj.h info_mask     uint8_t，8 位封闭集
 *
 * 本弧线已三次证明："两处约定必须一致"只要靠人记得，最终都会分叉
 * （`name_hash` 的清理表 / `node_count` 的两份实现 / conv 的可信区常量）。
 *
 * ============================================================================
 * 当前阶段：**只定义、不接管**
 * ============================================================================
 *
 * 本文件此刻**不改变任何行为**，也没有任何模块 include 它。它做两件事：
 *
 *   ① 把"现代化之后应该是什么"写成可判的常量（下面那块）
 *   ② 让 `tools/check_obj_limits.py` 能拿它当**基准**，去量现有代码里的字面量
 *      是否与它一致 —— 不一致就红（现在必然红，因为两者本来就不同）
 *
 * 为什么先这样：`obj.c` / `obj.h` 此刻带着另一会话未提交的改动。
 * 硬改那两个文件会和它冲突；而"定义 + 判据"是**零侵入**的，且是后面每一项的公共前置。
 * 等树静下来，第二步才是让 `obj.c` 的 `h_make` / 退役阈值 / `MAX_CAP` **派生自**这里。
 *
 * ============================================================================
 * 为什么是 8 + 24 而不是 12 + 20
 * ============================================================================
 *
 * 句柄保持 **32 位**（不变宽），但位怎么分是自由参数。两套分法的取舍：
 *
 *     (gen:12)+(idx:20)   槽数上限 1,048,575      每槽可复用 4096 次
 *     (gen: 8)+(idx:24)   槽数上限 **16,777,216** 每槽可复用 **256** 次    ← 本文件采用
 *
 * 判据是**哪个维度更紧**：
 *   · 现代通用语言的对象数是百万到亿级 ⇒ 槽数是**硬墙**，必须放大
 *   · 每槽 256 次复用对"编译期对象"够用（一个常量的槽被换手 256 次已很极端）；
 *     而总周转 = 256 × 1.6e7 = **4.3e9**，比 12+20 的 4.3e9 **相同**（不是巧合：
 *     `2^32` 的周转总量在两种分法下一样，**换的只是"宽而浅"还是"窄而深"**）
 *   ⇒ 既然总周转不变，就该把位给更紧的那个维度：**槽数**。
 *
 * ⚠ 若将来要"又宽又深"，唯一出路是句柄加宽到 64 位。那是另一件事（会改 ABI），
 *   本文件写下这个边界，而不是假装已经解决。
 */
#ifndef LZ2_OBJ_LIMITS_H
#define LZ2_OBJ_LIMITS_H

#include <stdint.h>

/* ---- 句柄：32 位 = 世代 + 槽号 ---------------------------------------- */
#define LZ2_OBJ_HANDLE_BITS 32u
#define LZ2_OBJ_GEN_BITS     8u
#define LZ2_OBJ_IDX_BITS    (LZ2_OBJ_HANDLE_BITS - LZ2_OBJ_GEN_BITS)   /* 24 */

#define LZ2_OBJ_GEN_MAX     ((uint32_t)((1u << LZ2_OBJ_GEN_BITS) - 1u))       /* 255 */
#define LZ2_OBJ_IDX_MAX     ((uint32_t)((1u << LZ2_OBJ_IDX_BITS) - 1u))       /* 16,777,215 */

/* 槽数上限。句柄里 idx 存的是 (槽号+1)，故最大槽数 == IDX_MAX（不是 IDX_MAX+1）。 */
#define LZ2_OBJ_MAX_CAP     ((uint32_t)(1u << LZ2_OBJ_IDX_BITS))             /* 16,777,216 */

/* 一个槽在退役前可被复用的次数 = 世代空间的**大小**（gen 从 0 走到 GEN_MAX 都算可用，
 * 走满后再 +1 才退役）⇒ 是 `GEN_MAX + 1`，不是 `GEN_MAX`。
 *
 * ⚠ `[实测，R739]` 第一版写成了 `LZ2_OBJ_GEN_MAX`（255），而 `test_obj_recycle` 实测到
 * **256** 次才退役 —— 判据立刻抓出了这个差一。这就是"判据比推导可靠"的现场：
 * 若没有那条测试，255 这个错值会被沿用下去，并在每次容量估算里少算 0.4%。 */
#define LZ2_OBJ_REUSE_PER_SLOT ((uint64_t)LZ2_OBJ_GEN_MAX + 1u)

/* 池的**总周转**（create/unref 的次数上限）= 槽数 × 每槽复用次数。 */
#define LZ2_OBJ_CHURN_CAP   ((uint64_t)LZ2_OBJ_MAX_CAP * LZ2_OBJ_REUSE_PER_SLOT)

/* ---- 其它同类上限 ------------------------------------------------------ */
#define LZ2_OBJ_INFO_BITS    8u    /* 可选头位宽（info_mask）；见 §6 第 6 项 */
#define LZ2_OBJ_INFO_MAX     ((uint32_t)((1u << LZ2_OBJ_INFO_BITS) - 1u))

/* 标量头的**真实**上界。当前实现声明 uint64_t 却拒绝 > 0xFFFFFFFF
 * （obj.h:478）—— 那是"声明一个能力、实际不给"。现代化第 5 项要把它对齐；
 * 在那之前，本常量记录**契约应有的值**，判据用它来报"两者不一致"。 */
#define LZ2_OBJ_SCALAR_BITS  64u

/* ---- 编译期自守（这几条是免费的一致性，不依赖任何门禁）---------------- */
_Static_assert(LZ2_OBJ_GEN_BITS + LZ2_OBJ_IDX_BITS == LZ2_OBJ_HANDLE_BITS,
               "gen and idx bits must exactly fill the handle");
_Static_assert(LZ2_OBJ_HANDLE_BITS == 32u,
               "the handle is 32-bit by contract; widening it is an ABI change");
_Static_assert(LZ2_OBJ_MAX_CAP == (1u << LZ2_OBJ_IDX_BITS),
               "MAX_CAP must be exactly the idx space (one handle value per slot)");
_Static_assert(LZ2_OBJ_INFO_BITS <= 16u,
               "info_mask is carried in a uint8_t today; >16 needs a wider field first");
_Static_assert(LZ2_OBJ_GEN_BITS >= 4u,
               "a generation space smaller than 16 makes slot reuse detectable only rarely");

#endif /* LZ2_OBJ_LIMITS_H */
