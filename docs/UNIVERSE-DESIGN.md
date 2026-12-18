# 宇宙层级表达式与宇宙多态：内核设计草案

> 状态：设计稿，只描述目标表示、接口与迁移。**本文件不修改任何 `.c` / `.h`，也不表示当前内核已经实现下述能力。**
> 范围：`level-cic-kernel` 的层级值、`Sort` / `Const` / `Ind` 的存储、归一化与等价、环境实例化、判定规则和迁移判据。
> 非目标：前端层级求解、隐式参数展开、宏、unification。内核只认证已给出的层级表达式。

---

## 0. 结论摘要（ADR 速览）

| 编号 | 决策 | 拒绝的方案 | 主要理由 |
|---|---|---|---|
| D1 | `lz2_lvl` 扩为 **64 位值类型**：低 32 位可放完整具体层级，高 32 位作标签；非具体层级是 **arena 内的句柄** | 32 位 tagged、纯句柄表、结构体按值 | 必须同时保留 `0..0xFFFFFFFF` 旧具体层级和 `param/`max/imax；32 位无法同时做到。 |
| D2 | 层级 DAG 与层级实参表是 arena 的**独立区域**，不放进 term 节点；`Sort` 仍 20 字节，只用 `flags` 区分具体/句柄 | 改 `Sort.a` 的语义、把层级塞进 term side table | 旧 `Sort.a` 直接存具体层级；新增一位标志即可无损兼容。 |
| D3 | 参数用**声明内序号**（0-based），内核不用 universe 参数名做等价；名字只作为前端元数据 | 在层级节点中存 Name/哈希 | 避免 name intern、跨 arena 名字身份和名字哈希影响内核判定。 |
| D4 | 归一化使用 Lean4Lean / Géran 的规范形；等价和偏序都在**调用者提供的 workspace** 中完成，`YES/NO/INC` 三值返回 | 分配在 arena、全局缓存、失败即 NO、只做语法比较 | 无 `malloc`、无全局状态；资源不足必须走 INC，不能产生假 NO。 |
| D5 | `Const` 用 `flags + b` 指向 **level 实参表**；`get_type` / `get_body` 仍返回**模板**，环境新增 `get_level_arity`，内核统一做实例化 | 让环境各自做替换；把实参追加为 `App` | 实例化只有一份实现；不改变 `Const` 的 20 字节。 |
| D6 | `Ind` / 构造子的 universe 参数放**环境声明**；`Ind` 节点保持模板，跨宇宙引用通过带实参的 `Const` | 给 `Ind` 加第五个字段或新 side table | `Ind` 的四个字段已满；归纳和构造子本来就共享 levelParams。 |

---

## 1. 现状与必须保持的约束

当前表示在 `src/level.h` / `src/level.c`：

```c
typedef unsigned int lz2_lvl;          /* 0 = Prop, n+1 = Type n */
#define LZ2_LVL_MAX 0xFFFFFFFFu
```

`Sort` 的 `a` 直接存这个数（`src/term.c:490-505`），`Const` 只有一个 `a = obj`（`src/term.c:981-984`）。因此：

* `lz2_level_succ` 能报告具体溢出，`lz2_level_of_pi` 用 `cod == 0` 分支和 `max` 实现两个具体分支；
* `lz2_level_equiv` / `geq` / `normalize` 都直接比数；
* `conv.c` 的 Sort 分支只比较 `nt->a == nu->a` 的数值等价；
* `infer.c`、`posjudge.c`、`name_eval.c`、`obj.c` 中有多处把 `.a` 当层级读；
* `lz2_level_succ` 是唯一做 `+1` 的入口，且溢出必须变成 INC/CUT_LEVEL，不能回绕。

改造必须保留：

1. **具体层级行为不变**：尤其 `0 = Prop`、`Type 0 = 1`、Π 的两个分支、`0xFFFFFFFF` 后继溢出。
2. **term 节点 20 字节不变**，节点字段仍只由构造器写一次；`Sort` 的 `b/c/d` 约定不变。
3. **无 `malloc`、无全局可变状态**；arena 由调用者给出，容量不足必须显式失败。
4. 现有 `lz2_*` 具体层级 API 与现有判据（包括 `tests/test_level.c`、`tests/test_api_residual.c`）继续可编译、通过。
5. `lz2_struct_eq` 仍然是**结构**相等；定义等价只由 `conv` 的层级判定负责。

当前需审计的层级触点（见第 6 节迁移表）：`infer.c`（Pi、Sort、arity、join、`n->a`）、`conv.c`（Sort、Const）、`whnf.c`（δ）、`term.c`（构造、访问、结构相等、不变量）、`name_eval.c`、`posjudge.c`、`rewrite.c`、`subst.c`、`obj.c`（name hash）。

---

## 2. D1：层级值表示

### 2.1 备选比较

| 方案 | 具体层级范围 | 表达式 | 节点内存储 | 结论 |
|---|---|---|---|---|
| 32 位 tagged（例如高 2 位标签） | 损失，最多 30 至 31 位 | 可 | 32 位 | 破坏 `LZ2_LVL_MAX` 和溢出判据；拒绝 |
| 全部层级都是 32 位句柄 | 由表决定 | 可 | 32 位 | 每个 `Sort 0` 也要查表；旧 API 需要 arena；拒绝 |
| 结构体按值（tag + 两个指针/句柄） | 可 | 可 | 至少 12–16 字节，节点放不下 | 复制成本高；拒绝 |
| **64 位值：具体立即数 + 句柄标签** | **完整 32 位** | **可** | `Sort` 里仍是 32 位 | **采用** |

### 2.2 字节布局与不变量

```c
typedef uint64_t lz2_lvl;

#define LZ2_LVL_TAG_SHIFT       32u
#define LZ2_LVL_HANDLE_TAG      ((lz2_lvl)1u << 32u)
#define LZ2_LVL_CONCRETE_MAX    ((lz2_lvl)0xFFFFFFFFu)

/* 不变量：合法值只有两种形状 */
/* 1) 具体：(v >> 32) == 0，且 v <= LZ2_LVL_CONCRETE_MAX
   2) 句柄：(v >> 32) == 1，低 32 位是 1-based 的层级节点句柄 */

#define LZ2_LVL_IS_CONCRETE(v)  (((v) >> 32u) == 0u)
#define LZ2_LVL_IS_HANDLE(v)    (((v) >> 32u) == 1u)
#define LZ2_LVL_HANDLE(v)       ((uint32_t)((v) & 0xFFFFFFFFu))
```

`LZ2_LVL_MAX` 仍是 `0xFFFFFFFFu`，含义仍是“可表示的具体层级上界”；`LZ2_LVL_TYPE0` 仍是 `1`。

**为什么句柄从 bit 32 开始而不是 bit 63：** 这样低位 32 位始终是完整的具体数；高 32 位可以以后再扩展标签值（2、3……），不占用具体数空间。`lz2_lvl` 从 `unsigned int` 变成 `uint64_t` 是源级 ABI 变化，但旧测试里的 `0u`、`1u`、`LZ2_LVL_MAX` 仍可直接传入；比较和 `printf` 中按 `%u` 的地方需要迁移（不能静默截断）。

层级节点的种类与原语：

```c
typedef enum {
    LZ2_LV_ZERO = 0,   /* 也可只用具体 0；保留给显式构造 */
    LZ2_LV_PARAM,      /* a = 参数序号 */
    LZ2_LV_SUCC,       /* a = 基，b = 后继计数（具体） */
    LZ2_LV_MAX,        /* a, b 是 lz2_lvl */
    LZ2_LV_IMAX,       /* a, b 是 lz2_lvl */
    LZ2_LV_TAG_COUNT
} lz2_lv_tag;
```

节点字段必须能存两个完整的 `lz2_lvl`，因此层级节点约 24 字节；这只影响层级表，不影响 term 节点。层级节点创建后不可变，句柄 1-based、0 保留给无效。

### 2.3 溢出语义

保留原有“具体层级上界”比无界整数更符合当前内核的判定边界，也使 `test_level.c` 的三条溢出断言保持不变：

* 具体层级及其规范化后的常数部分必须在 `[0, LZ2_LVL_MAX]`。
* 具体 `succ(MAX)`、两个具体偏移相加超过 `MAX`，返回新的 `LZ2_E_LEVEL_OVERFLOW`（或调用者的 `INC + LZ2_CUT_LEVEL`）；**不得回绕**。
* 含参数的表达式允许存在，因为其具体值依赖实例化。例如 `succ u` 合法；当环境将 `u` 实例化为 `MAX` 时，实例化/归一化才报告溢出，判定给 `INC(LZ2_CUT_LEVEL)`。不能在不知道 `u` 时凭空拒绝整个参数化表达式。
* 若新 API 算出的规范形已经是具体 `MAX`，再求后继必须在规范形上发现并报溢出，不能只看语法头。
* 新 API 需要一个可命名的错误码 `LZ2_E_LEVEL_OVERFLOW`（建议紧跟 `LZ2_E_STUCK = 32`，取 33）；它必须同时实现 `lz2_err_name` 和所有错误 switch 的覆盖。旧 `lz2_level_succ(l, &ok)` 契约不变：`ok = 0` 表示无法表示，返回 0。

句柄数量、偏移计数受 32 位容量限制；节点表满返回 `LZ_E_ARENA_FULL`，这属于资源不足，不是语义上的层级溢出。

---

## 3. D2：存储、arena 与 term 节点

### 3.1 头文件分层，避免两个 `lz2_level` 定义

现状 `term.h` 有 `lz2_level`，`level.h` 有 `lz2_lvl`，两套 `unsigned int`。改造后只保留一个值类型：

* 新增 `src/level_rep.h`：只定义 `lz2_lvl`、标签宏、`lz2_lscope`（值类型，不依赖 term）。
* `term.h` 包含 `level_rep.h`，定义 `Sort` / `Const` / level side table 的构造与访问 API；`lz2_level` 作为 `lz2_lvl` 的兼容 typedef 保留，避免旧源码立即断编译。
* `level.h` 包含 `term.h`，定义层级表达式 API、归一化 API、判定 API。
* `level.c` 只实现层级值、构造器和归一化；`term.c` 只实现 arena 分配、term 构造与访问；新旧函数不得互相复制层级算术。

这样 `term.h` 不需要包含 `theta.h`，`level.h` 也不会与 `term.h` 形成环。

### 3.2 level arena 与表

`lz2_arena` 增加独立区域，仍在同一块调用者缓冲区里：

```c
struct lz2_lnode {        /* 24 字节 */
    uint8_t  tag;
    uint8_t  flags;
    uint16_t reserved;
    uint32_t hash;        /* 0 = 未算；可省略 */
    lz2_lvl  a;
    lz2_lvl  b;
};

struct lz2_lvlist {       /* 16 字节，1-based 链表节点 */
    uint64_t level;
    uint32_t next;
    uint32_t reserved;
};
```

新增字段（公开结构，因为 arena 本来就不是不透明类型）：

```c
struct lz2_lnode  *levels;      uint32_t nlevels,  level_cap;
struct lz2_lvlist *lvls;        uint32_t nlvls,    lvl_cap;
```

推荐布局仍是“所有持久区都从缓冲区的高端向下、互不重叠”：

```
[ level 节点区 ][ level 实参链表区 ][ 原 tbl 表区 ][ term 区 ]
```

旧 `lz2_arena_init(a, buf, cap, term_cap)` 原样保留：`level_cap = lvl_cap = 0`，即该 arena 只能存具体层级；这是兼容模式。新入口：

```c
lz2_err lz2_arena_init_ex(lz2_arena *a, void *buf, size_t cap,
                          lz2_term term_cap,
                          uint32_t level_cap, uint32_t lvl_cap);
size_t  LZ2_ARENA_MIN_EX(lz2_term term_cap,
                         uint32_t level_cap, uint32_t lvl_cap);
```

旧 `LZ2_ARENA_MIN` 不改变；旧测试用旧 init 仍按具体层级跑。需要宇宙多态的调用者必须显式给 level 区，不能因为“缓冲区还剩一点”就偷偷使用未声明的容量。

`lz2_arena_rewind` 目前只回退 term 与 tbl。新增：

```c
typedef struct lz2_arena_mark {
    lz2_term nterms; uint32_t ntbl;
    uint32_t nlevels; uint32_t nlvls;
} lz2_arena_mark;

void lz2_arena_mark(const lz2_arena *a, lz2_arena_mark *m);
void lz2_arena_rewind_ex(lz2_arena *a, lz2_arena_mark m);
```

层级节点不回收引用计数；回退只允许用于“这一段产生的层级没有被任何已发布 term 引用”的封闭检查过程（与现有 rewind 的所有权契约相同）。

### 3.3 `Sort` 仍是 20 字节

`Sort` 的存储约定扩展为：

| 字段 | 具体层级 | 符号层级 |
|---|---|---|
| `flags` | 不含 `LZ2_F_SORT_LVL` | 含 `LZ2_F_SORT_LVL` |
| `a` | 具体层级低 32 位 | level 节点句柄 |
| `b,c,d` | 全 0 | 全 0 |

新增 flag 位：

```c
LZ2_F_HDR       = 1u,   /* 既有：Ind/Construct/Case/Fix 表头 */
LZ2_F_SORT_LVL  = 2u,   /* Sort：a 是 level 句柄 */
LZ2_F_CONST_LVLS = 4u   /* Const：b 是 level 实参链表头 */
```

`LZ2_F_SORT_LVL` 只允许出现在 `Sort`；`LZ2_F_CONST_LVLS` 只允许出现在 `Const`；它们不能和 `LZ2_F_HDR` 混用。`lz2_arena_invariant` 要新增检查：

* `Sort`：`b == c == d == 0`；若置位则 `a` 是 `[1, nlevels]` 的层级句柄，否则 `a <= LZ2_LVL_MAX`；
* `Const`：`b` 若被解释为实参链表头，必须在 `[0, nlvls]`；链表链无环、长度可数；
* `Level` 节点：`tag < LZ2_LV_TAG_COUNT`；`SUCC` 的计数不得超过 `MAX`，依赖子节点必须合法；
* 所有层级节点的孩子句柄必须小于等于当前 `nlevels`，禁止前向/越界引用。

`Sort` 的字段访问改为：

```c
lz2_lvl lz2_sort_level(const lz2_arena *a, lz2_term t);      /* 具体或 tagged 句柄 */
lz2_err lz2_try_sort_level(const lz2_arena *a, lz2_term t, lz2_lvl *out);
lz2_err lz2_sort_scoped(lz2_arena *a, lz2_lscope sc, lz2_lvl l, lz2_term *out);
```

旧 `lz2_sort(a, l, &out)` 保留，写入具体或已有句柄；没有 scope 参数的版本不校验参数序号。需要进入当前声明作用域的构造走 `lz2_sort_scoped`。

### 3.4 作用域和参数

```c
typedef struct lz2_lscope { uint32_t n_params; } lz2_lscope;
```

`param i` 的 `i` 是**当前声明/上下文内**的 0-based 层级参数序号，不是 term 的 de Bruijn 索引。不变量：

* `Sort` / 层级表达式中的 `i < sc.n_params`；
* 同一 `sc` 下才比较层级；比较两个不同作用域的层级前，必须先实例化，API 不隐式重命名；
* 闭合项的 `n_params == 0`；常量类型/体是模板，模板的参数序号就是其声明的 levelParams 顺序；
* 内核不把名字放进层级节点。对象层/环境可以保留名字用于显示和前端，但不参与 `normalize`、`equiv`、`hash` 的语义。

这避免引入全局 Name 表，也让层级哈希和跨 arena 复制稳定。

### 3.5 结构相等、名字哈希与复制

* `lz2_struct_eq` / `lz2_struct_eq_slow` 的 `Sort` 分支不能只比 `a`：必须比较 `flags` 的“具体/句柄”状态，再比具体数或层级句柄所指数值结构。结构相等仍是**语法结构**相等；两个句柄即使指向定义等价的层级，也不因此变成结构相等。若层级结构比较超出栈预算，走现有 `EQ_UND` / `decided` 机制，不能返回假“相等”。
* `Const` 结构相等必须比较对象号、是否有实参以及实参逐个的结构；未提供实参的旧 `Const` 和显式空表可以是结构不同，是否定义等价由 `conv` 结合环境 arity 决定。
* `obj_name_hash` 的 `LZ2_T_SORT` 分支改为“具体数或层级结构哈希”；`Const` 分支加入实参表哈希。约束是：**结构相等 ⇒ 哈希相等**。哈希不得使用层级句柄的数值作为结构身份（否则两次构造的相同树哈希不同）。参数只按序号哈希；这正是不在层级中存名字的好处。预算不足时沿用 `name_hash = 0` 的“不可哈希、跳过桶”路径，不能把不可哈希当成重名。
* `rewrite.c`、`subst.c`、`name_eval.c`、`infer.c`、`conv.c` 中任何用 `n->a` 直接读取 `Sort` 的地方都必须改用 `lz2_sort_level` 后调用 `lz2_sort` / `lz2_sort_scoped` 重建；不得复制原始 32 位字段。`infer.c:3849` 和 `conv.c:887` 是当前明确的反例。
* 跨 arena 克隆必须复制 level 节点区和实参链表区。建议把克隆收回到内核：

```c
lz2_err lz2_arena_clone(lz2_arena *dst, void *buf, size_t cap,
                        const lz2_arena *src);
```

`kf_arena_clone` 改为调用它。层级句柄只是索引、节点内没有指针，因此整块内存复制后句柄仍有效；但只复制 term/tbl 的旧克隆会得到悬空层级句柄，必须视为实现缺陷。`lz2_obj_pool_clone` 不需要理解层级节点；对象池若引用 cloned arena 的 term，term 的层级句柄在新 arena 中保持同一索引。`gen` 由目标 arena 的初始化重新发布，不复制源生成号。

---

## 4. D4：归一化、等价与偏序

### 4.1 规范形选择

采用 Lean4Lean `Level.lean` 的算法（Géran 规范形）：

* 语义原语是 `zero`、`param`、`succ`、`max`、`imax`；
* 规范形把层级看作“条件集 → 常数/参数偏移”的映射，再做 subsumption；
* 参数只按声明内序号排序，因此不需要 `Ord Name`；
* 重新物化时按 `lexChain` 选择确定性的 `imax` 链，保证相同规范形得到相同表达式。

这比只做 `max` 交换/结合的语法归一化强：它可以判定诸如

```
max u (succ u) ≡ succ u
imax u 0 ≡ 0
imax u (succ v) ≡ max u (succ v)
max (imax u v) (imax u w) ≡ imax u (max v w)
```

这类具体层级中不出现的等式。

### 4.2 无动态分配的数据结构

公共 API 需要调用者提供 workspace；workspace 是普通字节缓冲区，内部只用偏移和数组，不产生全局状态：

```c
typedef struct lz2_lvl_ws {
    unsigned char *mem;
    size_t cap;
    size_t used;
} lz2_lvl_ws;

lz2_err lz2_lvl_ws_init(lz2_lvl_ws *ws, void *buf, size_t cap);
```

内部（不公开）用以下视图表示 Géran 的对象；指针只活在一次调用内：

```c
typedef struct { uint32_t param, offset; } lz2_norm_var;
typedef struct lz2_norm_entry {
    uint32_t key_off, key_len;       /* 条件集：排序后的 param 序号数组 */
    uint32_t const_;                 /* 常数部分 */
    uint32_t var_off, var_len;       /* lz2_norm_var 数组 */
} lz2_norm_entry;
typedef struct {
    lz2_norm_entry *e;               /* 按条件集字典序排序 */
    uint32_t n, cap;
    uint32_t *key_pool;
    lz2_norm_var *var_pool;
} lz2_norm_map;
```

`lz2_norm_map` 对应 Lean4Lean 的 `NormLevel`；树的中间态只需 `const/var/child` 三个数组，`child` 是 `(param, tree 索引)`。所有增长都从 `ws` 的 bump 区取；失败返回 `LZ_E_ARENA_FULL`，由判定层映射为 `LZ2_V_INC` + `LZ2_CUT_RESOURCE`。

### 4.3 算法步骤

对外只暴露“归一化/判定”，内部按以下顺序执行：

1. **快路径一：纯具体**。若两边都是具体值，直接用整数计算；`succ` 溢出检查；`imax(u,v)` 仅在具体时化简（`v == 0 → 0`，否则 `max`）。不创建层级节点。
2. **快路径二：无 `imax` 的平坦层级**（Lean4Lean 的 `flatAux`）。遍历语法树，累计一个常数 `K` 与每个参数的最大偏移 `k_i`；把结果按参数序号排序，物化为
   `max(K, max_i succ^{k_i} param_i)`。这是实际系统中绝大多数层级，避免建 map 和 subsumption。
3. **一般路径：有 `imax`**。按 `NormLevel.normalizeAux` 的规则递归（用显式工作栈，不使用 C 递归）把 `imax u 0`、`imax u (succ v)`、`imax u (max v w)` 等消去并加入“条件集”条目；然后执行 `subsumption`/`minimize`。这些规则与 Lean4Lean `Normalize.normalize` 的 Case 一一对应。
4. **比较**：
   * 等价：两个规范 map 的条目和容器的参数偏移逐项相等；
   * `u ≤ v`：按 Lean4Lean 的 `NormLevel.le` 检查 `u` 的每个子层都能被 `v` 的某个子层支配；不要用具体数值的 `<` 代替；
   * 只有具体值才走数值比较。
5. **物化**：`lz2_level_normalize_ex` 需要返回层级值时，用 `toTree` + `lexChain` 确定性重建 `max`/`imax`/`succ`/`param`，再经智能构造器写入 level 节点。`equiv/leq` 不物化，避免 conv 把临时节点留在 arena。

浅层归纳可直接复用内存，但只有在证明递归顺序与构造顺序一致时才能复用；这里选择显式栈，避免“先写栈再 push 子节点”的经典越序 bug。

### 4.4 接口、三值与 conv

```c
/* 只需 workspace；不写 arena 节点 */
lz2_err lz2_level_equiv_ex(const lz2_arena *a, lz2_lvl_ws *ws,
                           lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                           lz2_verdict *out);
lz2_err lz2_level_leq_ex(const lz2_arena *a, lz2_lvl_ws *ws,
                         lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                         lz2_verdict *out);

/* 写 level 节点；可能 ARENA_FULL */
lz2_err lz2_level_normalize_ex(lz2_arena *a, lz2_lvl_ws *ws,
                               lz2_lscope sc, lz2_lvl l, lz2_lvl *out);

/* 兼容具体层级的旧接口，保留原签名与语义 */
lz2_lvl lz2_level_normalize(lz2_lvl l);
int     lz2_level_equiv(lz2_lvl u, lz2_lvl v);
int     lz2_level_geq(lz2_lvl u, lz2_lvl v);
```

旧三个函数只对**具体层级**保证语义；传入符号句柄时不得假装已经归一化。它们的调用点应逐步迁到 `_ex`，`conv` 禁止继续调旧 `equiv`。

三值规则：

* `LZ2_V_YES`：规范形证明等价/≤；
* `LZ2_V_NO`：两侧规范形已完成且证明不等价/不 ≤；
* `LZ2_V_INC`：workspace 不足、层级过深、句柄坏到无法归一化之外的资源边界等情况；`cut` 填 `LZ2_CUT_RESOURCE` 或 `LZ2_CUT_LEVEL`；
* 结构/句柄错误仍返回 `lz2_err`，判决对象不写出半成品。

`conv.c` 的 `LZ2_T_SORT` 分支改为调用 `lz2_level_equiv_ex`：YES 继续，NO 返回 NO，INC 原样返回 INC（附 `at = tw`），**不能把 INC 降为 NO**。`infer.c` 中所有对层级大小关系的判别（arity join、归纳宇宙）同理；需要一个布尔的地方只能接受“YES 才通过”，不能接受“非 YES 即否”。

### 4.5 workspace 的来源

* 会话级：`lz2_kernel` / 顶层 `lz2_conv` / `lz2_infer` 的上下文持有调用者提供的 workspace；内部递归共用，不每层新建。
* 低层单次 API：调用者显式传 `lz2_lvl_ws *`；NULL 只可用于纯具体路径。
* 为兼容旧入口，可在顶层便利函数内使用一个固定大小的栈上 workspace（大小放 `config`，不是语义常量）。空间不够时返回 `INC/CUT_RESOURCE`，绝不借用全局缓冲区或 `malloc`。
* 不要在一次比较中把规范化结果写回 arena；否则 conv 的临时分配会污染“已发布句柄”的数量和 `rewind` 的边界。

---

## 5. D5 / D6：`Const` 的宇宙实参与环境

### 5.1 term 节点

`Const` 节点保持 20 字节：

| 字段 | 含义 |
|---|---|
| `a` | 对象号，不变 |
| `flags` | `LZ2_F_CONST_LVLS` 表示有无实参链 |
| `b` | level 实参链表头（0 = 空链；置位后有效） |
| `c,d` | 0 |

新增构造/访问 API：

```c
lz2_err lz2_const_lvls(lz2_arena *a, lz2_lscope sc, uint32_t obj,
                       const lz2_lvl *args, uint32_t nargs,
                       lz2_term *out);
lz2_err lz2_try_const_levels(const lz2_arena *a, lz2_term t,
                             lz2_lvl *buf, uint32_t cap,
                             uint32_t *nlevels_out);
uint32_t lz2_const_level_count(const lz2_arena *a, lz2_term t);
lz2_err  lz2_const_level_get(const lz2_arena *a, lz2_term t,
                             uint32_t i, lz2_lvl *out);
```

旧 `lz2_const(a, obj, &out)` 不置位、不写实参，语义是“没有提供 universe 实参”；它与“显式提供了空实参表”在结构上不同，但在环境 arity 为 0 时定义等价，由 conv 按 arity 处理。构造时检查每个实参的 parameter 序号属于 `sc`，但实参里的 `param` 代表当前作用域的参数，不是被引用常量的参数——它们要等到当前声明实例化时才替换。

level 实参链表节点在 level arena 中分配；链表顺序就是声明 levelParams 的顺序。访问器不假定 32 位长度，`nargs` 用 `uint32_t`，每次追加检查 `nlvls` 容量。

### 5.2 环境只提供模板和 arity

保留现有回调，新增一个查询元数据的回调：

```c
typedef struct lz2_env {
    lz2_lookup (*get_type)(void *ctx, uint32_t obj, lz2_term *out);
    lz2_lookup (*get_body)(void *ctx, uint32_t obj, lz2_term *out);

    /* 0 层参数 = 旧声明。返回 MISSING 与 get_type 对未声明对象的含义一致。
       成功时 out 是 levelParams 的个数；名字不属于内核契约。 */
    lz2_lookup (*get_level_arity)(void *ctx, uint32_t obj, uint32_t *out);

    /* 其余既有回调 ... */
} lz2_env;
```

契约：

* `get_level_arity == NULL` 等价于“所有对象 arity = 0”；这是旧环境的兼容路径。若这种环境下出现带实参的 `Const`，或 `Const` 缺少 arity > 0 所需实参，判定必须失败/INC，不能忽略实参。
* arity > 0 时，`get_type` / `get_body` 返回的是**模板**，其中层级 `param i` 指该常量第 `i` 个 levelParams；环境不得返回已替换的实例。内核用 `Const` 的实参表实例化。这样替换算法只有一份。
* 不把层级实例化交给回调：两个环境的替换顺序若不同，会导致同一对象在不同层得到不同定义等价关系。
* 没有提供实参但 arity 为 0：视为空表；arity > 0：把常量视为不完整/坏引用（infer 报 `LZ_E_STUCK` 或 `LZ_E_BAD_REF`，conv 走 INC，不能返回假 NO）。
* 实参数量与 arity 不一致：`LZ_E_BAD_REF`（或判决 INC），不得截断/补零。

仓库内 `env_adapter` 从对象池读取声明，因此对象声明记录需要新增 `level_arity`（以及给前端看的参数名表）；这些名字不进入层级判定。对象池 I/O / clone 的序列化版本要把这两个字段带入；旧记录缺省 arity 0。对象层接口建议提供 `lz2_obj_decl_level_arity` / `_level_name`，env_adapter 用它实现 `get_level_arity`。若外部环境不能提供该回调，就只能处理 arity 0，宇宙多态能力不可用，错误必须显式报告。

与回调配套，声明/归纳检查的顶层入口必须显式接收该声明的 `level_arity`（或等价的 `lz2_lscope`），并在该 scope 下检查类型模板、arity 和构造子模板；旧入口以 arity 0 调新入口。否则模板中 `param i` 没有可核验的个数，环境即使返回了模板也无法判定参数越界。

### 5.3 实例化

```c
lz2_err lz2_term_instantiate_levels(lz2_arena *a, lz2_lvl_ws *ws,
                                    lz2_term tmpl,
                                    const lz2_lvl *args, uint32_t nargs,
                                    lz2_lscope tmpl_scope,
                                    lz2_term *out);
```

* 同时替换 `Sort` 层级和每个 `Const` 的实参表中的 `param`；后者可能嵌套，所以遍历必须进入实参表。
* 同时检查 `tmpl_scope` 中每个 `param i < nargs`；模板里出现越界参数是不可表示的坏模板。若模板根本没有 `param`，返回原句柄，不分配节点（共享是安全的，因为节点不可变）。
* 不改变 term 的 de Bruijn 索引、绑定名、表结构；只替换层级。走新的迭代遍历，遇到深度/步数上限返回 `INC` 的资源码；不得复用 `lz2_subst` 的 term 变量语义来“顺手”替换 universe。
* 实例化结果仍是普通 term；所有 Sort / Const 的层级都满足当前作用域 `n_params == 0` 或当前声明的参数范围（取决于调用发生在顶层还是声明检查中）。

### 5.4 infer / delta / conv / whnf 的影响

**infer(Const)**：查 `get_type` 得模板，查 `get_level_arity`，取 `Const` 的实参，内核实例化后返回类型。类型查询缺失仍按现有 `MISSING` 规则；arity 查询失败不能默认为 0。实例化失败按 `LZ2_CUT_LEVEL` / `LZ2_CUT_RESOURCE` 传播。

**delta / whnf**：查 `get_body` 得模板，用同一 `Const` 的实参实例化，再按既有 β/δ/ι/ζ 规则归约。若 arity 为 0，等价于旧行为；若有实参缺表，不能把模板直接归约，否则会把带自由 parameter 的项当闭合项。

`lz2_delta` 的键不能继续只记对象号。对 `f@{u}` 与 `f@{v}`，只按对象号会阻止第二个展开，可能让本可转换的两个不同实例返回 NO。建议把 Δ 条目扩为 `(obj, level_signature)`：

* `level_signature` 是形参实参表的规范化/结构签名（存句柄或规范化哈希）；
* 同一 `(obj, signature)` 才阻止递归展开；
* 不同签名允许分别展开，终止性由既有 fuel 上界兜底；fuel 耗尽返回 INC，不可回绕；
* `name_eval` 的 Δ 记录同步扩展。

**conv(Const)**：先比较对象号；相同对象时比较实参数量与每个实参的定义等价。相同对象且实参等价 → YES 快路径。相同对象但实参**确定不等** → 不能立即 NO：展开两者的体后仍可能相等（例如常量忽略 universe 参数）；有 δ 权时展开比较，无 δ 或不可展开时才可判 NO。实参比较为 INC 时，若不能展开则 INC，不得 NO。对象号不同沿现有递归/δ 规则。`Const` 的结构相等仍按 5.1 的结构规则，不能拿结构相等代替这里的定义等价。

**whnf cache**：缓存键已是输入 term 句柄，不需要把 universe 实参加到键；但实例化后的结果只对那个具体 `Const` 节点有效，不能按对象号跨节点共享。

**Ind / Construct**：不增加 `Ind` 的第五个字段。环境声明中有一个 induction 的 `level_arity`（它的参数名表），arity 模板和每个构造子的类型模板都使用同一组序号；构造子共享 induction 的 levelParams。裸 `Ind` / `Construct(ind=raw Ind)` 是模板，在当前声明的 scope 中解释；引用一个已经实例化的归纳/构造子时使用带实参表的 `Const`（`Construct.ind` 可以指向它）。infer 对构造子做实例化后再按参数/索引应用；Case 的 motive 类型不需要新的 universe 实参字段，它从 scrutinee 的实例类型推出。

---

## 6. D6：判定规则的迁移

### 6.1 `Sort`

`Sort l : Sort (succ l)`。不再使用裸 `+1`；调用新的带 arena 的 successor：

```c
lz2_err lz2_level_succ_ex(lz2_arena *a, lz2_lvl l, lz2_lvl *out);
```

成功的具体后继保持数值语义；符号后继创建 `LZ2_LV_SUCC` 节点并重复使用翻转计数。溢出经 `LZ2_E_LEVEL_OVERFLOW` 转成 INC/CUT_LEVEL。旧 `lz2_level_succ` 仍只用于具体中间值和旧判据。

### 6.2 Pi：从“具体两分支”迁移到 `imax`

当前 `lz2_level_of_pi(dom_sort, cod_ty_lvl)` 先用 `cod == 0 ? 0 : max(dom_lvl(dom), cod)`；这在具体输入上与 Π 规则等价，但**不能用于符号**，因为无法用 `v == 0` 判断，也无法由 `max` 得到 `imax` 在条件分支上的行为。

迁移后的统一规则：

```
若 A : Sort u 且 B : Sort v，则 Pi(x:A).B : Sort (imax u v)
```

其中两个参数正是当前代码所说的“域的类型层级”和“体的类型层级”，不要重新减一；`u` 对 `A = Prop` 是 1（`Prop` 本身住在 `Type`），这正是旧 `dom_lvl` 抬高的来源。新实现：

```c
lz2_err lz2_level_of_pi_ex(lz2_arena *a, lz2_lvl_ws *ws,
                           lz2_lvl dom_sort, lz2_lvl cod_sort,
                           lz2_lvl *out);
```

内部用 `lz2_lvl_imax`；`imax u 0 = 0`、`imax u (succ v) = max u (succ v)` 等由归一化/智能构造器完成。旧 `lz2_level_of_pi` 保留为具体快速函数，并用具体输入的差分测试钉住与新 `imax` 结果一致。`lz2_dom_lvl` 仅保留给旧判据/旧调用，不得出现在新符号规则里。`lz2_level_of_pi_of_var_layer` 沿上下文链收集到的是一组**层级**而非一组数：累积步骤必须改为 `lz2_level_max_ex`，不得再写 `lv > acc`；其 scratch 仍需保留，层级节点分配失败按 INC/RESOURCE 传播。`lz2_to_offset` 的旧“base 恒为 0、k 即层级”只对具体值成立；符号层级若需要偏移分解，只能在规范化后查其所代表的偏移，不能把句柄低 32 位当计数。

### 6.3 归纳、arity、正性与消去

* arity 是 `Π(...). Sort l`（或 `Sort l`）；构造子的类型模板和 arity 都在 induction 的 scope 中。对 `Pi` 链逐层使用 `imax`，不自行做 `uint32_t` 加减。
* 构造子结果必须落在所声明的归纳宇宙中；比较使用 `lz2_level_leq_ex`。只有 YES 才通过；NO 是声明不成立；INC 是内核无法认证（不能装作通过，也不能报成明确的类型错误而丢失原因）。具体值路径与旧行为一致。
* 正性检查的核心仍是结构性的“归纳变量是否出现在严格正位置”；任何需要把项解释成 `Sort l`、给 `succ`、比较 universe 的地方都走上述 `_ex` API。`posjudge.c` 中现有的“错版/反向控制”函数如果使用层级算术，也要同步改类型，不能保留 `uint32_t` 假设。
* Case 的消去宇宙来自动机类型和已经被实例化的归纳类型，不新增独立 universe 实参表。对 `Case` 的分支类型比较继续由 conv 处理。

### 6.4 调用点迁移表

| 文件/位置 | 现在 | 迁移后 |
|---|---|---|
| `infer.c` Pi 分支 | `lz2_level_of_pi_of_types` / 具体两分支 | `lz2_level_of_pi_ex`；读取 `whnf` 后的两个 Sort；不自行 `+1` |
| `infer.c` Sort | `lz2_level_succ` + `lz2_sort` | `lz2_level_succ_ex` + `lz2_sort_scoped` |
| `infer.c` 签名链、arity、join | `uint32_t lv` / `lz2_level_geq` | 所有层级变量改 `lz2_lvl`；join 用 `leq/equiv_ex`，不能 `(uint32_t)n->a` |
| `level.c` 的 var-layer / `to_offset` | 数值 `lv > acc`、base 恒 0 | 用 `max_ex`；偏移只在规范化后解释，不能读句柄低位 |
| `infer.c:3849` | `inf_sort` 取 `n->a` | `lz2_try_sort_level` 得 `lz2_lvl` |
| `conv.c:887` Sort | 数值 `lz2_level_equiv` | `lz2_level_equiv_ex`，三值传播 |
| `conv.c` Const | 只比对象号 | 对象号 + 实参表三值 + 必要时 δ |
| `whnf.c` δ | `get_body` 模板、Δ 按 obj | `get_level_arity` + 实例化；Δ 带 level signature |
| `name_eval.c` Sort | 直接 `lz2_sort(a, n->a)` | 读 `lz2_sort_level`，重建时保留句柄 |
| `posjudge.c` | `lz2_level`/`lz2_level_succ` | `lz2_lvl` / `_ex`，判决传播 |
| `rewrite.c`、`subst.c` | 重建/复制 Sort 的字段 | 保留 `flags` 与层级句柄，不丢实参 |
| `term.c` | `Sort.a` 数值访问、结构相等 | 位标志、句柄、结构层级比较 |
| `obj.c` name hash | Sort 只 hash `.a` | `lz2_level_hash`（结构、非句柄）/ Const 实参表 |
| `env_adapter.c` | get_type/get_body | 增加 `get_level_arity`；读对象声明元数据 |
| `obj.c` 对象声明/I/O | 无 levelParams | 记录 `level_arity` 与（可选）参数名表；版本化 |
| `kfront/src/arena.c` | 复制 term/tbl | 走内核 clone，复制 level 区 |

---

## 7. 迁移阶段、判据与风险

### 7.1 阶段（每阶段独立提交，现有测试必须全绿）

**P1 — 值与 make 层，不改变判定**

* 引入 `level_rep.h`、64 位 `lz2_lvl`、tag 宏、层级节点/链表区、新 init/mark/clone。
* `Sort` 用 flags 的两种模式；访问器返回 `lz2_lvl`；结构相等、name hash、rewrite/subst 复制适配；新 arena 仍只写具体。
* 所有层级类型从 `uint32_t` 改 `lz2_lvl`（含 infer/posjudge 的局部变量），但算术仍走旧的立即数函数；符号构造器暂不对 checker 开放。
* 判据：全部现有测试 + `test_level.c` 不修改；新节点 20 字节静态断言；`arena_invariant` 新标记检查；旧 init 仍成功。

**P2 — 表达式构造器与平坦层级判定**

* 加 `param/succ/max/imax` 构造器、scope 校验、具体/平坦归一化、`equiv_ex` / `leq_ex` 与 workspace。
* checker 仍把符号输入拒绝为资源/未支持，具体输入走原路径；新增表达式单元测试。
* 判据：旧测试全绿；具体层级的 `equiv/geq/succ/Π` 差分网格（如现有 96×96）结果不变；符号构造经过 scope 校验。

**P3 — 完整 Géran 规范形与三值判定**

* 实现含 `imax` 的 map/subsumption/lexChain；把 `conv` Sort、infer 的关系判定迁到 `_ex`；保留具体快路径。
* 判据：旧测试全绿；新规范形例题、偏序反对称/传递性、归一化幂等；资源不足返回 INC 的反向测试；`conv` 不得用旧 `equiv`。

**P4 — `Const` 实参、env arity、实例化**

* `Const` level 链、环境 `get_level_arity`、模板实例化、infer/whnf/cache/Δ 改造；对象层元数据与 env_adapter。
* 旧的 arity 0 常量路径不变；带实参但无 arity 的环境显式失败。
* 判据：旧测试全绿；单个/多个 levelParams 的常量定义与应用；`f@{0} ≡ f@{1}` 当体忽略宇宙、`f@{0} ≠ f@{1}` 当体依赖宇宙；缺实参不误接受；Δ 不同实例分别展开。

**P5 — 归纳/构造子 levelParams、Pi/arity 统一**

* 环境 induction 记录 arity；constructor 模板共享参数；Pi 调用改 `imax`；正性/归纳宇宙比较迁到三值。
* 判据：旧测试全绿；所有现有具体 Pi 结果与 `imax` 差分一致；参数化归纳和构造子的类型；宇宙不合/不可判定两类分别给 NO/INC；正性反向控制仍可证伪。

**P6 — 清理与硬化（可选随后）**

* 审查旧 `lz2_level_*` 的剩余调用，能迁则迁；旧 API 保留为具体层级兼容层并标为 deprecated。
* 加入“禁止直接读 `Sort.a` / 禁止在层级上裸 `+1` / 禁止 conv 调旧 equiv”的结构检查。

### 7.2 新增判据清单

1. **具体回归**：`test_level.c` 全部值；`0/1/…/MAX-1/MAX`；`succ` 溢出；`lz2_to_offset` 现有断言；96×96 Π 网格，具体 `max` 两分支与 `imax` 一致。
2. **表示与不变量**：32 位具体值可存；`(1<<32)|h` 句柄；非法 tag/0 句柄/越界参数；`Sort` flags 互斥；节点/链表区越界、环、前向引用；新 clone 复制 level 区后句柄可用；旧 init 纯具体路径。
3. **表达式构造**：`zero/param/succ/max/imax` 幂等、交换、结合、`succ` 计数；具体与符号混合；scope 越界拒绝。
4. **规范化**：`max u (succ u)`、`imax u 0`、`imax u (succ v)`、`imax` 对 `max` 分配、参数偏移、嵌套条件集；幂等；`equiv` 对称；`leq` 的 YES/NO/INC；workspace 不足必须 INC，绝不 NO。
5. **宇宙多态常量**：arity 0 兼容；arity 1/2；缺实参、多实参、错 arity；实例化类型、δ 体、嵌套 `Const` 实参；不同实例的 conv；两常量对象号相同而 level 实参不同的情况。
6. **归纳/构造子**：arity 的层级包含 `param`；构造子共享 levelParams；正性；归纳宇宙上界比较的 NO/INC；Case 在实例化后类型正确。
7. **克隆与 I/O**：`lz2_arena_clone`（经 `kf_arena_clone`）后符号层级比较结果不变；对象池 clone；名称哈希重算/序列化往返；别名不因 clone 失效。
8. **溢出**：`succ(MAX)`；`succ(param)` 在实例化为 `MAX` 时；偏移相加；归一化后暴露的溢出；overflow 必须走 INC/CUT，不回绕。
9. **反向控制**（至少四条）：删除 `imax` 归一化分支 → 规范形/等价判据红；把“workspace 不足”改为 NO → conv 判据红；去掉旧 `succ` 溢出 guard → 现有 `test_level.c` 红；`Sort`/`Const` 任何一处复制 `.a` 丢掉 flags → 符号层级与新 clone 判据红。
10. **门禁**：`python tools/run_all_c.py`（Windows；POSIX 用 `make check`）全绿；新增结构检查命令只是审查辅助，不把测试通过当成语义证明。

### 7.3 风险与回滚

**最大风险：归一化在资源不足或 `imax` 未覆盖时被错误地降成二元答案。** 具体层级不会暴露的 `imax`、参数条件和 subsumption 在符号输入下第一次成为定义等价的主体；任何“判不了就 NO”的路径都会把定义等价变成 syntactic equality，产生假阴性或更糟的假阳性。必须以三值 API 为边界，conv 只接受 YES 为通过、INC 原样传播；workspace 不足和深度上限都是 INC。回归门禁要能证明这一点，否则不应合并 P3。

第二风险是**层级语义漏进 term 字段**：`n->a` 在 rewrite、subst、conv、name hash、arena invariant 中散落。P1 必须把“读取 Sort 必须经访问器”和“保留 flags”变成结构性检查，否则经过一次复制/哈希/克隆后同一定义会变成两个层级。

第三风险是**环境模板与替换不一致**：`get_level_arity` 与 `get_type/get_body` 必须描述同一组参数、同一顺序；对象层元数据、序列化版本和自定义环境必须对齐。若不能保证，宁可显式 INC/拒绝，不要猜 arity 或补零。

回滚策略：每个阶段独立提交并保留旧具体层级 API 与旧 env 路径。P1/P2/P3 出现问题时，checker 仍可只走具体路径；P4/P5 可按环境回调是否存在降级到 arity 0（仅对闭合常量安全）。但**不得**通过把符号层级截成 `uint32_t` 或复制 `Sort.a` 来回滚；那会把错误变成静默的假判定。若新归一化资源不足频繁触发，应调大调用者 workspace/arena，而不是把 INC 改成 NO。

---

## 附录 A：建议的公开接口清单

```c
/* level_rep.h */
typedef uint64_t lz2_lvl;
typedef struct lz2_lscope { uint32_t n_params; } lz2_lscope;

/* 值构造 */
lz2_err lz2_level_param(lz2_arena *a, uint32_t idx, lz2_lvl *out);
lz2_err lz2_level_succ_ex(lz2_arena *a, lz2_lvl l, lz2_lvl *out);
lz2_err lz2_level_max_ex(lz2_arena *a, lz2_lvl u, lz2_lvl v, lz2_lvl *out);
lz2_err lz2_level_imax_ex(lz2_arena *a, lz2_lvl u, lz2_lvl v, lz2_lvl *out);

/* 判定与归一化 */
lz2_err lz2_level_equiv_ex(const lz2_arena *a, lz2_lvl_ws *ws,
                           lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                           lz2_verdict *out);
lz2_err lz2_level_leq_ex(const lz2_arena *a, lz2_lvl_ws *ws,
                         lz2_lscope sc, lz2_lvl u, lz2_lvl v,
                         lz2_verdict *out);
lz2_err lz2_level_normalize_ex(lz2_arena *a, lz2_lvl_ws *ws,
                               lz2_lscope sc, lz2_lvl l, lz2_lvl *out);
lz2_err lz2_level_of_pi_ex(lz2_arena *a, lz2_lvl_ws *ws,
                           lz2_lvl dom_sort, lz2_lvl cod_sort,
                           lz2_lvl *out);

/* term 层 */
lz2_err lz2_sort_scoped(lz2_arena *a, lz2_lscope sc, lz2_lvl l, lz2_term *out);
lz2_err lz2_const_lvls(lz2_arena *a, lz2_lscope sc, uint32_t obj,
                       const lz2_lvl *args, uint32_t nargs,
                       lz2_term *out);
lz2_err lz2_term_instantiate_levels(lz2_arena *a, lz2_lvl_ws *ws,
                                    lz2_term tmpl,
                                    const lz2_lvl *args, uint32_t nargs,
                                    lz2_lscope tmpl_scope,
                                    lz2_term *out);

/* arena */
lz2_err lz2_arena_init_ex(lz2_arena *a, void *buf, size_t cap,
                          lz2_term term_cap, uint32_t level_cap,
                          uint32_t lvl_cap);
lz2_err lz2_arena_clone(lz2_arena *dst, void *buf, size_t cap,
                        const lz2_arena *src);
```

## 附录 B：判定的关键不变量

1. 一个 `lz2_lvl` 要么是完整具体值，要么是当前 arena 的合法层级句柄；不存在半截数值。
2. `Sort` 的 20 字节布局、`b/c/d` 约定不变；具体层级的旧节点无需迁移。
3. 只有 `level` 模块做归一化；只有 `level` 模块做层级 `+1`/Π；其他模块调用接口。
4. 同一作用域内才比较层级；跨声明先实例化。内核不使用 universe 参数名。
5. 归一化失败、workspace 不足、参数不可判一律不是 NO；定义等价只允许在证明后给 YES。
6. 环境提供模板和 arity，内核只做一次替换；每次 δ 展开必须使用该 `Const` 的实参。
7. 所有新建层级节点和实参链表都必须经层级表的分配/校验；跨 arena clone 必须复制它们。
