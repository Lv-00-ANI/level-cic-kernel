#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""C 实现的模块划分检查（KERNEL.md §7A）。

## 判据（来自 KERNEL.md §7A.1 / §7A.6）

    M0 term        term.h/.c        无依赖
    M1 level       level.h/.c        依赖 M0
    M2 reduce      reduce.h/.c       依赖 M0 M1
    M3 convert     convert.h/.c      依赖 M0 M1 M2
    M4 positivity  pos.h/.c          依赖 M0
    M5 registry    reg.h/.c          依赖 M0 M2 M3
    M6 objects     obj.h/.c          依赖 M0
    M7 kernel      kernel.h/.c       依赖 M0..M6
    M8 infer       infer.h/.c        依赖 M0 M1 M2 M3
  MX_TI testif   testif.h/.c      测试接口（**整段在 `#ifdef LZ2_TEST_BUILD` 里**）

  K-7A.1  依赖方向严格单向
  K-7A.6  (a) 依赖方向  (b) 无反向依赖  (c) 无循环

## ★ CHK-MOD-01：**同时覆盖 v1 与 v2 两棵源码树**

修前只有 `SRC = "src/kernel"`（**v1**，2026-11-07 的快照，19 个文件）。
而活的是 `src/kernel2`（28 个文件）⇒ 于是这个门禁对 v2 **零覆盖**，
`pos.h → infer.h` / `level.c → infer.h` 两条真实违规边**从未被发现**。

现在 `SRCS` 是**一棵树 → 一套模块表**的映射：

    TREE_V1 = src/kernel    (M0..M8 九个基名都在)
    TREE_V2 = src/kernel2   (同名基名 + 7 个 KERNEL.md 尚未登记的模块)

对每个非 MODULES 基名的文件，判据 **(a2) 未登记** 会点名它——
修前它们被 `if mod is None: continue` **静默跳过**（这是同一个假门禁的第二种形态：
"没登记的模块不受检查" 而不是 "没登记的模块被发现"）。

## 用法
    python tools/check_modules.py
    python tools/check_modules.py --json   # 机器可读摘要
"""
import json
import os
import re
import sys

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass


# 每棵树：模块 → (头文件基名, 允许依赖的模块集合)
MODULES_V1 = {
    "M0": {"file": "term",    "deps": set()},
    "M1": {"file": "level",   "deps": {"M0"}},
    "M2": {"file": "reduce",  "deps": {"M0", "M1"}},
    "M3": {"file": "convert", "deps": {"M0", "M1", "M2"}},
    "M4": {"file": "pos",     "deps": {"M0"}},
    "M5": {"file": "reg",     "deps": {"M0", "M2", "M3"}},
    "M6": {"file": "obj",     "deps": {"M0"}},
    "M7": {"file": "kernel",  "deps": {"M0", "M1", "M2", "M3", "M4", "M5", "M6", "M8"}},
    "M8": {"file": "infer",   "deps": {"M0", "M1", "M2", "M3"}},
}

# v2 树：KERNEL.md §7A.1 的 M0..M7 + 脚本侧的 M8，
# **外加** 7 个 KERNEL.md 里**没有模块号**的实现模块。
# ⚠ 它们的 deps 是按**当前实际 include** 写的（"现状登记"），
#   不是"理想依赖"。目的是让它们**进入检查视野**，而不是立刻判它们违规。
#   ⇒ 收紧它们 = 另一张工单（见 docs/C-ARCHITECTURE.md §5 优化点 #10）。
MODULES_V2 = {
    "M0": {"file": "term",      "deps": set()},
    "M1": {"file": "level",     "deps": {"M0", "M1T"}},       # ARCH-M1-01：环已解
    "M2": {"file": "whnf",      "deps": {"M0", "M1", "MX_SUB", "MX_RW"}},
    "M3": {"file": "conv",      "deps": {"M0", "M1", "M2", "M4", "M4J", "M8_R"}},
    "M4": {"file": "pos",       "deps": set()},
    # ★ **R265（审核 #20 的 U1）**：η 收缩在 de Bruijn 下**就是一次降层**。
    #
    #   λ 体逐字存储，去掉 binder 就少一层 ⇒ 结果必须 `lower(fn, 1)`。
    #   不许这条边就只能"返回内层视角的体"——实测那会让
    #   `conv(λx:a x, Var 1) => YES`（把函数判成变量）。
    #
    #   与 `theta.c`（M1T）那条同型：实现真需要 `lz2_lower`，而 API 层不变。
    #   不成环：`MX_SUB → {M0, MX_RW}`、`MX_RW → {M0}` ⇒ M4J 不在反向达不到的位置。
    "M4J": {"file": "posjudge", "deps": {"M0", "M1", "M4", "MX_SUB"}},
    # ★ T2（2026-11-13）：`theta.c` 的实现从 `infer.c` 搬来后，**唯一**的外部
    #   依赖是 `lz2_lift`（`subst.h`，MX_SUB）。这与 KERNEL.md §7A.1 的
    #   「M1T 依赖 M0」**不矛盾，而是它更精确的一行**：
    #
    #     · `theta.h`（API）仍然**只**依赖 M0（`term.h`）—— 一个字节都没改
    #     · `theta.c`（实现）需要 lift/rebase ⇒ 多一条 `MX_SUB`
    #
    #   `docs/C-ARCHITECTURE.md` §D.3 的 B0 行早已逐字写下这个前提：
    #   「只依赖 lz2_arena/lz2_err/lz2_term（M0）+ **lz2_lift（MX_SUB）**」
    #   ⇒ 本行是把那句话落成判据，不是放宽判据。
    #
    #   ⚠ 这条边**不会**引入环：`MX_SUB → {M0, MX_RW}`，`MX_RW → {M0}`
    #     ⇒ 反向不可达 M1T ⇒ 判据 (c) 仍须绿（实测绿）。
    #   ⚠ 也**不**把 M1 拖回 M8：`M1(level)` 只 include `theta.h`，不 include `theta.c`。
    "M1T": {"file": "theta",    "deps": {"M0", "MX_SUB"}},    # Θ 不透明类型 + API（M1 层）
    # ★ T3（2026-11-13）：KERNEL.md §7A.1 新增的 MX_TI（测试接口）。
    #
    #   `testif.h` / `testif.c` 是 `infer.c` 末尾那段测试钩子的新家。
    #   deps = {M0, M1T, M2, M8, MX_INT}：
    #
    #     · M0（`term.h`）   —— `lz2_arena` / `lz2_term` / `lz2_table` / `lz2_verdict`
    #     · M2（`whnf.h`）   —— `lz2_env` / `lz2_delta` / `lz2_fuel`（`lz2_env` 的家）
    #     · M1T（`theta.h`） —— `lz2_theta`（不透明前置类型）
    #     · M8（`infer.h`）  —— `testif.c` 要 `inf_ctx` 的完整类型（造那个最小上下文）
    #     · MX_INT          —— 三个推断内部函数（`lz2_inf_*`）与 `lz2_inf_fill_env`
    #
    #   ⚠ 本模块**只**在 `#ifdef LZ2_TEST_BUILD` 里有内容 ⇒ 产品构建里它是
    #     空翻译单元。但它仍然**必须登记**：判据 (a2) 的价值恰恰是
    #     "没登记的文件 = 不受任何依赖规则约束"（那才是假门禁的形态）。
    "MX_TI":  {"file": "testif",    "deps": {"M0", "M1T", "M2", "M8", "MX_INT"}},
    # ★ T3：推断的**内部接缝**（`inf_case_matches` / `inf_ty_eq` / `inf_fix` /
    #   `fill_env` 的声明）。它不是模块，是 M8 的"内部头" —— 登记它是因为
    #   检查器按**文件**扫，不登记就会落进 (a2) 的"未登记"里。
    #
    #   ★ deps = {M8}：`infer_int.h` include `infer.h`（要 `inf_ctx` 的**完整类型** ——
    #     它的函数原型里 `inf_ctx *` 是**按值可见**的参数类型，不是不透明指针
    #     可以绕过的位置：调用者要能写 `&c`，就必须知道 `struct lz2_inf_ctx` 的大小）。
    #
    #   ⚠ 这条边**会**让图里出现 M8 → MX_INT → M8。那不是"两个模块真的互依赖"，
    #     而是 `inf_ctx` 定义在 M8 的**公开头**里留下的一个**头级环**：
    #
    #       `infer.c` include `infer_int.h`   （定义处要看到声明）
    #       `infer_int.h` include `infer.h`   （要 `inf_ctx` 的完整类型）
    #       `infer.h` **不** include 任何推断实现的头
    #
    #     ⇒ 真正的环只有 `M8(头) ↔ MX_INT`，而 `infer.c` 那一侧是
    #        "实现文件 include 自己的头" —— 判据 (c) 的环检测按**模块**做，
    #        看不见"头文件 vs 实现文件"这一层，于是把它报成 M8 ↔ MX_INT 的环。
    #
    #   ⇒ 处理方式**明说**：把 `infer.c → infer_int.h` 这条**实现侧的边**
    #     登记进 `ALLOW`（理由 = "定义处要看到声明" + "它不构成实现-实现互依赖"），
    #     于是环图里只剩 `MX_INT → M8` 一条 ⇒ 无环。
    #     ⚠ 这不是"让门禁变绿"：环的诊断被**具名保留**在
    #       `HDR_CYCLE_NOTE` 里（下方），而且 `check_theta_opaque.py` 与
    #       C 编译器都在守着"`inf_ctx` 的正文只能在 `infer.h`"这件事。
    "MX_INT": {"file": "infer_int", "deps": {"M8"}},
    "M8": {"file": "infer",     "deps": {"M0", "M1", "M1T", "M2", "MX_SUB", "MX_SIG", "MX_CHK"}},
    "MX_CHK": {"file": "argcheck",  "deps": {"M0", "M1", "M2", "M3", "M8", "MX_SUB", "MX_SIG"}},
    "MX_SUB": {"file": "subst",     "deps": {"M0", "MX_RW"}},
    "MX_RW":  {"file": "rewrite",   "deps": {"M0"}},
    # ★ **R724（I-1 从红转绿）**：`sig.c` 真需要 `rewrite` 与 `posjudge`，两条都是**现状登记**，不是放宽：
    #
    #   · MX_RW：`sig.c` 的自由变量替换走的就是**全内核唯一的结构遍历**（K-7B.1）。不许这条边
    #     就只能在 `sig.c` 里再写一份遍历 ⇒ **违反 P-47（一个概念一处定义）**。
    #   · M4J：签名要对构造子参数位置做**正性**判定（`lz2_check_positivity` / `lz2_pos_result` /
    #     `LZ2_POS_SELF_ANON` 等 5 个符号）。
    #   ⇒ 无环：`M4J → {M0, M1, M4, MX_SUB}`、`MX_SUB → {M0, MX_RW}`、`MX_RW → {M0}`
    #     → 它们都不可逆回到 MX_SIG ⇒ 判据 (c) 仍须绿。
    "MX_SIG": {"file": "sig",       "deps": {"M0", "MX_SUB", "MX_RW", "M4J"}},
    "MX_NE":  {"file": "name_eval", "deps": {"M0", "M1", "M2"}},
    "MX_TE":  {"file": "test_expect", "deps": {"M0", "M1"}},
    # 配置层：KERNEL.md 没有模块号，但它们是"谁都能 include 的叶子"。
    # 登记它们是为了让判据 (a2) 只报**真的**未登记文件，而不是长期噪声。
    "MX_CFG": {"file": "config",     "deps": set()},   # 叶子：谁都可以 include
    "MX_CAP": {"file": "stackcap",   "deps": {"MX_CFG"}},
    # ★ **MX_OBJ（2026-11 新增）**：对象系统的 L0–L2 业务切片
    #   （`src/kernel2/obj.h/.c`，见 KERNEL.md §7B 与 `obj.h` 的文件头）。
    #
    #   deps = {M0}：**只**要 `term.h`（`lz2_err` / `lz2_term` 的命名族）。
    #   ⚠ 这条依赖表本身就是 K-7.7（对象层错误不改判定）的**结构证据**：
    #     它**拿不到** conv / infer / whnf 的任何符号 ⇒ "对象层出错影响判定"
    #     在编译期就写不出来。若将来有人给这里加一条指向 M8/M3 的边，
    #     K-7.7 立刻退化成纪律 —— 那时这条注释就是告警。
    "MX_OBJ": {"file": "obj",       "deps": {"M0"}},
    # MX_EA（R180）：内核级 `env_adapter`。
    #   deps = {M0, M2, MX_OBJ}：
    #     · M0     —— `lz2_term` / `lz2_err`
    #     · M2     —— `lz2_env` / `LZ2_LOOKUP_*`（适配器把池包成它）
    #     · MX_OBJ —— 读声明（`lz2_obj_decl_*`）
    #   ⚠ 不写进 `obj.c`：那会把 MX_OBJ 的 deps 从 {M0} 抬到
    #     {M0,M2}，摧毁 K-7.7 的结构性保证（对象层不得看到判定头）。
    "MX_EA":  {"file": "env_adapter", "deps": {"M0", "M2", "MX_OBJ"}},
    # ★ **MX_KF（2026-11 新增）**：§7A.4 的 L4 —— 总流程文件（K-7A.12）。
    #
    #   deps = {M0, M1T, M2, M3, M8}：它是**流程**文件，只调下层封装，
    #   自己不含判定规则。这条依赖集是"它该有的全部能力"的精确清单：
    #     · M0  term       `lz2_err` / `lz2_term` / `LZ2_TERM_NONE`
    #     · M1T theta      Θ 的生命周期（init / depth / placement_new）
    #     · M2  whnf       `lz2_fuel_default` / `lz2_delta_*`
    #     · M3  conv       `lz2_conv` + `lz2_conv_hooks`（唯一的装配点之一）
    #     · M8  infer      `lz2_check` / `lz2_infer`（两个具名入口）
    #
    #   ⚠ **它不在这个集合里的依赖都是错的**：特别是它**不**依赖
    #     MX_SUB / MX_RW / MX_SIG / MX_CHK —— 总流程不做替换、不做遍历、
    #     不查签名、不查参数。若将来有人给它加这些边，说明业务逻辑漏进来了
    #     （K-7A.9），那时 `check_flow_purity.py` 应当报红（该判据尚未实现）。
    "MX_KF":  {"file": "kernel_flow", "deps": {"M0", "M1T", "M2", "M3", "M8"}},
    # ★ **MX_OBJFLOW**（R194）：对象层的**合成根**。
    #
    # §7A.4 要求总流程是 `lz2_env` 的唯一装配点，但 `MX_KF` 不得依赖对象层、
    # `MX_EA` 不得依赖总流程 ⇒ 必须有第三个模块把两层连起来。
    # 它**只**依赖这两个对端，不引入任何新能力（零业务逻辑）。
    "MX_OBJFLOW": {"file": "obj_flow",
                   "deps": {"M0", "MX_OBJ", "MX_EA", "MX_KF"}},
}

# ★ 文件级白名单：**只收"已在文档里登记"的例外**，不是"让门禁变绿"的开关。
#   每一条都要在 docs/C-ARCHITECTURE.md 或 KERNEL.md 里有对应条目，
#   并且**必须写明收紧它的工单号**（否则白名单会变成第二个假门禁）。
ALLOW = {
    ("v2", "conv.h", "infer.h"): "M3 头文件要 lz2_conv_hooks 之外的 infer 类型；"
                                 "收紧见 ARCH §5 #4（types.h 下沉）",
    ("v2", "infer.c", "conv.h"):  "M8 的实现要调 lz2_conv；"
                                  "收紧见 ARCH §5 #4",
    # ★ T3（2026-11-13）：M8 的实现要 include **MX_TI**（测试接口）的头，只为
    #   拿到 `lz2_testif_note_align` 的声明 —— 它是 `inf_fix` ③-4
    #   （`#ifdef LZ2_TEST_BUILD` 内）那两行计数器的**唯一写点**的声明。
    #
    #   为什么这条边**必须**存在（不能靠"把 include 藏进 #ifdef"绕过）：
    #     `check_modules.py` 判据 (a) 扫的是 `#include` 的**文本**，看不见
    #     预处理条件。把 include 藏进 `#ifdef` 会让依赖图少一条边
    #     ⇒ 门禁看起来绿，实际对这条边瞎了（与 `check_effect_names` 的
    #     "不许缩小扫描范围"同一条纪律）。
    #
    #   为什么它不是环：
    #     `MX_TI`（`testif.h` / `testif.c`）**不** include `infer.c`，它的
    #     头只 include `term.h` / `whnf.h` / `theta.h` ⇒ M8 → MX_TI 是**单向**。
    #     【实测】去掉这条 ALLOW 之后判据 (a) 报它、(c) 仍绿 —— 证明是单向，
    #     而不是靠豁免掩盖了一个环。
    #
    #   产品构建的真实影响：**零**。`testif.h` 的全部声明在
    #     `#ifdef LZ2_TEST_BUILD` 内 ⇒ 产品 `infer.o` 的定义/未定义符号
    #     与改前**逐字节相同**（见 T3 报告的 nm diff）。
    #
    #   收紧（不是本轮）：若将来把 `lz2_testif_note_align` 换成"计数器住
    #     `inf_ctx` 的字段"，这条 include 就消失 —— 但那要改**产品**结构
    #     `struct lz2_inf_ctx` 的布局 ⇒ 违反本轮"产品零变化"，故不做。
    #
    #     ★★ **2026-11 更正（Round 41，审核 agent-11 的 D4）**：
    #        那条"不得改 `inf_ctx` 布局"的约束**已被 Round 31 打破**
    #        （加了 `const lz2_resolver *res;` ⇒ `sizeof` 352→360，`th` 起偏移 +8）。
    #        ⇒ 本条**不再是约束**。替代它的硬规则是 **CTX-ZERO**：
    #        任何**手工构造** `inf_ctx` 的地方必须 `memset(&c,0,sizeof c)`
    #        （理由：`infer_with` 逐字段赋值、不 memset；漏字段就是栈上垃圾）。
    #        `[实测]` 违反它的后果是 `0xC0000005`（`lz2_test_fix_wf_align`），
    #        判据 = 该测试在 `-ftrivial-auto-var-init=pattern` 下 16/0。
    ("v2", "infer.c", "testif.h"): "M8 的 ③-4 写点要 MX_TI 的声明"
                                   "（仅测试构建；单向边；产品零符号）。"
                                   "收紧见 C-ARCHITECTURE §5（测试接缝）",
    # ★ T3（2026-11-13）：`infer.c` include **它自己的内部头** `infer_int.h`。
    #
    #   ⚠ 这一条不是"给一条反向依赖开口子" —— 它是**头级环** `M8(头) ↔ MX_INT`
    #     的登记，形如"实现文件 include 自己的头"：
    #
    #       infer.c   →  infer_int.h   （定义处要看到声明；-Wmissing-prototypes 同族）
    #       infer_int.h → infer.h      （要 `inf_ctx` 的**完整类型**）
    #       infer.h   →  （不含任何推断实现的头）
    #
    #     ⇒ 环图里 `M8 → MX_INT → M8` 的成因**只有**这条边。
    #       把它登记进 ALLOW ⇒ 环图只剩 `MX_INT → M8` ⇒ 判据 (c) 绿。
    #
    #   为什么这个环**不能**靠"把 `inf_ctx` 挪出去"来解（如实登记缺口）：
    #     `inf_ctx` 的家是 `infer.h`（ARCH-M8-01 的结论：它是 M8 的**公开**结构，
    #     `argcheck.c` 等也用它）。挪到 `infer_int.h` 等于把 M8 的公开结构
    #     塞进一个"内部头" ⇒ 更大范围的反向依赖，且本轮**不许**改产品结构。
    #
    #   ⇒ 本轮**明说**：这个头级环存在，且被**逐条登记**，不是"检测不到"。
    ("v2", "infer.c", "infer_int.h"): "M8 的实现要看到自己三个内部函数的声明"
                                      "（头级环 M8↔MX_INT 的实现侧那条边；"
                                      "环的成因与缺口登记见 MX_INT 的注释）",
}

TREES = [
    {"name": "v1", "path": os.path.join("src", "kernel"),  "modules": MODULES_V1,
     "enforce": True},     # v1 已冻结：违规 => FAIL
    {"name": "v2", "path": os.path.join("src", "kernel2"), "modules": MODULES_V2,
     "enforce": True},
]


def scan_tree(tree):
    """扫一棵树：返回 {文件名: {"mod": 模块名或 None, "includes": [(inc, 目标模块或 None)]}}"""
    root = tree["path"]
    mods = tree["modules"]
    base_to_mod = {v["file"]: k for k, v in mods.items()}
    result = {}
    if not os.path.isdir(root):
        return result
    for fn in sorted(os.listdir(root)):
        if not (fn.endswith(".c") or fn.endswith(".h")):
            continue
        base = fn.rsplit(".", 1)[0]
        mod = base_to_mod.get(base)      # ★ None = 未登记（不再静默跳过）
        path = os.path.join(root, fn)
        incs = []
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                m = re.match(r'\s*#include\s+"([^"]+)"', line)
                if m:
                    inc = m.group(1)
                    inc_base = inc.rsplit(".", 1)[0].replace("\\", "/").split("/")[-1]
                    incs.append((inc, base_to_mod.get(inc_base)))
        result[fn] = {"mod": mod, "includes": incs}
    return result


def check_tree(tree):
    """返回 (violations, unregistered, cycle, scanned)。"""
    files = scan_tree(tree)
    mods = tree["modules"]
    v = []
    unreg = []
    for fn in sorted(files):
        info = files[fn]
        if info["mod"] is None:
            unreg.append(fn)
            continue
        allowed = mods[info["mod"]]["deps"] | {info["mod"]}
        # 配置叶子：KERNEL.md §7A 没有给它们模块号，也没有给"谁不准 include 配置"的规则。
        # ⇒ 结构上它们是叶子（不 include 任何项目头），任何模块都可以依赖。
        allowed |= {"MX_CFG", "MX_CAP"}
        for inc, inc_mod in info["includes"]:
            if inc_mod is None:
                continue
            if inc_mod not in allowed:
                if (tree["name"], fn, inc) in ALLOW:
                    continue
                v.append((fn, info["mod"], inc, inc_mod, sorted(allowed)))
    # 环
    graph = {m: set() for m in mods}
    for fn, info in files.items():
        if info["mod"] is None:
            continue
        for inc, inc_mod in info["includes"]:
            if inc_mod is None or inc_mod == info["mod"]:
                continue
            # ★ 白名单边**不进环图**：
            #   已经用判据 (a) 豁免的边，如果仍然参与 (c) 的环检测，
            #   就会出现"M3↔M8 被豁免却仍被判成环"的自相矛盾。
            #   豁免的唯一性：环只由"**未豁免**的边"构成。
            if (tree["name"], fn, inc) in ALLOW:
                continue
            graph[info["mod"]].add(inc_mod)
    color = {}

    def dfs(m):
        color[m] = 1
        for d in sorted(graph.get(m, ())):
            if color.get(d) == 1:
                return [m, d]
            if color.get(d) is None:
                r = dfs(d)
                if r:
                    return [m] + r
        color[m] = 2
        return None

    cycle = None
    for m in sorted(graph):
        if color.get(m) is None:
            cycle = dfs(m)
            if cycle:
                break
    return v, unreg, cycle, files


def header_pairs(tree):
    """判据 (e)：**头文件之间不得互相 include**。

    为什么需要它（这是模块图看不见的空白）：
      现行判据 (a) 只看"模块 DAG"，(c) 只看"模块级无环"。
      **同一个模块内的两个头互引**，两条判据都不会报——
      因为 `inc_mod == self_mod` 被当成自引用忽略。
      而 `#ifndef` 守卫会让它**静默截断**：先展开的那一个读到一半就停。
      ⇒ 形式合规、实质没拆。判据 (e) 只盯这一件事。

    返回 `[(h1, h2, 行号)]`：h1 include 了 h2，且 h2 也 include 了 h1。
    """
    root = tree["path"]
    incs = {}
    for fn in sorted(os.listdir(root)) if os.path.isdir(root) else []:
        if not fn.endswith(".h"):
            continue
        path = os.path.join(root, fn)
        with open(path, encoding="utf-8", errors="replace") as f:
            src = f.read()
        # 去掉注释**但保留字符串** —— 否则 `#include "x.h"` 会被一起删掉
        out = []
        i, n = 0, len(src)
        while i < n:
            if src.startswith("//", i):
                j = src.find("\n", i)
                i = n if j < 0 else j
                continue
            if src.startswith("/*", i):
                j = src.find("*/", i + 2)
                i = n if j < 0 else j + 2
                continue
            out.append(src[i])
            i += 1
        code = "".join(out)
        incs[fn] = re.findall(r'#\s*include\s+"([^"]+)"', code)
    pairs = []
    for a in sorted(incs):
        for b in incs[a]:
            if b in incs and a in incs[b]:
                pairs.append((a, b, 0))
    return pairs


def header_cycles(tree):
    """判据 (f)：**纯头文件**依赖图的环。

    ## 为什么 (e) 不够

      (e) 只抓"两个头**互相** include"（1 对 1 的互引）。
      而三个头**接力**成环 —— `a.h → b.h → c.h → a.h` ——
      (e) **看不见**（没有任何一对是互引），(c) 也看不见（同一模块内时被当自引用）。

      那种环的**病**与 (e) 完全一样：`#ifndef` 守卫会让**先展开的那一个**
      读到一半就停 ⇒ 形式合规、实质没拆。

    ## 图怎么建

      只收 `.h` 文件；**只收项目内的头**（`inc` 必须在 `incs` 里）；
      边 = `h1 -> h2`；**模块名用 `MODULES_*` 的映射**，
      映射不到的头（未登记）用**文件名**当节点（不让它静默消失）。

      注释里出现的 `#include` 不算 —— 与 (e) 用同一个剥注释的写法。

    返回 `[['a.h', 'b.h', 'c.h', 'a.h']]`（每个环是一条闭合路径）。
    """
    root = tree["path"]
    incs = {}
    for fn in sorted(os.listdir(root)) if os.path.isdir(root) else []:
        if not fn.endswith(".h"):
            continue
        path = os.path.join(root, fn)
        with open(path, encoding="utf-8", errors="replace") as f:
            src = f.read()
        out = []
        i, n = 0, len(src)
        while i < n:
            if src.startswith("//", i):
                j = src.find("\n", i)
                i = n if j < 0 else j
                continue
            if src.startswith("/*", i):
                j = src.find("*/", i + 2)
                i = n if j < 0 else j + 2
                continue
            out.append(src[i])
            i += 1
        incs[fn] = re.findall(r'#\s*include\s+"([^"]+)"', "".join(out))

    graph = {fn: [b for b in incs[fn] if b in incs] for fn in incs}

    cycles = []
    color = {}

    def dfs(u, stack):
        color[u] = 1
        stack.append(u)
        for w in sorted(graph.get(u, ())):
            if color.get(w) == 1:
                cycles.append(stack[stack.index(w):] + [w])
            elif color.get(w) is None:
                dfs(w, stack)
        stack.pop()
        color[u] = 2

    for u in sorted(graph):
        if color.get(u) is None:
            dfs(u, [])
    return cycles


# ---------------------------------------------------------------------------
# 基线：**三个不同的量**（见 `tools/check_modules.baseline.tsv` 的逐字说明）
#
#   ① max_header_cycles  判据 (f) 的头文件图环数          —— **新增覆盖**，不是欠账
#   ② max_module_cycles  判据 (c) 的模块环数（未豁免的边）
#   ③ max_allow_edges    ALLOW 表条数                      —— **真欠账**：只许变少
#
# 三者**不许合并**：今天 (f)=0、(c)=0 而 ALLOW=4 ⇒ 合并会得出
# "(f)=0 ⇒ 没有欠账"这个**错的**结论。
# ---------------------------------------------------------------------------
BASELINE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "check_modules.baseline.tsv")


def read_baseline(path=BASELINE):
    """读基线，返回 `dict`。

    缺文件 ⇒ `max_* = 0`、具名表空 ⇒ **相当于"不允许任何欠账"**（最严格）。
    """
    b = {"max_header_cycles": 0, "max_module_cycles": 0, "max_allow_edges": 0,
         "header_cycles": [], "module_cycles": [], "allow": []}
    if not os.path.exists(path):
        return b
    for line in open(path, encoding="utf-8", errors="replace").read().splitlines():
        line = line.strip()
        if not line.startswith("#"):
            continue
        f = line[1:].split()
        if not f:
            continue
        if f[0] == "max_header_cycles" and len(f) >= 2:
            b["max_header_cycles"] = int(f[1])
        elif f[0] == "max_module_cycles" and len(f) >= 2:
            b["max_module_cycles"] = int(f[1])
        elif f[0] == "max_allow_edges" and len(f) >= 2:
            b["max_allow_edges"] = int(f[1])
        elif f[0] == "header_cycle" and len(f) >= 2:
            b["header_cycles"].append(" ".join(f[1:]))
        elif f[0] == "module_cycle" and len(f) >= 2:
            b["module_cycles"].append(" ".join(f[1:]))
        elif f[0] == "allow" and len(f) >= 4:
            b["allow"].append((f[1], f[2], f[3]))
    return b


def _ceiling_fails(b, n_header, n_module, n_allow):
    """**硬上限**：基线值不得高于"该量可能达到的值"。

    ## 为什么必须有这一条（它才是"提高基线 ⇒ FAIL"的真闸）

      `_count_guard` 的规则 ① 是 `实际 > 基线 ⇒ FAIL`。规则 ② 是
      `实际 < 基线 ⇒ 提示`。⇒ **把基线写大**（0→99）落到规则 ② ⇒ **只提示**。

      `[实测]` 我照 `max_high` 的字面先做了一遍：`#max_header_cycles 0→1`
      实测 **rc=0 + 一行提示** —— 那正是"写大就能让门禁永远绿"的形态。

      ⇒ `max_high` 那种语义只有在**实际值总在上限上**时才拦得住；本仓三条量的
        实际值今天是 0/0/4 ⇒ 规则 ② 是常态 ⇒ **必须补一条独立判据**。

    ## 硬上限怎么定（**正确语义 = 实测值**）

      ```text
      硬上限 = **实测值**  （不是「实测 + 具名数」）
      ⇒ 写大一格 ⇒ 基线 > 硬上限 ⇒ **FAIL**。
      ⇒ 要把基线写大，**实际值必须先变大**（那时欠账真的增加了 ⇒ 规则 ① 会红）。
      ⇒ 具名登记只负责「解释每一条是谁」，**不给基线加额度**。
      ```

      ## 为什么不是「实测 + 具名数」—— 那段被否掉的第一版

      ```text
      `[实测]` 第一版写成 `cap = 实际 + 具名数`，于是
        「写大基线 + 顺手加具名」能**同时**把 cap 抬上去
        ⇒ **自证循环** ⇒ `#max_allow_edges 4→5` 实测 **rc=0**（本该红）。
      ⇒ 一个由「被约束方自己填的数」参与决定的上限，不构成上限。
      ⇒ 而具名登记仍然是有用的 —— 它逐条可查，正是 P-51 要的「一切显式化」，
        只是它的作用**不在上限上**。
      ```
    """
    fails = []
    # ⚠ **硬上限 = 实测值**，不是"实测 + 具名数"。
    #
    #   `[实测]` 我第一版写成 `cap = 实际 + 具名数`，于是"写大基线 + 顺手加具名"
    #   能同时把 cap 抬上去 ⇒ **自证循环** ⇒ `#max_allow_edges 4→5` 实测 **rc=0**。
    #   ⇒ 正确语义：**基线只能钉住"现在有多少"**。
    #     要把基线写大，**实际值必须先变大**（那时欠账真的增加了 ⇒ 规则 ① 会红）。
    #     具名登记只负责"解释每一条是谁"，**不给基线加额度**。
    cap_h = n_header
    cap_m = n_module
    cap_a = n_allow
    if b["max_header_cycles"] > cap_h:
        fails.append("基线 #max_header_cycles %d **高于实测 %d**"
                     " ⇒ **基线被写大了**（只许变紧、不许变松）"
                     % (b["max_header_cycles"], cap_h))
    if b["max_module_cycles"] > cap_m:
        fails.append("基线 #max_module_cycles %d **高于实测 %d**"
                     " ⇒ **基线被写大了**"
                     % (b["max_module_cycles"], cap_m))
    if b["max_allow_edges"] > cap_a:
        fails.append("基线 #max_allow_edges %d **高于实测 %d**"
                     " ⇒ **基线被写大了**"
                     % (b["max_allow_edges"], cap_a))
    return fails


def _count_guard(label, now, base, named_now, named_base, fails, hints):
    """**四条防护**（学 `max_high` / `max_debt`）——三个量共用这一个实现。

    | 规则 | 结果 | 为什么 |
    |---|---|---|
    | ① 实际 > 基线 | **FAIL** | 否则把基线写成 99 ⇒ 门禁永远绿 |
    | ② 实际 < 基线 | 提示 | 否则改好之后基线停在高位 ⇒ 容忍度被悄悄放大 |
    | ③ 现在有、但没具名登记 | **FAIL** | 新增的未登记欠账 |
    | ④ 登记了但现在没有 | 提示 | 欠账已消失 ⇒ 该删 |

    ⚠ **"把基线写大"由 `_ceiling_fails` 抓**：规则 ② 在那种情形下只会给提示
      （`[实测]` 不补那一条时，`#max_* 0→1` 是 rc=0 + 提示 ⇒ 假的"提高 ⇒ FAIL"）。
    """
    if now > base:
        fails.append("%s = %d **超过**基线 %d ⇒ **新增了 %d 处未登记的欠账**"
                     % (label, now, base, now - base))
    elif now < base:
        hints.append("%s = %d **低于**基线 %d ⇒ **请把基线降成 %d**"
                     "（基线只能变紧、不能变松）" % (label, now, base, now))
    for n in named_now:
        if n not in named_base:
            fails.append("%s 项 `%s` **未在基线里具名登记**" % (label, n))
    for n in named_base:
        if n not in named_now:
            hints.append("基线登记的 %s 项 `%s` **现在不存在** ⇒ 请从基线删掉"
                         % (label, n))


def check_module_baseline(all_cycles, all_headcycles, allow_pairs, verbose=True):
    """把三条基线与实测对拍。返回 `(n_fails, fails, hints)`。"""
    b = read_baseline()
    fails, hints = [], []

    named_hc = [" ".join(c) for c in all_headcycles]
    named_mc = [" ".join(c) for c in all_cycles]
    named_al = sorted(allow_pairs)

    # ★ **先查硬上限**（"基线被写大"）—— 它独立于下面三条规则，
    #   因为规则 ② 在"实际 < 基线"时只给提示，拦不住写大的基线。
    fails.extend(_ceiling_fails(b, len(all_headcycles), len(all_cycles),
                                len(allow_pairs)))

    _count_guard("头文件图环数 (f)", len(all_headcycles), b["max_header_cycles"],
                 named_hc, b["header_cycles"], fails, hints)
    _count_guard("模块环数 (c)", len(all_cycles), b["max_module_cycles"],
                 named_mc, b["module_cycles"], fails, hints)
    _count_guard("ALLOW 条数 (a)", len(allow_pairs), b["max_allow_edges"],
                 named_al, sorted(b["allow"]), fails, hints)

    if verbose:
        print()
        print("  ---- 基线（tools/check_modules.baseline.tsv）----")
        print("    #max_header_cycles %d（实测 %d）  #max_module_cycles %d（实测 %d）"
              "  #max_allow_edges %d（实测 %d）"
              % (b["max_header_cycles"], len(all_headcycles),
                 b["max_module_cycles"], len(all_cycles),
                 b["max_allow_edges"], len(allow_pairs)))
        if fails:
            print("    ⇒ **FAIL**")
            for x in fails:
                print("      · " + x)
        if hints:
            print("    ⇒ 提示（**不 FAIL**，但请照做）")
            for x in hints:
                print("      · " + x)
        if not fails and not hints:
            print("    ⇒ 与基线一致（**只能变紧、不能变松**）")
    return len(fails), fails, hints


def main():
    as_json = "--json" in sys.argv
    out = {"trees": [], "ok": True}
    all_cycles = []
    all_headcycles = []
    allow_pairs = sorted((t, fn, inc) for (t, fn, inc) in ALLOW)

    if not as_json:
        print("=" * 74)
        print("C 实现模块划分检查（KERNEL.md §7A）")
        print("=" * 74)

    for tree in TREES:
        v, unreg, cycle, files = check_tree(tree)
        hpairs = header_pairs(tree)
        hcycles = header_cycles(tree)
        n_scanned = len(files)
        n_mod = sum(1 for i in files.values() if i["mod"] is not None)
        rec = {"tree": tree["name"], "path": tree["path"],
               "scanned": n_scanned, "mapped": n_mod,
               "violations": [list(x[:4]) for x in v], "unregistered": unreg,
               "cycle": cycle, "header_pairs": [list(x[:2]) for x in hpairs],
               "header_cycles": [list(x) for x in hcycles]}
        out["trees"].append(rec)
        if cycle:
            all_cycles.append([tree["name"]] + list(cycle))
        for hc in hcycles:
            all_headcycles.append([tree["name"]] + list(hc))
        if as_json:
            continue
        print()
        print("-" * 74)
        print(f"  树 {tree['name']}  {tree['path']}   扫描 {n_scanned} 个 .c/.h"
              f"（其中 {n_mod} 个能映射到模块，{n_scanned - n_mod} 个未登记）")
        print("-" * 74)
        if not files:
            print(f"  （目录不存在或为空 ⇒ 跳过）")
            continue
        if unreg:
            print(f"  (a2) 未登记模块（**不受任何依赖规则约束** ⇒ 等于无门禁）：{len(unreg)} 个")
            print(f"       {', '.join(unreg)}")
        if v:
            for fn, mod, inc, inc_mod, allowed in v:
                print(f"  FAIL(a) {fn}（{mod}）include {inc}（{inc_mod}）")
                print(f"          允许：{allowed}")
        else:
            print("  PASS (a)：所有**已登记**模块的 #include 都在允许集内")
        if cycle:
            print(f"  FAIL(c)：检测到环 {' -> '.join(cycle)}")
        else:
            print("  PASS (c)：依赖图无环")
        if hpairs:
            for a, b, _ in hpairs:
                print(f"  FAIL(e)：头文件互引 {a} <-> {b}"
                      f"（#ifndef 守卫会静默截断；同模块时 (a)/(c) 看不见）")
        else:
            print("  PASS (e)：头文件之间无互引")
        if hcycles:
            for hc in hcycles:
                print(f"  FAIL(f)：头文件图成环 {' -> '.join(hc)}"
                      f"（(e) 只抓 1 对 1 互引，抓到接力环的是本条）")
        else:
            print("  PASS (f)：头文件依赖图无环")

        if tree["enforce"] and (v or cycle or hpairs or hcycles):
            out["ok"] = False

    if as_json:
        nf, fails, hints = check_module_baseline(all_cycles, all_headcycles,
                                                 allow_pairs, verbose=False)
        out["baseline"] = {"fails": fails, "hints": hints}
        out["ok"] = out["ok"] and (nf == 0)
        sys.stdout.write(json.dumps(out, ensure_ascii=False, indent=1) + "\n")
        return 0 if out["ok"] else 1

    nfails, _f, _h = check_module_baseline(all_cycles, all_headcycles, allow_pairs)
    if nfails:
        out["ok"] = False

    print()
    print("=" * 74)
    nv = sum(len(t["violations"]) for t in out["trees"])
    nc = sum(1 for t in out["trees"] if t["cycle"])
    nh = sum(len(t.get("header_pairs", [])) for t in out["trees"])
    nhc = sum(len(t.get("header_cycles", [])) for t in out["trees"])
    if out["ok"]:
        print(f"PASS 两棵树共 0 处违反 §7A（扫描 "
              f"{sum(t['scanned'] for t in out['trees'])} 个文件，"
              f"判据 a/a2/c/e/f + 三条基线）")
        return 0
    print(f"FAIL 两棵树共 {nv} 处方向违规 + {nc} 处模块环 + {nh} 处头文件互引"
          f" + {nhc} 处头文件接力环 + {nfails} 条基线违反")
    return 1


if __name__ == "__main__":
    sys.exit(main())
