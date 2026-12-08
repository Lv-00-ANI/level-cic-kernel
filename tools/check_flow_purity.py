#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""check_flow_purity.py —— **流程文件的纯度判据**（K-7A.9 / K-7A.10 / K-7A.11）

## 为什么它必须换机制（这一节是 2026-11 重写的原因）

第一版是**纯文本扫描**（在 `.c` 正文里找 `switch` / `LZ2_T_` / `lz2_get(` …）。
对抗性审核用 **40 个探针**实测：**22 个绕过**。根因不是"正则写漏了"，是**机制错**：

  「这一层有没有那份**能力**」是**符号级**事实；
  而文本扫描量的是「某个文件正文里有没有那几串**字符**」。

  ⇒ 把 `switch` 搬进另一个 TU、一次 `typedef`、一个 `extern` 声明、
    甚至放一个**空文件**当诱饵，都能让文本扫描看不见。

## 现在的三层判据（从弱到强）

```text
① 文本形状（保留，作为**快速失败**与可读诊断）
   switch / LZ2_T_ / struct lz2_tnode / 访问器家族 / *_int.h / 圈复杂度
   ⚠ 它们**不是**主判据 —— 主判据是 ②③（见下）

② **链接期符号允许表**（`nm -u`）—— **主判据**
   流程文件最终一定会 **调用** 它用到的东西。`nm -u` 列出这些"未定义符号"，
   然后逐个要求它们落在**允许表**里。
   ⇒ 这是"能力"级别的判据，而且**绕不过去**：
     · helper TU 里藏 `switch` ⇒ 流程文件必须调 `lz2_flow_tag()` 之类
       ⇒ 那个符号**不在允许表**里 ⇒ 红
     · 手写 `extern lz2_inf_fix(...)` ⇒ `nm -u` 里出现 `lz2_inf_fix` ⇒ 红
     · 想伪装成 `lz2_check` ⇒ **链接期符号冲突**，装不成

③ **预处理后的真实 include 集合**（`gcc -E`）—— 封堵 `#include` 的三种绕过
   第一版只匹配 `#include "…_int.h"` 的字面量 ⇒ 审核实测三种绕过：
     · `#define SEAM "infer_int.h"` + `#include SEAM`
     · `#include <infer_int.h>`（尖括号）
     · `#include "backdoor.h"`（后者内部再 include `_int.h`）
   ⇒ 用 `gcc -E` 取**展开后**的 `# 1 "<path>"` 行 ⇒ 那是真实的头文件集合，
     宏、尖括号、传递闭包**全都算在内**。
```

## 沉默跳过是禁止的（K-7A.15）

```text
· 目录里**一个** `*_flow.c` 都没有           ⇒ FAIL
· 某个 `*_flow.c` **一个函数都没有**（空诱饵） ⇒ FAIL
· `gcc` / `nm` 跑不起来（拿不到符号表）       ⇒ FAIL（**不许**降级成"跳过 ②"）
```

第一版只查"文件名集合非空" ⇒ 审核实测：放一个**0 字节**的 `foo_flow.c`
就能让它从红变绿。现在两条都查。

## 诚实边界（写在判据里，不是写在报告里）

```text
· 它判的是"**调用了什么**"，不是"**算出了什么**"。
  流程文件可以调 `lz2_check` 一千次做一件业务上的事 —— 那仍然是
  "编排两个合法步骤"，不是"自己实现判定"。K-7A.9 的 ⑤
  （判定结果不得由本文件算出）在**语义**上仍然只能靠人读；
  本判据做的是把它压缩到"只看调用了哪些符号"这一个维度。

· **唯一剩下的绕过：直接读结构体字段**（**没有函数调用**）。
  `term.h` 把 `struct lz2_tnode` 与 `lz2_arena.terms` **完全公开**
  ⇒ 一句 `a->terms[t].tag == 3u` 不需要任何符号 ⇒ `nm -u` 看不见、
  `gcc -E` 也看不见（`term.h` 本来就在允许集里）。

  `[实测]` 审核 agent-10 的 `b03` 探针就是这样绕的，而它能**编译通过**。

  ⇒ **这不是判据能修的**：它是 `term.h` 的**表示层**问题
    （`struct lz2_tnode` 不是不透明的，与 `lz2_theta` 相反）。
    正确修法是把节点结构改成不透明 + 提供语义访问器，
    那是波及全部 15 个业务模块的重构，**登记为后续工单**（不在这里假装解决）。

  ⇒ 在那之前，这条绕过靠**代码评审**兜住。本判据的立场是：
    **明说这个洞存在**，而不是给出"已经守住了"的错觉。

· 复杂度是**近似**（数 if/for/while/&&/||/?，**排除预处理行**），
  且**拆函数是它的根本盲区** —— 那一维由 ② 兜住（拆函数不改变调用了哪些符号）。
```
"""
import io
import os
import re
import shutil
import subprocess
import sys
import tempfile

try:
    sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8", errors="replace")
except Exception:            # pragma: no cover
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src", "kernel2")
CFG = os.path.join(SRC, "config")

# ======================================================================
# ② 符号允许表 —— **主判据**
# ======================================================================
# 每一项都必须能追到 KERNEL.md 的一条：流程层**允许**调什么。
#
# ⚠ 新增一个符号进这张表 = 扩大流程层的能力 ⇒ 必须同时给出理由。
#   这张表是**白名单**，所以"漏登记一个合法的"会假红（安全方向），
#   而"多登记一个非法的"会假绿（危险方向）—— 审查时看的是后者。
ALLOWED_SYMS = {
    # ---- 三个具名入口（K-7A.12 ③）----
    #   两代都登记：`lz2_check/infer/conv` 是**业务层**入口（`kernel_flow.c` 调它们），
    #   `lz2_kernel_*` 是**总流程层**入口（其它流程文件调它们）。
    #   ⚠ 这两代同时在表里是**有意的**：`kernel_flow.c` 自己就是 L4，
    #     它当然要调 L2/L3；而"别的流程文件调总流程"也是合法的编排。
    "lz2_check", "lz2_infer", "lz2_conv",
    "lz2_check_fuel",          # `lz2_check` 的带预算出口版本（D2，见 infer.h）
    "lz2_kernel_check", "lz2_kernel_infer", "lz2_kernel_conv",
    "lz2_kernel_init", "lz2_kernel_fuel_spent", "lz2_kernel_set_fuel",
    "lz2_kernel_theta_depth", "lz2_kernel_sizeof",
    "lz2_kernel_placement_new",
    # ---- Θ 的生命周期（K-7A.12 ②）----
    "lz2_theta_init", "lz2_theta_clear", "lz2_theta_depth",
    "lz2_theta_lookup", "lz2_theta_lookup_ex",
    # ---- Δ 的生命周期（R-δ-ONCE）----
    "lz2_delta_init", "lz2_delta_clear", "lz2_delta_has", "lz2_delta_add",
    # ---- 预算（K-3.6b）----
    "lz2_fuel_default",
    # ---- Verdict 的形状（K-7A.12 ④"归一 Verdict 的形状"）----
    "lz2_v_yes", "lz2_v_no", "lz2_v_inc", "lz2_v_err",
    "lz2_v_is_yes", "lz2_v_is_no", "lz2_v_is_inc", "lz2_v_has_err",
    # ---- 诊断（不改变任何判定）----
    "lz2_err_name",
    # ---- 参数检查（K-7A.9 的 allow-list **明文允许**"不变量"）----
    #   第一版把 `lz2_arena_*` 整族禁掉 ⇒ 审核记为**假阳性**：
    #   `lz2_arena_invariant` 只看 arena 的整体结构，不给任何节点视图。
    "lz2_arena_invariant",
    "lz2_env_obj_ctx_init",   # R194：对象层合成根
    "lz2_env_from_obj",   # R194：对象层合成根
}

# ======================================================================
# ③ 允许的 include（预处理后）
# ======================================================================
ALLOWED_HEADERS = {
    "term.h", "infer.h", "conv.h", "theta.h", "whnf.h", "level.h",
    "kernel_flow.h", "subst.h", "posjudge.h", "sig.h", "argcheck.h",
    "obj_flow.h", "env_adapter.h",   # R194：合成根与它的两个对端
    "obj.h",
    # config/
    "limits.h", "budget.h", "config.h",
}
ALLOWED_SYS_HEADERS = {
    "stddef.h", "stdint.h", "stdbool.h", "limits.h", "stdlib.h", "string.h",
    "stdio.h", "assert.h", "stdarg.h", "inttypes.h", "float.h",
}

# ======================================================================
# ① 文本形状（快速失败 + 可读诊断）
# ======================================================================
RULES = [
    ("①", "switch 分派", re.compile(r"\bswitch\s*\("), "code"),
    ("②", "LZ2_T_* 标签常量", re.compile(r"\bLZ2_T_[A-Z]"), "code"),
    ("③", "struct lz2_tnode（节点指针声明）",
     re.compile(r"\bstruct\s+lz2_tnode\b"), "code"),
    # ④ 只列**真正的节点/表访问器**。
    #    第一版把 `is_\w+` 整族禁掉 ⇒ 审核记为假阳性（`lz2_is_prop` 是判定函数，
    #    不是节点访问器）。它现在由 ② 以"不在允许表"的方式被判 —— 类别正确。
    ("④", "节点/表访问器直调",
     re.compile(r"\blz2_(get|get_app_\w+|table_\w+|try_\w+|bvar_\w+|"
                r"app_\w+|binding_\w+|const_\w+|sort_\w+|var_\w+|"
                r"ind_\w+|construct_\w+|case_\w+|fix_\w+|letin_\w+|"
                r"struct_eq\w*|fill)\s*\("), "code"),
    ("⑤", "include 内部接缝 *_int.h（字面）",
     re.compile(r'#\s*include\s*[<"][^">]*_int\.h[">]'), "nounstr"),
]

MAX_COMPLEXITY = 5
# 阈值理由见 KERNEL.md K-7A.10：3 是从 K-7A.5（无防御判空的顶层函数）照搬的；
# 流程文件有判空链 ⇒ 3 会让任何带 3 个判空的 C 函数都过不了。


def strip_comments_strings(s):
    out = []
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "/" and i + 1 < n and s[i + 1] == "*":
            j = s.find("*/", i + 2)
            i = (n if j < 0 else j + 2)
            out.append(" ")
            continue
        if c == "/" and i + 1 < n and s[i + 1] == "/":
            j = s.find("\n", i)
            i = (n if j < 0 else j)
            continue
        if c in ('"', "'"):
            q = c
            i += 1
            while i < n and s[i] != q:
                if s[i] == "\\":
                    i += 1
                i += 1
            i += 1
            out.append(" ")
            continue
        out.append(c)
        i += 1
    return "".join(out)


def strip_comments_only(s):
    out = []
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "/" and i + 1 < n and s[i + 1] == "*":
            j = s.find("*/", i + 2)
            i = (n if j < 0 else j + 2)
            out.append(" ")
            continue
        if c == "/" and i + 1 < n and s[i + 1] == "/":
            j = s.find("\n", i)
            i = (n if j < 0 else j)
            continue
        out.append(c)
        i += 1
    return "".join(out)


def strip_preproc(s):
    """去掉预处理行（含反斜杠续行）。

    ★ 修一个**假阳性**：`\\bif\\b` 会命中 `#if`。审核实测：
      5 个 `#if defined(...)` + 1 个真 `if` ⇒ 复杂度被数成 7（应 2）。
      `testif.h` 那套测试构建开关一旦进流程文件就必红。
    """
    out = []
    cont = False
    for line in s.split("\n"):
        st = line.strip()
        if cont:
            cont = st.endswith("\\")
            out.append("")
            continue
        if st.startswith("#"):
            cont = st.endswith("\\")
            out.append("")
            continue
        out.append(line)
    return "\n".join(out)


def func_bodies(code):
    res = []
    pat = re.compile(r"(?m)^[A-Za-z_][\w \*]*?\b(\w+)\s*\([^;{]*\)\s*\{")
    pos = 0
    while True:
        m = pat.search(code, pos)
        if not m:
            break
        i = m.end() - 1
        depth = 0
        while i < len(code):
            if code[i] == "{":
                depth += 1
            elif code[i] == "}":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        res.append((m.group(1), code[m.end():i]))
        pos = i + 1
    return res


def complexity(body):
    body = strip_preproc(body)
    n = 1
    n += len(re.findall(r"\bif\b", body))
    n += len(re.findall(r"\bfor\b", body))
    n += len(re.findall(r"\bwhile\b", body))
    n += len(re.findall(r"&&", body))
    n += len(re.findall(r"\|\|", body))
    n += len(re.findall(r"\?", body))
    return n


# ======================================================================
# ② 符号表：编译 + nm -u
# ======================================================================
def undefined_syms(path):
    """返回 (symbols, err)。err 非 None ⇒ **判据失败**（不许静默跳过）。

    ★ **SA-1（2026-11 修）**：中间 `.o` 放在**系统临时目录**（`tempfile.mkdtemp()`），
      **不**放在 `build/`。
      原因链：
        ① 固定路径 `build/_fp_chk.o` 是**共享产物** ⇒ 并发的判据进程互相覆盖
        ② 改成 PID 唯一路径解决了覆盖，但 `check_shared_artifact.py`（正确地）
           仍把"在 `build/` 下写文件"认成"写共享产物"，并要求 `with XxxLock(...)`
           ⇒ `[实测]` 它报 `INC-208-01` 复算失败
        ③ ⇒ 正确解法不是"加锁"，而是**别写共享位置**：
           "不需要锁"比"记得加锁"强（锁会忘，位置不会）。
    """
    tmpdir = tempfile.mkdtemp(prefix="lz2_fp_")
    obj = os.path.join(tmpdir, "probe.o")
    try:
        r = subprocess.run(
            ["gcc", "-std=c11", "-c", "-Isrc/kernel2", "-Isrc/kernel2/config",
             "-o", obj, path],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            cwd=ROOT)
        if r.returncode != 0:
            return None, "gcc 编译失败：%s" % (r.stderr or "").strip().split("\n")[0][:120]
        n = subprocess.run(["nm", "-u", obj], capture_output=True, text=True,
                           encoding="utf-8", errors="replace", cwd=ROOT)
        if n.returncode != 0:
            return None, "nm 失败：%s" % (n.stderr or "").strip()[:120]
        syms = set()
        for line in (n.stdout or "").split("\n"):
            parts = line.split()
            if len(parts) >= 2 and parts[-2] in ("U",):
                syms.add(parts[-1])
        return syms, None
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


# ======================================================================
# ③ 真实 include 集合：gcc -E
# ======================================================================
def real_includes(path):
    """返回 (项目内头文件集合, 工具链头文件个数, err)。

    ★ **按路径分类，不按名字**：`gcc -E` 的 `# 1 "<path>"` 行里，
      工具链自带的头（mingw 的 `_mingw.h` / `corecrt.h` / `vadefs.h` …）
      路径在系统目录下，**不属于本项目**。
      ⇒ 只有**路径落在 `src/` 下**的头才算"项目头"，其余只计数不判。
      这比维护一张"系统头白名单"可靠：换工具链/换平台都不用改判据。
    """
    r = subprocess.run(
        ["gcc", "-E", "-Isrc/kernel2", "-Isrc/kernel2/config", path],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=ROOT)
    if r.returncode != 0:
        return None, 0, "gcc -E 失败"
    src_abs = os.path.abspath(SRC).lower()
    self_abs = os.path.abspath(path).lower()
    proj = set()
    other = 0
    for line in (r.stdout or "").split("\n"):
        m = re.match(r'#\s+\d+\s+"([^"]+)"', line)
        if not m:
            continue
        p = m.group(1)
        if p.startswith("<"):
            continue
        ap = os.path.abspath(os.path.join(ROOT, p)).lower()
        if ap == self_abs:
            continue                      # 源文件自己不是"被引入的头"
        if ap.startswith(src_abs):
            base = os.path.basename(p.replace("\\", "/"))
            if base:
                proj.add(base)
        else:
            other += 1
    return proj, other, None


def main():
    argv = sys.argv[1:]
    strict = "--strict" in argv
    fails = []
    checked = 0

    files = []
    if os.path.isdir(SRC):
        files = sorted(f for f in os.listdir(SRC) if f.endswith("_flow.c"))

    print("=" * 78)
    print("流程文件纯度（K-7A.9 五条禁令 / K-7A.10 复杂度 / K-7A.11 接缝）")
    print(" 主判据 = ② 链接期符号允许表 + ③ 预处理后的 include 集合")
    print("=" * 78)

    if not files:
        print("  FAIL  一个 *_flow.c 都没有 ⇒ 空集合上不许报通过（K-7A.15）")
        print()
        print("PASS 0/0")
        return 1

    for f in files:
        path = os.path.join(SRC, f)
        raw = io.open(path, encoding="utf-8", errors="replace").read()
        code = strip_comments_strings(raw)
        code_ns = strip_comments_only(raw)
        checked += 1
        hit = False
        print()
        print("--- %s (%d 行) ---" % (f, raw.count("\n") + 1))

        # 空诱饵守卫（K-7A.15 的第二条）
        bodies = func_bodies(code)
        if not bodies:
            print("  FAIL  **一个函数都没有** ⇒ 不能作为被把关的流程文件（K-7A.15）")
            fails.append("%s 空诱饵" % f)
            continue
        print("  ok    函数体 %-24s (%d 个)" % ("", len(bodies)))

        # ---- ① 文本形状 ----
        for tag, desc, rx, which in RULES:
            hay = code_ns if which == "nounstr" else code
            ms = list(rx.finditer(hay))
            if ms:
                hit = True
                for m in ms[:3]:
                    ln = hay[:m.start()].count("\n") + 1
                    print("  FAIL  %s %-24s L%-5d %s"
                          % (tag, desc, ln, m.group(0).strip()[:36]))
                fails.append("%s %s" % (f, tag))
            else:
                print("  ok    %s %-24s (0 处)" % (tag, desc))

        # ---- ② 符号允许表（主判据）----
        syms, err = undefined_syms(path)
        if err is not None:
            print("  FAIL  ② 符号表 %-24s %s" % ("", err))
            fails.append("%s ②不可判定" % f)
            hit = True
        else:
            bad = sorted(syms - ALLOWED_SYMS)
            # libc 符号不算（printf/memcpy/...）—— 它们不碰内核内部
            bad = [s for s in bad if s.startswith("lz2_")]
            if bad:
                hit = True
                print("  FAIL  ② 符号表 %-24s 调用了 %d 个**不在允许表**的符号："
                      % ("", len(bad)))
                for s in bad[:8]:
                    print("        · %s" % s)
                fails.append("%s ②" % f)
            else:
                print("  ok    ② 符号表 %-24s (0 个越界；共 %d 个 lz2_ 符号)"
                      % ("", len([s for s in syms if s.startswith("lz2_")])))

        # ---- ③ 真实 include 集合 ----
        incs, n_toolchain, err = real_includes(path)
        if err is not None:
            print("  FAIL  ③ include %-24s %s" % ("", err))
            fails.append("%s ③不可判定" % f)
            hit = True
        else:
            outside = sorted(x for x in incs if x not in ALLOWED_HEADERS)
            if outside:
                hit = True
                print("  FAIL  ③ include %-24s 引入了 %d 个不允许的**项目**头："
                      % ("", len(outside)))
                for x in outside[:8]:
                    print("        · %s" % x)
                fails.append("%s ③" % f)
            else:
                print("  ok    ③ include %-24s (%d 个项目头，全在允许集内；"
                      "工具链头 %d 个不判)"
                      % ("", len(incs), n_toolchain))

        # ---- ⑥ 圈复杂度 ----
        worst, wname = 0, "-"
        for name, body in bodies:
            c = complexity(body)
            if c > worst:
                worst, wname = c, name
        ok6 = worst <= MAX_COMPLEXITY
        print("  %s ⑥ 圈复杂度 %-23s 最大 %d（%s），上限 %d"
              % ("ok   " if ok6 else "FAIL", "", worst, wname, MAX_COMPLEXITY))
        if not ok6:
            hit = True
            fails.append("%s ⑥" % f)

        if not hit:
            print("  ⇒ 纯净（五条形状 + 符号表 + include 集合 + 复杂度）")

    print()
    print("=" * 78)
    if fails:
        print("✗ 失败 %d 条：%s" % (len(fails), ", ".join(fails[:8])))
        print("PASS 0/%d" % checked)
        return 1
    print("✓ %d 个流程文件全部纯净（符号表 + include 集合 + 形状 + 复杂度）"
          % checked)
    if strict:
        print("  （--strict：本条判据没有「宽松档」—— 两种档位判同一件事）")
    print("PASS %d/%d" % (checked, checked))
    return 0


if __name__ == "__main__":
    sys.exit(main())
