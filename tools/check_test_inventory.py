"""check_test_inventory.py —— `run_all_c` 的**测试集合 + 断言数**基线。

## 为什么（对抗性审核 2026-11-14 的头号发现）

`tools/run_all_c.py` 是 24 条门禁里**唯一真正跑内核**的判据。
但它只判「能编译 + rc=0 + 输出里能看见 `PASS n/n`」：

    [实测] "39/42 通过" 当 PASS
    [实测] 删掉一个测试文件 ⇒ 只要有另一个能跑，`total_fail` 仍是 0 ⇒ **rc=0**
    [实测] 把断言 `==` 改成 `>=` ⇒ rc 仍是 0 ⇒ **rc=0**

⇒ ⇒ **"42 个测试通过" 这个数掉了不会红；断言被改弱也不会红。**
   而审核实测证明：**"合法重构让内核变坏而全部 s=1 判据变绿"可做到**
   —— 那时**唯一的防线就是 run_all_c 的 42 个用例**，而它可被"删测试 / 改弱断言"打穿。

## 本判据做什么

  ① 从 `src/kernel2/*.c` 编译产物**枚举测试清单**（与 `run_all_c` 同一发现方式）
  ② 对每个测试，**静态数**「决定 rc 的断言条数」（复用 `run_all_c.has_rc_assertion` 的
     同族口径：`ck(` / `ok(` / `g_fail++` / `return 非 0` …）
  ③ 与 `tools/run_all_c.baseline.tsv` 比对：
       · **测试名集合**必须完全一致（少一个 ⇒ FAIL；多一个 ⇒ 提示登记）
       · **每个测试的断言条数**不许减少（**只许增、不许减**）
  ④ **无静默跳过**：清单为空 ⇒ FAIL；基线文件缺失 ⇒ FAIL

## 为什么"只许增不许减"

减一条断言 = 削弱判别力，而那正是审核实测的绕过路径。
增一条 = 加强，允许（不用改基线）。

## 用法
    python tools/check_test_inventory.py             # 报告
    python tools/check_test_inventory.py --strict    # 失败即 EXIT=1
    python tools/check_test_inventory.py --regen     # 重新生成基线（见下方警告）

⚠ `--regen` 会**放宽**基线 ⇒ 只在"确实删了测试/合并了测试"时用，且必须写明理由。
"""

import io
import os
import re
import sys
from _gate import gate_exit

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:                       # noqa: BLE001
    sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8", errors="replace")
# ★★ **ROOT-ANCHOR**：锚到脚本自身位置，不跟 cwd（对抗性审核 C 的发现 ②）
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src", "kernel2")
TESTS = os.path.join(ROOT, "tests", "kernel2")
BASELINE = os.path.join(ROOT, "tools", "check_test_inventory.baseline.tsv")

# 与 `run_all_c.py` 的 `AUX` 一致：这些 .c **不是**独立测试
AUX = {"conformance_main", "x44b_count", "x44b_nomemo", "probe_constants_cfg"}

# 「决定 rc 的断言」的静态形态（与 `run_all_c.has_rc_assertion` 同族，但这里**数条数**）
# ★ **UT-INV-01（2026-11 修）**：允许一个 `_suffix`
#
#   修前只有 `\bck\s*\(` ⇒ **不匹配** `ck_yes(` / `ck_fixed(` / `ck_buggy(` / `ck_lvl(`；
#   `\bok\s*\(` 同理不匹配 `ok_eq(`。`[实测]` 后果：
#
#       test_soundness     真实断言 41 条（40×`ck_fixed` + 1×`ck_buggy`）
#       本判据数到          **4**（那 4 是 4 条 `return 1;`）
#       ⇒ 「断言只许增不许减」对 test_soundness **零约束**：
#         把 41 条全删，门禁仍报 4→4，不出红。
#
#   ⇒ 助手名后面允许 `_\w+`。只增不减（新增模式只会让计数变大）。
ASSERT_PATTERNS = [
    re.compile(r"\bck(?:_\w+)?\s*\("),  # ck / ck_yes / ck_fixed / ck_buggy / ck_lvl
    re.compile(r"\bok(?:_\w+)?\s*\("),  # ok / ok_eq（test_cic_positivity 用 ok_eq）
    re.compile(r"\bchk(?:_\w+)?\s*\("), # chk / chk_xxx
    re.compile(r"\bcase_fail\s*\("),     # test_x44
    re.compile(r"\bstep\s*\("),          # test_a13
    re.compile(r"\bfail\s*\+\+|g_fail\s*\+\+|\*_fail\s*\+="),
    re.compile(r"\breturn\s+1\s*;"),     # 早退式失败
]


def strip_strings(s):
    """剥掉 C 字符串字面量与会话注释（保留代码形状）。

    ## ★★ 2026-11-14，对抗性审核 A 的实证绕过

      `[实测]` 在测试里写 `printf("ck(fake)\\n");`
      ⇒ 本判据的 `count_assertions` 把 `ck(` 数进去了
      ⇒ 断言计数 **8 → 9** ⇒ 判据报「变多了，允许」
      ⇒ ⇒ **往字符串里写一个 `ck(` 就能骗过「防削弱」判据**。
      更糟：攻击者可以**先加假 `ck(` 制造余量，再删真断言**。

      ⇒ 修法：计数前**剥字符串**（含 `"..."`、`'...'`、以及 C11 的 `u8"..."`）。
    """
    out = []
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == '"' or ch == "'":
            q = ch
            i += 1
            while i < n:
                if s[i] == "\\":
                    i += 2
                    continue
                if s[i] == q:
                    i += 1
                    break
                i += 1
            out.append(" ")          # 用空格占位，保持列宽无意义但结构完整
            continue
        out.append(ch)
        i += 1
    return "".join(out)


#: **恒真形状**（这些写法让断言不可能失败 ⇒ 等价于删掉它）
#:
#: `[实测]` 审核 A 的绕过：`ck(x == y, w)` → `ck(x == x, w)` / `ck(1 || x == y, w)`
#: ⇒ 断言条数不变，判别力归零。判据只数条数 ⇒ 完全看不见。
#
#: ⚠ **2026-11-14 第二次修正**：第一版把 `fne == 0 && sne == 0` 判成恒真
#:   （规则 `0 &&` 匹配到了 `== 0 &&` 里的那三个字符）
#:   ⇒ 误杀 **2 条真断言**（`test_cic_terms` 142→141、`test_term` 40→39）。
#:   ⇒ 修法：`0 &&` / `1 ||` 前面**必须是运算符或左括号**，
#:     不能是比较运算符的一部分（`==`、`!=`、`<=`、`>=`、`=`）
#:     —— 用负向后视 `(?<![=!<>])` 挡住。
_TAUTOLOGY_PATTERNS = [
    # `expr == expr`（同一标识符两边相同）—— 这是真的恒真
    re.compile(r"\b(\w+)\s*==\s*\1\b"),
    re.compile(r"\b(\w+)\s*!=\s*\1\b"),
    # `1 ||` / `!0 ||` / `true ||` —— 短路恒真
    # ★ 负向后视：前面不能是比较运算符的一部分
    re.compile(r"(?<![=!<>])(?:^|[\s(,])\s*(?:1|!0|true)\s*\|\|"),
    # `0 &&` / `false &&` —— 短路恒假（正向断言里等于永不触发）
    re.compile(r"(?<![=!<>])(?:^|[\s(,])\s*(?:0|false)\s*&&"),
]

#: 永远为假的标识符：在本文件里**从未被赋过非 0 值**
_ASSIGN_ZERO = re.compile(r"^\s*(?:static\s+)?(?:const\s+)?(?:\w+\s+)*(\w+)\s*=\s*(0|false)\s*;")
_ASSIGN_ANY = re.compile(r"^\s*(?:static\s+)?(?:\w+\s+)*(\w+)\s*=\s*[^;]+;")
#: 只声明不赋值（`static int g_never_run;`）⇒ 初值 0
#:
#: ⚠ **必须要求类型关键字**（2026-11-14，实测踩到）
#:   `[实测]` 第一版写成 `(?:\w+\s+)*(\w+)\s*=` 之类的宽松形态
#:   ⇒ `n = snprintf(...)` 这种**纯赋值**也被当成"声明不赋值"
#:   ⇒ `n` 被当成"永远为假" ⇒ `if (!n) { ... }` 之后整段被判死区
#:   ⇒ **test_x79 的断言从 10 掉到 4**（判据虚报"断言变少"）。
#:   ⇒ 修法：类型关键字**必须**出现（不是可选）。
_DECL_ONLY = re.compile(
    r"^\s*(?:static\s+)?(?:const\s+)?"
    r"(?:unsigned\s+|signed\s+)?"
    r"(?:int|char|long|short|bool|size_t|float|double|void)\b"
    r"[^=;,{}]*?\b(\w+)\s*;")


def _dead_scope_lines(text):
    """返回「被恒假条件/恒假分支包住」的**行号集合**（1-based）。

    ## 为什么（2026-11-14 第二轮对抗审核的 T5）

      `[实测]` 把整段断言包进 `if (g_never_run)`（恒假的静态全局）
      ⇒ 断言**条数不变** ⇒ 判据 rc=0
      ⇒ 而运行时只跑了 7 条，**3 条真断言永远不会执行**。

      ⇒ 这是"断言条数 ≠ 判别力"最核心的漏洞：**条数对了，但没有一条会跑**。

    ## 认哪些"恒假"

      ① `if (0)` / `if (false)` —— 字面常量
      ② `if (<标识符>)`，而该标识符在本文件里**只被赋 0/false、或只声明不赋值**

    ## ⚠ 能力边界

      · 只做**本文件内**的静态分析，不跨 TU，不做完整常量传播
      · 认不出的写法（`if (some_func())`、`if (x && y)`）一律当**活**
        （宁可少剥，不可误删 —— 误删会让判据**虚报**"断言变少"）
    """
    lines = text.split("\n")

    # ---- 第一步：找"永远为假"的标识符 ----
    #
    # ⚠ **只认文件级 `static` 全局**（2026-11-14，实测踩到）
    #
    #   `[实测]` 第一版把"只声明不赋值的变量"一律当恒假
    #   ⇒ 局部变量 `n` / `i` / `next` 落进去
    #   ⇒ `if (!n) { … }` 之后整段被判死区 ⇒ **test_x79 断言 10 → 4**。
    #   局部变量的"初值 0"**不意味着它永远为 0**（后面会被赋值）。
    #
    #   ⇒ 修法：恒假变量**必须是 `static` 文件级声明**（`static int g_x;` 或
    #     `static int g_x = 0;`），且**从未被赋过非 0 值**。
    #     这是 T5 那种绕过的唯一真实形态（`static int g_never_run;`）。
    zero_vars, other_vars = set(), set()
    for ln in lines:
        if not re.match(r"^\s*static\b", ln):
            continue                       # ★ 只要 `static`（文件级）
        m = _ASSIGN_ZERO.match(ln)
        if m:
            zero_vars.add(m.group(1))
            continue
        m = _ASSIGN_ANY.match(ln)
        if m:
            other_vars.add(m.group(1))
            continue
        m = _DECL_ONLY.match(ln)
        if m:
            zero_vars.add(m.group(1))
    # 任何地方被赋过非 0 值的，从 zero_vars 里剔除
    for ln in lines:
        m = _ASSIGN_ANY.match(ln)
        if m:
            other_vars.add(m.group(1))
    forever_false = {v for v in zero_vars if v and v not in other_vars}

    # ---- 第二步：栈式扫描，标记死区行 ----
    #
    # ⚠ **2026-11-14 重写**（两次实测都错，第三次才对）
    #
    #   第一版：`if (cond) {` 压栈，`}` 出栈，`else` 翻转栈顶。
    #   `[实测]` 它在 `test_x79.c` 上报**死区 51 行**，而 `forever_false` 是**空集**。
    #   根因：`} else if (cond) {` 这种写法**既不算 `else` 也不算 `}`**
    #   ⇒ 栈深度错位 ⇒ 后面的 `}` 把不该弹的弹了 ⇒ 整段被判死区。
    #
    #   ⇒ 修法（第三版）：用**两条独立的信息**：
    #       ① `brace_depth`：数 `{` / `}`（用于知道何时退出 if 块）
    #       ② `dead_stack`：只记录「进入死区时的 brace_depth」
    #      `if` 的**块**在 `brace_depth` 回到进入时的值就结束 ⇒ 出栈。
    #      `else` 只在**紧邻**（`} else` / `else`）时翻转，且要求它属于同一个 if。
    dead = set()
    dead_depth = []        # 进入死区时的 brace_depth
    depth = 0
    for idx, ln in enumerate(lines, 1):
        s = ln.strip()

        # 死区继续？—— 在判断 `if` 之前，本行属于已进入的死区
        in_dead = len(dead_depth) > 0
        if in_dead:
            dead.add(idx)

        # `if (...)` 的判定（只认**行首**的 if）
        m = re.match(r"^if\s*\((.*?)\)\s*\{?\s*$", s)
        if m:
            cond = m.group(1).strip()
            is_dead = bool(re.match(r"^(0|false)$", cond)) or (cond in forever_false)
            if is_dead:
                dead_depth.append(depth)
            dead.add(idx)
            depth += ln.count("{") - ln.count("}")
            continue

        # 更新花括号深度
        depth += ln.count("{") - ln.count("}")
        # 关闭所有"深度已回到进入点"的死区
        while dead_depth and depth <= dead_depth[-1]:
            dead_depth.pop()
        # 关闭后若不再在死区，本行不该算死
        if not dead_depth and idx in dead:
            dead.discard(idx)
    return dead


def count_assertions(text):
    """数「决定 rc 的断言」条数（去重同一行内的多个宏不计两次）。

    ## ★★ 2026-11-14：三道修正（对抗性审核 A 的实证）

      原实现只做两件事：剥注释、按行匹配 `ASSERT_PATTERNS` 数 **行数**。
      审核 A 用 5 种方式把断言变弱而**条数不变**，全部 rc=0：

          T1  `ck(x == y, ...)` → `ck(x == x, ...)`      断言变恒真
          T2  断言包进 `#if 0 / #endif`                   编译期消失
          T3  断言包进 `if (0) { }`                       运行期消失
          T4  `ck(x == y, w)` → `ck(1 || x == y, w)`      短路恒真
          T6  字符串里写 `printf("ck(fake)\\n")`           计数虚增

      ⇒ 修正：
        ① 剥字符串字面量（修 T6）
        ② 剥 `#if 0 ... #endif` 区块（修 T2）
        ③ 剥 `if (0) { ... }` 块（修 T3）
        ④ 识别恒真/恒假形状，**按 0 条计**（修 T1/T4）

      ⚠ **诚实登记本函数的能力边界**：
        它仍然是**行级文本分析**，不是 C 语义分析。
        它能挡住上面 5 种**具体**形态，但挡不住"把 `==` 换成别的运算"这种
        **语义级**削弱 —— 那需要 AST 或编译器插桩，本判据不做。
        ⇒ 所以本判据的绿只意味着"**这 5 种已知形态没有出现**"，
          **不**意味着"断言都有判别力"。
    """
    body = text

    # ② 剥确定死的条件编译分支（**用共享实现**，见 `preproc_strip.py`）
    #
    # ⚠ **2026-11-14 第二轮对抗审核的 I1**：第一版用的是
    #     (?m)^[ \t]*#[ \t]*if[ \t]+0\b.*?^[ \t]*#[ \t]*endif\b   （DOTALL、非贪婪）
    #   `[实测]` 它在**两个方向上都是错的**：
    #       · `#if 0 / #else / 活代码 / #endif`  ⇒ **活代码被删**（虚报"断言变少"）
    #       · `#if 0 / #if 1 / … / #endif` 嵌套  ⇒ **死代码残留**
    #       · `#if (0)` / `#if 0 && 1`          ⇒ **完全没剥**
    #   而 `check_stage_markers.py` 里有一份**逐字相同**的正则 ⇒ 同一个 bug 的两侧。
    #   ⇒ 修法：抽到 `tools/preproc_strip.py`（栈式、按预处理器语义），两处共用。
    from preproc_strip import strip_if0 as _strip_if0
    body = _strip_if0(body)

    # ③ 剥 `if (0) { ... }`（非嵌套的最常见形态）
    body = re.sub(r"\bif\s*\(\s*0\s*\)\s*\{[^{}]*\}", "", body, flags=re.S)

    # ★★ **④ 计算"恒假作用域"的行号集合**（2026-11-14 第二轮对抗审核的 T5）
    #
    # `[实测]` 审核者的 T5：把整段断言包进 `if (g_never_run)`（**恒假的静态全局**）
    # ⇒ 断言**条数不变**（10 == 基线）⇒ 判据 rc=0
    # ⇒ 而运行时只跑了 7 条，**3 条真断言永远不会执行**。
    #
    # ⇒ 这是"断言条数 ≠ 判别力"最核心的漏洞：**条数对了，但没有一条会跑**。
    #
    # ⇒ 修法：把「被恒假条件/恒假分支包住的行」算出来，那些行上的断言**按 0 条计**。
    #
    # 认哪些"恒假"：
    #   · `if (0)` / `if (false)` —— 字面常量
    #   · `if (<标识符>)`，而该标识符在本文件里**只被赋值 0 / false / 从未被赋非零**
    #     （`g_never_run = 0;` 或 `static int g_never_run;` 从未被写）
    #
    # ⚠ 能力边界：只做**本文件内**的静态分析，不跨 TU，不做完整常量传播。
    #   认不出的写法（如 `if (some_func())`）一律当**活**（宁可少剥）。
    dead_lines = _dead_scope_lines(body)

    n = 0
    for lineno, ln in enumerate(body.split("\n"), 1):
        s = re.sub(r"/\*.*?\*/", "", ln)
        s = re.sub(r"//.*$", "", s)
        # ① 剥字符串/字符字面量
        s = strip_strings(s)
        hit = False
        for rx in ASSERT_PATTERNS:
            if rx.search(s):
                hit = True
                break
        if not hit:
            continue
        # ⑤ 在恒假作用域里 ⇒ **不算**
        if lineno in dead_lines:
            continue
        # ④ 恒真/恒假 ⇒ **不算一条有判别力的断言**
        if any(t.search(s) for t in _TAUTOLOGY_PATTERNS):
            continue
        n += 1
    return n


def discover():
    """枚举测试清单（与 run_all_c 同一发现方式：全收 .c 再减 AUX）。"""
    out = []
    for f in sorted(os.listdir(TESTS)):
        if not f.endswith(".c"):
            continue
        name = f[:-2]
        if name in AUX:
            continue
        out.append(name)
    return out


def read_baseline():
    rows = {}
    if not os.path.exists(BASELINE):
        return None
    for ln in io.open(BASELINE, encoding="utf-8").read().split("\n"):
        if not ln.strip() or ln.startswith("#"):
            continue
        parts = ln.split("\t")
        if len(parts) >= 2:
            try:
                rows[parts[0]] = int(parts[1])
            except ValueError:
                pass
    return rows


def write_baseline(data):
    lines = [
        "# check_test_inventory 基线：测试名 → 决定性断言条数",
        "#",
        "# ⚠ **断言数只许增、不许减**（减 = 削弱判别力，那正是实测过的绕过路径）。",
        "# ⚠ 新增测试 ⇒ 本表少一项 ⇒ FAIL；按提示补登（或跑 --regen 并写明理由）。",
        "#",
        "# 重生成：python tools/check_test_inventory.py --regen",
    ]
    for name in sorted(data):
        lines.append("%s\t%d" % (name, data[name]))
    io.open(BASELINE, "w", encoding="utf-8", newline="").write("\n".join(lines) + "\n")


#: ★★ 2026-11-17 第 243 轮（审核 15 的唯一实质建议）
#:
#: `[实测]` 审核 15 把 `g_pass + g_fail` 改成 `g_pass + 0`（模拟分母又写死）
#:   ⇒ **REAL 不变**（42→42）⇒ 门禁看不见这个回归。
#:   且 `PASS 0/0` 会被接受（分子==分母即可，无至少一条断言下限）。
#:
#: ⇒ 静态判据：**判据行的分母必须含失败变量**，且**分子不得为硬编码 0**。
_FAIL_NAME = r"(?:g_)?fail|bad|wrong|mismatch|n_fail"
_PASS_PRINTF = re.compile(
    r'printf\s*\(\s*"(?:[^"\\]|\\.)*?PASS\s*%[du]\s*/\s*%[du]'
    r'(?:[^"\\]|\\.)*?"\s*,\s*([^,()]+|\([^)]*\))\s*,\s*([^;]+?)\s*\)')


def check_falsifiable(txt):
    """返回 (问题列表)。每条是 (行号, 说明)。"""
    problems = []
    for m in _PASS_PRINTF.finditer(txt):
        num = m.group(1).strip()
        den = m.group(2).strip()
        line = txt[:m.start()].count("\n") + 1
        # ① 分母必须含失败变量（否则分母写死 ⇒ 判据行不可证伪）
        if not re.search(_FAIL_NAME, den, re.I):
            problems.append((line, "分母 %r 不含失败变量"
                                   "（判据行不可证伪）" % den[:30]))
            continue
        # ② 分子不得为硬编码 0
        if re.fullmatch(r"0+[uUlL]*", num):
            problems.append((line, "分子是硬编码 0 ⇒ `PASS 0/0` 无断言下限"))
    return problems


def main() -> int:
    strict = "--strict" in sys.argv
    regen = "--regen" in sys.argv

    print("  " + "=" * 72)
    print("  `run_all_c` 的测试集合 + 断言数基线")
    print("  " + "=" * 72)
    print()

    names = discover()
    print("  ① 发现 %d 个测试（全收 tests/kernel2/*.c 再减 AUX %d 个）"
          % (len(names), len(AUX)))
    if not names:
        print("     ✗ **清单为空** ⇒ 不能报「通过」（本路最老的教训：扫 0 个还 PASS）")
        return 1
    print()

    cur = {}
    for n in names:
        p = os.path.join(TESTS, n + ".c")
        txt = io.open(p, encoding="utf-8", errors="replace").read()
        cur[n] = count_assertions(txt)
    print("  ② 每个测试的决定性断言条数")
    for n in sorted(cur):
        print("     %-30s %4d" % (n, cur[n]))
    print()

    # 2026-11-17 round243 (audit15): 分母可证伪性
    print("  ②-bis 判据行的分母必须含失败变量（否则不可证伪）")
    _bad = []
    for n in sorted(cur):
        p = os.path.join(TESTS, n + ".c")
        txt = io.open(p, encoding="utf-8", errors="replace").read()
        for line, why in check_falsifiable(txt):
            _bad.append((n, line, why))
    if _bad:
        for n, line, why in _bad:
            print("     \u2717 %-30s L%-5d %s" % (n, line, why))
        print("     ⇒ **判据行不可证伪** ⇒ 它不能证明「测试会红」")
    else:
        print("     \u2713 全部 %d 个测试的判据行都含失败变量，"
              "分子也不是硬编码 0" % len(cur))
    print()

    if regen:
        write_baseline(cur)
        print("  ★ 已重新生成基线：%s（%d 项）" % (BASELINE, len(cur)))
        return 0

    base = read_baseline()
    if base is None:
        print("  ✗ 基线文件缺失：%s" % BASELINE)
        print("     ⇒ 第一次用请跑 `--regen`")
        return 1

    fails = []
    # 2026-11-17 round243b (audit15): 上面的 ②-bis 只报告不判红
    #   [实测] 把 `g_pass + g_fail` 改成 `g_pass + 0` 后，它打印 ✗
    #   但 rc 仍是 0 ⇒ 门禁不会因此变红。现在归入 fails。
    if _bad:
        fails.append("判据行不可证伪 %d 处" % len(_bad))

    # ③ 集合
    missing = sorted(set(base) - set(cur))
    added = sorted(set(cur) - set(base))
    print("  ③ 测试集合比对（基线 %d 项 vs 实得 %d 项）" % (len(base), len(cur)))
    if missing:
        print("     ✗ **基线里有、现在没有了**（%d 个 ⇒ 判别力下降）：" % len(missing))
        for n in missing:
            print("        - %s" % n)
        fails.append("测试缺失 %d 个" % len(missing))
    else:
        print("     ✓ 基线里的测试一个不少")
    if added:
        print("     ! 新增 %d 个（请跑 --regen 登记）：" % len(added))
        for n in added:
            print("        + %s（%d 条断言）" % (n, cur[n]))
    print()

    # ④ 断言数（只许增不许减）
    print("  ④ 断言条数比对（**只许增、不许减**）")
    less = []
    more = []
    for n in sorted(set(base) & set(cur)):
        if cur[n] < base[n]:
            less.append((n, base[n], cur[n]))
        elif cur[n] > base[n]:
            more.append((n, base[n], cur[n]))
    if less:
        print("     ✗ **断言变少**（%d 个 ⇒ 判别力被削弱）：" % len(less))
        for n, b, c in less:
            print("        - %-28s 基线 %d → 实得 %d" % (n, b, c))
        fails.append("断言变少 %d 个" % len(less))
    else:
        print("     ✓ 没有任何测试的断言变少")
    if more:
        print("     ✓ 变多的（允许，无需改基线）：%d 个" % len(more))
        for n, b, c in more:
            print("        + %-28s %d → %d" % (n, b, c))
    print()

    print("  " + "=" * 72)
    if fails:
        print("  ✗ 失败 %d 条：" % len(fails))
        for f in fails:
            print("     - %s" % f)
        return gate_exit(strict, fails)
    print("  ✓ 测试集合完整、断言条数未削弱（%d 个测试，共 %d 条断言）"
          % (len(cur), sum(cur.values())))
    return 0


def selftest() -> int:
    """自证：删掉一条断言 ⇒ 本判据必须红（断言变少）。"""
    from gate_selftest import run_selftest
    t = os.path.join(ROOT, "tests", "kernel2", "test_term.c")
    return run_selftest([
        ("把一条 ck( 改成普通调用",
         t,
         "ck(e == LZ_OK, \"arena_init\");",
         "assert(e == LZ_OK);"),
    ], "测试清单")


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(selftest())
    sys.exit(main())
