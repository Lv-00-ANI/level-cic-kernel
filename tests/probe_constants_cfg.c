/* 违规样例：不可构造，理由：本文件是零断言的常数探针，只把编译器实际看到的配置
 * 常数值原样打印；它不判定任何命题（不 ck、不打印 PASS 判据行、rc 恒 0），因此没有
 * 「正确答案 / 错误答案」这一对可供断言。若在此处补一条「某常量 == 某个期望值」，
 * 那既把探针变成了测试（下方长注释明确禁止），也是 docs/04-criteria.md 第 3.1 节
 * 明令禁止的恒真式：编译期常量与它自己的字面量比较。故本文件按简报第 5 条登记为
 * 不可构造，而不是硬凑一条对照。 */
/* 常数探针（CONST-01）：把**编译器实际看到的**非逻辑常数打印出来。
 *
 *                           ═══════════════════════════════════════════
 *                            **本文件不是测试**（零断言）
 *
 *                             它是 `tools/check_constant_matrix.py` 的
 *                             常数探针（该文件的 `PROBE_C`），
 *                             由 `tools/run_all_c.py` 的 `AUX` 排除。
 *
 *                             **不要**把它加回测试清单；
 *                             **不要**给它编断言来凑数 —— 它要回答的是
 *                             "编译器看到的值是多少"，那本身不是一个命题。
 *                           ═══════════════════════════════════════════
 *
 * ## 为什么需要它
 *
 * 常数矩阵验证里最危险的不是"测试红"，而是**静默无效**：
 * 你以为把 `NE_MAX_DELTA` 改成 4 了，其实没有（比如消融头忘了加、
 * 或改的是派生量而真实值来自别名），于是"14/14 全绿"变成一句空话。
 *
 * ⇒ 每一轮扫描**先编译并运行本探针**，把实际生效的值打出来。
 *   脚本比对"期望值 vs 探针值"，不一致就报 `**消融未生效**`。
 *
 * ## 输出格式
 *
 *   每行 `NAME=值`，脚本用正则解析。
 *
 * ## 为什么它不算测试，以及**文件名为什么带 `_cfg`**
 *
 * 它是探针：**没有断言**（不 `ck`）、**不打印判据行** `PASS n/n`、
 * rc 恒 0 ⇒ 把它算进"测试通过数"就是**虚数**。
 *
 *  **文件名坑**（F-2，2026-11，实测 ）：
 *   `tools/run_all_c.py` 是**自动发现**（遍历 `tests/kernel2` 目录里所有
 *   以 `.c` 结尾的文件，再减去 `AUX`），**不是**按文件名前缀 `test_` 过滤。
 *   ⇒ 所以叫 `probe_constants.c` 以前照样会被当测试跑（输出空 summary）。
 *   ⇒ 而探针的自发现器 `tools/check_probes.py` 只认
 *      `(?=.*probe).*\.(lean|py)$` —— **只认 .lean / .py，不认 .c**
 *   ⇒ ⇒ 两个发现器都盖不到它。
 *
 *    这一行注释本身就是一次事故的现场记录：实测 我第一版在这里写了
 *     “遍历 `tests/kernel2/` 下的通配路径”（通配符用真星号）⇒ 那个「斜杠 + 星号」
 *     **开启了一个嵌套注释** ⇒ `gcc` 报 `error: comment 里出现斜杠星号`
 *     ⇒ 整个清单**全部 COMPILE FAIL**（实测 24 个通过 / 19 个失败）。
 *     **C 注释里不许出现「斜杠 + 星号」这个两字符序列**（连解释它都不行：
 *       本行第一版把那个序列**原样引用**了 ⇒ **再红一次** ⇒ 第二次才写成文字描述）。
 *
 *   本文件因此从 `probe_constants.c` **改名**为 `probe_constants_cfg.c`
 *   （ 不能叫 `probe_constants.c`：`check_probes.py` 会把任何
 *     `path` 里含 `probe` 的新文件判成"新增探针" ⇒ 它会红。
 *     名字里避开 `probe_` 这个**文件名开头**，而 `_cfg` 表示"读的是配置常数"）。
 *   `tools/run_all_c.py` 的 `AUX` 与 `tools/check_probes.py` 的
 *   `PROBES_C` 都显式登记了 `probe_constants_cfg`。
 *
 * ## 谁在用它
 *
 * 只有 `tools/check_constant_matrix.py`（`PROBE_C`）单独编译并解析它。
 */
#include <stdio.h>

#include "config.h"

int main(void)
{
    printf("LZ2_MAX_STRUCT_DEPTH=%u\n", (unsigned)LZ2_MAX_STRUCT_DEPTH);
    printf("NE_MAX_BINDINGS=%u\n", (unsigned)NE_MAX_BINDINGS);
    printf("NE_MAX_NAME_LEN=%u\n", (unsigned)NE_MAX_NAME_LEN);
    printf("LZ2_FRAMES_PER_LEVEL=%u\n", (unsigned)LZ2_FRAMES_PER_LEVEL);
    printf("NE_MAX_TRACKED_CONSTS=%u\n", (unsigned)NE_MAX_TRACKED_CONSTS);
    printf("NE_MAX_DELTA=%u\n", (unsigned)NE_MAX_DELTA);
    printf("NE_MAX_APP_ARGS=%u\n", (unsigned)NE_MAX_APP_ARGS);
    printf("NE_MAX_APPLY_BINDS=%u\n", (unsigned)NE_MAX_APPLY_BINDS);
    printf("NE_MAX_FV_DIGITS=%u\n", (unsigned)NE_MAX_FV_DIGITS);
    printf("LZ2_MAX_RPI_DEPTH=%u\n", (unsigned)LZ2_MAX_RPI_DEPTH);
#ifdef LZ2_MAX_TERM_STR_CAP
    printf("LZ2_MAX_TERM_STR_CAP=%u\n", (unsigned)LZ2_MAX_TERM_STR_CAP);
#endif
    return 0;
}
