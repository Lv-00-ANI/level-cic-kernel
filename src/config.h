/* LevelZero 内核 v2 · **非逻辑常量的唯一入口**（P-51.5）
 *
 * 实现位于 `config/` 目录：
 *   config/limits.h   深度 / 容量 / 预算
 *   (未来可拆) config/codes.h / config/paths.h …
 *
 * **为什么用 `config/继保留 config.h 作入口**：
 *   若把 `term.h` 的常量放到 `config/term.h`，
 *   则任何 `#include "term.h"` 都会**与目录名歧义**（哪个 term.h？）。
 *   ⇒ `config.h` 作为唯一入口，`config/` 内部用 `limits.h` 这类**无冲突名**。
 *
 * **本文件不得含枚举定义**：
 *   枚举需要编译器看到完整定义，否则 `-Wswitch -Werror=switch` 失效（P-10 的对策）。
 */
#ifndef LZ2_CONFIG_H
#define LZ2_CONFIG_H

#include "config/limits.h"

#endif /* LZ2_CONFIG_H */
