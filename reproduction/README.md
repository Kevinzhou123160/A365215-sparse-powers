# 3 的幂何时至多有 50 个二进制 1

[English instructions](README-en.md) · [中文证明](A365215-complete.pdf) · [英文稿](A365215-english.pdf) · [从 1 到 50 的全部答案](data/answers.csv)

## 结论

对每个非负整数 k，3 的 k 次幂的二进制表示中至多有 50 个 1，当且仅当 k 在 0 至 67 之间且不等于 60、61、63、64、65。共有 63 个指数。从 68 起每个指数都给出至少 51 个 1。这个起点不能向前移动。

[OEIS A365215](https://oeis.org/A365215) 第 38 至 50 项依次是
`47, 56, 57, 50, 58, −1, −1, 66, 51, 67, 59, 62, −1`。
其中 −1 表示无解。相同证明也给出 [A364650](https://oeis.org/A364650) 从 1 至 50 的精确计数。

这是本地计算机辅助证明，供独立复核。没有向 [Left to Solve](https://lefttosolve.com/p/oeis-a365215) 投稿或提交 PR。未主张优先权，尚未经独立同行评审。Lean 目前覆盖 105 步提升中的 104 步，初筛和第二次加倍仍由外部计算支持。

## 从这里开始

所有路径相对本目录。使用 64 位 Python 3.10 或更新版本，保留断言。主证明与交叉复核只用标准库。示例使用 `python`，如果本机命令是 `python3` 请相应替换。用 Windows 的 PowerShell 或常用 Unix 终端执行。

```text
python -I -B verify.py
python -I -B solve.py
python -I -B audit/run.py 4
python -I -B orbit_examples.py
```

- `verify.py` 检查包内文件、68 个小幂、两张答案表、180 位清单中的每个代表、区间衔接、105 行参数和回归测试。通过摘要只能说明文件一致。
- `solve.py` 重建 108 位清单，然后对附带的 180 位清单实施完整交叉筛选、两支枚举和 105 步提升。主运行用时约 161 秒。
- `audit/run.py 4` 以 4 个进程运行另一套算法。它与主程序共享 180 位清单和尾部数值参数，独立计算进位差、三组数字和的约束以及后续提升。附带日志用 6 个进程完成。使用的备用模数 209924353 要求把有限指数范围扩大 2761 倍，最终低位精度不变。第 15 页说明原因。
- `orbit_examples.py` 直接复算形式化附录中第 1、3、4 步的例子。
- 从零独立复算还需要**重新生成 180 位完整周期清单**。可以选用下面的任一实现。清单的完备性依赖全周期遍历。

## 用 CPU 重建完整长周期

C11 源码有标量路径。处理器和编译器支持 AVX-512 VPOPCNTDQ 时可自动用向量路径。包中未包含可执行文件。新结果请另存，以便和原始数据对照。

Linux 示例

```sh
cc -std=c11 -O3 -march=native -fPIC -shared scan/portable.c -o scan/portable.so
python -I -B scan/portable.py scan/portable.so --size 8000000 --output small.txt
python -I -B scan/portable.py scan/portable.so --threads 8 --output cpu180.txt --shard my-intervals.txt
```

Windows 示例，需有可用的 64 位 C 编译器。本次用 Zig 的 C 编译器，亦可用支持 C11 的 GCC。

```powershell
zig cc -std=c11 -O3 -march=native -shared scan/portable.c -o scan/portable.dll
python -I -B scan/portable.py scan/portable.dll --size 8000000 --output small.txt
python -I -B scan/portable.py scan/portable.dll --threads 8 --output cpu180.txt --shard my-intervals.txt
```

完成后核验区间覆盖，再把自己生成的列表交给主程序。

```text
python -I -B scan/ranges.py my-intervals.txt
python -I -B solve.py cpu180.txt
```

`--threads` 根据机器调整。`--start` 和 `--size` 指从指数 3 起的偏移量和区间长度。第一条小测试会用 Python 大整数直接逐个比对。默认完整运行覆盖 287,476,712,523,000 个偏移量。`--shard` 生成的每行依次是左端、右端、初步命中数和零个或多个最终指数，采用左闭右开区间。`scan/ranges.py` 默认检查随附的 `data/intervals.txt`。区间日志记录覆盖及命中值，区间内没有漏解须由算法和独立重跑保障。

## 用 NVIDIA 显卡重建

需要支持当前设备的 CUDA 驱动、NVRTC 与 NumPy。实测配置为 Python 3.12.14、NumPy 2.3.5、NVRTC 12.9.86 和 RTX 5080 Laptop GPU。Windows 通过 `NVRTC_HOME` 指定含 NVRTC 与 builtins DLL 的绝对目录。Linux 可用 `NVRTC_LIB` 指定共享库，且依赖库需在动态链接器搜索路径内。

```text
python -I -B scan/census.py 180 --limit 8000000
python -I -B scan/stride.py 8000000
python -I -B scan/census.py 180
python -I -B scan/stride.py
python -I -B solve.py scan/all180.sorted.txt
```

前两条用于测试。步长 1 和步长 8 两种全周期扫描分别约用 17 和 23 分钟。它们以不同的整数表示和取模算法计算。步长 8 的程序优先对照 `scan/all180.sorted.txt`，文件不存在时使用 `data/all180.sorted.txt`。GPU 脚本在 `scan/` 里写入生成文件。同名的临时结果会被覆盖，原始 `data/` 清单保持不变。

## 计算结果对照

| 项目 | 预期结果 |
| --- | ---: |
| 108 位初筛 | 1,913,152 |
| 180 位初筛 | 35,785 |
| 恢复低 10 位的扩展 | 162,203 |
| 比较对数 | 17,175,463 |
| 非负预算的候选 | 90,013 |
| 三角形检验和存留对数 | 54,895 和 44 |
| 矩阵检验和存留对数 | 35,118 和 12 |
| 主程序矩阵路径 | 135,886,412,666 |
| 另一套程序矩阵路径 | 135,452,751,411 |
| 提升前的代表 | 56 |
| 加上 0 至 6 后的指数总数 | 63 |

两种路径数计算的中间对象不同。两套程序在合并前的候选三元组以及最后的指数集上完全一致。主算法前四次加倍的区间命中数依次是 680、55,666,029、19、51。日志见 `logs/`。

清单按整数升序排列，每行一个 ASCII 十进制整数，用 LF 结尾。三元组按字典序排列，每行是用一个空格分开的 `i j h`，末尾同样是 LF。SHA-256 预期值为

```text
492216f10bb7a52a847e88ad1af3b2bc91311fe69ab86dd4b6359d33d531bd77  data/all180.sorted.txt
6da63eb0a27a9940a580324b06f50719e7767f9b54735ec79f241466664d7da4  joined triples
```

## Lean 复核

使用 Lean 4.36.0 和 [Mathlib 指定版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。使用已有的 Mathlib checkout，确保该目录已通过 `lake exe cache get` 取得编译缓存。命令中填入对应的 Lean 可执行文件和 Mathlib 的根目录。

```text
python -I -B lean/check.py --lean /path/to/lean --mathlib /path/to/mathlib4 --jobs 2
```

脚本先验证版本，在临时目录从源代码构建。内存有限时用 `--jobs 1`。只看较基础的归约可加 `--target A365215`。`lean/OneLeft.lean` 的 `last28`、`cutoff50` 和 `counts50` 依赖两个前提。

- `FilterCheck` 覆盖完整的长短周期、匹配和余下的排除。`lean/a365/prefix/FrontJoin.lean` 证明它等价于原始 Front。`Triangle.lean` 验证了格点枚举公式及 44 个真代表的零拆分。`Combined.lean` 可把初筛进一步分为非对角三角形检验、图分支排除和 12 个真代表的唯一性。
- `Check1080` 只涉及第二次加倍的区间和同余排除。`lifts.py` 中的 `crt_test`、`order` 和 `to8640` 负责验证。其他 104 步已通过内核，包括第 1、3、4 步的替代枚举和最后 101 步。基础归约中的 `Front` 与 `Back` 是显式假设。检查公理列表时也应阅读定理本身的前提。

`证明.html` 可离线阅读，嵌入 KaTeX 字体与排版样式，许可见 `KaTeX-LICENSE.txt`。`A365215.tex` 是可用 Tectonic 编译的英文稿。序列由 Pontus von Brömssen 创建，原始数据来源为 OEIS Foundation，采用 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)。Left to Solve 所用 Lean 题面署名 Sudharsan Rajendiran。论文中的参考文献列出了相关工作。
