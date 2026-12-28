# A365215 的 105 次提升和短三角分支

本补充包收录 328 个 Lean 源文件。它可独立复查，配合《哪些 3 的幂至多有 50 个二进制 1？》正文阅读。[首发复算包](../reproduction/)记录的是较早的 104 步版本，[v1.0.0 中文稿](../paper/A365215-zh-v1.0.0.pdf)说明了本次更新。本包覆盖最后一次缺失的验证，位置是提升链第 2 步，另覆盖初筛的一条分支。

## 结论与界限

[FinalAnswers.lean](lean/FinalAnswers.lean) 是入口。在 `SparsePowers.Verified` 名字空间中

* `all_lifts : Back startPeriod gain lastIndex` 已经无条件成立。它把通过初筛的每个小代表沿 105 步提升链传递到终点。它本身没有关于初筛正确性的结论。
* `answer` 给出 [Left to Solve](https://lefttosolve.com/p/oeis-a365215) 所问的 28 项，仍以 `FrontJoin.FilterCheck` 为前提。
* `by_graph` 给出同一结论，明确把剩余工作拆成 `OtherExclusions` 与 `OtherUnique`。它们定义在 [Triangle.lean](lean/a365/prefix/Triangle.lean)。第一项要排除非短三角分支中的错误配对，第二项要求 12 个给定代表各自的高位字唯一。
* `cutoff50`、`counts50`、`sums50` 分别给出完整分类、A364650 的计数和允许重复的二次幂之和分类。这三条定理也以 `FrontJoin.FilterCheck` 为前提。

完整分类是 $s_2(3^k)\le 50$ 当且仅当 $0\le k\le 67$ 且 $k\notin\{60,61,63,64,65\}$。本包只负责形式化部分。剩余前提的外部计算、数表、独立算法与复算记录见原包。`#print axioms` 报告标准公理时，定理参数仍然需要逐项查看。

## 第二次加倍

对代表 $i$ 写 $a=3^i$，$c=50-s_2(a)$，$R=2^c\lfloor a/1024\rfloor$。从长度 1080 到 2160 的提升给出 $0\le Z\le R$，且 $s_2(Z)+s_2(R-Z)\le s_2(R)+c$。选取下表两模数 $Q,U$ 后，$Z$ 在各模数下的余数来自周期分别为 $d,e$ 的两组候选。

|使用范围|$Q$|$U$|$d$|$e$|
|---|---:|---:|---:|---:|
|51 个较小代表|$9680454209\cdot6281281$|8369281|727|1453|
|另外 12 个代表|508899597135232825646849|4278255361|1056331|65537|

设 $Z=A+Qk$，$0\le A<Q$，$H=\lfloor R/Q\rfloor<U$。设 $I$ 为 $Q$ 模 $U$ 的逆元，$y=AI\bmod U$，$x=(Z\bmod U)I\bmod U$。于是 $y+k$ 等于 $x$ 或 $x+U$，其中 $0\le k\le H$。

1. 取桶宽 $S$。第二组余数产生每个 $x$ 时，对 $X=x,x+U$ 和所有与 $[X-H,X]$ 相交的桶，核验表中含偏移 $X-bS$，其中 $b$ 是桶号。表的产生过程可以不受信任。
2. 第一组产生每个 $A$ 后，查 $b=\lfloor y/S\rfloor$ 对应的桶，偏移 $t$ 给出 $k=t-(y\bmod S)$。只要 $k$ 非负，就检查 $A+Qk$。允许超出区间的值、零和超过重量限制的值。其余情形使检查失败。
3. 重量测试使用恒等式
   $$s_2(Z)+s_2(R-Z)-s_2(R)=s_2\bigl(R\mathbin{\mathrm{xor}}Z\mathbin{\mathrm{xor}}(R-Z)\bigr).$$
   将右侧位串逐次抹去最低一个 1 共 $c$ 次，仍为正即表示重量超限。
4. 这证明了 $Z=0$。再用 727、1453、65537 三个周期的检查推进指数条件。核心推理见 [TableResult.lean](lean/TableResult.lean)、[SecondOrder.lean](lean/SecondOrder.lean) 与 [SecondStep.lean](lean/SecondStep.lean)。[FinalChecks.lean](lean/FinalChecks.lean) 覆盖全部 63 个代表。

## 短三角分支

[TriEnd.lean](lean/TriEnd.lean) 给出无条件的 `finished : TriangleCheck` 和 `buckets : BucketCheck`。候选满足 $x,y\ge 0$、$x+y\le R$ 及 $x+(B+1)y\equiv\delta\pmod m$，其中 $B=2^{180}$，$m$ 是 `FrontJoin.tri`。

选取 $D=2372683314380194819914$、$C=1013783594712760070689$，满足 $D(B+1)\equiv C\pmod m$ 且 $0<C<D$。令 $h=Dx+Cy$。只需检查 $h\equiv D\delta\pmod m$ 且 $h\le DR$ 的值。每次让 $y$ 从 $hC^{-1}\bmod D$ 起以 $D$ 为步长增加，直至 $Cy>h$ 或 $h+(D-C)y>DR$，再由 $x=(h-Cy)/D$ 复原横坐标并检查进位。覆盖证明见 [TriCovered.lean](lean/TriCovered.lean)，常数和循环见 [TriData.lean](lean/TriData.lean)。

## 重放

准备 Python 3.10 或更新版本、Lean 4.36.0 以及已编译的 Mathlib 版本 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从本目录运行

```sh
python lean/check.py --lean /path/to/lean --mathlib /path/to/mathlib4 --target FinalAnswers --jobs 4
```

可把 `FinalAnswers` 替换为 `TriEnd` 或 `FinalChecks` 只复核相应分支。脚本在空临时目录中写入编译结果，结束后释放。大型表的内核检查需要较长时间，内存有限时请减小 `--jobs`。使用 `--mathlib` 时搜索路径由临时目录、指定的 Mathlib 和它的依赖组成。

本补充包的数字证书均以 Lean 源码给出。复核这里的条件定理无需 GPU 和原始扫描文件。仓库根目录的 [SHA256SUMS.txt](../SHA256SUMS.txt) 用于核对发布文件的完整性。

全部模块已在原工作目录中增量检查，入口的公理输出见 [FinalAnswers.log](checks/FinalAnswers.log)。从空目录开始的全量重编译在完成前暂停。整个分类仍依赖外部计算。
