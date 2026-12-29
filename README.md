# Powers of three with at most fifty nonzero binary digits

**Kevinzhou123160** · 28 December 2026 · [v1.0.0](https://github.com/Kevinzhou123160/A365215-sparse-powers/releases/tag/v1.0.0) · Research draft for independent review

[Download the full ZIP](https://github.com/Kevinzhou123160/A365215-sparse-powers/releases/download/v1.0.0/A365215-v1.0.0.zip) · [File checksums](SHA256SUMS.txt) · [English manuscript](paper/A365215-en-v1.0.0.pdf) · [中文证明](paper/A365215-zh-v1.0.0.pdf) · [All solutions by weight](reproduction/data/answers.csv) · [How to reproduce the calculations](reproduction/README-en.md) · [中文复算指南](reproduction/README.md) · [Lean 4](formal/README.md)

Let $s_2(x)$ count the ones in the binary expansion of $x$. This research draft gives a computer-assisted argument for the following classification of **all nonnegative exponents**.

$$
s_2(3^k)\le 50 \quad\Longleftrightarrow\quad k\in\{0,1,\ldots,59,62,66,67\}.
$$

## Three OEIS sequences through weight 50

The classification gives **63 exponents**. The largest is 67, with $s_2(3^{67})=47$. For each weight $1\le n\le 50$, let $E_n$ consist of the exponents on this list for which $3^k$ has exactly $n$ ones in binary. Each group gives one term of each of three sequences.

| Sequence | What to read from $E_n$ | If the group is empty |
| --- | --- | ---: |
| [A365214](https://oeis.org/A365214) | Least exponent | −1 |
| [A365215](https://oeis.org/A365215) | Greatest exponent | −1 |
| [A364650](https://oeis.org/A364650) | Number of exponents | 0 |

For example, only $3^{46}$ and $3^{66}$ have exactly 45 ones in binary. The three values at $n=45$ are therefore **46, 66 and 2**, respectively.

The [v1.0.0 manuscript](paper/A365215-en-v1.0.0.pdf) states the maxima and counts. The minima follow from the same [lists of exponents](reproduction/data/answers.csv). Among weights 23–50, **23, 31, 37, 43, 44 and 50** are absent. Checking the first 68 exponents alone would leave open the possibility of a later occurrence. The classification excludes it because $s_2(3^k)>50$ for every $k>67$.

[Download all three sequences and their exponents for weights 1–50 (CSV)](three-sequences.csv)

## 结论与核验范围

根据计算机辅助证明稿的分类，对任意非负整数 $k$，$3^k$ 的二进制表示中至多有 50 个 1，当且仅当 $k$ 在 0 到 59 之间，或等于 62、66、67。

按二进制中 1 的个数 $n$ 将这 63 个指数分组，就能同时确定 **A365214（最小指数）、A365215（最大指数）和 A364650（指数个数）的第 1–50 项**。原论文列出了最大值和个数，本页补上最小值这一直接推论。在第 23–50 项中，恰有六个 $n$ 值无解，分别为 23、31、37、43、44、50。因为当 $k>67$ 时，$3^k$ 的二进制表示中至少有 51 个 1，所以更大的指数也无法补上这六项。对应的最小值和最大值都记作 −1，个数为 0。

新版 Lean 文件覆盖 105 步提升和短三角分支。长周期清单的完备性和图分支的排除仍依赖外部程序。原始复算目录保留首发版本，论文请读[新版中文稿](paper/A365215-zh-v1.0.0.pdf)。

## Weights 23–50 · 三序列对照表

| $n$ | A365214 (min) | A365215 (max) | A364650 (count) | All exponents $k$ |
| ---: | ---: | ---: | ---: | :--- |
| 23 | -1 | -1 | 0 | ∅ |
| 24 | 26 | 26 | 1 | 26 |
| 25 | 28 | 30 | 3 | 28, 29, 30 |
| 26 | 31 | 32 | 2 | 31, 32 |
| 27 | 36 | 36 | 1 | 36 |
| 28 | 40 | 40 | 1 | 40 |
| 29 | 34 | 34 | 1 | 34 |
| 30 | 27 | 27 | 1 | 27 |
| 31 | -1 | -1 | 0 | ∅ |
| 32 | 35 | 39 | 2 | 35, 39 |
| 33 | 49 | 49 | 1 | 49 |
| 34 | 33 | 45 | 4 | 33, 37, 44, 45 |
| 35 | 53 | 53 | 1 | 53 |
| 36 | 38 | 38 | 1 | 38 |
| 37 | -1 | -1 | 0 | ∅ |
| 38 | 42 | 47 | 2 | 42, 47 |
| 39 | 41 | 56 | 4 | 41, 43, 54, 56 |
| 40 | 57 | 57 | 1 | 57 |
| 41 | 48 | 50 | 2 | 48, 50 |
| 42 | 52 | 58 | 3 | 52, 55, 58 |
| 43 | -1 | -1 | 0 | ∅ |
| 44 | -1 | -1 | 0 | ∅ |
| 45 | 46 | 66 | 2 | 46, 66 |
| 46 | 51 | 51 | 1 | 51 |
| 47 | 67 | 67 | 1 | 67 |
| 48 | 59 | 59 | 1 | 59 |
| 49 | 62 | 62 | 1 | 62 |
| 50 | -1 | -1 | 0 | ∅ |

## Checking the argument

The proof combines cyclic binary folding at lengths 108 and 180, a joint carry bound at length 540 and 105 lifting steps. The finite computations include a census of 287,476,712,523,000 positions. The package contains two GPU implementations, a CPU implementation and two algorithms for checking the exclusions. They share some inputs and mathematical reductions.

```sh
cd reproduction
python -I -B verify.py
python -I -B solve.py
python -I -B audit/run.py 4
```

These commands use the supplied 180-bit list. **To check completeness, regenerate that list** using the [full census instructions](reproduction/README-en.md). Checking the digest only establishes file identity.

For citation, use **Kevinzhou123160 (2026), *Powers of three with at most fifty nonzero binary digits*, v1.0.0.** [Citation file](CITATION.cff) · [First public commit](https://github.com/Kevinzhou123160/A365215-sparse-powers/commit/f0c0144730863de9c2053684291ef1b943a02204)

## Status and credit

This is a public research draft. The argument relies on external computations and has a partial Lean 4 formalization. The [updated companion](formal/README.md) covers all 105 lifts and the short triangle branch. Its [entry point](formal/lean/FinalAnswers.lean) still requires the initial filter or two explicit graph conditions. The full clean rebuild of this updated companion was paused before completion. The [original snapshot](reproduction/) preserves its 104-step formalization, the original manuscripts and all reproduction hashes. The complete classification has not been checked end to end by Lean, peer reviewed or accepted by [Left to Solve](https://lefttosolve.com/p/oeis-a365215).

Kevinzhou123160 is the public author handle. OpenAI Codex was used extensively in developing the argument, generating and testing code, writing Lean proofs and preparing both manuscripts. The computational cross-checks described here are part of the same project. Independent review is welcome.

The original sequences are by Pontus von Brömssen. OEIS source data are credited to the OEIS Foundation under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The Lean statement adapted in `A365215.lean` in both Lean trees credits Sudharsan Rajendiran. See the [upstream notice](third-party/Left-to-Solve-NOTICE.txt), [Apache 2.0 license](third-party/Apache-2.0.txt) and [KaTeX notice](reproduction/KaTeX-LICENSE.txt). No additional license is granted for original contributions in this snapshot.
