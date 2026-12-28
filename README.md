# Powers of three with at most fifty nonzero binary digits

**Kevinzhou123160** · 28 December 2026 · [v1.0.0](https://github.com/Kevinzhou123160/A365215-sparse-powers/releases/tag/v1.0.0) · Research draft for independent review

[Download the full ZIP](https://github.com/Kevinzhou123160/A365215-sparse-powers/releases/download/v1.0.0/A365215-v1.0.0.zip) · [File checksums](SHA256SUMS.txt) · [English manuscript](paper/A365215-en-v1.0.0.pdf) · [中文证明](paper/A365215-zh-v1.0.0.pdf) · [All solutions by weight](reproduction/data/answers.csv) · [How to reproduce the calculations](reproduction/README-en.md) · [中文复算指南](reproduction/README.md) · [Lean 4](formal/README.md)

Let $s_2(x)$ count the ones in the binary expansion of $x$. This research draft gives a computer-assisted argument for the following classification of **all nonnegative exponents**.

$$
s_2(3^k)\le 50 \quad\Longleftrightarrow\quad k\in\{0,1,\ldots,59,62,66,67\}.
$$

There are 63 exponents. The cutoff is sharp since $s_2(3^{67})=47$. This determines the maxima [OEIS A365215](https://oeis.org/A365215) and multiplicities [OEIS A364650](https://oeis.org/A364650) through weight 50. For weights 38 through 50 the maxima are

```text
47, 56, 57, 50, 58, -1, -1, 66, 51, 67, 59, 62, -1
```

Here −1 denotes an empty level set. All 28 values for weights 23 through 50 are in the [table](reproduction/data/answers.csv).

## 结论与核验范围

对每个非负整数 $k$，$3^k$ 的二进制表示中至多有 50 个 1，当且仅当 $k$ 在 0 到 59 之间，或等于 62、66、67。这里给出计算机辅助证明，供独立复核。新版 Lean 文件覆盖 105 步提升和短三角分支。长周期清单的完备性和图分支的排除仍依赖外部程序。原始复算目录保留首发版本，论文请读[新版中文稿](paper/A365215-zh-v1.0.0.pdf)。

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
