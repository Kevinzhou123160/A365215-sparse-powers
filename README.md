# Powers of three with at most fifty nonzero binary digits

**Kevinzhou123160** · 28 December 2026 · Computer-assisted proof · Research draft for independent review

[English manuscript](reproduction/A365215-english.pdf) · [中文证明](reproduction/A365215-complete.pdf) · [All solutions by weight](reproduction/data/answers.csv) · [How to reproduce the calculations](reproduction/README-en.md) · [中文复算指南](reproduction/README.md)

Let $s_2(x)$ count the ones in the binary expansion of $x$. This research draft gives a computer-assisted argument for the following classification of **all nonnegative exponents**.

$$
s_2(3^k)\le 50 \quad\Longleftrightarrow\quad k\in\{0,1,\ldots,59,62,66,67\}.
$$

There are 63 exponents. The cutoff is sharp since $s_2(3^{67})=47$. This determines the maxima [OEIS A365215](https://oeis.org/A365215) and multiplicities [OEIS A364650](https://oeis.org/A364650) through weight 50. For weights 38 through 50 the maxima are

```text
47, 56, 57, 50, 58, -1, -1, 66, 51, 67, 59, 62, -1
```

Here −1 denotes an empty level set. All 28 values for weights 23 through 50 are in the [table](reproduction/data/answers.csv).

## Checking the argument

The proof combines cyclic binary folding at lengths 108 and 180, a joint carry bound at length 540 and 105 lifting steps. The finite computations include a census of 287,476,712,523,000 positions. The package contains two GPU implementations, a CPU implementation and two algorithms for checking the exclusions. They share some inputs and mathematical reductions.

```sh
cd reproduction
python -I -B verify.py
python -I -B solve.py
python -I -B audit/run.py 4
```

These commands use the supplied 180-bit list. **To check completeness, regenerate that list** using the [full census instructions](reproduction/README-en.md). Checking the digest only establishes file identity.

## Status and credit

This is a public research draft. The argument relies on external computations and has a partial Lean 4 formalization. The archived snapshot in `reproduction/` includes 104 of the 105 lifts in Lean. It preserves its original file hashes. The complete classification has not been checked end to end by Lean, peer reviewed or accepted by [Left to Solve](https://lefttosolve.com/p/oeis-a365215).

Kevinzhou123160 is the public author handle. OpenAI Codex was used extensively in developing the argument, generating and testing code, writing Lean proofs and preparing both manuscripts. The computational cross-checks described here are part of the same project. Independent review is welcome.

The original sequences are by Pontus von Brömssen. OEIS source data are credited to the OEIS Foundation under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The Lean statement adapted in `reproduction/lean/A365215.lean` credits Sudharsan Rajendiran. See the [upstream notice](third-party/Left-to-Solve-NOTICE.txt), [Apache 2.0 license](third-party/Apache-2.0.txt) and [KaTeX notice](reproduction/KaTeX-LICENSE.txt). No additional license is granted for original contributions in this snapshot.
