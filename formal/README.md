# Lean 4 companion

[中文技术说明](NOTES-zh.md) · [Entry point](lean/FinalAnswers.lean) · [Initial filter](lean/a365/prefix/FrontJoin.lean) · [Two remaining conditions](lean/a365/prefix/Triangle.lean)

This directory contains the 328 Lean source modules needed for the updated companion. The separate directory [reproduction/lean](../reproduction/lean/) is a historical snapshot with 27 modules. Use one tree at a time.

## Scope of the theorems

| Declaration | What the kernel checks | Further assumptions on the finite searches |
|---|---|---|
| [`all_lifts`](lean/FinalAnswers.lean) | The entire second finite claim, `Back startPeriod gain lastIndex`, with all 105 lifting steps | None |
| [`finished`](lean/TriEnd.lean) | The short triangle branch, including off-diagonal exclusions | None |
| [`answer`](lean/FinalAnswers.lean) | All 28 maxima for weights 23 to 50 | `FrontJoin.FilterCheck` |
| [`by_graph`](lean/FinalAnswers.lean) | The same 28 maxima with a more specific interface | `OtherExclusions` and `OtherUnique` |
| [`cutoff50`, `counts50` and `sums50`](lean/FinalAnswers.lean) | The full cutoff, preimage counts and classification permitting repeated powers of two | `FrontJoin.FilterCheck` |

The new files discharge the second doubling at length 1080, which is an explicit assumption in the earlier kernel companion. The comments at intermediate reductions, including `A365215.lean`, describe the assumptions at that stage. The final signatures in `FinalAnswers.lean` govern this version.

The computational proof supplies evidence for the initial filter by the [full census and exclusion algorithms](../reproduction/README-en.md). In particular, reproducing a hash of the supplied list does not establish its completeness.

## Rebuild from source

Use 64-bit Python 3.10 or newer, Lean 4.36.0 and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run from the repository root, replacing both paths with local ones.

```sh
python -I -B formal/lean/check.py --lean /path/to/lean --mathlib /path/to/mathlib4 --target FinalAnswers --jobs 4
```

The driver follows the import graph and writes compiled modules to a fresh temporary directory. The large tables take considerable time. Reduce the job count on machines with limited memory. To inspect only the triangle branch, replace `FinalAnswers` with `TriEnd`.

The modules were checked incrementally in the original working tree. The [entry-point diagnostics](checks/FinalAnswers.log) report `propext`, `Classical.choice` and `Quot.sound`. This is a report about axiom dependencies. Explicit premises of a theorem still need to be supplied. The separate clean rebuild of the entire updated tree was interrupted before completion. This release makes no claim of a complete clean replay or of end-to-end formal verification.
