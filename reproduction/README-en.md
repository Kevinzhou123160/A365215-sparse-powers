# Powers of three with at most fifty nonzero binary digits

[English manuscript](A365215-english.pdf) · [Chinese manuscript](A365215-complete.pdf) · [All solutions](data/answers.csv)

For every nonnegative k, the binary weight of 3^k is at most 50 if and only if k is between 0 and 67, inclusive, with 60, 61, 63, 64 and 65 excluded. This gives all 63 exponents and the complete preimages for weights 1 through 50. It implies the requested maxima in [A365215](https://oeis.org/A365215) and the counts in [A364650](https://oeis.org/A364650).

This local research draft gives a computer-assisted proof and a partial Lean formalization. It is offered for independent verification. No submission has been made to [Left to Solve](https://lefttosolve.com/p/oeis-a365215), and no priority claim or independent peer review is implied.

## Verification levels

Run from the unpacked directory with 64-bit Python 3.10 or newer. Keep assertions enabled. The four commands below require only the standard library.

```text
python -I -B verify.py
python -I -B solve.py
python -I -B audit/run.py 4
python -I -B orbit_examples.py
```

1. The quick verification checks the manifest, the two tables, the retained representatives, the CPU coverage log, all 105 rows of parameters and regression tests.
2. The main program reconstructs the length-108 list, joins it to the supplied length-180 list, and verifies both exclusion branches and all lifts. One recorded run took 161 seconds.
3. The audit runs a separate carry calculation and a different enumeration of three sums. It shares the length-180 list and final numerical parameters with the main run. It also tests a different CRT configuration, with a 2761-fold increase in the allowed exponent period for the extra modulus. The argument is in Section 8.3. The argument 4 sets the worker count. The archived audit used six workers.
4. The optional orbit script reproduces the examples for the separate kernel checks of rows 1, 3 and 4.

**A full replication additionally requires a complete census.** Verifying every item of a supplied list or comparing the hash cannot establish that none was missed. Choose at least one implementation below.

## C11 and Python, CPU only

This scans both parities independently with three 60-bit limbs modulo 2^180−1. It checks lane endpoints in every batch, and tests scalar and optional AVX-512 VPOPCNTDQ paths against arbitrary-precision arithmetic. No binaries are supplied. Edit the number of threads to suit the machine.

Linux example

```sh
cc -std=c11 -O3 -march=native -fPIC -shared scan/portable.c -o scan/portable.so
python -I -B scan/portable.py scan/portable.so --size 8000000 --output small.txt
python -I -B scan/portable.py scan/portable.so --threads 8 --output cpu180.txt --shard my-intervals.txt
```

Windows example with Zig as the C compiler

```powershell
zig cc -std=c11 -O3 -march=native -shared scan/portable.c -o scan/portable.dll
python -I -B scan/portable.py scan/portable.dll --size 8000000 --output small.txt
python -I -B scan/portable.py scan/portable.dll --threads 8 --output cpu180.txt --shard my-intervals.txt
```

Then run

```text
python -I -B scan/ranges.py my-intervals.txt
python -I -B solve.py cpu180.txt
```

The small run includes a direct comparison to the Python recurrence. The full run scans 287,476,712,523,000 offsets. The `--start` and `--size` arguments specify an offset from exponent 3 and a length. Each line of the shard log gives the endpoints of a half-open interval of offsets, the number passing the weaker filter, and all final retained exponents in the interval. Use separate output filenames for your own results.

## CUDA alternatives

Requires NumPy, the NVIDIA driver and a compatible NVRTC installation. On Windows set `NVRTC_HOME` to the absolute directory containing the NVRTC DLL and its builtins. On Linux use `NVRTC_LIB` if necessary and make sure its dependencies are available to the dynamic loader.

```text
python -I -B scan/census.py 180 --limit 8000000
python -I -B scan/stride.py 8000000
python -I -B scan/census.py 180
python -I -B scan/stride.py
python -I -B solve.py scan/all180.sorted.txt
```

The first two runs are smoke tests. The full unit-step and eight-step runs took approximately 17 and 23 minutes on an RTX 5080 Laptop GPU with Python 3.12.14, NumPy 2.3.5 and NVRTC 12.9.86. The two CUDA implementations use different recurrences and limb sizes. Both write generated lists in `scan/`. The step-eight program compares with the freshly generated unit-step list when present and otherwise with `data/all180.sorted.txt`.

## Expected observations

There are 1,913,152 representatives in the shorter list, 35,785 in the longer list, 162,203 low-bit extensions, 17,175,463 comparisons and 90,013 joined triples. The main algorithm examines 54,895 triangle cases and 35,118 graph cases with 44 and 12 surviving cases, respectively. The two matrix path counts, 135,886,412,666 and 135,452,751,411, refer to different intermediate objects. Both algorithms leave the same 56 active indices. The main CRT match counts are 680, 55,666,029, 19 and 51. See `logs/`.

The canonical files use LF-terminated ASCII, with one decimal exponent per line or the three space-separated decimal integers `i j h`, sorted numerically or lexicographically by integers. The expected SHA-256 values are

```text
492216f10bb7a52a847e88ad1af3b2bc91311fe69ab86dd4b6359d33d531bd77  data/all180.sorted.txt
6da63eb0a27a9940a580324b06f50719e7767f9b54735ec79f241466664d7da4  joined triples
```

## Lean

Use Lean 4.36.0 and [this exact Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its usual build cache, obtainable by running `lake exe cache get` in the checkout. Replace the two paths with the Lean executable and Mathlib checkout. The checker builds into a temporary directory. Lower `--jobs` to 1 if memory is limited.

```text
python -I -B lean/check.py --lean /path/to/lean --mathlib /path/to/mathlib4 --jobs 2
```

`OneLeft.lean` establishes the stated answer from two explicit finite hypotheses. `FilterCheck` covers the initial scan and exclusions. `Check1080` covers the second doubling. All the remaining 104 lifts are checked by the kernel. `Combined.lean` gives a finer breakdown into the bounded triangle test, the graph exclusions, uniqueness at 12 genuine graph indices, and the remaining CRT check. The absence of extra axioms does not discharge explicit hypotheses. To check the original reduction alone use `--target A365215`.

The English LaTeX source can be built with Tectonic. The Chinese HTML has embedded KaTeX fonts and styles, with licensing details in `KaTeX-LICENSE.txt`. The original sequence data are by Pontus von Brömssen, OEIS Foundation, [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The formal problem statement on Left to Solve credits Sudharsan Rajendiran. See the manuscript for references.
