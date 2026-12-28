"""Audit a CPU coverage log, including all reported exponents.

Usage: python -I -B scan/ranges.py [intervals.txt] [--prefix]
This checks coverage metadata and accepted hits. Replaying the scanner
is still necessary to determine that each interval's scan is complete.
"""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parents[1]
P = 287476712523000
M = 32 * ((1 << 180) - 1)
if not __debug__:
    raise RuntimeError("Use Python without -O.")


def verify(path, prefix=False):
    records = path.read_bytes()
    if prefix and not records.endswith(b"\n"):
        records = records.rpartition(b"\n")[0]
    start = count = 0
    hits = []
    for row in records.splitlines():
        lo, hi, raw, *xs = map(int, row.split())
        assert lo == start < hi <= P
        assert raw >= len(xs) and xs == sorted(set(xs))
        for k in xs:
            assert lo + 3 <= k < hi + 3
            n = pow(3, k, M)
            assert n >= 32 and n.bit_count() <= 50
        hits += xs
        count += 1
        start = hi
    truth = list(map(int, (ROOT / "data" / "all180.sorted.txt").read_bytes().split()))
    assert hits == [k for k in truth if k < start + 3]
    if not prefix:
        assert start == P and len(hits) == 35785
    print(f"PASS {count:,} contiguous batches, {start:,}/{P:,} offsets, {len(hits):,} hits.")
    return start, len(hits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path, nargs="?", default=ROOT / "data" / "intervals.txt")
    parser.add_argument("--prefix", action="store_true")
    args = parser.parse_args()
    verify(args.log, args.prefix)
