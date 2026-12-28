"""Recheck all finite stages following the 180-bit census and derive A365215.

To independently regenerate that census, see scan/ and README.md.  A digest
check detects changed data. Completeness requires the separate full scan.
"""

from pathlib import Path
import csv, sys, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
if not __debug__:
    raise RuntimeError("Run without -O.")
import front50
import lifts
import bridge

TARGET = [
    -1,
    26,
    30,
    32,
    36,
    40,
    34,
    27,
    -1,
    39,
    49,
    45,
    53,
    38,
    -1,
    47,
    56,
    57,
    50,
    58,
    -1,
    -1,
    66,
    51,
    67,
    59,
    62,
    -1,
]


def table():
    # Independently multiply in decimal integers and count the digits by division.
    def count(n):
        s = 0
        while n:
            n, d = divmod(n, 2)
            s += d
        return s

    x = 1
    rows = []
    for i in range(68):
        w = count(x)
        assert x == 3**i and w == x.bit_count()
        rows.append((i, x, w))
        x *= 3
    assert [(i, a, 50 - w) for i, a, w in rows if w <= 50] == lifts.CASES
    assert [i for i, a, w in rows if w > 50] == [60, 61, 63, 64, 65]
    answers = []
    for n in range(1, 51):
        hits = [i for i, a, w in rows if w == n]
        answers.append((n, max(hits, default=-1), len(hits), " ".join(map(str, hits))))
    assert [a for n, a, _, _ in answers[22:]] == TARGET
    assert sum(v for _, _, v, _ in answers) == 63
    return rows, answers


def main(path):
    start = time.perf_counter()
    print("Checking all stages after the separate full 180-bit census.", flush=True)
    final = bridge.run()
    p, t, survivors = front50.front(path)
    assert (p, t) == (lifts.P, 540)
    assert front50.W == lifts.W == 50
    assert survivors == [(i, a) for i, a, c in lifts.CASES if i >= 7]
    assert all(3**i < 1024 for i in range(7))
    t, p, b = lifts.from540(p)
    assert (t, p, b) == final
    assert b >= 107 and 3**67 < 1 << b
    rows, answers = table()
    for name, data in [("powers", rows), ("answers", answers)]:
        with (HERE / "data" / (name + ".csv")).open("r", encoding="ascii", newline="") as f:
            it = csv.reader(f)
            next(it)
            assert list(it) == [list(map(str, row)) for row in data]
    print("Verified all 63 admissible exponents and both CSV tables.")
    print("n    a(n)    count    exponents")
    for n, a, c, hits in answers[22:]:
        print(f"{n:2}   {a:3}      {c:3}      {hits or '-'}")
    print(
        "PASS A365215 n=23..50 given the census, seconds", round(time.perf_counter() - start, 2)
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "data" / "all180.sorted.txt")
