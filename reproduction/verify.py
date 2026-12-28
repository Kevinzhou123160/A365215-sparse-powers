"""Integrity, positive witnesses and deterministic regression checks. No complete search."""
from pathlib import Path
from hashlib import sha256
import csv
from collections import Counter
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE / "audit"))
sys.path.insert(2, str(HERE / "scan"))
if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def integrity():
    manifest = (HERE / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    checked = set()
    for line in manifest:
        digest, name = line.split("  ", 1)
        p = (HERE / name).resolve()
        assert p.is_relative_to(HERE) and p.is_file() and name not in checked, name
        assert sha256(p.read_bytes()).hexdigest() == digest, name
        checked.add(name)
    assert {"solve.py", "lifts.py", "front50.py", "bridge.py", "scan/portable.c",
            "data/all180.sorted.txt", "data/intervals.txt", "audit/run.py",
            "lean/A365215.lean", "data/powers.csv", "data/answers.csv"} <= checked
    print("PASS", len(checked), "file hashes")


def tables():
    import solve, bridge, ranges
    rows, answers = solve.table()
    for name, data in [("answers", answers), ("powers", rows)]:
        with (HERE / "data" / (name + ".csv")).open(encoding="ascii", newline="") as h:
            assert list(csv.reader(h))[1:] == [list(map(str, row)) for row in data]
    raw = (HERE / "data" / "all180.sorted.txt").read_bytes()
    assert sha256(raw).hexdigest() == "492216f10bb7a52a847e88ad1af3b2bc91311fe69ab86dd4b6359d33d531bd77"
    data = list(map(int, raw.split()))
    assert data == sorted(set(data)) and len(data) == 35785
    assert raw == "".join(f"{j}\n" for j in data).encode("ascii")
    assert [i for i in data if i < 68] == [i for i, a, w in rows if a >= 32 and w <= 50]
    ranges.verify(HERE / "data" / "intervals.txt")
    bridge.run()
    print("PASS 68 exponents, 50 level sets, 35,785 retained representatives")


def small_tests():
    import front50 as f
    import mat
    rng = Random(365215)
    count = 0
    for r in range(16):
        want = {}
        for x in range(r + 1):
            for y in range(r - x + 1):
                key = (x + (f.B+1)*y) % f.M
                want.setdefault(key, []).append((x, y))
        for key in list(want) + [f.M - 1, 0, r+1]:
            assert sorted(f.triangle(r, key)) == sorted(want.get(key, []))
            count += 1
    print("PASS", count, "triangle comparisons, including the boundary")
    assert mat.price((2, 2, 2, 2), (4, 2, 2)) == 4
    for _ in range(1000):
        rows = rng.randrange(1, 7)
        cols = rng.randrange(1, 6)
        x = [[rng.getrandbits(rng.randint(1, 16)) for _ in range(cols)] for _ in range(rows)]
        r = tuple(map(sum, x))
        c = tuple(map(sum, zip(*x)))
        assert mat.price(r, c) <= sum(v.bit_count() for line in x for v in line)
    print("PASS 1,000 sampled matrix lower bounds and unequal-length margins")
    for _ in range(2000):
        word = sum(1 << k for k in rng.sample(range(540), rng.randrange(1, 51)))
        r = word % f.M108
        s = word % f.M180
        assert 0 < r and 0 < s
        excess = (f.planes(r, 3) & ~f.planes(s, 5)).bit_count()
        a = [(r >> (36*i)) & f.MASK for i in range(3)]
        b = [(s >> (36*i)) & f.MASK for i in range(5)]
        first, rem = divmod(sum(b)-sum(a), f.MASK)
        assert not rem
        w = first
        budget = r.bit_count()
        for t in range(36):
            w, rem = divmod(w+sum((i >> t)&1 for i in b)-sum((i >> t)&1 for i in a), 2)
            assert not rem
            budget += max(w, 0)
        assert w == first and s.bit_count()+excess == budget <= word.bit_count()
    print("PASS 2,000 comparisons of scalar carry costs to masks")

    for case in range(120):
        n = 1
        paths = [[0]]
        graph = []
        for depth in range(5):
            n2 = rng.randrange(1, 4)
            layer, follow = [], [[] for _ in range(n2)]
            for a in range(n):
                edges = []
                for _ in range(rng.randrange(1, 4)):
                    b = rng.randrange(n2)
                    values = tuple(rng.randint(0, 9) + rng.randrange(3)*f.Q for _ in range(rng.randrange(1, 3)))
                    edges.append((b, values))
                    follow[b].extend(x + y for x in paths[a] for y in values)
                layer.append(edges)
            graph.append(layer)
            paths = follow
            n = n2
        # The production function expects exactly 36 layers.
        for _ in range(31):
            graph.append([[(a, (0,))] for a in range(n)])
        freq = Counter(x % f.Q for layer in paths for x in layer)
        for target in [0, case % 46, max(freq), 50]:
            assert f.match(graph, n, target) == (freq[target], sum(freq.values()))
    print("PASS 480 graph comparisons against explicit path enumeration")
    w = (1 << 35) | (1 << 143) | (1 << 215)
    r, s = w % f.M108, w % f.M180
    required = s.bit_count() + (f.planes(r, 3) & ~f.planes(s, 5)).bit_count()
    slack = w.bit_count() - required
    u = (1 << (50 - w.bit_count())) - 1
    results = [f.match(g, n, w % f.Q) for g, n in f.graphs(r, s, u, slack, [])]
    assert sum(x for x, _ in results) >= 1
    print("PASS a known word with a wrap-around carry")


if __name__ == "__main__":
    integrity()
    tables()
    small_tests()
    print("PASS quick checks. Regenerate the census and run solve.py for full verification.")
