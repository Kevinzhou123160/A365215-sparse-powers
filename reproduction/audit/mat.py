"""Alternate verification of 180 to 540 for general index pairs."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from planes import D, Q, g, M, N, F, joint, small
from collections import defaultdict, Counter
from itertools import product
from functools import lru_cache


@lru_cache(None)
def tables(m):
    a = defaultdict(list)
    for pat in range(1 << (3 * m)):
        row = tuple(((pat >> (3 * j)) & 7).bit_count() for j in range(m))
        col = [0, 0, 0]
        label = 0
        bits = pat
        while bits:
            r, k = divmod((bits & -bits).bit_length() - 1, 3)
            col[(r - k) % 3] += 1
            if k:
                label += (1 if k == 1 else D) << (36 * r)
            bits &= bits - 1
        a[row, tuple(col)].append(label % Q)
    return a


def price(a, b):
    # Evaluate both sides at the same boundaries. At levels above a
    # side's largest margin, its sum of residues may still be large.
    assert sum(a) == sum(b)
    cost = sum(map(int.bit_count, a))
    for i in range(1, max(max(a), max(b)).bit_length() + 1):
        mask = (1 << i) - 1
        delta = sum(x & mask for x in b) - sum(x & mask for x in a)
        assert delta & mask == 0
        cost += max(0, delta >> i)
    return cost


assert price((2, 2, 2, 2), (4, 2, 2)) == 4
assert (
    price(
        (17180002321, 43016847371, 39767778640, 37474023972, 301170),
        (68719476735, 3, 68719476736),
    )
    == 46
)


def digits(x, n):
    return tuple(x >> (36 * j) & g for j in range(n))


def starts(R, c, d):
    # H is the required projection of the 3-column block matrix.
    H = (R + N * d) % M
    m = (R.bit_length() + 35) // 36
    assert H > 0 and m in (3, 4, 5, 6)
    A = digits(R, m)
    B = digits(H, 3)
    cap = R.bit_count() + c
    for boundary in product(range(3), repeat=m - 1):
        incoming = (0, *boundary, 0)
        a = tuple(v + F * incoming[j + 1] - incoming[j] for j, v in enumerate(A))
        if min(a) < 0 or max(a) > 3 * g or sum(map(int.bit_count, a)) > cap:
            continue
        s = (sum(a) - sum(B)) // g
        assert s * g == sum(a) - sum(B)
        for p in range(max(0, s - 2 * m + 2), min(m, s + 1)):
            for q in range(max(0, s - p - m + 1), min(m, s - p + 1)):
                t = s - p - q
                b = B[0] + q * F - p, B[1] + t * F - q, B[2] + p * F - t
                if min(b) < 0 or max(b) > m * g or sum(map(int.bit_count, b)) > cap:
                    continue
                if price(a, b) > cap:
                    continue
                yield (36, a, b, cap)


@lru_cache(4096)
def patterns(excess, m):
    return list(product(*(range(max(0, v - m + 1), min(v, m) + 1) for v in excess)))


def solve(rows, d):
    n, a, b, cap = rows
    m = len(a)
    table = tables(m)
    # At each boundary the difference between total row carries and
    # column carries is forced by the margins modulo that power of two.
    ar = [0]
    br = [0]
    for i in range(1, n + 1):
        T = (1 << i) - 1
        diff = (sum(z & T for z in b) - sum(z & T for z in a)) >> i
        ar.append(ar[-1] + max(0, diff))
        br.append(br[-1] + max(0, -diff))

    def margins(t, mult, bound, ex):
        # Remove a candidate top bit plane from all row or column margins.
        for r in patterns(tuple(x // mult for x in t), bound):
            cost = sum(r)
            p = tuple(x - mult * z for x, z in zip(t, r))
            if max(p) > bound * (mult - 1) or sum(map(int.bit_count, p)) + cost > ex:
                continue
            yield cost, p, r

    @lru_cache(None)
    def graph(n, a, b, cap):
        # Count completions with these margins and this unused weight.
        # Edges retain the separate residues, even when two agree.
        if not n:
            return int(not any(a) and not any(b)), []
        mult = 1 << (n - 1)
        left = list(margins(a, mult, 3, cap - ar[n - 1]))
        if not left:
            return 0, []
        right = defaultdict(list)
        for cost, q, u in margins(b, mult, m, cap - br[n - 1]):
            right[cost].append((q, u))
        edges = []
        total = 0
        for cost, p, r in left:
            for q, u in right[cost]:
                v = table.get((r, u))
                if not v:
                    continue
                nt = n - 1, p, q, cap - cost
                ways, _ = graph(*nt)
                if not ways:
                    continue
                total += ways * len(v)
                edges.append((nt, v, mult))
        return total, edges

    @lru_cache(None)
    def suffix(node):
        if node[0] == 0:
            return (0,)
        return [
            v * mul + other for nt, vs, mul in graph(*node)[1] for v in vs for other in suffix(nt)
        ]

    try:
        size, _ = graph(*rows)
        nodes = graph.cache_info().currsize
        hits = work = accounted = 0
        group = {rows: [0]} if size else {}
        while group:
            nxt = defaultdict(list)
            for state, prefix in group.items():
                s, edges = graph(*state)
                if s <= len(prefix):
                    right = suffix(state)
                    assert len(right) == s
                    look = Counter(z % Q for z in right)
                    hits += sum(look[(d - z) % Q] for z in prefix)
                    work += len(prefix) + s
                    accounted += len(prefix) * s
                else:
                    for nt, lab, mul in edges:
                        for v in lab:
                            z = v * mul
                            nxt[nt].extend(x + z for x in prefix)
            group = nxt
        assert accounted == size
        return hits, size, nodes, work
    finally:
        graph.cache_clear()
        suffix.cache_clear()


def main(i, j, verbose=False):
    R, c, d = joint(i, j)
    if i == j:
        assert i <= 67 and d == 0 and (3**i).bit_count() <= 50
    if R.bit_length() <= 77:
        ans = small(R, c, d)
        assert ans == int(i == j)
        return ans, 0, 0, 0, 0
    out = [0] * 5
    for rows in starts(R, c, d):
        a = solve(rows, d)
        for h, v in enumerate(a):
            out[h] += v
        out[4] += 1
    if verbose:
        print(i, j, R.bit_length(), c, out)
    assert out[0] == int(i == j), (i, j, R, c, out)
    return out
