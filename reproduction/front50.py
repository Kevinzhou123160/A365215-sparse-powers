"""A365215, weight 50. Combine full periods 108 and 180, then force 540.

Run with Python 3.10+ without -O. The ASCII input is the sorted list from
the separate exhaustive 180-bit census, one exponent representative per line.
This verifier checks every supplied representative. The separate census
establishes completeness of the list.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, lcm
from pathlib import Path
import sys
from time import perf_counter

if not __debug__:
    raise RuntimeError("Run this certificate without -O.")

W = 50
P108 = 33_488_640
P180 = 287_476_712_523_000
P = lcm(P108, P180)
G = gcd(P108, P180)
STEP = gcd(P108, 32 * P180)
M108 = (1 << 108) - 1
M180 = (1 << 180) - 1
MASK = (1 << 36) - 1
LOW = [pow(3, i, 1024) for i in range(256)]
Q = 271 * 811 * 15121 * 541 * 30241 * 49681
assert pow(3, 4 + P108, M108 << 10) == 81
assert pow(3, 3 + P180, M180 << 5) == 27
assert G == 1080 and STEP == 34560 and STEP % 256 == 0
assert STEP == 32 * G and P == lcm(P108, 32 * P180)
assert P == 8914077901913184000 and pow(3, 256, 1024) == 1
assert pow(2, 540, Q) == pow(3, P, Q) == 1
INV = pow(P108 // G, -1, P180 // G)


def crt(i, j):
    assert (j - i) % G == 0
    k = (i + P108 * ((j - i) // G * INV)) % P
    assert (k - i) % P108 == (k - j) % P180 == 0
    return k


def planes(y, n):
    """Fold n blocks to 36 bits with positive representatives 1..2^36-1.

    For an addition x + z -> v, x XOR z XOR v is the mask of incoming
    carries, including the carry from the last bit to the first. Record
    positions with at least one and at least two incoming carries.
    """
    x = y & MASK
    one = two = 0
    for _ in range(1, n):
        y >>= 36
        z = y & MASK
        a = x + z
        v = (a & MASK) + (a >> 36)
        carry = x ^ z ^ v
        two |= one & carry
        one |= carry
        x = v
    return one | (two << 36)


def join(ids):
    """Complete necessary-condition join for the two exponent periods."""
    mod = M108 << 10
    buckets = [[] for _ in range(STEP)]
    a = 81
    for i in range(4, P108 + 4):
        if a >= 1024 and a.bit_count() <= W:
            buckets[i % STEP].append((i, planes(a >> 10, 3)))
        a = 3 * a % mod
    assert a == 81
    n108 = sum(map(len, buckets))
    assert n108 == 1913152
    out = []
    extensions = comparisons = 0
    for j in ids:
        assert 3 <= j < 3 + P180
        a = pow(3, j, M180 << 5)
        assert a >= 32 and a.bit_count() <= W
        # The 32 lifts are the possible exponents modulo 32*P180.
        # At each lift the low ten bits are known. To remove bits 5..9
        # subtract their value from the high residue and rotate by five.
        for v in range(32):
            key = (j + v * P180) % STEP
            u = LOW[key % 256]
            assert (a - u) % 32 == 0
            z = ((a >> 5) - (u >> 5)) % M180
            room = W - z.bit_count() - u.bit_count()
            if not z or room < 0:
                continue
            s = (z >> 5) | ((z & 31) << 175)
            neg = ~planes(s, 5)
            extensions += 1
            comparisons += len(buckets[key])
            for i, first in buckets[key]:
                # The 108 side has at most two incoming carries per column.
                # The popcount below is sum of their positive excess over
                # the 180 side. Graph cases recheck this bound directly.
                slack = room - (first & neg).bit_count()
                if slack >= 0:
                    out.append((i, j, slack))
    print(
        "length 108",
        n108,
        "length 180",
        len(ids),
        "extensions",
        extensions,
        "comparisons",
        comparisons,
        "joined pairs",
        len(out),
        flush=True,
    )
    return out


# When j is small, bound three sums of leaf shares for the factor 180 -> 540.
# The lattice below is used only for this finite enumeration.
B = 1 << 180
M = 4251995867679572461623681241002532903001371
E = (-1358899719667434749225, -1013783594712760070689)
F = (1013783594712760070689, -2372683314380194819914)
assert pow(3, P, M) == 1 and (B * B + B + 1) % M == 0
assert gcd(M, 2 * (B - 1)) == 1
assert all((x + (B + 1) * y) % M == 0 for x, y in (E, F))
assert E[0] * F[1] - E[1] * F[0] == M and -F[1] > F[0] > 0


def triangle(R, delta):
    """All x,y >= 0, x+y <= R, x+(B+1)y == delta modulo M.

    The kernel of the map has index M. Hence E,F span the whole kernel
    by their determinant. Write (x,y) = (delta,0) + n E + m F.
    Extremize n at the three vertices, then intersect three bounds on m.
    """
    f, g = F
    lo = (-delta * g + min(0, R * g, -R * f) + M - 1) // M
    hi = (-delta * g + max(0, R * g, -R * f)) // M
    for n in range(lo, hi + 1):
        X, Y = delta + n * E[0], n * E[1]
        first = max(-(X // f), -((R - X - Y) // (-f - g)))
        last = Y // (-g)
        for m in range(first, last + 1):
            yield X + m * f, Y + m * g


def short_test(i, j, k, u, real):
    """Return True if this pair has been settled by triangle enumeration."""
    if j > 67:
        return False
    d = 3**j - u
    assert d > 0
    e = (d & -d).bit_length() - 1
    z = d >> e
    budget = W - u.bit_count()
    c = budget - z.bit_count()
    assert 0 < z < M180 and c >= 0
    R = z << c
    if R * R >= 2000 * M:
        return False
    delta = (pow(3, k, M) - 3**j) * pow(2, c - e, M) * pow(B - 1, -1, M) % M
    hits = []
    for x, y in triangle(R, delta):
        assert x >= 0 and y >= 0 and x + y <= R
        assert (x + (B + 1) * y) % M == delta
        if x.bit_count() + y.bit_count() + (R - x - y).bit_count() <= budget:
            hits.append((x, y))
    assert hits == ([(0, 0)] if real else []), (i, j, hits[:5])
    return True


def table():
    """Each 15-bit mask encodes the bits t+36*m for 0 <= m < 15."""
    rows = [sum(1 << m for m in range(a, 15, 3)) for a in range(3)]
    cols = [sum(1 << m for m in range(b, 15, 5)) for b in range(5)]
    bank = defaultdict(list)
    cost = []
    for mask in range(1 << 15):
        r = tuple((mask & a).bit_count() for a in rows)
        s = tuple((mask & b).bit_count() for b in cols)
        bank[r, s].append(mask)
        cost.append(sum(1 << (36 * m) for m in range(15) if mask >> m & 1) % Q)
    return {key: tuple(v) for key, v in bank.items()}, cost


BANK, COST = table()


@lru_cache(None)
def weights(t, masks):
    return tuple((COST[m] << t) % Q for m in masks)


@lru_cache(None)
def margins(x, n, width):
    """Predecessor carries v of sum n and line sums x-v.

    The carries are between 0 and width-1. Indeed a cyclic maximum of width
    would force equality at the previous bit and then at every bit, making
    the entire 540-bit word full.
    """
    if not x:
        return (((), ()),) if n == 0 else ()
    lo = max(0, x[0] - width, n - sum(x[1:]))
    hi = min(n, x[0], width - 1)
    return tuple(
        ((a,) + v, (x[0] - a,) + r)
        for a in range(lo, hi + 1)
        for v, r in margins(x[1:], n - a, width)
    )


@lru_cache(50000)
def transitions(x, y, w, extra):
    ans = []
    for u, r in margins(x, max(w, 0) + extra, 5):
        for v, s in margins(y, max(-w, 0) + extra, 3):
            masks = BANK.get((r, s))
            if masks:
                ans.append((u, v, masks))
    return ans


@lru_cache(None)
def initial(w):
    """All outgoing carry vectors when the extra cost at a column is zero."""
    rows = [a for a in product(range(5), repeat=3) if sum(a) == max(w, 0)]
    cols = [b for b in product(range(3), repeat=5) if sum(b) == max(-w, 0)]
    return tuple(product(rows, cols))


def graphs(r, s, u, slack, report):
    """Construct acyclic graphs for all possible 540-bit high words.

    A layer records both outgoing carry vectors and total extra carries so far.
    Read columns in decreasing order. The two fixed folded high words give
    the required row and column sums once adjacent carries are specified.
    """
    assert 0 < r < M108 and 0 < s < M180
    A = tuple((r >> (36 * a)) & MASK for a in range(3))
    C = tuple((s >> (36 * b)) & MASK for b in range(5))
    R, S, w = [], [], []
    prev, rem = divmod(sum(C) - sum(A), MASK)
    assert rem == 0
    for t in range(36):
        R.append(tuple((a >> t) & 1 for a in A))
        S.append(tuple((b >> t) & 1 for b in C))
        prev, rem = divmod(prev + sum(S[t]) - sum(R[t]), 2)
        assert rem == 0
        w.append(prev)
    assert w[-1] * MASK == sum(C) - sum(A)
    assert slack == W - u.bit_count() - r.bit_count() - sum(max(a, 0) for a in w)
    # Of the first slack+1 columns in any fixed order, at least one
    # has zero extra cost. Classify by the first such column and its
    # outgoing vectors. Ordering by |w| reduces the number of choices.
    assert 0 <= slack < 36
    report.append(w.count(0))
    order = sorted(range(36), key=lambda t: abs(w[t]))
    starts = (
        (t, set(order[:j]), a, b)
        for j, t in enumerate(order[: slack + 1])
        for a, b in initial(w[t])
    )
    for anchor, required, a0, b0 in starts:
        states = [(a0, b0, 0)]
        required_left = len(required)
        graph = []
        for step in range(36):
            t = (anchor - step) % 36
            p = (t - 1) % 36
            lo = int(p in required)
            required_left -= lo
            new = {}
            layer = []
            for U, V, used in states:
                x = tuple(a + 2 * b for a, b in zip(R[t], U))
                y = tuple(a + 2 * b for a, b in zip(S[t], V))
                edges = []
                hi = min(
                    slack - used - required_left,
                    sum(x) - max(w[p], 0),
                    sum(y) - max(-w[p], 0),
                    0 if p == anchor else slack,
                )
                for extra in range(lo, hi + 1):
                    for a, b, masks in transitions(x, y, w[p], extra):
                        if t == 0:
                            # Bit 35 of a block feeds bit 0 of the next block.
                            a = a[1:] + a[:1]
                            b = b[1:] + b[:1]
                        if p == anchor and (a != a0 or b != b0):
                            continue
                        idx = new.setdefault((a, b, used + extra), len(new))
                        edges.append((idx, weights(t, masks)))
                layer.append(edges)
            if not new:
                break
            graph.append(layer)
            states = new
        if len(graph) == 36:
            assert all(a == a0 and b == b0 for a, b, used in states)
            yield graph, len(states)


def match(graph, n, target):
    """Count paths with edge sum congruent to target. Keep all multiplicities.

    The count of paths to a vertex is nondecreasing along a path, and
    the count of paths from it is nonincreasing. Split each path at its
    unique edge from a left vertex to a right vertex. Terminals are right.
    """
    back = [[1] * n]
    for layer in reversed(graph):
        back.append([sum(len(z) * back[-1][m] for m, z in edges) for edges in layer])
    back.reverse()
    assert back[0][0] > 0
    fwd = [[1]]
    for t, layer in enumerate(graph):
        nxt = [0] * len(back[t + 1])
        for k, edges in enumerate(layer):
            for m, z in edges:
                nxt[m] += len(z) * fwd[t][k]
        fwd.append(nxt)
    left = [[a <= b for a, b in zip(l, r)] for l, r in zip(fwd, back)]
    left[-1] = [False] * n
    prefixes = [[0]]
    cuts = defaultdict(list)
    for t, layer in enumerate(graph):
        nxt = [[] for _ in back[t + 1]]
        for k, edges in enumerate(layer):
            if not left[t][k]:
                continue
            assert len(prefixes[k]) == fwd[t][k]
            for m, z in edges:
                if not back[t + 1][m]:
                    continue
                if left[t + 1][m]:
                    for v in z:
                        nxt[m].extend([a + v for a in prefixes[k]])
                else:
                    cuts[t, m].append((prefixes[k], z))
        prefixes = nxt
    suffixes = [[0] for _ in range(n)]
    hits = words = 0
    for t in range(35, -1, -1):
        for m, ys in enumerate(suffixes):
            for xs, z in cuts.get((t, m), ()):
                assert len(ys) == back[t + 1][m]
                words += len(xs) * len(ys) * len(z)
                a, b = (xs, ys) if len(xs) <= len(ys) else (ys, xs)
                lut = Counter(x % Q for x in a)
                for v in z:
                    r = target - v
                    hits += sum(lut.get((r - y) % Q, 0) for y in b)
        nxt = [[] for _ in back[t]]
        for k, edges in enumerate(graph[t]):
            if left[t][k] or not back[t][k]:
                continue
            for m, z in edges:
                if back[t + 1][m]:
                    assert not left[t + 1][m]
                    for v in z:
                        nxt[k].extend([a + v for a in suffixes[m]])
        suffixes = nxt
    assert words == back[0][0]
    return hits, words


def verify(ids):
    start = perf_counter()
    assert ids == sorted(set(ids))
    expected = [(i, 3**i) for i in range(7, 68) if (3**i).bit_count() <= W]
    pairs = join(ids)
    # Hash every joined triple, including the genuine ones, before any
    # triangle or graph test. The third field h is the available budget
    # for extra common carries, W - wt(u) - wt(r) - sum(max(w[t],0)).
    raw = "".join(f"{i} {j} {h}\n" for i, j, h in sorted(pairs)).encode("ascii")
    print("joined triples SHA-256", sha256(raw).hexdigest(), flush=True)
    print("slack histogram", sorted(Counter(h for i, j, h in pairs).items()), flush=True)
    active = []
    assert (
        sha256(raw).hexdigest()
        == "6da63eb0a27a9940a580324b06f50719e7767f9b54735ec79f241466664d7da4"
    )
    short = long = words = short_real = 0
    exceptional = []
    for i, j, slack in pairs:
        k = crt(i, j)
        u = LOW[i % 256]
        real = i == j and i <= 67
        if short_test(i, j, k, u, real):
            short += 1
            short_real += int(real)
        else:
            target = (pow(3, k, Q) - u) * pow(2, -10, Q) % Q
            r = pow(3, i, M108 << 10) >> 10
            s = (pow(3, j, M180) - u) * pow(2, -10, M180) % M180
            hits = 0
            report = []
            for graph, n in graphs(r, s, u, slack, report):
                c, size = match(graph, n, target)
                hits += c
                words += size
            assert len(report) == 1
            if report[0] <= slack:
                exceptional.append((i, j, slack, report[0]))
            assert hits == int(real), (i, j, hits)
            long += 1
            if long % 5000 == 0:
                print(
                    "graph tests", long, "seconds", round(perf_counter() - start, 2), flush=True
                )
        if real:
            assert 3**i >= 1024 and (3**i).bit_count() <= W
            active.append((i, 3**i))
    assert sorted(active) == expected
    print("survivors by triangle and graph", short_real, len(active) - short_real)
    print("fewer than h+1 zero differences (i,j,h,count)", exceptional)
    assert (short, short_real, long, len(exceptional), words) == (
        54895,
        44,
        35118,
        5,
        135886412666,
    )
    print(
        "triangle tests",
        short,
        "graph tests",
        long,
        "paths",
        words,
        "active",
        len(active),
        "seconds",
        round(perf_counter() - start, 2),
        flush=True,
    )
    return P, 540, sorted(active)


def front(path):
    ids = [int(line) for line in Path(path).read_text(encoding="ascii").splitlines()]
    # Guard against an incomplete or different census file. Canonicalize
    # line endings before comparing the separate census program's digest.
    assert len(ids) == 35785
    raw = "".join(f"{j}\n" for j in ids).encode("ascii")
    assert (
        sha256(raw).hexdigest()
        == "492216f10bb7a52a847e88ad1af3b2bc91311fe69ab86dd4b6359d33d531bd77"
    )
    return verify(ids)


if __name__ == "__main__":
    arg = (
        sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parent / "data" / "all180.sorted.txt"
    )
    p, t, active = front(arg)
    print("checked supplied census", "P", p, "T", t, "i", [i for i, a in active])
