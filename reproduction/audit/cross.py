"""Independent 108/180 compatibility check, using scalar column differences.

For each compatible residue class modulo 34560 the low ten bits are fixed.
This uses neither XOR carry masks nor any code from the main verifier.
"""

from collections import defaultdict
from math import gcd, lcm
from time import perf_counter
from pathlib import Path
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Use Python without -O.")

A = 33488640
B = 287476712523000
P = lcm(A, B)
F = 1 << 36
g = F - 1
M = F**3 - 1
N = F**5 - 1
W = 50
assert gcd(A, B) == 1080 and A // 1080 == 31008
assert gcd(A, 32 * B) == 34560 and lcm(A, 32 * B) == P
assert pow(3, A + 4, 1024 * M) == 81 and pow(3, B + 3, 32 * N) == 27
assert pow(3, 34560, 1024) == 1


def profile(x, n):
    # Little-endian digits, zero padded. No carries are performed.
    limbs = [(x >> (36 * j)) & g for j in range(n)]
    cols = [format(z, "036b")[::-1].encode("ascii") for z in limbs]
    if n == 3:
        values = bytes(a + b + c - 144 for a, b, c in zip(*cols))
    else:
        values = bytes(a + b + c + d + e - 240 for a, b, c, d, e in zip(*cols))
    return sum(limbs), values


def lift(ids):
    keys = defaultdict(list)
    for j in ids:
        v = pow(3, j, 32 * N)
        assert 3 <= j < B + 3 and v >= 32 and v.bit_count() <= 50
        for key in range(j % 1080, 34560, 1080):
            low = pow(3, key, 1024)
            assert (v - low) % 32 == 0
            s = (v - low) * pow(1024, -1, N) % N
            if s and low.bit_count() + s.bit_count() <= 50:
                total, cols = profile(s, 5)
                keys[key].append((j, total, cols))
    return keys


def cross(path):
    ids = list(map(int, Path(path).read_bytes().split()))
    assert ids == sorted(set(ids)) and len(ids) == 35785
    clock = perf_counter()
    keys = lift(ids)
    ext = sum(map(len, keys.values()))
    print("lifted", ext, "elapsed", round(perf_counter() - clock, 2), flush=True)
    assert ext == 162203
    step = 1024 * M
    x = 81
    n = tested = 0
    pairs = []
    for i in range(4, 4 + A):
        w = x.bit_count()
        if x >= 1024 and w <= W:
            n += 1
            choices = keys.get(i % 34560)
            if choices:
                tot, col = profile(x // 1024, 3)
                tested += len(choices)
                for j, s, b in choices:
                    start, rem = divmod(s - tot, g)
                    assert rem == 0
                    d = start
                    slack = W - w
                    for r, z in zip(col, b):
                        d = (d + z - r) // 2
                        if d > 0:
                            slack -= d
                            if slack < 0:
                                break
                    if slack >= 0:
                        assert d == start
                        pairs.append((i, j, slack))
        x *= 3
        if x >= step:
            x -= step
        if x >= step:
            x -= step
        if i % 5000000 == 0:
            print(
                "108 residue",
                i,
                "pairs",
                len(pairs),
                "elapsed",
                round(perf_counter() - clock, 2),
                flush=True,
            )
    assert x == 81 and n == 1913152 and tested == 17175463
    assert len(pairs) == len(set(pairs)) == 90013
    pairs.sort()
    raw = "".join(f"{i} {j} {h}\n" for i, j, h in pairs).encode("ascii")
    digest = sha256(raw).hexdigest()
    print("Scalar join", len(pairs), "SHA256", digest, flush=True)
    assert digest == "6da63eb0a27a9940a580324b06f50719e7767f9b54735ec79f241466664d7da4"
    return [(i, j) for i, j, h in pairs]


if __name__ == "__main__":
    cross(Path(__file__).resolve().parents[1] / "data" / "all180.sorted.txt")
