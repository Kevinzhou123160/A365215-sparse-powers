"""Turn a pair of folded words into a single congruence for two nonnegative sums."""

from pathlib import Path
from math import gcd
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from cross import A, B, P, F, g, M, N, W

E = F**2 + F + 1
Q = 271 * 541 * 811 * 30241 * 15121 * 49681
G = E * Q
D = (1 << 180) + 1
assert N == F**5 - 1 and M == E * g
assert gcd(E, Q) == gcd(N, Q) == gcd(N // g, E) == 1
assert pow(2, 540, Q) == pow(3, P, Q) == 1
assert (D * D - D + 1) % G == 0 and (D + F) % E == 0
iNE = pow(N // g, -1, E)
iNQ = pow(N, -1, Q)
iEQ = pow(E, -1, Q)


def joint(i, j):
    assert (i - j) % 1080 == 0
    pos = i + A * ((j - i) // 1080 * pow(A // 1080, -1, B // 1080) % (B // 1080))
    assert pos % A == i % A and pos % B == j % B
    low = pow(3, i, 1024)

    def high(t, h):
        return ((pow(3, h, t) - low) * pow(1024, -1, t)) % t

    y = high(N, j)
    x = high(M, i)
    assert x > 0 and y > 0 and (x - y) % g == 0
    # Choose an especially short rotation for the 180-bit word.
    v = y
    best = y
    shift = 0
    while v and i != j:
        r = (v & -v).bit_length() - 1
        a = (-r) % 180
        rotated = (y << a) % N
        if rotated < best:
            best, shift = rotated, a
        v &= v - 1
    x = (x << shift) % M
    y = (y << shift) % N
    q = (high(Q, pos) << shift) % Q
    c = W - low.bit_count() - y.bit_count()
    assert c >= 0
    R = y << c
    # After dividing by 2^36-1 the first congruence is invertible mod E.
    de = (((x - y) // g) << c) * iNE % E
    dq = ((q - y) << c) * iNQ % Q
    delta = de + E * ((dq - de) * iEQ % Q)
    return R, c, delta


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sq(a):
    return a[0] ** 2 + a[1] ** 2


def basis():
    # A two-dimensional integral basis of the kernel of x+D*y mod G.
    a = (G, 0)
    b = (-D % G, 1)
    while True:
        if sq(b) < sq(a):
            a, b = b, a
        d = (2 * (a[0] * b[0] + a[1] * b[1]) + sq(a)) // (2 * sq(a))
        if d == 0:
            break
        b = b[0] - d * a[0], b[1] - d * a[1]
    if det(a, b) < 0:
        a, b = b, a
    assert det(a, b) == G and all((u + D * v) % G == 0 for u, v in (a, b))
    return a, b


a1, a2 = basis()


def small(R, c, d):
    # Enclose triangle by rectangle in basis coordinates.
    corners = [(-d, 0), (R - d, 0), (-d, R)]
    u = [det(z, a2) for z in corners]
    v = [det(a1, z) for z in corners]
    ans = 0
    cap = R.bit_count() + c
    low, hi = -(-min(v) // G), max(v) // G
    if low > hi:
        return 0
    for m in range(-(-min(u) // G), max(u) // G + 1):
        x = d + a1[0] * m + a2[0] * low
        y = a1[1] * m + a2[1] * low
        for n in range(low, hi + 1):
            if (
                x >= 0
                and y >= 0
                and x + y <= R
                and x.bit_count() + y.bit_count() + (R - x - y).bit_count() <= cap
            ):
                assert (x + D * y - d) % G == 0
                ans += 1
            x += a2[0]
            y += a2[1]
    return ans
