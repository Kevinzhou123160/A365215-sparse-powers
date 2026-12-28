"""Second verification from T=540. Python 3.10+, no external libraries.
Imports only the static numeric tail parameters of lifts.py.
"""

from bisect import bisect_left
from math import gcd, lcm, isqrt
from time import perf_counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from lifts import TAIL

if not __debug__:
    raise RuntimeError("Assertions required")
A = [3**i for i in range(68) if (3**i).bit_count() <= 50]


def exact_order(p, g, d, q):
    # Trial division tests every possible proper prime-factor reduction.
    assert pow(g, p * d, q) == 1
    for z in range(2, isqrt(d) + 1):
        if d % z == 0:
            assert pow(g, p * z, q) != 1 and pow(g, p * (d // z), q) != 1
    assert d == 1 or pow(g, p, q) != 1


def probe(t, p, b, G, left, right, a, c, R):
    # Z=G*H. Impose H=r (mod q) via H=r+q*k, then use
    # k=(s-r)/q (mod u) to enumerate the short interval for k.
    q, d = left
    u, e = right
    assert gcd(q * G, u) == gcd(q, G) == 1 and R < G * q * u
    factor = a * pow(2, c - b - 1, G * q * u)
    rq = factor * pow(G, -1, q) % q
    ru = factor * pow(G * q, -1, u) % u
    baseq = pow(3, p, q)
    baseu = pow(3, p, u)
    seq = []
    x = ru
    for _ in range(e):
        seq.append((ru - x) % u)
        x = x * baseu % u
    seq.sort()
    seq.extend([s + u for s in seq])
    invq = pow(q, -1, u)
    limit = 50 - (a & ((1 << b) - 1)).bit_count()
    x = rq
    n = hits = 0
    for _ in range(d):
        r = (rq - x) % q
        x = x * baseq % q
        ymax = (R // G - r) // q
        if ymax < 0:
            continue
        off = r * invq % u
        beg = bisect_left(seq, off)
        end = bisect_left(seq, off + ymax + 1)
        n += end - beg
        for y in seq[beg:end]:
            z = (r + (y - off) * q) * G
            if z.bit_count() + (R - z).bit_count() <= limit:
                assert z == 0
                hits += 1
    assert hits >= 1
    return n


END_T = 51074935686807595380291698781868523520
END_P = 79436407055832517897798749479760694020257996763845128811959120891478016000
# The alternative q=209924353 is admissible for the actual exponent k.
# For a finite Back statement its exponent range must be enlarged.
AUDIT_PERIOD = 2761 * END_P


def admissible(q):
    assert q > 1 and q % 2 == 1
    assert pow(3, AUDIT_PERIOD, q) == 1
    assert pow(2, END_T, q) == 1


def test_double(t, p):
    b = (p & -p).bit_length() + 1
    assert pow(3, p, 1 << b) == 1
    if t == 540:
        G = 17 * 241 * 433 * 2161 * 21601
        both = [(38737 * 33975937, 269 * 113), (61681 * 4562284561, 58853)]
        small = [(33975937, 113), (38737, 269)]
        gain = both
    elif t == 1080:
        G = 97 * 257 * 577 * 673
        # A different third prime is used here for testing Z.
        both = [(6281281 * 8369281, 727 * 1453), (209924353, 2761)]
        small = [(8369281, 1453), (6281281, 727)]
        gain = [both[0], (4278255361, 65537)]
    elif t == 2160:
        G = 193 * 1153 * 6337 * 8641 * 23041 * 37441
        both = [(65537, 256), (414721, 2)]
        gain = both + [(1745281, 101)]
        small = both
    else:
        assert t == 4320
        G = 641 * 3457 * 26881
        both = [(4855681, 281), (18446744069414584321, 32768)]
        gain = small = both
    for q, d in [(G, 1)] + both + small + gain:
        assert q > 1 and q % 2 and pow(2, t, q) == q - 1
        admissible(q)
        exact_order(p, 3, d, q)
    total = 0
    for a in A:
        c = 50 - a.bit_count()
        R = (a >> b) << c
        if R >= G:
            which = small if R.bit_length() <= 79 else both
            total += probe(t, p, b, G, *which, a, c, R)
    p *= lcm(*(d for q, d in gain))
    print(t, total, p, flush=True)
    return p


def run():
    start = perf_counter()
    p = lcm(33488640, 287476712523000)
    for t in (540, 1080, 2160, 4320):
        p = test_double(t, p)
    # Derive the modulus here from the two periods by gcd.
    t = 8640
    T = ((1 << (3 * t)) - 1) // ((1 << t) - 1)
    q = gcd(T, pow(3, p, T) - 1)
    admissible(q)
    assert gcd(q, (1 << t) - 1) == 1
    assert pow(3, p, 1 << 33) == 1
    assert all(q > ((a >> 33) << (50 - a.bit_count())) ** 2 for a in A)
    t *= 3
    for h, q, d in TAIL:
        admissible(q)
        assert q > 1 and q % 2 and d > 0
        b = (p & -p).bit_length() + 1
        assert pow(3, p, 1 << b) == 1
        L = pow(2, t, q)
        assert pow(3, p * d, q) == 1
        if h == 2:
            assert L == q - 1
            for a in A:
                c = 50 - a.bit_count()
                r = (a >> b) << c
                if not r:
                    continue
                assert r < q
                scale = pow(2, b - c, q)
                low = a % (1 << b)
                for j in range(d):
                    # Signed difference J=r-2Z. Our parity formula recovers Z.
                    J = (a * pow(3, p * j, q) - low) * pow(scale, -1, q) % q
                    z = (r - J) * pow(2, -1, q) % q
                    assert (z == 0 and j == 0) or z > r
            p *= d
        else:
            assert d == 1 and h in [7, 11, 17, 19]
            assert ((L**h - 1) // (L - 1) if L != 1 else h) % q == 0
            assert max(((a >> b) << (51 - a.bit_count())) ** (h - 1) for a in A) < q
        t *= h
    b = (p & -p).bit_length() + 1
    assert pow(3, p, 1 << b) == 1 and max(A) < 1 << b
    assert (t, p, b) == (END_T, END_P, 111)
    assert pow(3, AUDIT_PERIOD, 2**111) == 1
    print("Auxiliary exponent period (2761 times final p)", AUDIT_PERIOD)
    print("PASS alternate certificate from 540", t, p, b, round(perf_counter() - start, 2))


if __name__ == "__main__":
    run()
