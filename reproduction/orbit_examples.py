"""Extra arithmetic checks in the Lean appendix. Standard Python 3.10+."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lifts as m
import bridge
if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def targets(a, c, b, p, q, d):
    x = a * pow(2, c-b-1, q) % q
    y = x
    g = pow(3, p, q)
    for _ in range(d):
        yield (x-y) % q
        y = y*g % q
    assert y == x


for i in [66, 67]:
    a = 3**i
    c = 50 - a.bit_count()
    R = (a >> 10) << c
    Q = 23303237424187870863020771201
    u = 33975937
    v = 38737
    A = set(targets(a, c, 10, m.P, Q, 58853))
    B = set(targets(a, c, 10, m.P, u, 113))
    C = set(targets(a, c, 10, m.P, v, 269))
    assert [len(A), len(B), len(C)] == [58853, 113, 269]
    n = h = k = 0
    for z0 in A:
        for z in range(z0, R+1, Q):
            if z == 0:
                continue
            n += 1
            if z % u in B:
                h += 1
                k += z % v in C
    print("T 540, i", i, "positive Z after 1/2/3 moduli", n, h, k)
    assert (n, h, k) == {66: (2438993, 10, 0), 67: (1829271, 5, 0)}[i]

for row, params in zip(bridge.report()[2:4], m.DOUBLES[2:]):
    _, t, _, b, p, _, _, _, _, _ = row
    _, q0, _, _, ((q1, d), (u, e)) = params
    q = q0 * q1
    hits = 0
    for i, a, c in m.CASES:
        R = (a >> b) << c
        assert R < q
        B = set(targets(a, c, b, p, u, e))
        assert len(B) == e
        for j, z in enumerate(targets(a, c, b, p, q, d)):
            if z <= R and j:
                assert z > 0 and z % u not in B
                hits += 1
    print("T", t, "extra candidates before last modulus", hits)
    assert hits == {2160: 6, 4320: 197}[t]
print("PASS direct enumeration of the examples for rows 1, 3 and 4")
