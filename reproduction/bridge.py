"""Interface between the congruence tests and the two finite Lean hypotheses.

This script checks the admissibility of the selected divisors, including
both small and large CRT choices. The actual exclusions are in front50.py and
lifts.py. Congruences here never construct 2**final_T as an integer.
"""

from pathlib import Path
from math import lcm
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
if not __debug__:
    raise RuntimeError("Assertions are required.")
import front50 as f
import lifts as m

SCALE = 94583214234828880333873516262719488
GAIN = 8911343150678936602451075599747331734674541900332007424
T = 540 * SCALE
F = m.P * GAIN
CUBIC = 12221652169844248906845756220809475820693085075678650571656983


def precision(p):
    return (p & -p).bit_length() + 1


def report():
    lean = (ROOT / "lean" / "A365215.lean").read_text(encoding="utf-8-sig")
    for name, value in [("scale", SCALE), ("gain", GAIN), ("startPeriod", m.P)]:
        assert f"def {name} : ℕ := {value}\n" in lean
    frontQ = [1024 * f.M108, 32 * f.M180, f.M, f.Q]
    for q in frontQ:
        assert q > 1 and (1024 * ((1 << 540) - 1)) % q == 0
        assert pow(3, 7 + f.P, q) == pow(3, 7, q)
    assert f.P == m.P
    assert 2000 * f.M < f.M180**2
    assert 3**67 < 2**107 <= 3**68
    assert pow(3, F, 2**111) == 1
    backQ = set()
    rows = []

    def register(t, p, h, mods, ratio):
        b = precision(p)
        assert b <= 111 and p * ratio > 0 and F % (p * ratio) == 0 and T % (t * h) == 0
        assert pow(3, p, 1 << b) == 1
        r = max((a >> b) << c for _, a, c in m.CASES)
        assert r < (1 << 180) - 1 and t >= 540
        for q in mods:
            assert q > 1 and q % 2 and pow(2, t * h, q) == pow(2, T, q) == 1
            assert pow(3, p * ratio, q) == pow(3, F, q) == 1
            backQ.add(q)
        rows.append((len(rows) + 1, t, h, b, p, r, ratio, t * h, precision(p * ratio), p * ratio))
        return t * h, p * ratio

    t, p = 540, m.P
    for u, q0, cut, short, full in m.DOUBLES:
        assert t == u
        mods = [q0] + [q for q, _ in short + full]
        t, p = register(t, p, 2, mods, lcm(*(d for _, d in full)))
    assert precision(p) == 33 and t == 8640
    assert CUBIC == m.CUBIC
    t, p = register(t, p, 3, [CUBIC], 1)
    for h, q, d in m.TAIL:
        t, p = register(t, p, h, [q], d)
    assert (t, p, precision(p)) == (T, F, 111) and len(rows) == 105
    print("Front moduli:", len(frontQ), "Back distinct odd moduli:", len(backQ))
    print("All", len(rows), "lift parameters fit the bounded tests and final period.")
    return rows


def run():
    import csv

    rows = report()
    with (ROOT / "data" / "lifts.csv").open("r", encoding="ascii", newline="") as h:
        data = list(csv.reader(h))
    assert data[1:] == [list(map(str, row)) for row in rows]
    return T, F, 111


if __name__ == "__main__":
    print("PASS parameter bridge", *run())
