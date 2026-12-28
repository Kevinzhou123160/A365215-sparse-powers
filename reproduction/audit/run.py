"""Run an independent audit of the supplied census, from the join onward."""

from pathlib import Path
from time import perf_counter
import sys
from concurrent.futures import ProcessPoolExecutor

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
if not __debug__:
    raise RuntimeError("Run without -O.")
from cross import cross
from mat import main
import tail


def batch(rows):
    return list(map(sum, zip(*(main(i, j) for i, j in rows))))


def run(nprocs):
    assert 1 <= nprocs <= 60
    t0 = perf_counter()
    pairs = cross(here.parent / "data" / "all180.sorted.txt")
    eq = [i for i, j in pairs if i == j]
    assert eq == [i for i in range(7, 68) if bin(3**i).count("1") <= 50]
    totals = [0] * 5
    jobs = [pairs[u : u + 32] for u in range(0, len(pairs), 32)]
    with ProcessPoolExecutor(nprocs) as pool:
        for i, d in enumerate(pool.map(batch, jobs)):
            for r, x in enumerate(d):
                totals[r] += x
            if i % 250 == 0:
                print(
                    "pairs through",
                    min((i + 1) * 32, len(pairs)),
                    totals,
                    "elapsed",
                    round(perf_counter() - t0, 2),
                    flush=True,
                )
    assert totals[0] == len(eq) == 56
    print(
        "PASS",
        len(pairs),
        "pairs. Hits, paths, nodes, table entries, roots:",
        *totals,
        flush=True,
    )
    print("active exponents", eq, flush=True)
    tail.run()
    print("PASS alternate proof after the 180-bit census. Seconds", round(perf_counter() - t0, 2))


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
