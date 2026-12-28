"""Check all supplied Lean modules using a fresh output directory. Python >=3.10."""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
REVISION = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="path to Lean 4.36.0")
    parser.add_argument("--mathlib", type=Path, help="Mathlib checkout with its .lake cache")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 17))
    parser.add_argument("--target", default=None, help="one root module, e.g. FinalAnswers")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None and Path(args.lean).is_file():
        lean = str(Path(args.lean).resolve())
    if not lean:
        raise RuntimeError("Could not find lean. Use --lean /path/to/lean.")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.36.0" not in version:
        raise RuntimeError("Expected Lean 4.36.0.")
    src = {".".join(f.relative_to(HERE).with_suffix("").parts): f.relative_to(HERE)
           for f in HERE.rglob("*.lean")}
    deps = {}
    for name, path in src.items():
        s = (HERE / path).read_text(encoding="utf-8-sig")
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b", s):
            raise ValueError(f"Unexpected token in {name}")
        imports = re.findall(r"^import +([\w.]+)", s, flags=re.M)
        deps[name] = {x for x in imports if not x.startswith("Mathlib.")}
        if deps[name] - src.keys():
            raise ValueError(f"Missing dependency of {name}: {deps[name] - src.keys()}")
    if not src:
        raise ValueError("No input files")
    pending = set(src)
    if args.target:
        pending = {args.target}
        while not all(deps[k] <= pending for k in pending):
            pending |= set().union(*(deps[k] for k in pending))
    with TemporaryDirectory(prefix="sparse-lean-") as build:
        out = Path(build)
        env = os.environ.copy()
        env["PATH"] = str(Path(lean).parent) + os.pathsep + env.get("PATH", "")
        paths = [out]
        if args.mathlib:
            root = args.mathlib.resolve()
            if (root / ".git").exists() and shutil.which("git"):
                rev = subprocess.check_output(
                    ["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
                if rev != REVISION:
                    raise ValueError(f"Unexpected Mathlib commit {rev}")
                print("Mathlib", rev)
            paths.append(root / ".lake/build/lib/lean")
            paths.extend(p / ".lake/build/lib/lean"
                         for p in sorted((root / ".lake/packages").iterdir()) if p.is_dir())
        else:
            paths += [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
        start = time.perf_counter()

        def check(name):
            ole = out / src[name].with_suffix(".olean")
            ole.parent.mkdir(parents=True, exist_ok=True)
            args = [lean, "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
                    "-Dweak.linter.concreteInstances=false", "-j1", "-o", str(ole), str(src[name])]
            result = subprocess.run(args, cwd=HERE, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            lines = result.stdout.strip()
            if result.returncode or not ole.is_file() or "sorryAx" in lines or "error:" in lines:
                raise RuntimeError(f"{name} failed ({result.returncode})\n{lines}")
            return lines

        done, running = set(), {}
        with ThreadPoolExecutor(args.jobs) as pool:
            while pending or running:
                ready = sorted((k for k in pending if deps[k] <= done), key=lambda k: (-sum(k in deps[v] for v in pending) if len(pending)<350 else 0, k))
                for k in ready[:args.jobs - len(running)]:
                    running[pool.submit(check, k)] = k
                    pending.remove(k)
                if not running:
                    raise ValueError(f"Circular dependencies: {pending}")
                futures, _ = wait(running, return_when=FIRST_COMPLETED)
                for f in futures:
                    k = running.pop(f)
                    messages = f.result()
                    print("PASS", k, flush=True)
                    if messages:
                        print(messages, flush=True)
                    done.add(k)
        print(f"PASS {len(done)} Lean modules in {time.perf_counter()-start:.1f} s.")
        print("Inspect the signatures of the root theorems in FinalAnswers.lean.")


if __name__ == "__main__":
    main()
