#!/usr/bin/env python3
"""Rebuild the 26-place checkpoint without project olean imports."""
from pathlib import Path
from hashlib import sha256
import os, re, subprocess, sys, time
root = Path(__file__).resolve().parents[5]
files = (Path(__file__).parent / "source-files.txt").read_text().splitlines()
paths = list(map(Path, files))
mods = [p.stem for p in paths]
assert len(mods) == len(set(mods)) == 54
src = root / ".scratch/26-place-build/src"
out = root / ".scratch/26-place-build/out"
src.mkdir(parents=True, exist_ok=True)
out.mkdir(parents=True, exist_ok=True)
imports = {}
for p, name in zip(paths, mods):
    target = src / p.name
    if target.exists() and target.read_bytes() != (root / p).read_bytes():
        raise RuntimeError(f"conflicting source path {target}")
    target.write_bytes((root / p).read_bytes())
    imports[name] = re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)",
        target.read_text(), re.M)
local = set(mods)
def dependencies(n):
    return [x for x in imports[n] if x in local]
order = []
def visit(n, stack):
    if n in order: return
    if n in stack: raise RuntimeError("cycle: " + str(stack + [n]))
    for d in dependencies(n): visit(d, stack + [n])
    order.append(n)
for n in mods: visit(n, [])
assert len(order) == 54
print(f"SOURCE_COUNT {len(order)}")
print("LEAN_PATH", out)
print("PYTHON_PROJECT_OLEAN_PATH_IS_NOT_USED")
env = os.environ.copy()
env["LEAN_PATH"] = str(out) + ":" + env.get("LEAN_PATH", "")
assert ".scratch/descent-export" not in env["LEAN_PATH"]
log = root / "research/elkies28-rank/checks/PrimeFibreProgress/Checkpoint26/build.log"
with log.open("w") as receipt:
    for i, name in enumerate(order, 1):
        start = time.monotonic()
        print(f"[{i:02d}/{len(order)}] {name}", flush=True)
        run = subprocess.run(["lean", "-j", "1", "-o", str(out / (name + ".olean")),
            str(src / (name + ".lean"))], env=env, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT)
        receipt.write(run.stdout)
        receipt.write(f"stage={name} exit={run.returncode} seconds={time.monotonic()-start:.3f}\n")
        receipt.flush()
        if run.returncode:
            print(run.stdout)
            raise SystemExit(f"Build stopped at {name}; no later stages or success claimed")
print(f"ALL_54_REBUILT log={log}")
