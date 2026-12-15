"""Compare root modules in the NonScalar closure between line1 and line2.

Traverses imports from line1 NonScalar.OrdinaryPiOn and
NonScalar.GeneratedAggregates.R000000R133640.  Modules whose source exists
under line2 `proof/` are compared CRLF-normalised.
"""
import os
import re

LINE2 = os.getcwd()
LINE1 = r"D:\Spaces\Lean\Elkies28-line1"
IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)")


def src(base, mod):
    return os.path.join(base, "proof", mod.replace(".", os.sep) + ".lean")


def norm(p):
    with open(p, encoding="utf-8", errors="replace") as f:
        return f.read().replace("\r\n", "\n")


def main():
    queue = [
        "NonScalar.OrdinaryPiOn",
        "NonScalar.GeneratedAggregates.R000000R133640",
    ]
    seen = set()
    roots = set()
    non_scalar_mods = set()
    while queue:
        mod = queue.pop()
        if mod in seen:
            continue
        seen.add(mod)
        p1 = src(LINE1, mod)
        if not os.path.exists(p1):
            continue
        if mod.startswith("NonScalar."):
            non_scalar_mods.add(mod)
        elif not mod.startswith(("Mathlib", "OAI.", "RouteE.")):
            roots.add(mod)
        for line in norm(p1).split("\n"):
            m = IMPORT_RE.match(line)
            if m:
                dep = m.group(1)
                if dep.startswith(("RouteE.", "OAI.")):
                    continue
                queue.append(dep)
    same, diff, missing2 = [], [], []
    for mod in sorted(roots):
        p2 = src(LINE2, mod)
        if not os.path.exists(p2):
            missing2.append(mod)
        elif norm(p2) == norm(src(LINE1, mod)):
            same.append(mod)
        else:
            diff.append(mod)
    print(f"NonScalar closure: {len(non_scalar_mods)} NonScalar modules; root modules {len(same)+len(diff)+len(missing2)}; identical {len(same)}; differing {len(diff)}; absent in line2 {len(missing2)}")
    for m in diff:
        print("  DIFF", m)
    for m in missing2:
        print("  MISSING_L2", m)


if __name__ == "__main__":
    main()
