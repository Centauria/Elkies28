"""Check which modules needed by the line1 non-scalar aggregate lack oleans in line2.

Usage (from repo root):
  python research/elkies28-rank/generation/route-e/final_closure_check.py

Reads imports of `NonScalar.OrdinaryPiOn` and
`NonScalar.GeneratedAggregates.R000000R133640` (sources in the read-only line1
repo), resolves every module to a source in line2 (or line1), and reports which
modules have no `.olean` in the line2 `.lake/build/lib/lean` tree, and whether
the olean exists in line1's build tree.
"""
import os
import re
import sys

LINE2 = os.getcwd()
LINE1 = r"D:\Spaces\Lean\Elkies28-line1"
IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)")


def source_path(mod):
    rel = mod.replace(".", os.sep) + ".lean"
    for root in (os.path.join(LINE2, "proof"), os.path.join(LINE1, "proof")):
        p = os.path.join(root, rel)
        if os.path.exists(p):
            return p
    return None


def olean_path(base, mod):
    return os.path.join(base, ".lake", "build", "lib", "lean", mod.replace(".", os.sep) + ".olean")


def imports_of(mod):
    p = source_path(mod)
    if p is None:
        return None
    out = []
    with open(p, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = IMPORT_RE.match(line)
            if m:
                out.append(m.group(1))
    return out


def main():
    roots = [
        "NonScalar.OrdinaryPiOn",
        "NonScalar.GeneratedAggregates.R000000R133640",
        "RouteE.FinalAssembly",
    ]
    seen = set()
    missing_ole2 = []
    missing_src = []
    stack = list(roots)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        imps = imports_of(mod)
        if imps is None:
            missing_src.append(mod)
            continue
        if not os.path.exists(olean_path(LINE2, mod)):
            missing_ole2.append(mod)
        for dep in imps:
            if dep not in seen:
                stack.append(dep)
    # Only count modules that are actually in the import closure (all seen are).
    avail_in_line1 = [m for m in missing_ole2 if os.path.exists(olean_path(LINE1, m))]
    absent_line1 = [m for m in missing_ole2 if not os.path.exists(olean_path(LINE1, m))]
    print(f"modules in closure: {len(seen)}")
    print(f"sources not found: {len(missing_src)}")
    for m in sorted(missing_src)[:20]:
        print("  NOSRC", m)
    print(f"missing olean in line2: {len(missing_ole2)}")
    print(f"  of which present in line1 build: {len(avail_in_line1)}")
    print(f"  of which absent in line1 too: {len(absent_line1)}")
    from collections import Counter
    c = Counter(m.split(".")[0] for m in missing_ole2)
    print("missing by top-level namespace:", dict(c))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "final_closure_missing.txt"), "w") as f:
        for m in sorted(missing_ole2):
            f.write(m + "\n")
    for m in sorted(absent_line1)[:40]:
        print("  ABSENT_BOTH", m)


if __name__ == "__main__":
    main()
