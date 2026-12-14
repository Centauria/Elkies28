"""Compare root modules imported by RouteE between line2 and line1.

Traverses the import closure of all `proof/RouteE/*.lean` sources. Any module
whose source exists under `proof/` in line2 is a root module (or RouteE/OAI
itself). For root modules (outside RouteE/OAI) we compare the source text with
line1 after normalizing CRLF, so final cross-repository assembly only mixes
environments for statement-identical modules.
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
    route_dir = os.path.join(LINE2, "proof", "RouteE")
    queue = []
    for dirpath, _, files in os.walk(route_dir):
        for fn in files:
            if fn.endswith(".lean"):
                p = os.path.join(dirpath, fn)
                rel = os.path.relpath(p, os.path.join(LINE2, "proof"))
                queue.append(rel[:-5].replace(os.sep, "."))
    seen = set()
    rootmods = set()
    while queue:
        mod = queue.pop()
        if mod in seen:
            continue
        seen.add(mod)
        p2 = src(LINE2, mod)
        if not os.path.exists(p2):
            if mod.startswith("OAI."):
                continue
            # Root module compiled in line2 but maybe source elsewhere; skip.
            continue
        if not mod.startswith("RouteE.") and not mod.startswith("OAI."):
            rootmods.add(mod)
        for line in norm(p2).split("\n"):
            m = IMPORT_RE.match(line)
            if m:
                dep = m.group(1)
                if dep.startswith("RouteE.") or dep.startswith("OAI.") or dep.startswith("Mathlib"):
                    continue
                queue.append(dep)
    same, diff, missing_l1 = [], [], []
    for mod in sorted(rootmods):
        p1 = src(LINE1, mod)
        if not os.path.exists(p1):
            missing_l1.append(mod)
        elif norm(src(LINE2, mod)) == norm(p1):
            same.append(mod)
        else:
            diff.append(mod)
    print(f"routee root modules: {len(same) + len(diff) + len(missing_l1)}; identical: {len(same)}; differing: {len(diff)}; absent in line1: {len(missing_l1)}")
    for m in diff:
        print("  DIFF", m)
    for m in missing_l1:
        print("  MISSING_L1", m)


if __name__ == "__main__":
    main()
