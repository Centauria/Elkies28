"""Check which root modules imported by RouteE have oleans in line1/line2."""
import os
import re

LINE2 = os.getcwd()
LINE1 = r"D:\Spaces\Lean\Elkies28-line1"
IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)")


def src(base, mod):
    return os.path.join(base, "proof", mod.replace(".", os.sep) + ".lean")


def olean(base, mod):
    return os.path.join(base, ".lake", "build", "lib", "lean", mod.replace(".", os.sep) + ".olean")


def norm(p):
    with open(p, encoding="utf-8", errors="replace") as f:
        return f.read().replace("\r\n", "\n")


def main():
    queue = []
    for dirpath, _, files in os.walk(os.path.join(LINE2, "proof", "RouteE")):
        for fn in files:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dirpath, fn), os.path.join(LINE2, "proof"))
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
            continue
        if not mod.startswith(("RouteE.", "OAI.")):
            rootmods.add(mod)
        for line in norm(p2).split("\n"):
            m = IMPORT_RE.match(line)
            if m:
                dep = m.group(1)
                if dep.startswith(("RouteE.", "OAI.", "Mathlib")):
                    continue
                queue.append(dep)
    both = only2 = only1 = neither = 0
    only2_list = []
    only1_list = []
    for mod in sorted(rootmods):
        o2 = os.path.exists(olean(LINE2, mod))
        o1 = os.path.exists(olean(LINE1, mod))
        if o1 and o2:
            both += 1
        elif o2:
            only2 += 1
            only2_list.append(mod)
        elif o1:
            only1 += 1
            only1_list.append(mod)
        else:
            neither += 1
    print(f"root modules imported by RouteE: {len(rootmods)}; olean both: {both}; only line2: {only2}; only line1: {only1}; neither: {neither}")
    if only1_list:
        print("ONLY LINE1:", only1_list[:20], "..." if len(only1_list) > 20 else "")
    if only2_list:
        print("ONLY LINE2 first 20:", only2_list[:20])
        print("ONLY LINE2 last 10:", only2_list[-10:])


if __name__ == "__main__":
    main()
