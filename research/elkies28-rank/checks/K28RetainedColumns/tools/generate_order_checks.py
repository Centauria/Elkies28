#!/usr/bin/env python3
"""Generate the bounded adjacent-order checks for the accepted retained map."""
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
OUT = HERE / "src/K28RetainedColumns/OrderChecks.lean"
COUNT = 92637
LEAF = 1024

nodes = []
lines = [
    "import K28RetainedColumns.AllEntriesLogic",
    "",
    "set_option maxRecDepth 12000",
    "set_option maxHeartbeats 4000000",
    "",
    "namespace Elkies28.K28RetainedColumns.Checks",
    "",
    "open Elkies28.FlatLead Elkies28.K28RetainedColumns",
    "",
]
for i, start in enumerate(range(0, COUNT, LEAF)):
    length = min(LEAF, COUNT - start)
    name = f"leaf_{i:03d}"
    lines += [f"private theorem {name} : scan keepStepCheck {start} {length} = true := by",
              "  decide +kernel", ""]
    nodes.append((name, start, length))
join_count = 0
while len(nodes) > 1:
    following = []
    for k in range(0, len(nodes), 2):
        if k + 1 == len(nodes):
            following.append(nodes[k])
            continue
        an, astart, alen = nodes[k]
        bn, bstart, blen = nodes[k + 1]
        assert astart + alen == bstart
        name = f"join_{join_count:03d}"
        join_count += 1
        lines += [
            f"private theorem {name} : scan keepStepCheck {astart} {alen + blen} = true :=",
            f"  scan_join (left := {alen}) (right := {blen}) {an} {bn}", ""]
        following.append((name, astart, alen + blen))
    nodes = following
name, start, length = nodes[0]
assert (start, length) == (0, COUNT)
lines += [f"theorem keep_order_all : keepOrderCheck = true := {name}", "",
          "#print axioms keep_order_all", "",
          "end Elkies28.K28RetainedColumns.Checks", ""]
OUT.write_text("\n".join(lines))
print(f"wrote {OUT.relative_to(HERE)}: {len(range(0, COUNT, LEAF))} leaves")
