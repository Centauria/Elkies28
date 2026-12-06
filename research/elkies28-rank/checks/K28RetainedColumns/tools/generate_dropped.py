#!/usr/bin/env python3
"""Generate a compact typed dropped-column enumeration and bounded audits."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
SRC = HERE / "src/K28RetainedColumns"
summary = json.loads((HERE / "verification/data-audit.json").read_text())
zeros = summary["audit"]["deleted_original_indices"]
assert len(zeros) == 307 and zeros == sorted(set(zeros))
assert all(0 <= c < 92945 for c in zeros)


def packed_page(values, bits):
    assert len(values) <= 64
    return sum(v << (bits * k) for k, v in enumerate(values))


def page_tree(cases, level=2):
    """Small nested-if lookup, avoiding evaluator-dependent match compilation."""
    if len(cases) == 1:
        p, value = cases[0]
        return [f"0x{value:x}"]
    mid = len(cases) // 2
    pivot = cases[mid][0]
    left = page_tree(cases[:mid], level + 1)
    right = page_tree(cases[mid:], level + 1)
    pad = "  " * level
    lines = [f"if p < {pivot} then"]
    lines.extend(pad + "  " + x for x in left)
    lines.append(pad + "else")
    lines.extend(pad + "  " + x for x in right)
    return lines


original_pages = [packed_page(zeros[p * 64:(p + 1) * 64], 17)
                  for p in range((len(zeros) + 63) // 64)]
lines = [
    "import FullData.ExactInput",
    "",
    "/- Generated from the independently audited 307 zero original columns. -/",
    "namespace Elkies28.K28RetainedColumns",
    "",
    "open Elkies28.FlatLead",
    "",
    "private def droppedOriginalPage (p : Nat) : Nat :=",
]
page_lines = page_tree(list(enumerate(original_pages)))
lines.extend("  " + x for x in page_lines)
lines += [
    "",
    "/-- The 307 original indices which are being deleted, packed in 17-bit slots. -/",
    "def droppedOriginalCode (j : Nat) : Nat :=",
    "  if j < 307 then slot (droppedOriginalPage (j / 64)) 17 (j % 64) else 0",
    "",
    "/-- A binary search tree over the sorted dropped indices; 307 is the miss code.",
    "The audited checks below, rather than this implementation choice, establish semantics. -/",
    "def droppedIndexCode (c : Nat) : Nat :=",
]


def search_tree(items, depth=2):
    """items are (original_index, dropped_index), already sorted."""
    pad = "  " * depth
    if len(items) == 1:
        original, dropped = items[0]
        return [f"{pad}if c = {original} then {dropped} else 307"]
    mid = len(items) // 2
    pivot = items[mid][0]
    lines = [f"{pad}if c < {pivot} then"]
    lines += search_tree(items[:mid], depth + 1)
    lines.append(f"{pad}else")
    lines += search_tree(items[mid:], depth + 1)
    return lines


lines += search_tree(list(zip(zeros, range(307))))
lines += ["", "end Elkies28.K28RetainedColumns", ""]
(SRC / "DroppedData.lean").write_text("\n".join(lines))

lines = [
    "import K28RetainedColumns.DroppedData",
    "",
    "set_option maxRecDepth 12000",
    "set_option maxHeartbeats 4000000",
    "",
    "namespace Elkies28.K28RetainedColumns.Checks",
    "",
    "open Elkies28.FlatLead Elkies28.K28RetainedColumns",
    "",
    "/-- Bound and inverse for each dropped index, and exclusion from retained columns. -/",
    "def droppedOK (j : Nat) : Bool :=",
    "  decide (droppedOriginalCode j < 92945 ∧",
    "    droppedIndexCode (droppedOriginalCode j) = j) &&",
    "  !FullData.ExactInput.allowed (droppedOriginalCode j)",
    "",
    "/-- At every original index excluded from the retained map, recover its dropped index. -/",
    "def droppedRoundTripCheck (c : Nat) : Bool :=",
    "  if FullData.ExactInput.allowed c then true else",
    "    decide (droppedIndexCode c < 307 ∧ droppedOriginalCode (droppedIndexCode c) = c)",
    "",
    "theorem dropped_data_all : scan droppedOK 0 307 = true := by",
    "  decide +kernel",
    "",
]
COUNT = 92945
LEAF = 1024
nodes = []
for i, start in enumerate(range(0, COUNT, LEAF)):
    length = min(LEAF, COUNT - start)
    name = f"leaf_{i:03d}"
    lines += [f"private theorem {name} : scan droppedRoundTripCheck {start} {length} = true := by",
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
            f"private theorem {name} : scan droppedRoundTripCheck {astart} {alen + blen} = true :=",
            f"  scan_join (left := {alen}) (right := {blen}) {an} {bn}", ""]
        following.append((name, astart, alen + blen))
    nodes = following
name, start, length = nodes[0]
assert (start, length) == (0, COUNT)
lines += [
    f"theorem dropped_roundtrip_all : scan droppedRoundTripCheck 0 92945 = true := {name}",
    "",
    "#print axioms dropped_data_all",
    "#print axioms dropped_roundtrip_all",
    "",
    "end Elkies28.K28RetainedColumns.Checks",
    "",
]
(SRC / "DroppedChecks.lean").write_text("\n".join(lines))
print(f"generated dropped enumeration: {len(zeros)} indices, {len(original_pages)} source pages")
