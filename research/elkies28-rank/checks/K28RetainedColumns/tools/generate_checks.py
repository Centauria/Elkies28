#!/usr/bin/env python3
"""Generate bounded Lean all-entry checks after auditing the actual CSR exports.

Only Booleanscan blocks are generated.  The signed row payload and retained map
remain the accepted FullData objects; no matrix value is assumed by a Lean theorem.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[2]
DATA = ROOT / "research/elkies28-rank/checks/FullMatrix/data"
SRC = HERE / "src/K28RetainedColumns"
GROUPS = SRC / "Checks"
NROWS = 149155
NCOLS = 92945
GROUP_SIZE = 960
LEAF_SIZE = 40

EXPECTED = {
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
    "RelationF2.csr": "d15943f0638304c4d82e92599ba65247b5a10c2645382041561eeb7a431755cd",
    "RelationReduced.csr": "d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2",
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
}


def sha256(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def integer_rows():
    with (DATA / "RelationInteger.csr").open() as f:
        assert f.readline().split() == ["#", "rows", str(NROWS), "columns", str(NCOLS)]
        count = 0
        for line in f:
            entries = []
            previous = -1
            for item in line.split():
                c, v = map(int, item.split(":"))
                assert previous < c < NCOLS and v != 0
                previous = c
                entries.append((c, v))
            yield entries
            count += 1
        assert count == NROWS


def parity_rows():
    with (DATA / "RelationF2.csr").open() as f:
        assert f.readline().split() == ["#", "rows", str(NROWS), "columns", str(NCOLS)]
        count = 0
        for line in f:
            entries = list(map(int, line.split()))
            assert entries == sorted(set(entries))
            assert all(0 <= c < NCOLS for c in entries)
            yield entries
            count += 1
        assert count == NROWS


def audit():
    for name, digest in EXPECTED.items():
        assert sha256(DATA / name) == digest
    used = set()
    odd_used = set()
    entry_count = 0
    odd_count = 0
    for i, (row, parity) in enumerate(zip(integer_rows(), parity_rows(), strict=True)):
        expected_parity = []
        for c, v in row:
            used.add(c)
            entry_count += 1
            if v % 2:
                odd_used.add(c)
                odd_count += 1
                expected_parity.append(c)
        assert parity == expected_parity, i
    zeros = sorted(set(range(NCOLS)) - used)
    assert len(used) == len(odd_used) == 92638
    assert used == odd_used, "an even-only column would need separate treatment"
    assert len(zeros) == 307
    columns = {}
    for line in (DATA / "Columns.txt").read_text().splitlines():
        i, p, tag = line.split()
        i = int(i)
        assert i == len(columns)
        columns[i] = (int(p), tag)
    assert len(columns) == NCOLS
    assert min(columns[c][0] for c in zeros) == 504817
    keep = sorted(used)
    assert all(a < b for a, b in zip(keep, keep[1:]))
    return {
        "input_sha256": EXPECTED,
        "rows": NROWS,
        "original_columns": NCOLS,
        "retained_columns": len(keep),
        "deleted_zero_columns": len(zeros),
        "nonzero_entries": entry_count,
        "odd_nonzero_entries": odd_count,
        "integer_support_equals_parity_support": used == odd_used,
        "first_deleted_column": zeros[0],
        "minimum_deleted_underlying_prime": 504817,
        "retained_map_strictly_increasing": True,
        "deleted_original_indices": zeros,
    }


def leaf_and_join_source(group_index: int, start: int, length: int) -> str:
    lines = [
        "import K28RetainedColumns.AllEntriesLogic",
        "",
        "set_option maxRecDepth 12000",
        "set_option maxHeartbeats 4000000",
        "",
        f"namespace Elkies28.K28RetainedColumns.Checks.G{group_index:05d}",
        "",
        "open Elkies28.FlatLead Elkies28.K28RetainedColumns",
        "",
    ]
    nodes = []
    leaf_count = (length + LEAF_SIZE - 1) // LEAF_SIZE
    for leaf in range(leaf_count):
        s = start + leaf * LEAF_SIZE
        n = min(LEAF_SIZE, start + length - s)
        name = f"leaf_{leaf:02d}"
        lines += [
            f"private theorem {name} : scan rowAllAllowed {s} {n} = true := by",
            "  decide +kernel",
            "",
        ]
        nodes.append((name, s, n))
    join_count = 0
    while len(nodes) > 1:
        next_nodes = []
        for k in range(0, len(nodes), 2):
            if k + 1 == len(nodes):
                next_nodes.append(nodes[k])
                continue
            an, astart, alen = nodes[k]
            bn, bstart, blen = nodes[k + 1]
            assert astart + alen == bstart
            name = f"join_{join_count}"
            join_count += 1
            lines += [
                f"private theorem {name} : scan rowAllAllowed {astart} {alen + blen} = true :=",
                f"  scan_join (left := {alen}) (right := {blen}) {an} {bn}",
                "",
            ]
            next_nodes.append((name, astart, alen + blen))
        nodes = next_nodes
    name, s, n = nodes[0]
    assert (s, n) == (start, length)
    lines += [
        f"theorem scanned : scan rowAllAllowed {start} {length} = true := {name}",
        "",
        "#print axioms scanned",
        "",
        f"end Elkies28.K28RetainedColumns.Checks.G{group_index:05d}",
        "",
    ]
    return "\n".join(lines)


def join_source(groups):
    lines = []
    for i, _, _ in groups:
        lines.append(f"import K28RetainedColumns.Checks.G{i:05d}")
    lines += [
        "",
        "namespace Elkies28.K28RetainedColumns.Checks",
        "",
        "open Elkies28.FlatLead Elkies28.K28RetainedColumns",
        "",
    ]
    nodes = [(f"G{i:05d}.scanned", start, length) for i, start, length in groups]
    join_count = 0
    while len(nodes) > 1:
        next_nodes = []
        for k in range(0, len(nodes), 2):
            if k + 1 == len(nodes):
                next_nodes.append(nodes[k])
                continue
            an, astart, alen = nodes[k]
            bn, bstart, blen = nodes[k + 1]
            assert astart + alen == bstart
            name = f"join_{join_count}"
            join_count += 1
            lines += [
                f"private theorem {name} : scan rowAllAllowed {astart} {alen + blen} = true :=",
                f"  scan_join (left := {alen}) (right := {blen}) {an} {bn}",
                "",
            ]
            next_nodes.append((name, astart, alen + blen))
        nodes = next_nodes
    name, s, n = nodes[0]
    assert (s, n) == (0, NROWS)
    lines += [
        f"theorem all_entries_all : allRowsCheck = true := {name}",
        "",
        "#print axioms all_entries_all",
        "",
        "end Elkies28.K28RetainedColumns.Checks",
        "",
    ]
    return "\n".join(lines)


def generate():
    GROUPS.mkdir(parents=True, exist_ok=True)
    groups = []
    for index, start in enumerate(range(0, NROWS, GROUP_SIZE)):
        length = min(GROUP_SIZE, NROWS - start)
        groups.append((index, start, length))
        (GROUPS / f"G{index:05d}.lean").write_text(
            leaf_and_join_source(index, start, length))
    (SRC / "AllEntryChecks.lean").write_text(join_source(groups))
    return {"groups": len(groups), "leaf_size": LEAF_SIZE, "group_size": GROUP_SIZE}


def main():
    summary = {"audit": audit()}
    (HERE / "verification/data-audit.json").write_text(
        json.dumps(summary, indent=2) + "\n")
    summary["generation"] = generate()
    (HERE / "verification/generation.json").write_text(
        json.dumps(summary, indent=2) + "\n")
    print(json.dumps({"audit": {k: v for k, v in summary["audit"].items()
                                if k not in {"deleted_original_indices", "input_sha256"}},
                      "generation": summary["generation"]}, indent=2))


if __name__ == "__main__":
    main()
