#!/usr/bin/env python3
"""Independent semantic audit of a private shard_plan.py JSON output.

This deliberately does not import the planner.  It streams the pinned CSR and
RelationInput sources again, rebuilds the global retained-column mapping, and
rejects any missing row, signed-entry, denominator-induced, or norm mismatch.
The resulting plan is external arithmetic evidence, not a Lean theorem.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INPUT = ROOT / ".scratch/non-scalar-pilot/input"
HASHES = {
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
    "RelationInput.txt": "a7b522a226bfed89bc7838319e67659ed98627b79948dae868b5e5c432072145",
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
}
C1 = 64023127168000
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
C1V = {2: 10, 3: 0, 5: 3, 7: 2, 11: 1, 13: 2, 17: 2, 19: 1, 48463: 0}
# original -> retained,p,ramification,family,root in the source generator model
SPECIAL = {
    0: (0, 2, 2, "twoFirst", 1),
    1: (1, 2, 1, "twoSecond", 0),
    2: (2, 3, 1, "threeFirst", 2),
    3: (3, 3, 1, "threeSecond", 1),
    4: (4, 3, 1, "threeThird", 0),
    5: (5, 5, 1, "fiveFirst", 1),
    6: (6, 5, 1, "fiveSecond", 3),
    7: (7, 5, 1, "fiveThird", 2),
    8: (8, 7, 1, "sevenLinear", 3),
    9: (9, 11, 1, "elevenLinear", 8),
    10: (10, 13, 1, "thirteenLinear", 4),
    11: (11, 17, 2, "seventeenRamified", 15),
    12: (12, 17, 1, "seventeenSimple", 4),
    13: (13, 19, 1, "nineteenSimple", 18),
    14: (14, 19, 2, "nineteenRamified", 10),
    4899: (4899, 48463, 2, "large48463Ramified", 5956),
    4900: (4900, 48463, 1, "large48463Simple", 36551),
}
AUX = ((92638, 7, "quadraticSeven"), (92639, 11, "quadraticEleven"),
       (92640, 13, "quadraticThirteen"))


def fail(message: str) -> None:
    raise RuntimeError(message)


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def model(family: str) -> str:
    if family == "ordinary":
        return "rawAlpha"
    if family.startswith("five") or family in {"sevenLinear", "elevenLinear", "thirteenLinear"}:
        return "eta"
    return "theta"


def sources() -> dict[str, str]:
    ans = {}
    for name, expected in HASHES.items():
        path = INPUT / name
        require(path.is_file() and sha256(path) == expected, f"source hash mismatch: {name}")
        ans[name] = expected
    return ans


def columns() -> list[tuple[int, str]]:
    with (INPUT / "Columns.txt").open() as f:
        ans = []
        for i, line in enumerate(f):
            fields = line.split()
            require(len(fields) == 3 and int(fields[0]) == i, f"Columns row {i}")
            ans.append((int(fields[1]), fields[2]))
        require(len(ans) == 92945, "raw column count")
        return ans


def read_inputs(start: int, stop: int) -> dict[int, tuple[int, int, int, int]]:
    out = {}
    with (INPUT / "RelationInput.txt").open() as f:
        for i, line in enumerate(f):
            fields = json.loads(line)
            require(isinstance(fields, list) and len(fields) == 4
                    and all(type(x) is int for x in fields), f"RelationInput row {i}")
            if start <= i < stop:
                out[i] = tuple(map(int, fields))
        require(i == 149154, "RelationInput row count")
    require(sorted(out) == list(range(start, stop)), "selected input rows")
    return out


def read_csr(start: int, stop: int):
    selected = {}
    kept = []
    with (INPUT / "RelationInteger.csr").open() as f:
        require(f.readline().split() == ["#", "rows", "149155", "columns", "92945"],
                "CSR dimensions")
        total = 0
        for i, line in enumerate(f):
            require(line.endswith("\n"), f"unterminated CSR row {i}")
            items = line.split()
            entries = []
            previous = -1
            for item in items:
                j, sep, e = item.partition(":")
                require(sep == ":", f"bad CSR cell at row {i}")
                j, e = int(j), int(e)
                require(0 <= j < 92945 and j > previous and e != 0, f"CSR order/zero at row {i}")
                previous = j
                entries.append((j, e))
                total += 1
                if j >= len(kept):
                    kept.extend([False] * (j + 1 - len(kept)))
                kept[j] = True
            if start <= i < stop:
                selected[i] = entries
        require(i == 149154 and not f.read(), "CSR row count/trailing data")
        kept.extend([False] * (92945 - len(kept)))
    require(total == 2848019 and sum(kept) == 92638, "global CSR totals")
    retained = {original: retained_index for retained_index, original in enumerate(
        original for original, present in enumerate(kept) if present)}
    require(sorted(selected) == list(range(start, stop)), "selected CSR rows")
    return selected, retained


def prime_data(original: int, cols: list[tuple[int, str]]):
    p, label = cols[original]
    if original in SPECIAL:
        retained, expected_p, ram, family, root = SPECIAL[original]
        require(p == expected_p, f"special p mismatch at {original}")
        return retained, p, ram, family, root
    require(label.startswith("r"), f"unexpected special/ordinary label at {original}")
    return None, p, 1, "ordinary", int(label[1:])


def require(condition: bool, message: str) -> None:
    if not condition:
        fail(message)


def audit(plan_path: Path) -> dict:
    plan = json.loads(plan_path.read_text())
    require(plan["schema"] == "elkies28-non-scalar-source-plan-v1", "schema")
    require(plan["sources"] == sources(), "source hash dictionary")
    require(plan["generatorSha256"] == sha256(ROOT / "scripts/non-scalar/shard_plan.py"),
            "planner hash differs")
    require(plan["replayDataSha256"] == sha256(ROOT / "scripts/non-scalar/replay_data.py"),
            "replayer hash differs")
    require(plan["dimensions"] == {"rows": 149155, "rawColumns": 92945,
            "retainedColumns": 92638, "nonScalarRows": 133640, "auxiliaryColumns": 3},
            "dimensions")
    start, stop = plan["start"], plan["stop"]
    require(0 <= start < stop <= 133640, "interval")
    require(plan["rowNumbers"] == list(range(start, stop)), "rowNumbers/holes")
    require(plan["constants"] == {"c1": C1, "k": K, "A": A, "C": C}, "constants")
    cols = columns()
    inputs = read_inputs(start, stop)
    csr, retained_map = read_csr(start, stop)
    for original, data in SPECIAL.items():
        require(retained_map[original] == data[0], f"special retained map {original}")
    rows = plan["rows"]
    require([r["row"] for r in rows] == list(range(start, stop)), "row objects")
    raw_count = scaled_count = ordinary_count = 0
    used = set()
    for i, row in zip(range(start, stop), rows):
        a, b, n, d = inputs[i]
        require((row["a"], row["b"], row["normNumerator"], row["normDenominator"]) == (a, b, n, d),
                f"input mismatch {i}")
        raw_expected = []
        numerator = denominator = 1
        raw_by_original = {}
        for original, exponent in csr[i]:
            retained, p, ram, family, root = prime_data(original, cols)
            if retained is None:
                retained = retained_map[original]
            correction = ram * C1V.get(p, 0)
            scaled = exponent + correction
            require(scaled >= 0, f"negative scaled exponent {i}/{original}")
            raw_expected.append({"original": original, "retained": retained,
                "exponent": exponent, "p": p, "root": root, "rootModel": model(family),
                "ramificationIndex": ram, "c1Correction": correction,
                "scaledExponent": scaled, "family": family})
            raw_by_original[original] = exponent
            if exponent > 0:
                numerator *= p ** exponent
            else:
                denominator *= p ** (-exponent)
            used.add(retained)
        require(row["rawEntries"] == raw_expected, f"raw entries differ at {i}")
        require(numerator * d == abs(n) * denominator, f"raw norm product {i}")
        denominator_originals = {j for j, data in SPECIAL.items()
                                 if data[2] * C1V.get(data[1], 0) > 0}
        scaled_expected = []
        for original in sorted(set(raw_by_original) | denominator_originals):
            retained, p, ram, family, root = prime_data(original, cols)
            if retained is None:
                retained = retained_map[original]
            correction = ram * C1V.get(p, 0)
            exponent = raw_by_original.get(original, 0) + correction
            if exponent:
                scaled_expected.append({"original": original, "retained": retained,
                    "exponent": exponent, "rawExponent": raw_by_original.get(original, 0),
                    "rawPresent": original in raw_by_original, "p": p, "root": root,
                    "rootModel": model(family), "ramificationIndex": ram,
                    "c1Correction": correction, "family": family, "inertiaDegree": 1,
                    "kind": "raw" if original in raw_by_original else "denominator"})
        for retained, p, family in AUX:
            exponent = C1V[p]
            scaled_expected.append({"original": None, "retained": retained,
                "exponent": exponent, "p": p, "root": None, "rootModel": None,
                "ramificationIndex": 1, "c1Correction": exponent, "family": family,
                "inertiaDegree": 2, "kind": "auxiliary"})
        scaled_expected.sort(key=lambda e: e["retained"])
        require(row["scaledEntries"] == scaled_expected, f"scaled entries differ at {i}")
        require(len({e["retained"] for e in scaled_expected}) == len(scaled_expected)
                and all(e["exponent"] > 0 for e in scaled_expected), f"scaled support {i}")
        s = a * C1 - b * K
        norm = s ** 3 + A * s * b * b + C * b ** 3
        require(row["scaledLinear"] == s and row["scaledNorm"] == norm, f"scaled norm {i}")
        require(norm * d == n * C1 ** 3, f"source/scaled norm identity {i}")
        product = 1
        for e in scaled_expected:
            product *= e["p"] ** (e["inertiaDegree"] * e["exponent"])
        require(product == abs(norm), f"scaled norm product {i}")
        raw_count += len(raw_expected)
        scaled_count += len(scaled_expected)
        ordinary_count += sum(e["family"] == "ordinary" for e in scaled_expected)
    summary = {"rowCount": stop - start, "rawEntryCount": raw_count,
        "scaledEntryCount": scaled_count, "ordinaryScaledEntryCount": ordinary_count,
        "maximumRawEntries": max(len(r["rawEntries"]) for r in rows),
        "maximumScaledEntries": max(len(r["scaledEntries"]) for r in rows),
        "usedRetainedColumns": sorted(used)}
    require(plan["summary"] == summary, "summary mismatch")
    require("not a Lean theorem" in plan["proofBoundary"], "proof boundary")
    return {"plan": str(plan_path.resolve()), "sha256": sha256(plan_path),
            "start": start, "stop": stop, **summary,
            "usedRetainedColumns": len(used), "status": "independent semantic audit passed"}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("plan", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit(args.plan.resolve()), indent=2))


if __name__ == "__main__":
    main()
