#!/usr/bin/env python3
"""Literal retained-data cutoff audit; exact external discovery, not a Lean proof.

Only Projection.lean packed tables, the actual rawData leaves, their referenced
Datum declarations, and the 17 K28Special columns are used.  No norm search,
integer factorization, matrix rebuild, Smith form, GP, or FullData replay occurs.
The parser holds one root module and one raw leaf at a time, plus packed tables.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import random
import re
import sys
import time
import tracemalloc

assert __debug__
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PROOF = ROOT / "proof"
RAW_COUNT = 92945
RETAINED_COUNT = 92638
LEAF_SIZE = 200
WIDTH = 17
PER_PAGE = 64
DATUM_HEAD = re.compile(r"def datum(\d{3}) : Datum :=")
DATUM_BODY = re.compile(
    r"⟨(?P<raw>\d+), (?P<p>\d+), (?P<r>\d+), (?P<t>-?\d+), "
    r"prime_(?P<pp>\d+), exponent_(?P<pe>\d+), by decide, by decide, by decide⟩")
RAW_DATUM = re.compile(
    r"Elkies28\.K28Column\.ofDatum Elkies28\.(K28[A-Z]\d{3})\.datum(\d{3})")
RAW_SPECIAL = re.compile(r"Elkies28\.K28Special\.column(\d{3,5})")
SPECIAL_DEF = re.compile(
    r"noncomputable def column(?P<num>\d{3,5}) : Column :=\s*"
    r"(?:(?:thetaColumn|qColumn)\s+(?P<qr>\d+)\s+(?P<qp>\d+)|"
    r"ofPrime\s+(?P<or>\d+)\s+(?P<op>\d+))")


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def packed_table(page: str, count: int):
    """Stream the decision tree; do not load Projection.lean as one string."""
    path = PROOF / "FullData" / "Projection.lean"
    marker = f"private def {page} (p : Nat) : Nat :="
    out = []
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            if line.strip() == marker:
                break
        else:
            raise AssertionError(f"missing packed table {page}")
        lines = iter(stream)

        def go(lo: int, hi: int):
            line = next(lines).strip()
            match = re.fullmatch(r"if p < ([0-9]+) then", line)
            if match:
                mid = int(match[1])
                assert lo < mid < hi
                go(lo, mid)
                assert next(lines).strip() == "else"
                go(mid, hi)
            else:
                assert hi == lo + 1 and re.fullmatch(r"0x[0-9a-fA-F]+", line)
                value = int(line, 16)
                assert value >> (WIDTH * PER_PAGE) == 0
                for _ in range(min(PER_PAGE, count - lo * PER_PAGE)):
                    out.append(value & ((1 << WIDTH) - 1))
                    value >>= WIDTH

        go(0, (count + PER_PAGE - 1) // PER_PAGE)
        assert next(lines).strip() == ""
    assert len(out) == count
    return out


def parse_special():
    # K28Special.lean is a single small semantic source, not a generated payload.
    path = PROOF / "K28Special.lean"
    text = path.read_text(encoding="utf-8")
    records = {}
    for match in SPECIAL_DEF.finditer(text):
        number = int(match["num"])
        raw = int(match["qr"] or match["or"])
        p = int(match["qp"] or match["op"])
        assert number == raw
        records[number] = {"kind": "K28Special", "raw": raw, "p": p,
                           "constructor": re.search(r": Column :=\s*(thetaColumn|qColumn|ofPrime)", match[0])[1], "datum": None,
                            "rawRoot": None, "translatedRoot": None,
                           "source": "proof/K28Special.lean"}
    assert len(records) == 17
    assert sorted(records) == [*range(15), 4899, 4900]
    assert len(re.findall(r"noncomputable def column\d+ : Column", text)) == 17
    return records


def root_module(module: str):
    """Return only this module's Datum records, streaming its two-line entries."""
    path = PROOF / "roots" / f"{module}.lean"
    assert path.is_file(), path
    records = {}
    declarations = 0
    with path.open(encoding="utf-8") as stream:
        lines = iter(stream)
        for line in lines:
            head = DATUM_HEAD.fullmatch(line.strip())
            if not head:
                continue
            declarations += 1
            number = int(head[1])
            body = DATUM_BODY.fullmatch(next(lines).strip())
            assert body is not None, (module, number)
            raw = int(body["raw"])
            p = int(body["p"])
            assert p == int(body["pp"]) == int(body["pe"])
            assert number not in records
            records[number] = {
                "kind": "Datum", "raw": raw, "p": p,
                "rawRoot": int(body["r"]), "translatedRoot": int(body["t"]),
                "datum": f"Elkies28.{module}.datum{number:03d}",
                "source": f"proof/roots/{module}.lean",
            }
    assert declarations == len(records) and declarations > 0
    return records, declarations, sha256(path)


def public_record(raw: int, retained: int | None, datum: dict, leaf: str):
    return {"raw": raw, "retained": retained, "below": datum["p"],
            "absNormIfDatum": datum["p"] if datum["kind"] == "Datum" else None,
            "kind": datum["kind"], "datum": datum["datum"],
            "rawRoot": datum["rawRoot"], "translatedRoot": datum["translatedRoot"],
            "datumSource": datum["source"], "rawLeaf": leaf}


def main():
    started = time.monotonic()
    tracemalloc.start()
    keep = packed_table("keepCodePage", RETAINED_COUNT)
    inverse = packed_table("invCodePage", RAW_COUNT)
    assert len(set(keep)) == RETAINED_COUNT
    assert all(0 <= raw < RAW_COUNT for raw in keep)
    assert all(0 <= j <= RETAINED_COUNT for j in inverse)
    for retained, raw in enumerate(keep):
        assert inverse[raw] == retained
    deleted = [raw for raw in range(RAW_COUNT) if inverse[raw] == RETAINED_COUNT]
    assert len(deleted) == RAW_COUNT - RETAINED_COUNT
    for raw, retained in enumerate(inverse):
        if retained < RETAINED_COUNT:
            assert keep[retained] == raw
        else:
            assert raw in deleted

    constants_text = (PROOF / "K28Cubic.lean").read_text(encoding="utf-8")
    constants = {}
    for name in ("c1", "c2", "c3", "c4", "k", "cubA", "cubC"):
        match = re.search(rf"\bdef {name} : ℤ :=\s*(-?\d+)", constants_text)
        assert match, name
        constants[name] = int(match[1])
    c1, c2, c3, c4 = (constants[x] for x in ("c1", "c2", "c3", "c4"))
    k, A, C = (constants[x] for x in ("k", "cubA", "cubC"))

    rng = random.Random(280125)
    random_retained = sorted(rng.sample(range(RETAINED_COUNT), 64))
    random_deleted = sorted(rng.sample(deleted, 16))
    raw_controls = {0, 1, 14, 15, 4899, 4900, RAW_COUNT - 2, RAW_COUNT - 1,
                    46029, 86406}
    raw_controls.update(keep[j] for j in random_retained)
    raw_controls.update({keep[0], keep[RETAINED_COUNT - 1]})
    raw_controls.update(random_deleted)

    special = parse_special()
    cached_module = None
    cached_data = None
    root_scans = {}
    retained_seen = bytearray(RETAINED_COUNT)
    controls = {}
    kept_datum = kept_special = deleted_datum = deleted_special = 0
    root_declarations_joined = 0
    max_record = None
    max_records = []
    max_p = -1
    min_deleted_record = None
    min_deleted_p = None
    retained_gt_200440 = 0
    retained_gt_legacy_examples = []
    raw_leaf_hashes = {}
    raw_files = (RAW_COUNT + LEAF_SIZE - 1) // LEAF_SIZE
    label_path = HERE / "retained-datum-labels.txt"
    label_temp = HERE / "retained-datum-labels.txt.part"
    label_stream = label_temp.open("w", encoding="utf-8", newline="\n")

    for leaf_number in range(raw_files):
        leaf_path = PROOF / "raw" / f"K28C{leaf_number:03d}.lean"
        start = leaf_number * LEAF_SIZE
        expected_length = min(LEAF_SIZE, RAW_COUNT - start)
        entries = []
        imported_modules = set()
        length_ok = raw_columns_ok = in_data = closed = False
        with leaf_path.open(encoding="utf-8") as stream:
            for line in stream:
                stripped = line.strip().rstrip(",")
                imported = re.fullmatch(r"import roots\.(K28[A-Z]\d{3})", stripped)
                if imported:
                    imported_modules.add(imported[1])
                if stripped == "def rawData : List Column := [":
                    assert not in_data and not closed
                    in_data = True
                    continue
                if in_data:
                    if stripped == "]":
                        in_data = False
                        closed = True
                        continue
                    if stripped:
                        entries.append(stripped)
                if stripped == f"theorem rawData_length : rawData.length = {expected_length} := by decide":
                    length_ok = True
                if stripped == (f"theorem rawData_rawColumns : rawData.map Column.rawColumn = "
                                f"List.range' {start} {expected_length} := by decide"):
                    raw_columns_ok = True
        assert closed and not in_data and length_ok and raw_columns_ok
        assert len(entries) == expected_length
        raw_leaf_hashes[str(leaf_path.relative_to(ROOT)).replace("\\", "/")] = sha256(leaf_path)

        for position, entry in enumerate(entries):
            raw = start + position
            retained = inverse[raw]
            retained = retained if retained < RETAINED_COUNT else None
            datum_match = RAW_DATUM.fullmatch(entry)
            special_match = RAW_SPECIAL.fullmatch(entry)
            assert bool(datum_match) != bool(special_match), (raw, entry)
            leaf = str(leaf_path.relative_to(ROOT)).replace("\\", "/")
            if datum_match:
                module, number = datum_match[1], int(datum_match[2])
                assert module in imported_modules
                if module != cached_module:
                    cached_data, declaration_count, digest = root_module(module)
                    cached_module = module
                    root_scans[module] = {"declarations": declaration_count,
                                          "sha256": digest}
                datum = cached_data[number]
                assert datum["raw"] == raw
                if retained is None:
                    deleted_datum += 1
                else:
                    kept_datum += 1
                root_declarations_joined += 1
                p, r, t = datum["p"], datum["rawRoot"], datum["translatedRoot"]
                assert 0 <= r < p and 0 <= t < p and c1 % p != 0
                assert (t**3 + A*t + C) % p == 0
                assert (-c1*r-k-t) % p == 0
                assert (c1*r**3+c2*r**2+c3*r+c4) % p == 0
            else:
                number = int(special_match[1])
                datum = special[number]
                assert datum["raw"] == raw
                if retained is None:
                    deleted_special += 1
                else:
                    kept_special += 1
                p = datum["p"]

            if retained is not None:
                assert keep[retained] == raw and retained_seen[retained] == 0
                retained_seen[retained] = 1
                if datum_match:
                    label_stream.write(f"[{p},{t},{raw},{retained}]\n")
                if p > 200440:
                    retained_gt_200440 += 1
                    if len(retained_gt_legacy_examples) < 24:
                        retained_gt_legacy_examples.append(
                            public_record(raw, retained, datum, leaf))
                if p > max_p:
                    max_p = p
                    max_record = public_record(raw, retained, datum, leaf)
                    max_records = [max_record]
                elif p == max_p:
                    max_record["additionalMaximumRaw"] = max_record.get("additionalMaximumRaw", []) + [raw]
                    max_records.append(public_record(raw, retained, datum, leaf))
            else:
                assert raw not in keep
                if min_deleted_p is None or p < min_deleted_p:
                    min_deleted_p = p
                    min_deleted_record = public_record(raw, None, datum, leaf)
            if raw in raw_controls:
                controls[raw] = public_record(raw, retained, datum, leaf)

    assert all(retained_seen)
    assert len(controls) == len(raw_controls)
    assert kept_datum + kept_special == RETAINED_COUNT
    assert deleted_datum + deleted_special == len(deleted)
    assert root_declarations_joined == RAW_COUNT - 17
    label_stream.close()
    label_temp.replace(label_path)
    assert sum(1 for _ in label_path.open(encoding="utf-8")) == kept_datum
    assert retained_gt_200440 > 0
    assert max_record is not None and max_record["retained"] is not None
    # These two independently known nonidentity coordinates are mandatory controls.
    assert controls[46029]["retained"] == 46025 and controls[46029]["below"] == 560827
    assert controls[86406]["retained"] == 86182 and controls[86406]["below"] == 1110349

    control_rows = [controls[raw] for raw in sorted(controls)]
    control_path = HERE / "semantic-controls.json"
    control_payload = {
        "description": "Actual rawData -> Datum/K28Special joins, not norm or residue controls.",
        "deterministicSeed": 280125,
        "randomRetainedCoordinates": random_retained,
        "randomDeletedRawCoordinates": random_deleted,
        "explicitRawCoordinates": sorted(raw_controls - {keep[j] for j in random_retained} - set(random_deleted)),
        "controls": control_rows,
    }
    control_path.write_text(json.dumps(control_payload, indent=2) + "\n", encoding="utf-8")

    core_paths = [PROOF / "FullData" / "Projection.lean", PROOF / "K28Special.lean",
                  PROOF / "K28RootDatum.lean", PROOF / "K28Column.lean", PROOF / "K28Cubic.lean"]
    max_record["literalDegreeOneAbsNorm"] = max_record["below"]
    result = {
        "status": "LITERAL_RETAINED_MAX_OBTAINED",
        "scope": "exact external audit of actual keepCode/invCode/rawData/Datum/K28Special coordinates; not a Lean theorem",
        "retainedCount": RETAINED_COUNT,
        "rawCount": RAW_COUNT,
        "deletedCount": len(deleted),
        "keep_inv_bijection_verified": True,
        "rawDataRowsJoined": RAW_COUNT,
        "degreeOneDatumRowsJoined": root_declarations_joined,
        "retainedDatumRows": kept_datum,
        "retainedSpecialRows": kept_special,
        "retainedSpecialBelowMaximum": max(row["p"] for row in special.values()),
        "deletedDatumRows": deleted_datum,
        "deletedSpecialRows": deleted_special,
        "retainedBelowMaximum": max_p,
        "retainedDatumDegreeOneAbsNormMaximum": max_p,
        "maximumRecord": max_record,
        "allMaximumRecords": max_records,
        "maximumRawCoordinateCount": len(max_records),
        "strictIdealFactorLimitForAllRetainedPrimes": max_p + 1,
        "legacyThreshold200440IsNotRetainedMaximum": retained_gt_200440 > 0,
        "retainedRowsWithBelowGreaterThan200440": retained_gt_200440,
        "firstRetainedRowsAbove200440": retained_gt_legacy_examples,
        "deletedMinimumBelow": min_deleted_p,
        "deletedMinimumRecord": min_deleted_record,
        "historicalDeletedCount307AndMinimum504817Match": len(deleted) == 307 and min_deleted_p == 504817,
        "rootAndModelArithmeticCheckedForEveryDatumRow": True,
        "semanticControlsPath": "research/elkies28-rank/generation/retained-cutoff-audit/semantic-controls.json",
        "semanticControlCount": len(control_rows),
        "retainedDatumLabelsPath": "research/elkies28-rank/generation/retained-cutoff-audit/retained-datum-labels.txt",
        "retainedDatumLabelsSha256": sha256(label_path),
        "rootModulesRead": len(root_scans),
        "rootModuleDeclarationsReadOncePerContiguousModule": sum(x["declarations"] for x in root_scans.values()),
        "parserMemory": "two packed integer tables, 307 deleted raw indices, one root module, one 200-entry raw leaf, and bounded controls",
        "tracemallocPeakBytes": tracemalloc.get_traced_memory()[1],
        "wallSeconds": time.monotonic() - started,
        "sourceHashes": {str(p.relative_to(ROOT)).replace("\\", "/"): sha256(p) for p in core_paths},
        "rootModuleHashes": root_scans,
        "rawLeafHashes": raw_leaf_hashes,
        "auditScriptSha256": sha256(Path(__file__).resolve()),
    }
    # Large source-hash maps are moved to a replay manifest, keeping the summary small.
    result["rootModuleHashes"] = {"manifest": "source-hashes.json"}
    result["rawLeafHashes"] = {"manifest": "source-hashes.json"}
    (HERE / "source-hashes.json").write_text(json.dumps({
        "corePaths": result["sourceHashes"], "rootModules": root_scans,
        "rawLeaves": raw_leaf_hashes}, indent=2) + "\n", encoding="utf-8")
    (HERE / "retained-audit.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: result[key] for key in (
        "status", "retainedCount", "retainedBelowMaximum",
        "retainedDatumDegreeOneAbsNormMaximum", "strictIdealFactorLimitForAllRetainedPrimes",
        "retainedRowsWithBelowGreaterThan200440", "deletedMinimumBelow",
        "semanticControlCount", "tracemallocPeakBytes", "wallSeconds")}, indent=2))


if __name__ == "__main__":
    main()
