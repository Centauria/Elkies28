#!/usr/bin/env python3
"""Deterministic candidate screen on the actual root-labelled retained columns.

Candidate production only: no primality or class-group assertion is imported
from this script.  Every label is recovered from the current Lean raw tables.
"""
from __future__ import annotations

from argparse import ArgumentParser
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
GLOBAL = ROOT / "research/elkies28-rank/checks/K28GlobalIndex"
SHORT = ROOT / "research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion"
sys.path.insert(0, str(GLOBAL))
sys.path.insert(0, str(SHORT))
from source_matrix import table  # noqa: E402
from generate_lean import parse as parse_short  # noqa: E402

RAW = 92945
COLS = 92638
SPECIAL_RAW = tuple(range(15)) + (4899, 4900)


def integer_definition(text: str, name: str) -> int:
    match = re.search(r"\bdef " + name + r" : ℤ :=\s*(-?\d+)", text)
    assert match, name
    return int(match[1])


def constants() -> tuple[int, int, int, int, int, int, int, int]:
    cubic = (ROOT / "proof/K28Cubic.lean").read_text(encoding="utf-8")
    eta = (ROOT / "proof/K28EtaGenerator.lean").read_text(encoding="utf-8")
    return tuple(integer_definition(cubic if name != "xiD" else eta, name)
                 for name in ("c1", "c2", "c3", "c4", "k", "cubA", "cubC", "xiD"))


def datums() -> dict[tuple[str, str], tuple[int, int, int, int]]:
    result = {}
    pattern = re.compile(
        r"def (datum\d+) : Datum :=\s*⟨\s*(\d+),\s*(\d+),\s*(\d+),\s*(-?\d+),")
    for path in sorted((ROOT / "proof/roots").glob("K28[QRZ]*.lean")):
        text = path.read_text(encoding="utf-8")
        for datum, raw, prime, root, translated in pattern.findall(text):
            key = path.stem, datum
            value = tuple(map(int, (raw, prime, root, translated)))
            assert key not in result or result[key] == value
            result[key] = value
    return result


def raw_labels(records: dict[tuple[str, str], tuple[int, int, int, int]]):
    """Return the raw table's actual datum references in raw-column order."""
    labelled = []
    raw_refs = []
    special = []
    for path in sorted((ROOT / "proof/raw").glob("K28C*.lean")):
        text = path.read_text(encoding="utf-8")
        body = text.split("def rawData : List Column := [", 1)[1].split(
            "]\ntheorem rawData_length", 1)[0]
        entries = re.findall(r"Elkies28\.K28Column\.ofDatum Elkies28\.(K28[QRZ]\d+)\.(datum\d+)", body)
        specials = [int(x) for x in re.findall(r"Elkies28\.K28Special\.column(\d+)", body)]
        assert len(entries) + len(specials) == int(re.search(
            r"theorem rawData_length : rawData\.length = (\d+)", text)[1])
        special.extend(specials)
        raw_refs.extend(entries)
    assert special == list(SPECIAL_RAW), special
    missing = sorted(set(raw_refs) - records.keys())
    assert not missing, f"unparsed raw datum references: {missing[:20]}"
    labelled = [(key, records[key]) for key in raw_refs]
    assert [v[0] for _, v in labelled] == [
        raw for raw in range(RAW) if raw not in SPECIAL_RAW]
    return labelled


def retained() -> list[int]:
    keep = table(ROOT / "proof/FullData/Projection.lean", "keepCodePage", COLS, 64, 17)
    assert len(keep) == len(set(keep)) == COLS
    assert keep == sorted(keep) and 0 <= keep[0] < keep[-1] < RAW
    inverse = table(ROOT / "proof/FullData/Projection.lean", "invCodePage", RAW, 64, 17)
    assert all(inverse[c] == i for i, c in enumerate(keep))
    return keep


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument("--output", type=Path, default=HERE / "candidates.txt")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    assert __debug__, "run without optimization"
    c1, c2, c3, c4, k, A, C, d = constants()
    records = datums()
    labelled = raw_labels(records)
    keep = set(retained())
    short = [row[1][0] for row in parse_short((SHORT / "witnesses.txt").read_text(encoding="ascii"))]
    assert len(short) == 22
    basis: dict[int, int] = {}
    chosen = []
    eligible = zero = 0
    scanned = 0
    for (namespace, datum), (raw, p, raw_root, t) in labelled:
        scanned += 1
        # Validate all four source labels, including candidates not retained.
        assert (c1*raw_root**3 + c2*raw_root**2 + c3*raw_root + c4) % p == 0
        assert (t**3 + A*t + C) % p == 0
        assert (t + c1*raw_root + k) % p == 0
        assert c1 % p and 0 <= raw_root < p
        if raw not in keep or p % 4 != 1:
            continue
        eligible += 1
        eta = (t*t - k*t - 2*d) * pow(c1, -1, p) % p
        assert (c1*eta - t*t + k*t + 2*d) % p == 0
        mask = 0
        good = True
        for i, (a, b, c) in enumerate(short):
            value = (a + b*t + c*eta) % p
            if value == 0:
                good = False
                break
            sign = pow(value, (p-1)//2, p)
            assert sign in (1, p-1)
            if sign == p-1:
                mask |= 1 << i
        if not good:
            zero += 1
            continue
        reduced = mask
        while reduced:
            pivot = reduced.bit_length()-1
            if pivot in basis:
                reduced ^= basis[pivot]
            else:
                basis[pivot] = reduced
                chosen.append((raw, namespace, datum, p, raw_root, t, eta, mask))
                break
        if len(chosen) == 22:
            break
    if len(chosen) != 22:
        raise SystemExit(f"only rank {len(chosen)} after {scanned} root labels; no certificate emitted")
    lines = ["K28RETAINEDCHAR1 22"]
    lines += [" | ".join(map(str, row)) for row in chosen]
    text = "\n".join(lines) + "\n"
    if args.check:
        assert args.output.read_bytes() == text.encode("ascii"), "stale candidate certificate"
        print(f"REGENERATION_MATCH {args.output}")
    else:
        args.output.write_text(text, encoding="ascii", newline="\n")
        print(f"WROTE {args.output}")
    print(f"ROOT_LABELS={len(labelled)} SCANNED={scanned} RETAINED_Q1_MOD4={eligible} ZERO_SKIPPED={zero}")
    print(f"RANK=22 RAW={[r[0] for r in chosen]}")
    print(f"PRIMES={[r[3] for r in chosen]}")


if __name__ == "__main__":
    main()
