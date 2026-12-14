#!/usr/bin/env python3
"""Independently authenticate the generated modular table and its small Lean block.

All 92638 modular relations are recomputed from current FullData and the strict
primitive file.  The emitted pilot terms must also be the complete nonzero
modular support of that one column, with direct raw packed positions.  This
script does not assert an integer relation, determinant, global index or class
number.  Only the separately invoked Lean compiler checks kernel statements.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, str(HERE.parent))
from source_matrix import table, row  # noqa: E402
from BoundedCRT.bounded_crt import primitive  # noqa: E402

P = 1000000007
N = 92638
RAW = 92945


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 22), b""):
            h.update(chunk)
    return h.hexdigest()


def one(pattern: str, text: str) -> str:
    matches = re.findall(pattern, text, re.M | re.S)
    if len(matches) != 1:
        raise ValueError(f"nonunique generated field: {pattern}")
    return matches[0]


def generated(path: Path) -> tuple[list[int], int, int, list[tuple[int, int, int]]]:
    text = path.read_text(encoding="utf-8")
    if one(r"def modulus : Nat := (\d+)", text) != str(P):
        raise ValueError("unexpected modulus")
    words = table(path, "coefficientPage", N // 2, 1, 60)
    residues = [(word >> (30 * (slot % 2))) & ((1 << 30) - 1)
                for slot in range(N) for word in [words[slot // 2]]]
    if any(x >= P for x in residues):
        raise ValueError("noncanonical coefficient residue")
    denominator = int(one(r"def denominator : ZMod modulus := (\d+)", text))
    if not 0 <= denominator < P:
        raise ValueError("noncanonical denominator residue")
    pilot = int(one(r"def pilotColumn : Nat := (\d+)", text))
    if pilot >= N:
        raise ValueError("pilot column out of range")
    body = one(r"def pilotTerms : List ModTerm := \[(.*?)\]\n", text)
    terms = [tuple(map(int, match)) for match in
             re.findall(r"⟨(\d+), (\d+), (\d+)⟩", body)]
    if len(terms) < 2:
        raise ValueError("pilot is not the requested nonzero block")
    if any(a[0] >= b[0] for a, b in zip(terms, terms[1:])):
        raise ValueError("pilot slots are not strictly ordered")
    return residues, denominator, pilot, terms


def direct_entry(code: int, position: int) -> tuple[int, int]:
    word = (code >> (17 + 22 * position)) & ((1 << 22) - 1)
    return word % 131072, word // 131072


def peak_working_set() -> int | None:
    """Read the OS high-water mark from this live process, without dependencies."""
    if sys.platform != "win32":
        return None
    import ctypes
    from ctypes import wintypes

    class Counters(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
            (name, ctypes.c_size_t) for name in (
                "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage",
                "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
                "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]

    counters = Counters()
    counters.cb = ctypes.sizeof(counters)
    current = ctypes.windll.kernel32.GetCurrentProcess
    current.restype = wintypes.HANDLE
    query = ctypes.windll.psapi.GetProcessMemoryInfo
    query.argtypes = [wintypes.HANDLE, ctypes.POINTER(Counters), wintypes.DWORD]
    query.restype = wintypes.BOOL
    process = current()
    if not query(process, ctypes.byref(counters), counters.cb):
        raise ctypes.WinError()
    return counters.PeakWorkingSetSize


def main() -> int:
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        raise SystemExit("unoptimized native Python 3.12 is required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primitive", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    started = utc()
    primitive_path = args.primitive.resolve(strict=True)
    source_path = args.source.resolve(strict=True)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    residues, denominator, pilot, pilot_terms = generated(source_path)
    selected_text = (ROOT / "proof/K28SelectedRowLiteralData.lean").read_text(encoding="utf-8")
    words = [int(x) for x in re.findall(r"^\s*\| \d+ => (\d+)$", selected_text, re.M)]
    if len(words) != 1448:
        raise ValueError("wrong selected-row table size")
    ids = [(word >> (18 * j)) & ((1 << 18) - 1)
           for word in words for j in range(64)][:N]
    if ids != sorted(set(ids)) or ids[-1] != 149154 or 4 in ids:
        raise ValueError("invalid selected-row table")
    d, huge, _ = primitive(primitive_path, ids)
    if denominator != d % P:
        raise ValueError("wrong denominator residue")
    if residues != [huge.get(slot, 0) % P for slot in range(N)]:
        raise ValueError("coefficient table differs from the primitive integer source")
    del huge
    keep = table(ROOT / "proof/FullData/Projection.lean", "keepCodePage", N, 64, 17)
    inverse = table(ROOT / "proof/FullData/Projection.lean", "invCodePage", RAW, 64, 17)
    raw_to_slot = {raw: slot for slot, raw in enumerate(keep)}
    if any(inverse[raw] != slot for raw, slot in raw_to_slot.items()):
        raise ValueError("wrong retained-column inverse")
    matrix = table(ROOT / "proof/FullData/Payload.lean", "rowCodePage", 149155, 16, 586)
    sums = [0] * N
    incidences = 0
    counts = [0] * N
    positive = [False] * N
    negative = [False] * N
    expected_pilot: list[tuple[int, int, int]] = []
    for slot, raw in enumerate(ids):
        entries = row(matrix[raw], raw_to_slot)
        residue = residues[slot]
        for position, (column, value) in enumerate(entries):
            raw_column, field = direct_entry(matrix[raw], position)
            if raw_column != keep[column] or field != 2 * abs(value) + (value < 0):
                raise ValueError("direct raw position/sign disagrees with decoded row")
            if residue:
                incidences += 1
                counts[column] += 1
                positive[column] |= value > 0
                negative[column] |= value < 0
                sums[column] = (sums[column] + residue * value) % P
                if column == pilot:
                    expected_pilot.append((slot, position, field))
    rhs = dict(row(matrix[4], raw_to_slot))
    for column in range(N):
        if sums[column] != (d % P) * rhs.get(column, 0) % P:
            raise ValueError(f"full modular relation failed at column {column}")
    if pilot_terms != expected_pilot:
        raise ValueError("pilot is not the complete nonzero modular support with direct positions")
    candidates = [column for column in range(N) if counts[column] >= 2]
    if not candidates or pilot != min(candidates, key=lambda column: (counts[column], column)):
        raise ValueError("pilot is not the smallest nonzero modular column")
    if not all(P % q for q in range(2, __import__("math").isqrt(P) + 1)):
        raise ValueError("modulus is composite")
    (out / "pilot.txt").write_text(
        f"column={pilot}\ncount={len(pilot_terms)}\nright_hand_side={rhs.get(pilot, 0)}\n" +
        "\n".join(f"{slot} {position} {field} {residues[slot]}" for slot, position, field in pilot_terms) + "\n",
        encoding="utf-8")
    (out / "receipt.txt").write_text(
        f"COMMAND={sys.executable} {Path(__file__).resolve()} --primitive {primitive_path} --source {source_path} --out {out}\n"
        f"UTC_START={started}\nUTC_END={utc()}\nRETURN_CODE=0\nPYTHON={sys.version}\n"
        f"PRIME={P}\nPRIMITIVE_GCD=1\nPRIMITIVE_BEZOUT=1\n"
        f"SELECTED_ROWS={N}\nVERIFIED_EXTERNAL_MODULAR_COLUMNS={N}\n"
        f"VERIFIED_EXTERNAL_MODULAR_INCIDENCES={incidences}\n"
        f"PILOT_COLUMN={pilot}\nPILOT_COMPLETE_MODULAR_SUPPORT={len(pilot_terms)}\n"
        f"PILOT_DIRECT_RAW_POSITIONS=1\nPILOT_RHS={rhs.get(pilot, 0)}\n"
        f"SOURCE_SHA256={sha256(source_path)}\nPRIMITIVE_SHA256={sha256(primitive_path)}\n"
        f"PEAK_WORKING_SET_BYTES={peak_working_set()}\n"
        "BOUNDARY=external modular arithmetic; Lean is run separately; no integer determinant, global index, full Lean support theorem, odd-primary or class-number conclusion\n",
        encoding="utf-8")
    print(f"VERIFIED_EXTERNAL_MODULAR_COLUMNS={N} INCIDENCES={incidences}")
    print(f"PILOT_COLUMN={pilot} COMPLETE_MODULAR_SUPPORT={len(pilot_terms)} DIRECT_RAW_POSITIONS=1")
    print(f"SOURCE_SHA256={sha256(source_path)}")
    print("INTEGER_DETERMINANT=NOT_COMPUTED GLOBAL_INDEX=NOT_A_LEAN_THEOREM CLASS_NUMBER=NOT_ACCESSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
