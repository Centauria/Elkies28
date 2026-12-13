#!/usr/bin/env python3
"""Measure the pinned primitive replay without dense matrices or output proofs."""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import math
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[4]
INPUT = ROOT / ".scratch/k28-odd-primary-index/inputs"
sys.set_int_max_str_digits(1_000_000)
spec = importlib.util.spec_from_file_location(
    "untrusted_primitive_replay", ROOT / "research/elkies28-rank/checks/K28CRT/ExportPrimitive.py")
assert spec and spec.loader
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)

p = argparse.ArgumentParser()
p.add_argument("--columns", type=int, default=0)
a = p.parse_args()
if a.columns < 0 or a.columns > 16:
    p.error("--columns must be between 0 and 16; only explicitly measured bounded columns are replayed")
args = argparse.Namespace(
    matrix=str(INPUT / "source.sparse"), rows_file=str(INPUT / "v2minor.ids"),
    ops=str(INPUT / "inact64.ops"), cert=str(INPUT / "dixon-extra4-full.cert"),
    prefix="", projection=ROOT / "proof/FullData/Projection.lean")
start = time.perf_counter()
paths = replay.pinned_files(args)
paths["rows_file"] = paths.pop("rows")
d, pivot, selected, nz, adds = replay.replay_certificate(paths)
q = dict(nz)
coeff = [q.get(r, 0) for r in selected]
assert len(selected) == 92638 and q[4] == -d and math.gcd(*coeff) == 1
rows = {}
for r, entries in replay.sparse_rows(paths["matrix"]):
    if r in q:
        rows[r] = entries
assert set(rows) == set(q)
terms = sum(len(entries) for entries in rows.values())
coef_decimal = sum(len(str(v)) for v in coeff if v)
coef_binary = sum((abs(v).bit_length() + 7) // 8 for v in coeff if v)
max_coeff = max(map(abs, coeff))
print(f"REPLAY determinant_digits={len(str(d))} selected={len(selected)} "
      f"nonzero_total={len(q)} zero_selected={coeff.count(0)} additions={adds}")
assert terms == sum(1 for entries in rows.values() for _, v in entries if v)
assert all(abs(v) <= 15 for entries in rows.values() for _, v in entries)
sparse_bits = sum(abs(v).bit_length() + 34 + 18 + 13  # slot byte lengths + slot + field + position
                  for entries in rows.values() for _, v in entries)
compressed_bound = 3 + math.ceil((12 + 8 * coef_binary + sparse_bits) / 8)
print(f"MEASURE retained_terms={terms} coeff_nonzero_decimal_chars={coef_decimal} "
      f"coeff_nonzero_binary_bytes={coef_binary} max_coeff_bits={max_coeff.bit_length()} "
      f"d_binary_bytes={(d.bit_length()+7)//8}")
print(f"ENCODING_LOWER_BOUND balanced_sparse_bytes_at_least={compressed_bound} "
      "(varints + slot/field, excluding tree pointers, positions, proofs and Lean syntax)")
for j in range(min(a.columns, 92638)):
    triples = [(r, v, q[r]) for r, entries in rows.items() if r != 4
               for jj, v in entries if jj == j]
    rhs = dict(rows[4]).get(j, 0)
    lhs = sum(coef*v for _,v,coef in triples)
    assert lhs == d*rhs, f"unvalidated counterexample at column {j}"
    print(f"COLUMN {j} terms={len(triples)} row4_value={rhs} "
          f"exact_zero_relation_verified={lhs-d*rhs == 0} "
          f"lhs_digits={len(str(lhs))} rhs_digits={len(str(d*rhs))}")
print(f"REPLAY_SECONDS {time.perf_counter()-start:.3f}")
print(f"SELECTED_LITERAL_SHA256 {hashlib.sha256((ROOT / 'proof/K28SelectedRowLiteralData.lean').read_bytes()).hexdigest()}")
print("VERDICT raw coefficient magnitude alone excludes a few-MB literal table; "
      "balanced trees do not reduce integer data or constructive term-check cost.")
print("BOUNDED_REPLAY_ONLY no Lean all-column support or reconstruction claim; "
      "external Python assertions are untrusted evidence, not kernel proofs.")
