#!/usr/bin/env python3
"""Independent source/data check for LocalizedClassNoGo.lean (stdlib only)."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "LocalizedClassNoGo.lean"
JSON = HERE.parents[2] / "research/elkies28-rank/checks/LocalizedClass/data/PartialLocalization.json"

text = SOURCE.read_text()
block = text.split("def smallDual", 1)[1].split("/-- Five row patterns", 1)[0]
rows = [[int(x) for x in match.group(1).split(",")]
        for match in re.finditer(r"!\[([0-9]+(?:,[0-9]+)*)\]", block)]
assert len(rows) == 17, len(rows)
assert all(len(row) == 20 for row in rows)
assert {x for row in rows for x in row} == {0, 1}

payload = json.loads(JSON.read_text())
expected = payload["small_dual_matrix_rows"]
assert rows == expected, "Lean literal matrix differs from PartialLocalization.json"
assert payload["small_dual_rank"] == 5
assert payload["small_dual_kernel_coordinate_pivots"] == [0, 1, 3, 4, 8]

# Independent dense GF(2) elimination; no use of the Lean proof or M4RI.
a = [row[:] for row in rows]
pivots = []
rank = 0
for col in range(20):
    pivot = next((i for i in range(rank, 17) if a[i][col]), None)
    if pivot is None:
        continue
    a[rank], a[pivot] = a[pivot], a[rank]
    for i in range(17):
        if i != rank and a[i][col]:
            a[i] = [x ^ y for x, y in zip(a[i], a[rank])]
    pivots.append(col)
    rank += 1
assert rank == 5, rank
assert pivots == [0, 1, 3, 4, 8], pivots
assert rows[5] == rows[7]
nonzero = [i for i, row in enumerate(rows) if any(row)]
assert nonzero == [0, 5, 7, 11, 14, 15], nonzero

print("SOURCE", SOURCE)
print("SOURCE_SHA256", hashlib.sha256(SOURCE.read_bytes()).hexdigest())
print("JSON", JSON)
print("JSON_SHA256", hashlib.sha256(JSON.read_bytes()).hexdigest())
print("LITERAL_ROWS_EQUAL", len(rows))
print("NONZERO_ROW_INDICES", nonzero)
print("DENSE_GF2_RANK", rank)
print("DENSE_GF2_PIVOTS", pivots)
print("RIGHT_NULLITY", 20-rank)
print("SMALL_DUAL_SOURCE_AUDIT_OK")
