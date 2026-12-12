"""Emit only the 5 by 20 selected Nmod entries for a kernel-level Lean audit.
This is discovery/input generation, not a proof of FullData.keep semantics.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

root = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
source = (root / "proof/K28TwoLocalData.lean").read_text(encoding="utf8")
start = source.index("def kernelBits : Fin 20 → Nat")
block = source[start:source.index("\n]", start)]
entries = [int(v.replace("_", ""), 16) for v in re.findall(r"0x[0-9a-fA-F_]+", block)]
assert len(entries) == 20, len(entries)
raw = [0, 5, 11, 14, 4899]
rows = [[(v >> j) & 1 for v in entries] for j in raw]
minor = [0, 1, 3, 4, 8]
payload = {"selected_raw_coordinates_for_this_literal_arithmetic_probe": raw,
           "rows_mod2": rows, "minor_columns": minor,
           "sha256_kernel_data": hashlib.sha256(source.encode()).hexdigest()}
print(json.dumps(payload, indent=2))
