"""Exact arithmetic for the rejected leading-coordinate experiment.

This script emits only a negative-data report, never a mathematical Lean draft.
"""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research/elkies28-rank/generation"))
from probe_relations import table

text = (ROOT / "proof/K28TwoLocalData.lean").read_text(encoding="utf8")
start = text.index("[", text.index("def kernelBits : Fin 20"))
end = text.index("]", start)
lines = [line.strip().rstrip(",") for line in text[start + 1:end].splitlines() if line.strip()]
assert len(lines) == 20
# A Lean underscore-separated hexadecimal integer is one integer, not a sum.
ns = [int(line.replace("_", ""), 16) for line in lines]
free_cols = [92613, 92614, 92615, 92616, 92617, 92618, 92619, 92621, 92622, 92623,
             92624, 92625, 92627, 92628, 92630, 92631, 92633, 92634, 92636, 92637]
keep = table(ROOT / "proof/FullData/Projection.lean", "keepCodePage", 92638, 64, 17)
matrix = [[((ns[t] >> keep[j]) & 1) for t in range(20)] for j in range(20)]
for t in range(20):
    for j in free_cols:
        assert (ns[t] >> keep[j]) & 1 == int(j == free_cols[t]), (j, t)

work = [row[:] for row in matrix]
rank = 0
for col in range(20):
    pivot = next((i for i in range(rank, 20) if work[i][col]), None)
    if pivot is None:
        continue
    work[rank], work[pivot] = work[pivot], work[rank]
    for i in range(20):
        if i != rank and work[i][col]:
            work[i] = [x ^ y for x, y in zip(work[i], work[rank])]
    rank += 1

if rank != 8:
    raise RuntimeError("Literal data changed or decoding is wrong; no Lean draft is generated.")
report = {
    "status": "EXACT_NEGATIVE_DISCOVERY_NOT_LEAN_PROOF",
    "actualLeadingRank": rank,
    "literalFreeIdentityRegression": True,
    "leadingRetained": keep[:20],
    "leadingMatrix": matrix,
    "freeColumns": free_cols,
    "interpretation": "The leading twenty coordinates do not justify an inverse, a zero character-evaluation defect, or ordinary square-class generation.",
}
(ROOT / "research/elkies28-rank/generation/restricted-coordinate-generation/negative-result.json").write_text(
    json.dumps(report, indent=2) + "\n", encoding="utf8")
print("EXACT_NEGATIVE_DISCOVERY: leading rank=8")
