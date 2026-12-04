#!/usr/bin/env python3
"""Independent checker for gen_sparse_cert.py's CSR/TSV/Lean bindings."""
import argparse
import ast
import hashlib
import re
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("--csr", required=True)
ap.add_argument("--tsv", required=True)
ap.add_argument("--data", required=True)
a = ap.parse_args()
raw = Path(a.csr).read_bytes()
sha = hashlib.sha256(raw).hexdigest()
decoded = raw.decode().splitlines()
head = decoded[0].split()
m, n = int(head[2]), int(head[4])
rows = [[int(x) for x in line.split()] for line in decoded if line and not line.startswith("#")]
assert len(rows) == m
all_leads = {r[0] for r in rows if r}
tsv_lines = Path(a.tsv).read_text().splitlines()
hdr = tsv_lines[0].split()
assert hdr[1:3] == ["payload_sha256", sha]
assert hdr[3:5] == ["rows", str(m)] and hdr[5:7] == ["cols", str(n)]
records = []
for line in tsv_lines[1:]:
    src, lead, support = line.split("\t")
    records.append((int(src), int(lead),
                    [int(x) for x in support.split(",")] if support else []))
assert len(records) == int(hdr[8])
previous = -1
for src, lead, support in records:
    assert 0 <= src < m
    assert rows[src] == support, ("source/support mismatch", src)
    assert support and support[0] == lead, ("wrong lead", src)
    assert previous < lead, ("leads not strictly increasing", lead)
    previous = lead
assert {lead for _, lead, _ in records} <= all_leads
# The generated data has one `(lead, [support])` pair per line.
lean_lines = Path(a.data).read_text().splitlines()
in_data = False
parsed = []
for line in lean_lines:
    if line.startswith("def payloadData"):
        in_data = True
        continue
    if in_data and line.startswith("#check payloadData"):
        break
    if in_data and line.strip().startswith(("[", "(")):
        match = re.fullmatch(r"\s*\[?\((\d+), (\[[0-9, ]*\])\)\]?,?", line)
        assert match, ("unparsed Lean data line", line)
        parsed.append((int(match.group(1)), ast.literal_eval(match.group(2))))
assert parsed == [(lead, support) for _, lead, support in records], "Lean/TSV mismatch"
complete = {lead for _, lead, _ in records} == all_leads
print(f"OK payload_sha256 {sha} rows {m} cols {n}")
print(f"OK {len(records)} literal rows, sorted distinct leads; Lean=TSV=CSR")
print(f"coverage_all_distinct_leads={complete} total_distinct_leads={len(all_leads)}")
