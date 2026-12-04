#!/usr/bin/env python3
"""Generate modular Lean sparse-row certificates from the literal KSW CSR.

One original row is selected for each distinct least-support column. The TSV
keeps source indices; the Lean data omits them. All side conditions are
kernel-checkable. No elimination, randomness, native_decide or rank claim.
"""
import argparse
import hashlib
import json
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("--csr", required=True)
ap.add_argument("--out", required=True, help="path ending in DataOnly.lean")
ap.add_argument("--limit", type=int, default=0, help="0 means all distinct leads")
a = ap.parse_args()
CSR = Path(a.csr).resolve()
OUT = Path(a.out).resolve()
assert OUT.name.endswith("DataOnly.lean"), OUT.name
prefix = OUT.name[:-len("DataOnly.lean")]
raw = CSR.read_bytes()
sha = hashlib.sha256(raw).hexdigest()
decoded = raw.decode().splitlines()
header = decoded[0].split()
assert header[0] == "#" and header[1] == "rows" and header[3] == "columns"
m, n = int(header[2]), int(header[4])
rows = []
for src, line in enumerate(x for x in decoded if x and not x.startswith("#")):
    support = [int(x) for x in line.split()]
    assert all(0 <= c < n for c in support), (src, "column out of range")
    assert support == sorted(set(support)), (src, "unsorted or duplicate support")
    rows.append(support)
assert len(rows) == m
by_lead = {}
for src, support in enumerate(rows):
    if support:
        by_lead.setdefault(support[0], (src, support))
selected = sorted((lead, src, support) for lead, (src, support) in by_lead.items())
if a.limit:
    selected = selected[:a.limit]
k = len(selected)
leads = [x[0] for x in selected]
assert all(x < y for x, y in zip(leads, leads[1:]))
for lead, src, support in selected:
    assert rows[src] == support and support[0] == lead
OUT.parent.mkdir(parents=True, exist_ok=True)

def slist(xs):
    return "[" + ", ".join(map(str, xs)) + "]"

pairs = ",\n  ".join(f"({lead}, {slist(support)})" for lead, _, support in selected)
data = f'''import SparseRowCert
/-! Generated sparse literal-row certificate. Do not edit.
CSR: {CSR.name}
SHA256: {sha}
Dimensions: {m} x {n}; selected rows: {k}.
The companion TSV records source row indices and supports. This theorem is only
an exact lower-bound transport interface; it does not ingest all {m} rows and
is not an Elkies rank equality, a Selmer bound, or a GRH statement.
-/
namespace Elkies28.PayloadSparseRows
open Elkies28.SparseRowCert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
def payloadData : List (Nat × List Nat) :=
  [{pairs}]

#check payloadData
end Elkies28.PayloadSparseRows
'''
sorted_mod = prefix + "SortedOnly"
min_mod = prefix + "MinLinear"
other_mod = prefix + "OtherLinear"
data_mod = OUT.stem
sorted_src = f'''import {data_mod}
namespace Elkies28.PayloadSparseRows
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem hsorted : (payloadData.map Prod.fst).SortedLT := by
  decide
#print axioms hsorted
end Elkies28.PayloadSparseRows
'''
min_src = f'''import {data_mod}
namespace Elkies28.PayloadSparseRows
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem hmin : payloadData.Forall
    (fun row => List.Forall (fun c => row.1 ≤ c) row.2) := by
  decide
#print axioms hmin
end Elkies28.PayloadSparseRows
'''
other_src = f'''import {data_mod}
namespace Elkies28.PayloadSparseRows
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem hpivot : payloadData.Forall (fun row => row.1 ∈ row.2) := by
  decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem hlt : payloadData.Forall (fun row => row.1 < {n}) := by
  decide
#print axioms hpivot
#print axioms hlt
end Elkies28.PayloadSparseRows
'''
final_src = f'''import {sorted_mod}
import {min_mod}
import {other_mod}

namespace Elkies28.PayloadSparseRows
open Elkies28.SparseRowCert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Any `GF(2)` matrix containing the {k:,} selected literal CSR rows has rank
at least {k:,}. This is only a transport theorem, not ingestion of the whole
{m}-row matrix and not an Elkies/Selmer rank statement. -/
theorem payload_rank_ge (m : Nat) (M : Matrix (Fin m) (Fin {n}) (ZMod 2))
    (ρ : Fin payloadData.length → Fin m)
    (hM : ∀ i, M.row (ρ i) = supportVec {n} (payloadData.get i).2) :
    {k} ≤ M.rank := by
  have h := rank_ge_of_sparse_rows M payloadData ρ hM hsorted hmin hpivot hlt
  exact h

#print axioms payload_rank_ge
end Elkies28.PayloadSparseRows
'''
outputs = {
    OUT: data,
    OUT.with_name(sorted_mod + ".lean"): sorted_src,
    OUT.with_name(min_mod + ".lean"): min_src,
    OUT.with_name(other_mod + ".lean"): other_src,
    OUT.with_name(prefix + "SparseFinal.lean"): final_src,
}
hashes = {}
for path, text in outputs.items():
    path.write_text(text)
    hashes[path.name] = {"bytes": len(text.encode()),
                         "sha256": hashlib.sha256(text.encode()).hexdigest()}
tsv_path = OUT.with_name(prefix + "SparseRows.tsv")
tsv_path.write_text(f"# payload_sha256 {sha} rows {m} cols {n} selected {k}\n" +
    "".join(f"{src}\t{lead}\t{','.join(map(str, support))}\n"
            for lead, src, support in selected))
meta = {"csr": str(CSR), "sha256": sha, "rows": m, "cols": n,
        "selected_rows": k, "distinct_leads_all": len(by_lead),
        "tsv_sha256": hashlib.sha256(tsv_path.read_bytes()).hexdigest(),
        "lean": hashes}
OUT.with_name(prefix + "SparseRows.json").write_text(json.dumps(meta, indent=2) + "\n")
print(json.dumps(meta, indent=2))
