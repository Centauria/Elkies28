import time
from pathlib import Path
P = str(Path(__file__).resolve().parents[1] / "FullMatrix" / "data" / "RelationReduced.csr")
t0=time.time()
with open(P) as f:
    hdr=f.readline().strip()
    rows=[[int(x) for x in line.split()] for line in f]
print(hdr, "nrows", len(rows), "parse %.2fs"%(time.time()-t0))
nnz=[len(r) for r in rows]
print("total nnz", sum(nnz), "max", max(nnz), "nonzero rows", sum(1 for n in nnz if n))
leads={r[0] for r in rows if r}
print("distinct least", len(leads))
import collections
print("nnz hist", sorted(collections.Counter(nnz).items())[:12])
bad=sum(1 for r in rows if any(r[i]>=r[i+1] for i in range(len(r)-1)))
print("unsorted rows", bad)
print("min col", min(r[0] for r in rows if r), "max col", max(max(r) for r in rows if r))
