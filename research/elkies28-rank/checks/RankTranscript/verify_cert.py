"""Independent checker for the XOR-transcript certificate format.

Reads the payload (CSR), rebuilds every pivot mask from the declared supports,
and checks, for every pivot i:
  (1) its source row is a row of the payload;
  (2) mask[i] == payload[src[i]] XOR (XOR of mask[j], j in ops[i]) with all j < i;
  (3) mask[i] != 0 and its leading column (least set bit) is new.
Any violation is reported; the checker has no knowledge of the elimination code.
"""
import sys, hashlib
from pathlib import Path
P = str(Path(__file__).resolve().parents[1] / "FullMatrix" / "data" / "RelationReduced.csr")
CERT=sys.argv[1]; TAMPER=sys.argv[2] if len(sys.argv)>2 else ""
t=hashlib.sha256(open(P,'rb').read()).hexdigest()
with open(P) as f:
    f.readline(); rows=[[int(x) for x in line.split()] for line in f]
hdr=open(CERT).readline().split()
declared_hash=hdr[2]
assert declared_hash==t, ("payload hash mismatch", declared_hash, t)
src=[];ops=[];sup=[]
for line in open(CERT):
    if line.startswith("#"): continue
    a,b,c=line.split()
    src.append(int(a)); ops.append([int(x) for x in b.split(",")] if b not in ("","-") else []); sup.append([int(x) for x in c.split(",")] if c else [])
if TAMPER=="flipbit":
    sup[500][3]+=1
elif TAMPER=="dropbit":
    del sup[700][5]
elif TAMPER=="duplead":
    # Preserve the entire XOR equation, but repeat a previous valid witness.
    # The duplicate least-column check, not an earlier mask mismatch, must fire.
    src.append(src[0]); ops.append(ops[0]); sup.append(sup[0])
def maskeq(l): return sum(1<<c for c in l)
masks=[]
lead_used={}
for i in range(len(sup)):
    s=maskeq(sup[i])
    if s==0: print("FAIL empty pivot",i); sys.exit(1)
    if any(j>=i for j in ops[i]): print("FAIL forward reference",i); sys.exit(1)
    acc=0
    for c in rows[src[i]]: acc^=1<<c
    for j in ops[i]: acc^=masks[j]
    if acc!=s: print("FAIL xor equation at pivot",i); sys.exit(1)
    lb=(s&-s).bit_length()-1
    if lb in lead_used: print("FAIL repeated lead",lb); sys.exit(1)
    lead_used[lb]=i; masks.append(s)
print("OK pivots %d distinct_leads %d payload_rows %d"%(len(masks),len(lead_used),len(rows)))
