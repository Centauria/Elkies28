"""Build an XOR-transcript rank certificate for the KSW relation matrix.

Greedy lowest-pivot-column GF(2) elimination on the literal CSR payload.  For
each new pivot we record (source row, pivot vectors XORed in, resulting vector as
a sorted support list).  This is the witness format of `lean/RankCert2.lean`.
"""
import sys, time, hashlib
from pathlib import Path
P = str(Path(__file__).resolve().parents[1] / "FullMatrix" / "data" / "RelationReduced.csr")
K=int(sys.argv[1]); OUT=sys.argv[2]
t0=time.time()
h=hashlib.sha256(open(P,'rb').read()).hexdigest()
with open(P) as f:
    f.readline(); rows=[[int(x) for x in line.split()] for line in f]
def mask(r):
    m=0
    for c in r: m|=1<<c
    return m
pmask={}; pid={}; mv=[]; src=[]; ops=[]; cum=0; nops=0
for idx,r in enumerate(rows):
    v=mask(r); o=[]
    while v:
        b=(v&-v).bit_length()-1
        if b in pmask:
            v^=pmask[b]; o.append(pid[b]); nops+=1
        else:
            pmask[b]=v; pid[b]=len(mv); mv.append(v); src.append(idx); ops.append(o)
            cum+=v.bit_count(); break
    if len(mv)>=K: break
print("pivots %d cum_support_bits %d xor_ops %d time %.1fs"%(len(mv),cum,nops,time.time()-t0), flush=True)
def supp(m):
    out=[]
    while m:
        b=(m&-m).bit_length()-1; out.append(b); m&=m-1
    return out
with open(OUT,"w") as f:
    f.write("# payload_sha256 %s rows %d cols 92638 pivots %d cum_support_bits %d xor_ops %d\n"%(h,len(rows),len(mv),cum,nops))
    for i in range(len(mv)):
        f.write("%d %s %s\n"%(src[i], (",".join(map(str,ops[i])) or "-"), ",".join(map(str,supp(mv[i])))))
print("wrote %s bytes %d"%(OUT, len(open(OUT,'rb').read())), flush=True)
