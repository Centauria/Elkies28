#!/usr/bin/env python3
"""Independent naive-GF2 and Sage-classical controls for the M4RI wrapper."""
import random
import re
import subprocess
from pathlib import Path
from sage.all import GF, Matrix

ROOT = Path(__file__).resolve().parent

def naive_rank(rows, nc):
    rows = [set(r) for r in rows]
    rank = 0
    for col in range(nc):
        pivot = next((i for i in range(rank, len(rows)) if col in rows[i]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(rank + 1, len(rows)):
            if col in rows[i]:
                rows[i] ^= rows[rank]
        rank += 1
    return rank

def sage_classical_rank(rows, nr, nc):
    mat = Matrix(GF(2), nr, nc, {(i,j): 1 for i,r in enumerate(rows) for j in r})
    mat.echelonize(algorithm="classical")
    return mat.rank()

def run(rows, nr, nc, name):
    path = ROOT / (name + ".csr")
    with path.open("w") as f:
        f.write(f"# rows {nr} columns {nc}\n")
        for row in rows:
            assert list(row) == sorted(set(row))
            assert all(0 <= j < nc for j in row)
            f.write(" ".join(map(str,row))+"\n")
    expected = naive_rank(rows,nc)
    assert expected == sage_classical_rank(rows,nr,nc)
    for algorithm in ["m4ri","pluq"]:
        output = subprocess.check_output([str(ROOT/"m4ri_rank"),str(path),algorithm], text=True)
        assert f"RANK {expected} NULLITY {nc-expected} " in output, output
        assert "ALL_ORIGINAL_ROWS_KERNEL_CHECK = PASS" in output if algorithm=="m4ri" else True
    kernel = []
    free = None
    for line in path.with_suffix(".csr.kernel.txt").read_text().splitlines():
        if line.startswith("VECTOR"):
            free = int(line.split()[3]); kernel.append((free,[]))
        elif line and not line.startswith("#"):
            if free is None or not kernel: raise AssertionError(line)
            kernel[-1][1].extend(map(int,line.split()))
    assert len(kernel) == nc-expected
    basis = Matrix(GF(2), len(kernel), nc,
                   {(i,j): 1 for i,(_,row) in enumerate(kernel) for j in row})
    assert basis.rank() == nc-expected
    for i,(f,row) in enumerate(kernel):
        assert f in row
        for j,(other,_) in enumerate(kernel):
            if j != i: assert other not in row
    original = Matrix(GF(2),nr,nc,{(i,j):1 for i,row in enumerate(rows) for j in row})
    assert original * basis.transpose() == 0
    print(f"PASS {name}: {nr}x{nc}, naive={sage_classical_rank(rows,nr,nc)}=M4RI=PLUQ={expected}")

run([[],[0,1],[0,1],[2],[0,2,3]],5,4,"edge")
subprocess.run([str(ROOT/"m4ri_rank"),str(ROOT/"control.csr"),"m4ri"],check=True,stdout=subprocess.DEVNULL)
run([list(map(int,s.split())) for s in (ROOT/"control.csr").read_text().splitlines()[1:]],5,7,"control")
for seed in range(12):
    rng=random.Random(1879+seed)
    nr,nc=40+seed*9,35+seed*7
    rows=[]
    for i in range(110):
        rows.append(sorted(j for j in range(nc) if rng.randrange(4)==0))
    run(rows,110,nc,f"control_{seed}")
print("ALL PACKED-RANK CONTROLS PASSED")
