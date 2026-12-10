#!/usr/bin/env python3
"""Run exact FLINT LU on signed small test matrices; direct permutation det."""
from itertools import product,permutations
import hashlib,pathlib,random,subprocess,tempfile,sys

def det(a,p):
    value=0
    for perm in permutations(range(len(a))):
        inversions=sum(perm[i]>perm[j] for i in range(len(a)) for j in range(i+1,len(a)))
        term=1
        for i,j in enumerate(perm):term=term*a[i][j]%p
        value+=(-1)**inversions*term
    return value%p

def main():
    exe=pathlib.Path(sys.argv[1])
    cases=[]
    for n in range(1,5):
        for vals in product(range(-6,6),repeat=n*n):
            a=[list(vals[i*n:(i+1)*n]) for i in range(n)]
            cases.append(a)
            if len(cases)>=75:break
        if len(cases)>=75:break
    for n in (0,1,2,5,9):cases.append([[(j==i) for i in range(n)] for j in range(n)])
    rng=random.Random(20261210)
    for n in (2,3,5,6,7):
        while True:
            a=[[rng.randrange(-13,14) for _ in range(n)] for _ in range(n)]
            if det(a,29):cases.append(a);break
    with tempfile.TemporaryDirectory(prefix='k28-flint-small-',dir=sys.argv[2] if len(sys.argv)>2 else None) as d:
        for i,a in enumerate(cases):
            path=pathlib.Path(d)/f'{i}.matrix'
            with path.open('w') as f:
                f.write(f'{len(a)} {len(a)}\n')
                for row in a:f.write(str(len(row))+' '+' '.join(f'{j} {int(v)}' for j,v in enumerate(row))+'\n')
            p=13 if i<75 else 13
            want=det(a,p)
            for algorithm in ['default','classical','delayed','recursive']:
                if not len(a):continue
                event=subprocess.run([str(exe),'--text',str(path),str(p),'1',algorithm],text=True,capture_output=True)
                if not want:
                    if event.returncode!=1 or event.stderr!='FLINT_LU_ERROR: matrix singular modulo p\n':
                        raise AssertionError(('singular not rejected correctly',i,algorithm,event.returncode,event.stdout,event.stderr))
                    continue
                if event.returncode:raise AssertionError((i,algorithm,event.stderr))
                out=event.stdout.strip()
                got=int(out.split(' det=')[1].split()[0])
                if got!=want:raise AssertionError((i,a,p,want,algorithm,out))
        print(f'FLINT_SMALL_EXACT_PASS cases={len(cases)} algorithms=4 determinant=full_permutations exe_sha256={hashlib.sha256(exe.read_bytes()).hexdigest()}')
if __name__=='__main__':main()
