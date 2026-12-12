"""Independently verify the complete signed left-kernel and prepare raw weights."""
from pathlib import Path
import sys


def verify(matrix, weights, raw, unit_input):
    wi={}
    for line in weights.read_text(encoding='ascii').splitlines():
        i,x,y=line.split();i=int(i)
        assert 0<=i<149155 and len(x)<600 and len(y)<600 and (int(x,16) or int(y,16))
        assert i not in wi
        wi[i]=int(x,16),int(y,16)
    # Use a second ordering of accumulations from the producer's tape reversal.
    residuals=[[] for _ in range(92638)]
    with matrix.open(encoding='ascii') as stream:
        assert stream.readline().split()==['149155','92638']
        nnz=0
        for i,line in enumerate(stream):
            n,*v=map(int,line.split()); assert len(v)==2*n; nnz+=n
            x,y=wi.get(i,(0,0))
            assert bool(x or y)==(i in wi)
            for j,a in zip(v[::2],v[1::2],strict=True):
                assert 0<=j<92638 and a
                if x or y:residuals[j].append((a*x,a*y))
        assert i==149154 and nnz==2848019 and not stream.read().strip()
    assert all(sum(v for v,_ in r)==0 and sum(v for _,v in r)==0 for r in residuals)
    with unit_input.open(encoding='ascii') as source,raw.open('x',encoding='ascii') as out:
        for i,line in enumerate(source):
            a,b,num,den=map(int,line.strip()[1:-1].split(','))
            assert den>0 and num
            if i in wi:
                x,y=wi[i]
                print([i,a,b,num,den,x,y],file=out)
        assert i==149154 and len(list(wi))==78455
    print('SIGNED_LEFT_KERNEL_MATRIX_CHECK rows=149155 cols=92638 nnz=2848019 support=78455')
