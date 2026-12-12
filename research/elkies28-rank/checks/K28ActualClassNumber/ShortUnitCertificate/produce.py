"""Produce a complete signed weight pair from its compact seed.
Only a source-preserving candidate transformer.  The replay subsequently checks
all signed matrix columns and every finite field valuation independently.
"""
from pathlib import Path
import re

M, N = 149155, 92638


def produce(data, short, output):
    with (data/'v2minor.ids').open(encoding='ascii') as stream:
        assert stream.readline().split() == ['K28ROWS1',str(M),str(N),str(N)]
        ids=list(map(int,stream))
    chosen=set(ids)
    assert ids == sorted(chosen) and len(ids)==N
    with (data/'inact64.ops').open(encoding='ascii') as stream:
        assert stream.readline().split()==['K28INACTOPS1',str(M),str(N)]
        pivoted=set();adds=[];seen=set()
        for line in stream:
            op,*args=line.split()
            if op=='+':
                i,j,a=map(int,args)
                assert i not in pivoted and j in chosen and j not in pivoted and i!=j and a
                adds.append((i,j,a))
                continue
            if op=='p':
                i,c=map(int,args);assert i in chosen and i not in pivoted
                pivoted.add(i)
            else:
                assert op=='s';c,=map(int,args)
            assert c not in seen and 0<=c<N
            seen.add(c)
    assert len(seen)==N and len(chosen-pivoted)==9954
    w=[(0,0)]*M
    with short.open(encoding='ascii') as stream:
        for i in sorted((chosen-pivoted)|set(sorted(set(range(M))-chosen)[:96])):
            row,x,y=stream.readline().split()
            assert int(row)==i and all(re.fullmatch(r'-?[0-9a-f]+',s) for s in (x,y))
            w[i]=int(x,16),int(y,16)
        assert not stream.read().strip()
    for i,j,a in reversed(adds):
        x,y=w[i]
        if x or y:
            u,v=w[j];w[j]=u-a*x,v-a*y
    with output.open('x',encoding='ascii',newline='\n') as stream:
        for i,(x,y) in enumerate(w):
            if x or y: print(i,format(x,'x'),format(y,'x'),file=stream)
    return w
