"""Inspect the external result and evaluate both units independently mod p.
This is a split-prime character test, not the proof of an exact unit identity;
that proof is the all-prime-branch HNF verification executed by certify.gp.
"""
from pathlib import Path
import re
from math import prod


def check(receipt, raw):
    text=receipt.read_text(encoding='ascii')
    assert '***' not in text
    assert 'SHORT_UNIT_ALL_FINITE_PLACES_VANISH support=78455 nonzero valuations=1433477 union=78361' in text
    q=1000001137
    # Pull the three real checked raw-residue coordinates for this prime from
    # the two-Torsion character verifier (they are not degree-one-ideal data).
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'ShortTwoTorsion'))
    import verify_short
    V,_=verify_short.source()
    records=[(int(n),int(p),int(raw),int(t)) for n,p,raw,t in re.findall(
        r'def checkedCharacter(\d{3}) : Datum :=\s*⟨\d+, (\d+), (\d+), (\d+)',
        (Path(__file__).resolve().parents[5]/'proof'/'K28CheckedCharacterPrimes.lean').read_text(encoding='utf-8'))][:3]
    rawzs=[]
    for n,p,raw_residue_coordinate,t in records:
        assert p==q and (V['c1']*raw_residue_coordinate+t+V['k'])%p==0
        rawzs.append(raw_residue_coordinate)
    rawzs+=rawzs
    v=[1,1,1,1,1,1]
    count=0
    for line in raw.read_text(encoding='ascii').splitlines():
        i,a,b,num,den,x,y=map(int,line[1:-1].replace('][',',').replace('[','').replace(']','').replace(',',' ').split())
        for j in range(6):
            v[j]=v[j]*pow((a+b*rawzs[j])%q,x if j<3 else y,q)%q
        count+=1
    assert count==78455
    assert prod(v[:3])%q==prod(v[3:])%q==1
    print('six exact raw-residue products',v,'with absolute norms one at all three branches',flush=True)
    assert all(v[j]!=1 for j in range(6))
    print('INDEPENDENT_SPLIT_PRIME_NEGATIVE_CHECK_REPLAYED p=',q,'units=1')
    print('NOT_YET true_regulators full_unit_saturation classNumber odd_primary_kernel')
