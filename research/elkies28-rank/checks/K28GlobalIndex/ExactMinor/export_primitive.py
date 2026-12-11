#!/usr/bin/env python3
"""Export actually replayed primitive c,d and an explicit integral Bezout certificate.

This uses the read-only GlobalWitness.py verifier as a library. It does not treat
an integer gcd assertion or d alone as a Lean primitive witness.
"""
import argparse, hashlib, importlib.util, json, pathlib, sys

def xgcd(a,b):
    old_r,r=a,b; old_s,s=1,0; old_t,t=0,1
    while r:
        q=old_r//r
        old_r,r=r,old_r-q*r
        old_s,s=s,old_s-q*s
        old_t,t=t,old_t-q*t
    return (old_r,old_s,old_t) if old_r>=0 else (-old_r,-old_s,-old_t)

def self_tests():
    known=[(2,3),(3,-5),(-7,0),(0,0),(12,18),(30,-42),(-6,9),(49,35),(-49,35),(49,-35)]
    for a,b in known:
        g,s,t=xgcd(a,b)
        assert g>=0 and s*a+t*b==g
        assert __import__('math').gcd(a,b)==g
    print('PRIMITIVE_BEZOUT_SMALL_TESTS_OK',len(known))

def sha(p):
    h=hashlib.sha256()
    with pathlib.Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''): h.update(b)
    return h.hexdigest()

def read_ids(p):
    p=pathlib.Path(p)
    with p.open() as f:
        header=f.readline().split()
        if len(header)!=4 or header[0]!='K28ROWS1' or list(map(int,header[1:]))!=[149155,92638,92638]:
            raise ValueError('wrong K28ROWS1 header')
        ids=[int(x) for x in f.read().split()]
    if len(ids)!=92638 or any(ids[i]>=ids[i+1] for i in range(len(ids)-1)) or ids[-1]>=149155:
        raise ValueError('selected row IDs are not an increasing bounded enumeration')
    return ids

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--verify-module',required=True,type=pathlib.Path)
    ap.add_argument('--matrix',required=True,type=pathlib.Path)
    ap.add_argument('--rows',required=True,type=pathlib.Path)
    ap.add_argument('--ops',required=True,type=pathlib.Path)
    ap.add_argument('--cert',required=True,type=pathlib.Path)
    ap.add_argument('--output',required=True,type=pathlib.Path)
    a=ap.parse_args()
    if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
    for p in [a.verify_module,a.matrix,a.rows,a.ops,a.cert]:
        if not p.is_file(): ap.error(f'input is not a file: {p}')
    if a.output.exists(): ap.error('primitive output must be a new file')
    self_tests()
    spec=importlib.util.spec_from_file_location('k28_existing_exact_primitive_checker',a.verify_module)
    mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    d,w=mod.verify_relation(a.matrix,a.rows,a.ops,a.cert,excluded_row=4)
    ids=read_ids(a.rows)
    if len(w)!=149155 or d<=0 or w[4]!=-d or 4 in ids: raise ValueError('wrong original-row relation data')
    assert 4 not in ids
    c=[w[i] for i in ids]
    nonzero=[(j,i,x) for j,(i,x) in enumerate(zip(ids,c)) if x]
    # Keep the relation's accumulator exactly equal to the current Bezout sum.
    g,u=d,1; v={}
    for j,x in enumerate(c):
        if x:
            new_g,s,t=xgcd(g,x)
            assert new_g==s*g+t*x
            u*=s
            for k in list(v):
                v[k]*=s
                if v[k]==0: del v[k]
            if t: v[j]=t
            g=new_g
    assert g==1 and u*d+sum(v.get(j,0)*x for j,x in enumerate(c))==1
    # Independent gcd implementation agrees with the full coefficient list.
    assert __import__('math').gcd(d,*c)==1
    sparse_v=sorted(v.items())
    with a.output.open('x',encoding='ascii',newline='\n') as f:
        f.write('K28PRIMITIVE1\n')
        f.write('selected_rows 92638\nexcluded_row 4\n')
        f.write(f'denominator {d}\nnonzero_coefficients {len(nonzero)}\n')
        for j,original,x in nonzero: f.write(f'coefficient {j} {original} {x}\n')
        f.write(f'bezout_u {u}\nnonzero_bezout_coefficients {len(sparse_v)}\n')
        for j,x in sparse_v: f.write(f'bezout_coefficient {j} {x}\n')
        f.write('IDENTITY u*d + sum_j(v_j*c_j) = 1\n')
        f.write('RELATION -d*A[4] + sum_j(c_j*selected_row_j) = 0\n')
    # Re-read the actual serialized file, not just the arrays that generated it.
    sparse_c={}; recovered_v={}; recovered_d=None; recovered_u=None; expected_v_count=None
    with a.output.open() as f:
        assert f.readline().strip()=='K28PRIMITIVE1'
        assert f.readline().strip()=='selected_rows 92638'
        assert f.readline().strip()=='excluded_row 4'
        recovered_d=int(f.readline().split()[1])
        count=int(f.readline().split()[1])
        for line in f:
            p=line.split()
            if p[0]=='nonzero_bezout_coefficients':
                assert expected_v_count is None and len(p)==2
                expected_v_count=int(p[1])
            elif p[0]=='coefficient':
                assert len(p)==4 and 0<=int(p[1])<92638
                j=int(p[1]); assert j not in sparse_c and int(p[2])==ids[j]
                sparse_c[j]=int(p[3])
            elif p[0]=='bezout_u': recovered_u=int(p[1])
            elif p[0]=='bezout_coefficient':
                j=int(p[1]); assert 0<=j<92638 and j not in recovered_v
                recovered_v[j]=int(p[2])
    assert len(sparse_c)==count and expected_v_count==len(recovered_v)
    assert recovered_d==d and recovered_u==u
    assert all((j in sparse_c)==(x!=0) for j,x in enumerate(c))
    assert all((j in sparse_c and sparse_c[j]==x) if x else j not in sparse_c for j,x in enumerate(c))
    assert recovered_u*recovered_d+sum(sparse_c.get(j,0)*x for j,x in recovered_v.items())==1
    rec={'format':'K28PRIMITIVE1','dimension':92638,'denominator_bits':d.bit_length(),
         'nonzero_coefficients':len(nonzero),'nonzero_bezout_coefficients':len(sparse_v),
         'integral_bezout_rechecked_from_serialized_file':True,
         'primitive_replay':'existing GlobalWitness.verify_relation on fresh exported source matrix',
         'certificate_file':str(a.output),'sha256':sha(a.output),
         'inputs':{k:{'path':str(getattr(a,k)),'sha256':sha(getattr(a,k))} for k in ['matrix','rows','ops','cert']},
         'status':'external arithmetic certificate only; not imported into Lean'}
    receipt=a.output.with_suffix('.receipt.json')
    receipt.write_text(json.dumps(rec,indent=2)+'\n')
    print('PRIMITIVE_C_D_BEZOUT_EXPORT_OK',json.dumps(rec,ensure_ascii=False))
if __name__=='__main__': main()
