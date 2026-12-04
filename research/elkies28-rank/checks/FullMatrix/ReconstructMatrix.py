#!/usr/bin/env python3
"""Reconstruct m1's exact integer and F2 matrices from independently replayed GP valuations.

The file all_valuations.tsv contains the eight-row positive-control export
followed by the full export. Both occurrences must give the same matrix rows.
"""
from pathlib import Path
from collections import Counter
import hashlib,json,time

ROOT=Path(__file__).resolve().parents[2]
MEMBER=ROOT/'.ultramath/smx3a2pac/m1'
LOCAL=ROOT/'.scratch/coordinator-full-relations'
B=1202639
C1=64023127168000
C2=10309553525987840512490787747
C3=-3858878002265332645698861066081585182608
C4=-69043295714402138353376748510210837676894689434302674
t0=time.process_time()
columns=[]
for line in (MEMBER/'data/columns.txt').read_text().splitlines():
    i,p,tag=line.split()
    assert int(i)==len(columns)
    columns.append((int(p),tag))
assert len(columns)==92945
column_index={key:i for i,key in enumerate(columns)}
special=[]
for line in (MEMBER/'logs/special_full.log').read_text().splitlines():
    if line.startswith('DEC '): special.append(int(line.split()[1]))
assert special==[2,3,5,7,11,13,17,19,48463]
raw_rels=LOCAL.joinpath('full_rels.txt').read_bytes()
assert hashlib.sha256(raw_rels).hexdigest()=='a7b522a226bfed89bc7838319e67659ed98627b79948dae868b5e5c432072145'
rels=[list(map(int,x[1:-1].split(','))) for x in raw_rels.decode().splitlines()]
assert len(rels)==149155
expected_integer=[]
with (MEMBER/'data/matrix_integer.csr').open() as f:
    header=f.readline().split()
    assert header==['#','rows','149155','columns','92945']
    for line in f:
        row={}
        for item in line.split():
            c,v=map(int,item.split(':')); assert c not in row
            row[c]=v
        expected_integer.append(row)
assert len(expected_integer)==149155
computed=[{} for _ in range(149155)]
occurrences={}
export=LOCAL/'all_valuations.tsv'
roots_by_prime={}
for p,tag in columns:
    if tag.startswith('r'):
        roots_by_prime.setdefault(p,[]).append(int(tag[1:]))
for roots in roots_by_prime.values():
    assert roots==sorted(set(roots))
for line in export.read_text().splitlines():
    i,p,k,v=map(int,line.split('\t'))
    assert 0<=i<149155 and p>=2 and k>=1 and v
    a,b,nn,dn=rels[i]
    if b==0:
        assert a==p and v>=1,(i,a,p,k,v)
        if p not in special:
            assert v==1,(i,a,p,k,v)
            roots=roots_by_prime[p]
            assert len(roots)==3 and 1<=k<=3
            r=roots[k-1]
            assert (C1*r**3+C2*r*r+C3*r+C4)%p==0,(p,r)
            key=(p,f'r{r}')
        else:
            key=(p,f'j{k}')
    elif p not in special:
        assert b%p!=0,(i,p,b)
        r=(-a*pow(b,-1,p))%p
        assert (C1*r**3+C2*r*r+C3*r+C4)%p==0,(i,p,k,r)
        key=(p,f'r{r}')
    else:
        # Index primes are treated directly in the certified maximal-order
        # decomposition.  Their alpha residues need not satisfy the naive root.
        key=(p,f'j{k}')
    c=column_index[key]
    if c in computed[i]:
        assert i<8 and computed[i][c]==v and occurrences[(i,c)]==1
        occurrences[(i,c)]+=1
        continue
    computed[i][c]=v
    occurrences[(i,c)]=1
assert all(n==(2 if i<8 else 1) for (i,c),n in occurrences.items())
assert computed==expected_integer, next((i for i in range(149155) if computed[i]!=expected_integer[i]),None)
print('EXACT_INTEGER_MATRIX_MATCH = PASS; all 149155 rows, including 8 repeated controls')
used=set().union(*(set(row) for row in computed))
zeros=[c for c in range(92945) if c not in used]
keep=[c for c in range(92945) if c in used]
assert len(zeros)==307 and min(columns[c][0] for c in zeros)==504817
assert len(keep)==92638 and min(columns[c][0] for c in zeros)>=200440
print('EMPTY_COLUMN_CERTIFICATE = PASS; count 307, minimum underlying prime 504817 >= 200440')
renum={c:i for i,c in enumerate(keep)}
def write_csr(path,rows,nc):
    h=hashlib.sha256()
    with path.open('w') as f:
        first=f'# rows {len(rows)} columns {nc}\n'
        f.write(first);h.update(first.encode())
        for row in rows:
            body=' '.join(f'{c}:{row[c]}' for c in sorted(row)) if isinstance(row,dict) else ' '.join(map(str,row))
            body+='\n';f.write(body);h.update(body.encode())
    return h.hexdigest()
int_hash=write_csr(LOCAL/'reconstructed_integer.csr',computed,92945)
f2rows=[[c for c in sorted(row) if row[c]&1] for row in computed]
f2hash=write_csr(LOCAL/'reconstructed_f2.csr',f2rows,92945)
reduced=[[renum[c] for c in row] for row in f2rows]
redhash=write_csr(LOCAL/'reconstructed_f2_reduced.csr',reduced,92638)
expected={
    'integer':'c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1',
    'f2':'d15943f0638304c4d82e92599ba65247b5a10c2645382041561eeb7a431755cd',
    'reduced':'d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2',
}
got={'integer':int_hash,'f2':f2hash,'reduced':redhash}
assert got==expected,(got,expected)
print('ALL_MATRIX_SHA256 = PASS',got)
# Validate the coordinator's free-column kernel with fresh Python bit sets.
input_path=LOCAL/'reconstructed_f2_reduced.csr'
with input_path.open() as f: f.readline(); rows=[list(map(int,line.split())) for line in f]
kernel_path=ROOT/'.scratch/coordinator-packed-rank/matrix_f2_reduced.csr.kernel.txt'
free=[];basis=[];current=None
for line in kernel_path.read_text().splitlines():
    if line.startswith('VECTOR '):
        if current is not None: basis.append(current)
        current=[];free.append(int(line.split()[3]))
    elif line and not line.startswith('#'): current=list(map(int,line.split()))
if current is not None:basis.append(current)
assert len(basis)==20
for i,(f,v) in enumerate(zip(free,basis)):
    assert f in v and all(f!=other for j,other in enumerate(free) if j!=i)
    S=set(v)
    assert all(len(S.intersection(row))%2==0 for row in rows),i
    print('PYTHON_KERNEL_CHECK',i,'free',f,'nnz',len(v),'all_original_rows',len(rows))
summary={
    'scope':'reconstructed full principal-ideal valuation inputs and independent M4RI rank, not GRH or a Lean theorem',
    'input_relations':149155,
    'control_rows_repeated':8,
    'exact_integer_matrix_match':True,
    'matrix_hashes':got,
    'columns_before_empty_deletion':92945,
    'columns_after_empty_deletion':92638,
    'empty_columns':307,
    'minimum_empty_column_provided_prime':504817,
    'required_belabas_strict_norm_bound':200440,
    'packed_rank':92618,
    'packed_right_nullity':20,
    'kernel_vectors_python_checked':len(basis),
    'kernel_basis_free_columns':free,
    'kernel_file_sha256':hashlib.sha256(kernel_path.read_bytes()).hexdigest(),
    'cpu_seconds_reconstruction_and_fresh_python_checks':time.process_time()-t0,
}
LOCAL.joinpath('matrix_audit_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
