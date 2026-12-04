#!/usr/bin/env python3
"""Build and independently cross-check the small-bad-prime localization matrix.

This is a finite F2 payload calculation, not a class-group generation proof.  It
uses the hash-identified FullMatrix payload, verifies the 20 old right-kernel
vectors against all 149155 original rows, checks a 17 by 20 dual matrix, and
constructs the 149155 by 92621 matrix with the 17 available bad-prime columns
removed.  See README.md for the three large-prime class inputs still missing.
"""
from pathlib import Path
import hashlib,json

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "FullMatrix" / "data"
TARGET = HERE / "data"
TARGET.mkdir(exist_ok=True)
BAD = [2,3,5,7,11,13,17,19,48463,20650099,
       315574902691581877528345013999136728634663121,
       376018840263193489397987439236873583997122096511452343225772113000611087671413]
BAD = set(BAD)
BIG = sorted(BAD - {2,3,5,7,11,13,17,19,48463})
EXPECTED_REDUCED = "d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2"
EXPECTED_LOCALIZED = "26c8ef8f472e942b54cfcc327675dfc38ca94d114e813dd55f9dec434a943e00"

def rows(path, nrows, ncols):
    with path.open() as f:
        assert f.readline().split() == ["#","rows",str(nrows),"columns",str(ncols)]
        count=0
        for line in f:
            row=list(map(int,line.split()))
            assert row == sorted(set(row)) and all(0 <= j < ncols for j in row)
            count += 1
            yield row
        assert count == nrows

# The retained original columns are those used by the full, unreduced matrix.
used=set()
original=[]
for row in rows(SOURCE/"RelationF2.csr",149155,92945):
    original.append(row)
    used.update(row)
keep=sorted(used)
assert len(keep)==92638 and 92945-len(keep)==307
columns={}
for line in (SOURCE/"Columns.txt").read_text().splitlines():
    i,p,tag=line.split()
    assert int(i)==len(columns)
    columns[int(i)]=(int(p),tag)
assert len(columns)==92945
red_to_original=dict(enumerate(keep))
bad_columns=[j for j in range(92638) if columns[red_to_original[j]][0] in BAD]
assert len(bad_columns)==17
assert [(red_to_original[j],columns[red_to_original[j]]) for j in bad_columns] == [
 (0,(2,"j1")),(1,(2,"j2")),(2,(3,"j1")),(3,(3,"j2")),(4,(3,"j3")),
 (5,(5,"j1")),(6,(5,"j2")),(7,(5,"j3")),(8,(7,"j1")),(9,(11,"j1")),
 (10,(13,"j1")),(11,(17,"j1")),(12,(17,"j2")),(13,(19,"j1")),
 (14,(19,"j2")),(4899,(48463,"j1")),(4900,(48463,"j2"))]
assert not any(columns[c][0] in BIG for c in keep)

# Recreate the established reduced matrix, including its hash, rather than trusting
# the old renumbering.  At the same time verify every old kernel vector.
old_vectors=[]
free=[]
for line in (SOURCE/"RightKernel.txt").read_text().splitlines():
    if line.startswith("VECTOR "):
        fields=line.split()
        assert fields[0]=="VECTOR" and fields[2]=="FREE" and fields[4]=="VERIFIED_ROWS"
        free.append(int(fields[3]))
        assert int(fields[5])==149155
        old_vectors.append(set())
    elif line and not line.startswith("#"):
        old_vectors[-1].update(map(int,line.split()))
assert len(old_vectors)==len(free)==20 and len(set(free))==20
for i,v in enumerate(old_vectors):
    assert all(0 <= j < 92638 for j in v)
    assert free[i] in v and all(f not in v for f in free[:i]+free[i+1:])
renum={c:i for i,c in enumerate(keep)}
reduced=[]
reduced_hash=hashlib.sha256()
reduced_hash.update(b"# rows 149155 columns 92638\n")
for i,row in enumerate(original):
    rr=sorted(renum[c] for c in row)
    reduced.append(rr)
    reduced_hash.update((" ".join(map(str,rr))+"\n").encode())
    for k,v in enumerate(old_vectors):
        assert len(v.intersection(rr))%2==0,(i,k)
assert reduced_hash.hexdigest()==EXPECTED_REDUCED
assert reduced == list(rows(SOURCE/"RelationReduced.csr",149155,92638))

# The classes of the available bad columns in the dual of the 20-dimensional
# right kernel.  The rank of this small matrix gives the exact change of nullity:
# Q_B = (V/R)/span(B) has dual restrictions B^*|_K, K=R^perp.
def rank(rows, ncols):
    a=[sum(bit<<j for j,bit in enumerate(row)) for row in rows]
    piv=[]
    for c in range(ncols):
        i=next((i for i in range(len(piv),len(a)) if (a[i]>>c)&1),None)
        if i is None:
            continue
        r=len(piv);a[r],a[i]=a[i],a[r]
        for i in range(len(a)):
            if i!=r and ((a[i]>>c)&1):
                a[i]^=a[r]
        piv.append(c)
    return len(piv),piv,a

dual_rows=[[int(j in v) for v in old_vectors] for j in bad_columns]
dual_rank, dual_pivots, dual_echelon=rank(dual_rows,20)
assert (dual_rank,dual_pivots)==(5,[0,1,3,4,8])
assert 20-dual_rank==15

# Construct the simply restricted presentation as an independent payload.
selected=set(bad_columns)
new_index={j:i for i,j in enumerate(j for j in range(92638) if j not in selected)}
assert len(new_index)==92621
localized=[]
localized_hash=hashlib.sha256()
localized_hash.update(b"# rows 149155 columns 92621\n")
with (TARGET/"RelationLocalized.csr").open("w") as f:
    f.write("# rows 149155 columns 92621\n")
    for row in reduced:
        rr=[new_index[j] for j in row if j in new_index]
        assert rr==sorted(rr)
        localized.append(rr)
        body=" ".join(map(str,rr))+"\n"
        f.write(body)
        localized_hash.update(body.encode())
assert localized_hash.hexdigest()==EXPECTED_LOCALIZED
assert localized_hash.digest()==hashlib.sha256((TARGET/"RelationLocalized.csr").read_bytes()).digest()

# The three large primes do not occur in any existing degree-one valuation export.
# Hence this relation payload does not locate their classes in the small basis.
large_counts={p:0 for p in BIG}
with (SOURCE/"Valuations.tsv").open() as f:
    for line in f:
        i,p,k,v=map(int,line.split())
        if p in large_counts:
            large_counts[p]+=1
assert large_counts=={p:0 for p in BIG}

summary={
 "input_matrix":{"rows":149155,"columns":92638,"sha256":EXPECTED_REDUCED,
                  "old_kernel_vectors_freshly_checked":20},
 "available_bad_degree_one_columns":len(bad_columns),
 "bad_column_indices":bad_columns,
 "absent_large_primes_in_factor_base_and_valuations":BIG,
 "large_prime_valuation_record_counts":large_counts,
 "small_dual_matrix_rows":dual_rows,
 "small_dual_rank":dual_rank,
 "small_dual_kernel_coordinate_pivots":dual_pivots,
 "small_dual_echelon_bitmasks":dual_echelon,
 "restricted_matrix":{"rows":149155,"columns":92621,"sha256":EXPECTED_LOCALIZED},
 "predicted_direct_rank":92606,
 "direct_right_nullity":15,
 "class_interpretation":"conditional upper bound g_S0 <= 15 for the 20 primes above the nine small bad rational primes, using existing GRH generation and ideal identities",
 "missing_for_full_S_and_norm_bound":"three large ramified prime classes must cut three independent dimensions to derive g_S <= 12 and 16+g_S <= 28",
 "not_established":["quadratic Dedekind GRH","factor-base generation in Lean",
                     "three large-prime class vectors","full NormRestrictedSelmer dimension",
                     "rank_elkies28 or OMA.solution"]
}
(TARGET/"PartialLocalization.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps({k:v for k,v in summary.items() if k not in {"small_dual_matrix_rows","small_dual_echelon_bitmasks","bad_column_indices"}},indent=2))
print("FULL KERNEL RECHECK = PASS; SMALL DUAL RANK = 5; LOCAL NULLITY = 15")
