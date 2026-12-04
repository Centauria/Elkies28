# Exact normalization counterexample for the left-kernel residue evaluations

## Result

The residue evaluations produced by the exploratory
`.ultramath/smx49f8oy/m1/evaluate_kummer_big.py` must not be used as
class-character evidence in their current form. They substitute the wrong
element of K28.

For the raw Elkies polynomial `f` and the monic K28 model `h`, the checked
principal-relation scripts define

```
alpha(a,b) = a + b*iso,  iso = nfisisom(f,h)[1].
```

A fresh GP computation gives the exact formulas

```
c1 = 64023127168000
k  = 3436517841995946837496929249
iso = -(theta + k)/c1.
```

Thus

```
alpha(a,b) = (a*c1 - b*(theta+k))/c1.
```

The evaluation script instead computes `a+b*r` at a modular root `r` of `h`.
This is neither `a+b*iso(r)` nor `a+b*(1-3*r)`. At any big prime `p`
(coprime to `c1`), the required residue is

```
(a*c1-b*(r+k)) * inverse_mod(c1,p) mod p.
```

A correct evaluation must also account for zero/poles and the actual
valuations at each big prime before taking a quadratic residue sign.

## Concrete independent check

For the first row of `full_rels.txt`, `(a,b)=(-14793034398038,3)`, GP reports:

```
FIRST_ROW_NORM_OK 1
WRONG_THETA_NORM_MATCH= 0
```

At `p=20650099`, `r=3215712`, it reports the distinct residues

```
FIRST_ROW_RESIDUE_CORRECT= 3144846
WRONG= 4069332
```

The receipt `.scratch/CheckRelationIsomorphism.gp` also checks `iso==-(x+k)/c1`
and rejects both `iso==x` and `iso==1-3*x`.

Consequently, the `parity`, `relation_compatible`, and rank-three table in
`kummer_big_evaluations.json` describes other field elements and cannot prove
nonvanishing of the three ramified ideal classes. This invalidates that
evaluation step, not the underlying ideal-relation matrix or the proved
relation `[r1]+[r2]+[r3]=0`. It also does **not** decide whether those classes
are zero; fresh evaluations using the displayed formula are required.

## Receipts and scope

- `.scratch/CheckRelationIsomorphism.gp` — fresh exact GP source.
- `.scratch/CheckRelationIsomorphism.log` — output quoted above.
- `.scratch/first_relation.txt` — single independent input row.
- `.scratch/normalization_counterexample.sha256` — SHA-256 hashes.

No class bound, Selmer bound, or `finrank elkies28.Point = 28` is claimed.
No Lean build was run for this arithmetic counterexample. The source relation
validation already used `a+b*iso`; this finding does not allege an error in
those checked HNF identities.
