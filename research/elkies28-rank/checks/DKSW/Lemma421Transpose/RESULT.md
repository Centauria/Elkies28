# DKSW Lemma 4.21: transpose-cokernel exactness

## Outcome

`work/Lemma421Transpose.lean` proves a new integral homological component of
Lemma 4.21.  It does **not** claim a proof of DKSW Theorem 1.1,
`ERHLiteratureInputs.DKSWDyadicUnits`, ERH, or an Elkies/rank result.

For abelian groups `U,V,Q,B`, write

```
transposeCoker (f : X →ₗ[ℤ] Y) = Dual_ℤ X ⧸ range f.dualMap.
```

Given `i : U → V`, `q : V → Q`, and `k : Q → B`, the file constructs

* `localCokernelMap q k`, from `transposeCoker k` to
  `transposeCoker (k.comp q)`;
* `transposeProjection i q k hki`, from the latter cokernel to
  `Dual_ℤ U`.

The theorem `shortExact_localCokernelMap_transposeProjection_of_free`
assumes

* `q` is surjective, `i` is injective, and `Function.Exact i q`;
* `(k.comp q).comp i = 0`;
* `Q` is free over `ℤ`.

It proves simultaneously

```
Function.Injective (localCokernelMap q k) ∧
Function.Exact (localCokernelMap q k) (transposeProjection i q k hki) ∧
Function.Surjective (transposeProjection i q k hki).
```

Thus the explicit transpose cokernels form a short exact sequence with the
unit dual on the right.  No `Ext` statement or extension-group API is used.

## Proof

`localCokernelMap_injective` evaluates a relation after choosing preimages
under `q`.  `transposeProjection_surjective` extends a functional along an
explicit left split.  For exactness in the middle, a functional killed on
`U` is descended through `LinearMap.quotKerEquivOfSurjective`.
`exists_leftSplit_of_free` uses projectivity of the free quotient and the
splitting lemma, rather than adding a section as a hypothesis.

The earlier, more granular theorems expose these arguments separately.  The
source has no `sorry`, `admit`, custom axiom, `native_decide`, `opaque`, or
`unsafe` declaration.  Its eight `#print axioms` reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.

## Exact boundary

This is the **transpose-cokernel homological core** of Lemma 4.21, not the
whole lemma packaged under a different name.  The left term is deliberately
retained as the literal cokernel `coker(Hom(B,ℤ) → Hom(Q,ℤ))`.  The separate
identification with `Ext¹(N,ℤ)` and with the torsion Pontryagin dual
`N_tors^∨` is not proved here.  There is also no CM-field instantiation, no
new covariant Fitting member, no one-real cone identification, no full-dual
Strong–Brumer–Stark input, and no selected-prime unit.

Comments elsewhere in the retained repository mention a
`selEquivTranspose`; there was no such declaration to borrow for this proof.
The present result supplies the missing exactness computation itself, with
ordinary integer-linear maps and explicit cokernels.

## Replay

Run `bash replay.sh` from `.ultramath/smx5q390f/m1/`.  It verifies Lean
4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and
DedekindZeta `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, derives
`LEAN_PATH` from `.scratch/dk-sw-layer-36/source`, and compiles the source
and `work/InspectLemma421.lean` under the shared `compile.lock` with `-R`
on the source root.  The inspection records both expanded principal
signatures and their axiom reports.  The successful receipt is

```
M1_LEMMA421_TRANSPOSE_REPLAY_OK: exact transpose-cokernel sequence; 10 standard-axiom reports.
```

`build/Sources.sha256` records the submitted source, inspection, replay, and
this report.  Failed development logs were removed and are not evidence.
