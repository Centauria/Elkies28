# Classical ordinary attachments produce the auxiliary Hilbert package

## Outcome

This direction proves a new arithmetic reduction for the target-free
`AuxiliaryHilbertPoint` input left by R26–R27. Standard ordinary Hida–Wiles
representations at the auxiliary classical points already contain both the
good Frobenius arithmetic and the ordinary local filtrations required by that
package. Two Lean modules formalize the comparison and carry it through the
actual cyclic-layer Selmer consumer.

The work is **conditional on the classical ordinary representations**; it does
not construct those representations from Hilbert modular forms. It also does
not supply the cofinal cusp congruence or `ConeArithmetic` data.

## New mathematical steps

### 1. Good Frobenius polynomials from an ordinary attachment

`ERH.DKRibet.charpoly_at_frobenius_of_classical` proves, from an actual
`IsOrdinaryHilbertRepresentation` and `CoversHilbertLevel`,

```text
(ρ g).val.charpoly = X^2 - C (a v) * X + C d
```

at every arithmetic Frobenius `g` over a good place `v`, where
`d = rayWeight θ v.asIdeal * (v.q : K)^(k-1)`. The proof uses the trace clause
of the ordinary representation and evaluates its determinant clause with:

* `hilbertRayAvatar_at_frobenius`, identifying the diamond character with the
  ideal-theoretic ray weight;
* `IsFrob.cyclotomicChar_eq`, identifying the cyclotomic value with `v.q`.

The level-cover hypothesis shows both that the representation's good-prime
clause applies and that the cyclotomic evaluation lemma applies. There is no
additional characteristic-polynomial assumption.

### 2. Actual target-free auxiliary Hilbert points

`ERH.DKRibet.auxiliaryHilbertPoint_of_classical` constructs an
`AuxiliaryHilbertPoint` from compact Hecke evaluations, their target and
auxiliary determinant compatibilities, common oddness, and standard ordinary
classical representations at the auxiliary points. In particular:

* continuity of every auxiliary representation is read from the classical
  attachment;
* unramifiedness and the good characteristic polynomial are proved as above;
* every ordinary local character and basis is obtained from the representation's
  own local clause, including its unramifiedness and exact `U`/trace reading;
* only the target point has the supplied coefficient function `a`; no target
  representation is present.

`ClassicalAuxiliaryPoint.toAuxiliary` retains these arithmetic ingredients in a
named input structure. `StabilizedClassicalInput.auxiliary` then produces the
exact `StabilizedAuxiliaryInput` consumed by R27, and
`LocalizedAttachmentInput.of_classical` applies the existing target-free
interpolation theorem. The input still contains the standard representations,
ray/determinant compatibility and oddness explicitly; none is hidden in a
custom axiom.

### 3. Actual layer-cone consequences

For a genuine `D.ConeArithmetic M` and its cofinal `D.tameCusps` input:

* `ideal_eq_of_cone_cusps_classical` proves
  `Ideal.span {M.matrix.det} = Ideal.span {M.theta}`;
* `polynomial_mem_fitt_of_classical` proves literally

```text
D.polynomial ∈ New.Selmer.fitt ℤ_[p][X] D.selmer ⊔
  Ideal.span {(X ^ D.order - 1 : ℤ_[p][X])}.
```

This is the actual `D.selmer` statement, with no `p ≠ 2` guard. It uses the
checked determinant presentation and the stated classical auxiliary input; it
is not a fully marked-cone or full-dual theorem.

## Scope and remaining gaps

* No producer of `StabilizedClassicalInput` from the analytic Hilbert cusp-form
  definitions is proved. The ordinary Hida–Wiles attachments at auxiliary
  points remain genuine deep input.
* No new cofinal ordinary cusp congruence, `ConeArithmetic` square/H5/Euler/
  Hecke producer, fully marked `hθ`, full-dual Strong Brumer–Stark member,
  normalized selected-prime `h₂`, or `DKSWDyadicUnits` theorem is claimed.
* The last Fitting statement concerns `D.selmer`; it is not identified with the
  fully marked Ritter–Weiss cone here.
* R26–R27 and R36 remain prior work. This result does not repeat the accepted
  irreducibility or local-density arguments and does not claim the ramified
  Steinberg construction left open by R36.

## Files and verification

* `ClassicalAuxiliaryPoint.lean`: Frobenius comparison and auxiliary constructor.
* `ClassicalAuxiliaryInput.lean`: stabilized reduction and actual cone consumers.
* `Signature.lean`: expanded input-structure and theorem-signature inspection.
* `replay.sh`: clean locked replay at the fixed revisions.
* `build/replay.log`: seven axiom reports; `build/signature.log`: signatures.

Run `bash replay.sh` from this directory. The replay checks Lean 4.36.0,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`; uses `-R` on the shared source
root and this directory; rebuilds both modules; and compiles the signatures.
All seven axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`. The script rejects `sorryAx`, declaration-sorry warnings,
`axiom`, `sorry`, `admit`, `native_decide`, `opaque`, and `unsafe` in the new
sources.
