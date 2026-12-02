# Direction 8: target-free auxiliary Ribet input (checked)

## Outcome

This is not a proof of `ERHLiteratureInputs.DKSWDyadicUnits`, DKSW Theorem 1.2,
the fully marked `hθ`, or the genuine full-dual membership.  It is a new checked
route simplification that changes which global arithmetic producer remains.

The previously overlooked cached theorem

```lean
StabilizedAuxiliaryInput.attachment :
  StabilizedAuxiliaryInput F p → LocalizedAttachmentInput F p
```

uses `exists_ordinary_representation_of_localized_cuspidal_family`.  Its target
Galois representation is constructed by compact Frobenius interpolation from
*auxiliary* representations.  The localized cusp and auxiliary ordinary flags
then prove the target ordinary/irreducible properties.  In particular, the
input structure `AuxiliaryHilbertPoint` has `rho : Aux → ...`, not a target
`rho none`.  There is no need to assume `StabilizedGlobalInput`,
`StabilizedOrdinaryInput`, or the now redundant
`StabilizedIrreducibilityInput` on this route.

`AuxiliaryAttachmentRoute.lean` composes this with the actual determinant and
Fitting-index consumers and proves, with no extra axioms:

* `OrdinaryRibetTest.det_mem_of_auxiliary`;
* `CofinalRibetTest.det_mem_of_auxiliary`;
* `IntegralRibetIndex.ideal_eq_of_auxiliary`.

Their conclusions retain the original matrix, determinant, projection and
Stickelberger scalar; only the unnecessary global-Galois packaging is changed.

## Actual cyclic cone

`AuxiliaryConeRoute.lean` specializes the route to the real
`LayerRibetDatum`/`Presentation` setting and proves:

```lean
ideal_eq_of_cone_auxiliary ...
ideal_eq_of_cone_cusps_auxiliary ...
```

with conclusion

```lean
Ideal.span {M.matrix.det} = Ideal.span {M.theta}.
```

The second theorem has exactly three global inputs:

1. `A : D.ConeArithmetic M` (the actual Tate square, bases, H5 bound, Euler
   readings, and fixed-depth Hecke comparisons);
2. `cusps : D.tameCusps M A.embedding A.rayLevel` (the cofinal ordinary
   cuspidal congruences on the nonunit fibres);
3. `aux : StabilizedAuxiliaryInput F₀ p` (the target-free auxiliary
   Hida representations and local ordinary flags).

It uses `integralIndexOfCone_cusp` to convert `tameCusps` to the exact
`IntegralRibetIndex.CuspCongruence`, then `ideal_eq_of_attachment`.  No extra
fixed-weight selection package is necessary: the cofinal congruence supplies
those weights internally.

This corresponds to DKSW §3.3: formulas (42)--(44) are precisely deep
Hida--Wiles auxiliary representations and ordinary local data; they have not
been manufactured here.  Theorem 3.9/cofinal cusp data and the ConeArithmetic
input remain equally explicit.  The first unresolved arithmetic edge on this
route is therefore an actual construction of `AuxiliaryHilbertPoint` from
Hida--Wiles, together with the independent `ConeArithmetic` and `tameCusps`
producers.  Neither the endpoint nor nonsplit annihilation is claimed solved.

## Verification

Run `./replay.sh`.  It uses the pinned Lean `leanprover/lean4:v4.36.0`, obtains
`LEAN_PATH` from the layer-36 Lake environment, compiles only these two files
under the shared lock, and checks all six axiom reports and forbidden syntax.
The final receipt is:

```text
M1_AUXILIARY_ROUTE_OK: six standard-axiom reports, including the actual cyclic cone.
```

Every printed theorem, including cached `StabilizedAuxiliaryInput.attachment`,
depends only on `propext`, `Classical.choice`, and `Quot.sound`.  The successful
logs and final hashes are retained beside this report and in
`route-sources.sha256`; the two earlier failed attempts were overwritten by the
successful replay logs and are not evidence for any result.
