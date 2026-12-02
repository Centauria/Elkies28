# Normalized integral repair (direction 5 / m6)

## Outcome

This is a new, checked arithmetic component for the normalized selected-prime
boundary. It is **not** a proof of `ERHLiteratureInputs.DKSWDyadicUnits` and
does not claim the nonsplit Ribet/Fitting inclusion, a full-dual Strong BS
input, or the fully-marked finite-place deletion.

The main new fact is that normalized membership in the dyadic minus quotient
is enough to choose an honest integral representative. No quotient element is
silently treated as an integral group-ring element.

## 1. Quotient-to-integral lift

`work/DyadicIntegralLift.lean` proves, for a finite commutative group `G` and
nontrivial involution `c`, the following. Put
`B = minusGroupRing ℤ G c` and `A = minusGroupRing ℤ_[2] G c`. If
`δ ∈ A`, `Θ ∈ B`, and `2^k δ = map Θ`, then there is `ε ∈ B` such that
`map ε = δ` and `2^k ε = Θ`. Applying quotient surjectivity turns this into
an actual `ε : MonoidAlgebra ℤ G` with

```
map [ε] = δ   and   [ε * 2^k] = [Θ].
```

The proof uses the explicit orbit basis, base-change compatibility of its
coordinates, and `PadicInt.pow_p_dvd_int_iff`. No additional integrality
premise is present.

The companion `MinusGroupRingBasis.lean` retains only the basis and base-change
map extracted from pinned `PadicNormIndexH5.lean` (whose full module had no
cached olean). The mathematical lift is new; the extracted declarations are
infrastructure, not presented as another result.

## 2. Exact correction, odd representatives, and uniqueness of choices

For `n ≥ 2`, the same file constructs
`ξ = (1-c)ε * 2^(n-2)` and proves explicitly
`ξ = Θ + (1+c)a` and `(1+c)ξ = 0`. Consequently, if the original integral
word also satisfies `(1+c)Θ = 0`, then the norm correction is forced to zero
and the exact identity `ξ = Θ` follows. This is an argument in the integral
group ring, not cancellation in the quotient.

`minusGroupRingMap_intCast_injective` proves injectivity coordinatewise.
`one_sub_conj_eq_of_mk_eq` then shows that any two representatives of the same
minus class have the same honest integral `(1-c)` action. Hence the h10 and
normalization equations cannot accidentally use incompatible arbitrary
choices.

`work/ActualLayerIntegralNormalization.lean` specializes these results to the
literal Ritter--Weiss layer and R25's `minusScalarAlgebra`. Its main theorem is
`exists_exact_layerWord_normalization_of_dyadic`; its conclusion uses the
literal `layerWord θ`. A second theorem retains the general norm correction
when integral odd symmetry is unavailable.

## 3. Same-representative principal correction / h10

`work/DyadicClassRepair.lean` fixes one representative `normalizedIntegralLift`.
`exists_principal_correction_of_dyadic_normalization` consumes genuine dyadic
and `Localization.Away 2` annihilation relations on **that representative**,
on the same element of the actual two-stage class quotient. It returns the
same `ε`, a principal submodule element `z`, a correction `a`, and

```
ε • x = z + (1+c) • a,
map [ε] = δ,
[ε * 2^k] = [Θ].
```

The scalar relations remain real inputs. In particular this component does
not call the bounded covariant character result a full-dual relation.

## 4. Selected-prime producer

`work/SelectedPrimeNormalizedProducer.lean` proves
`DKSW.IntegralLift.SelectedPrime.exists_unit_of_normalized_dyadic_and_awayTwo`.
It instantiates h10 at the actual
`DKSW.NormalizedBridge.selectedPrimeIdeal`, converts the principal submodule
member to a genuine smooth field unit, obtains the exact normalization on the
same `ε` when `hθodd : (1+c)Θ = 0`, and invokes the existing analytic/ideal
bridge. The conclusion is the literal four-clause selected-prime unit
statement (off-prime valuations, complex norms, all complex character Euler
readings, and the smoothing congruence).

The signature retains the genuine selected-class `h₂` and `haw` assumptions,
the original Dirichlet data, and `hθodd`. The last condition is essential:
quotient normalization alone cannot give the raw integral word equation.
The norm-correction theorem above handles the general case honestly.

## Verification

Run `./replay.sh` from this member directory. It checks Lean 4.36.0
`611c117b`, Mathlib `fc4f59e5`, DedekindZeta `15f9d0d3`, refuses inherited
`/opt` 4.33 paths, recompiles all new modules and the three byte-identical
uncached kernel dependencies, and checks the complete principal signature in
`work/InspectFinal.log`.

`replay.log` ends with:

```
M6_NORMALIZED_INTEGRAL_REPAIR_OK: new quotient-to-integral lift, same-representative h10/normalization, selected-prime unit; standard axioms only.
```

All new principal `#print axioms` reports contain only
`propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`,
new axiom, `native_decide`, `opaque`, or `unsafe`. Source hashes are in
`work/Sources.sha256`; the exact source-tree HEAD used by the replay is logged
in `work/source-head.log`.

## Remaining boundary

The new work closes the quotient-to-integral representative problem and
connects it to selected-prime h10/normalization. It does not manufacture the
raw fully-marked Fitting member, the finite-place change-of-cone map, genuine
full-dual membership, or general nonsplit DKSW. For R30's **unmodified raw
word** equation, integral odd symmetry must still be proved or the raw word
must be replaced by the constructed odd representative with its explicit
`(1+c)` correction.
