# Direction H: the `n = 1, F = Q` case

## Result on the literal endpoint

The specialized project statement `ERHLiteratureInputs.DKSWDyadicUnits` does **not**
require a separate `n = 1` argument. Its `HasUnitSubStar E` premise implies

```lean
1 < Module.finrank ℚ (maximalRealSubfield E)
```

This is the theorem

```lean
ERHLiteratureInputs.one_lt_finrank_maximalRealSubfield_of_hasUnitSubStar
```

in `BaseCaseRank.lean`. A second theorem,
`not_finrank_maximalRealSubfield_eq_one_of_hasUnitSubStar`, gives the direct
contradiction from rank one.

The proof is not a class-field or Brumer--Stark hypothesis. `HasUnitSubStar E`
makes `E / E+` unramified at all finite places. The already existing theorem
`HasUnitSubStar.two_le_numInfPlaces`, whose proof uses Minkowski's bound, gives
at least two infinite places. For a CM field,

* `[E:Q] = 2 [E+:Q]` (quadratic CM extension), and
* `[E:Q] = 2 #InfinitePlace(E)` (total complexness).

Consequently `[E+:Q] = #InfinitePlace(E) >= 2`. This is legitimate specialization
of the literal endpoint, not an assertion that the general `F = Q` case of DKSW is
vacuous or an attempt to prove Brumer--Stark from a trivial module model.

The imported Minkowski dependency and both new theorems print only `propext`,
`Classical.choice`, and `Quot.sound`.

## Additional non-vacuous classical components

To address the paper's actual classical Jacobi/Gauss-sum input rather than merely
discard it, three checked files extend the existing standard-axiom theorem
`New.OddPart.exists_isJacobiFamily`.

### `ClassicalJacobiOrbit.lean`

* `galUnitsRep_jacobi_eq_of_cyclotomicCharMod_eq_one`: full-rational
  cyclotomic-kernel fixedness of a Jacobi-family value.
* `exists_cyclotomicChar_ordRat_jacobi_eq`: at every `ClosurePlace A` above `p`,
  an explicit coefficient `a` satisfies
  `ordRat Q A (J x) = floorDiff c (a • x)`, rather than only at the selected `B`.

### `ClassicalJacobiLayer.lean`

* `jacobi_mem_layerField`: the value belongs to the literal `layerField ℓ E b`.
* `jacobiLayerUnit`: packages it as an actual unit of that field.
* `coe_jacobiLayerUnit`: computes its image back in `Omega`.
* `norm_jacobiLayerUnit`: absolute value one under every complex embedding.
* `valuation_jacobiLayerUnit_eq_one`: transports the unit property to a real layer
  place through `IsPlaceOver`.

### `ClassicalRationalCyclotomic.lean`

Defines `rationalCyclotomicField M` over `Q` and the actual
`jacobiRationalCyclotomicUnit`. It proves all-complex-embedding absolute value one,
away-from-`p` valuation one, and decomposition-group inclusion from
`p ≡ 1 [MOD M]` using inertia and Frobenius. Its main normalized valuation theorem
uses `ramification_in_tower`: at any place `w` above `p`, there is an explicit `a`
with

```text
-log w(u) = floorDiff c (a • x).
```

These are genuine field/unit/valuation results, not hypotheses restated under new
names. They still form only components of the classical Stickelberger argument.

## Independently rebuilt and audited

`replay.sh` rebuilds the four contributed modules and exactly one unchanged library
source module, `Lib/General/NumberTheory/LatticeCovolumes.lean`, which was absent
from the retained build. That module is needed only for the existing Minkowski
corollary; both of its imports were already built. Its object is written under
`artifacts/`, never into the source tree, and `artifacts/Lib` is a symlink overlay
of the existing build with that one added object.

The full clean rebuild completed. The corrected audit passed with 16 axiom rows,
all subsets of `{propext, Classical.choice, Quot.sound}`, and no forbidden source
constructs. See `replay/axioms.log`, `replay/sources.sha256`, and `replay/audit.log`.
The script uses Lean 4.36.0, the Lake-derived pinned 4.36 paths, and the shared
compile lock. It does not update dependencies or start a closure build.

## Remaining work (excluded from the claim above)

* No assertion is made here that the full `DKSWDyadicUnits` theorem has been proved.
* The analytic identification of `floorDiff` with `layerEulerReading`, including the
  primitive-character/depleted-value dictionary, remains to be done for a full
  classical Jacobi-unit proof.
* The final `T`-congruence for the desired Brumer--Stark unit remains. The existing
  `IsJacobiFamily` shift congruences at primes dividing `p - 1` are not that condition.
* The general `n = 1` body of DKSW is still classical Stickelberger mathematics;
  only the literal project specialization eliminates it by `HasUnitSubStar`.
* Ritter--Weiss/Fitting/hfit, away-from-2 transport, Theta normalization and endpoint
  assembly belong to the other directions and are unchanged by this component.
