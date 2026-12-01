# Direction A: base-prime stability (bounded result)

## Compiled result

Full local source:
`.ultramath/smx4oslg0/m1/checks/BasePrimeStability.lean`.
It contains ten new lemmas and no new definitions, type synonyms, axioms, or
unsafe declarations.

For number fields `F,L`, an `F`-algebra automorphism `σ : L ≃ₐ[F] L`, and
`w : HeightOneSpectrum (𝓞 L)`, the file proves
```
(primeAct σ.toRingEquiv⁻¹ w).under (𝓞 F) = w.under (𝓞 F).
```
It then proves the exact inverse stability premise required by the accepted
`SmoothUnitQuotient` interface for
`T = {w | w.under (𝓞 F) = q}`, and for the nested tower form
`T = {w | (w.under (𝓞 E)).under (𝓞 F) = q}`.  Consequently its two consumer
lemmas place `z / unitAct σ.toRingEquiv z` in the corresponding actual
`smoothUnits` subgroup whenever `z` is already there.

There are also two source-anchor forms.  One uses
`HeightOneSpectrum.comap (RingOfIntegers.mapRingHom σ)`, `Ideal.comap_comap`,
and equality of the composite ring homomorphisms; pointwise base-fixing is
exactly `σ.commutes`.  The main `primeAct` proof instead uses `mem_primeAct`
and fixes `(intEquiv σ).symm` on the embedded base, deriving the inverse
fixed-base identity explicitly.  Thus arbitrary `RingAut` stability is neither
assumed nor proved: the general ring-automorphism premise is the displayed
pointwise fixed-base condition.

`HeightOneSpectrum.under (𝓞 F)` is the ideal-level object underlying the New
source's `FinPlace.below F`: `FinPlace` is an abbreviation for
`HeightOneSpectrum (𝓞 _)`, `FinPlace.comap f` is `w.under` for the ring
homomorphism on integers, and `below` applies `comap` to `algebraMap`.

## Exact layer comparison and remaining adapter

The checked New-tree declarations have the following types:

* `layerConjugation p E b : RibetLayerGroup p E b`, where
  `RibetLayerGroup` is
  `layerField p E b ≃ₐ[maximalRealSubfield E] layerField p E b`, using the
  local `layerBaseAlgebra` instance;
* `layerPlacesAbove ℓ E b q =
  {w | (w.below E).below (maximalRealSubfield E) = q}`;
* `LayerSelmerAction.layerStab` already packages a New-tree stabilizer hom,
  with elementwise conversion through `layerTwistAut`.

The new nested-tower theorem has the same ideal-level shape.  A literal dyadic
adapter still has to be compiled in a module importing the real layer tree:
activate `layerBaseAlgebra`, install the `F,E,layerField 2 E b` scalar-tower
instance for that direct composite algebra map, unfold the two `below`
abbreviations to `under`, and take `σ := layerConjugation 2 E b` and the actual
base prime `q`.  The tower instance can be supplied by
`IsScalarTower.of_algebraMap_eq (fun _ => rfl)`; it is not silently assumed in
this artifact.  The adapter must also check the `toRingEquiv`/`primeAct`
conversion against any alternate use of `layerStab`/`layerTwistAut`.

That literal layer module was deliberately not rebuilt: it has a much larger
dependency chain, outside this bounded small-build scope.  Accordingly this is
a compiled **general F-algebra result requiring layer instantiation**, not a
claim that the literal dyadic `hT` adapter or DKSW (9)--(11) is complete.  It
makes no statement about the `t`-normalized Theta, annihilation, Euler
readings, Elkies28 rank, ERH, or the separate `n=1`, `F=Q` Stickelberger case.

## Actual rebuild and trust receipt

From `.ultramath/smx4oslg0/m1`, `checks/rebuild.sh` serially rebuilt:

1. the real New `SelmerModule.lean`;
2. the real New `SelmerAction.lean`;
3. a byte-identical copy of the accepted `SmoothUnitQuotient.lean`;
4. the new `BasePrimeStability.lean`.

`LEAN_PATH` contained this member's `build` directory and the installed
Mathlib paths, not the old `.scratch/dk-sw-locality-check` cache.  All four
OLEANS were deleted before their respective builds and checked nonempty after.
Lean 4.33.1 completed all four in about 7.2 seconds total.  See
`.ultramath/smx4oslg0/m1/build/rebuild.log` and the four individual logs.

All ten new `#print axioms` outputs and all three replayed
`SmoothUnitQuotient` outputs are exactly
`[propext, Classical.choice, Quot.sound]`; there is no `sorryAx`.
The new-source SHA-256 is
`f63a5f1c2e231a5686b9ff57a31a788deb18a5278684d5782e3e6bb5dc4df634`.
No git commit, push, branch, public note, toolchain installation, class search,
`bnfinit`, or full project build was performed.
