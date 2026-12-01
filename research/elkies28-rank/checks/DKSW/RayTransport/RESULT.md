# DKSW full ideal/idelic ray transport — checked result

## Scope

This is a completed **transport component**, not a proof of DKSW, Fitting
membership, annihilation, or `ERHLiteratureInputs.DKSWDyadicUnits`.  It uses no
new axiom, `sorry`, `admit`, `native_decide`, `opaque`, or `unsafe` declaration.
All 29 checked axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`.

Run `./replay.sh` in this directory.  The final log is `replay.log`; it ends in

```
M5_FULL_RAY_TRANSPORT_OK: 29 standard-axiom declaration reports; eight clean rebuilds.
```

The replay uses the required Lean 4.36 compiler and Lake-derived library path.
It compiles the two unchanged integral-kernel sources into this directory and
rebuilds six new modules, serially under the shared lock.  Hashes are in
`replayed-sources.sha256`.

## Proved chain

### 1. The correct full input comes from one real place

`RealPlaceFullRayTransport.lean` proves:

* `idelic_annihilation_of_realPlace`, directly from the existing
  `exists_real_place_ray_minus_injection` and its pure-tensor formula;
* `layer_idelic_annihilation_of_realPlace`, specialized to `layerRealPlace`,
  with `rayUnits` unfolded and `finiteSmoothing_layer` used to obtain the actual
  `layerPlacesAbove` modulus.

Thus annihilation on the assembled module with residual coefficient
`rayResidualCoefficient w q` yields the exact full (`S = ∅`) `rayNorm` tensor-zero
statement on `Cl^T(H)`.  This is the full ray group in DKSW (9), not the
`S_2`-localized class-field module.

**Remaining input:** the actual one-real-place cone annihilation `hθ`.  The
current `RitterWeissLayerFitting` input concerns the different dyadic-places
cone and does not supply this statement.  This matches the final
`Sel_{\{w\}}` step in the paper's proof of Theorem 2.4, not a new deep theorem
claimed here.

### 2. Genuine group-ring action, without a new ray-module definition

`FullRayGroupRingTransport.lean` proves:

* every actual layer automorphism has its signed lift from the proved
  `exists_layerAction`;
* `classProjection_fullAutRayAction`, the full-ray projection equivariance;
* `classProjection_groupRing_smul`: for arbitrary `θ : ℤ[G]`,
  `classProjection (θ • x)` is the explicit finite sum with coefficients
  `θ.coeff s` and actual signed ray twists;
* conversion of the source `rayNorm` premise to the finite-sum premise accepted
  by the divisor transport, via `layer_rayNorm_eq_starRange`.

No group-ring tensor product is replaced by a dual or a character-localized
statement.

### 3. Full idèle/divisor equivalence, in both scalar directions

`IdeleIdealTransport.lean` uses the existing canonical
`ideleRayClassGroupEmptyEquivBrumerStark` and its proved twist equivariance to
construct the equivalence of the actual `(1+c)` quotient modules.  It then
transports the same finite twist sum:

* `divisor_dyadic_sum_eq_zero_of_idelic`, over `ℤ₂`;
* `divisor_awayTwo_sum_eq_zero_of_idelic`, over `Localization.Away 2`.

The away-from-two map is a canonical `ℤ`-linear `TensorProduct.congr`
equivalence.  This avoids silently mixing `Algebra.toModule` with the canonical
integral module on the localization.

### 4. Actual smooth-principal correction

`FullRayPrincipalCorrection.lean` proves the quotient-kernel extraction with
representatives `a, ca` satisfying `[ca] = c[a]`.  On the real layer:

* `exists_not_two_dvd_smooth_principal_correction_of_idelic` gives a divisor
  `Dθ` whose class is the requested weighted twist sum, an integer `m` not
  divisible by two, an original `New.BrumerStark.smoothUnits` generator `z`,
  and actual divisors `a, ca` with

  ```
  m • Dθ = divD z + (a + ca),     [ca] = starD [a].
  ```

  All original `T`-congruences are retained.
* `exists_smooth_principal_correction_of_idelic_and_two_pow` removes the scalar
  only when given a power-of-two relation on that same transported minus class.
* `exists_smooth_principal_correction_of_idelic_and_awayTwo` instead accepts a
  genuine away-from-two tensor-zero relation on the same full idelic sum,
  transports it before clearing denominators, obtains the power-of-two relation
  on the identical divisor sum, and returns the unscaled equation.

`FullRayGroupRingPrincipal.lean` packages the direct source-shaped composition:
the projected `ℤ[G]` idelic annihilation conclusion gives the odd-scaled actual
smooth-principal divisor correction.

The genuine full-dual away-from-two input is still upstream.  It is not supplied
by the odd-guarded `StrongBrumerStarkStatement 2`, and it is not assumed in any
of the new declarations.

## The `S₂`-to-full relation is kept explicit

`LocalizedRayCorrection.lean` constructs the full-to-localized ideal ray-class
map and proves it surjective.  If a full divisor has zero `S`-localized class,
`exists_smooth_principal_add_supported_of_localized_eq_zero` returns an actual
`T`-smooth `z` and a full divisor `s` such that

```
d = principalDivisorOff z + s,
s w = 0 whenever w ∉ S.
```

For `S = S₂`, this is exactly the remaining divisor supported above two.  Hence
`S₂`-localized annihilation alone cannot be relabelled as DKSW (10).  The new
full transport uses the one-real-place input instead of making that false
implication.

## What remains for a unit theorem

1. Annihilation on the one-real-place assembled cone, with the normalized
   Stickelberger element.
2. Genuine away-from-two annihilation on the corresponding full dual/module.
3. The `S = ∅` to actual `P`-divisor representative and normalization dictionary.
4. The existing downstream `(10) → (11)` unit construction, analytic divisor to
   `layerEulerReading` identity, and final `2^(n−2)` powering.

None of those missing inputs is hidden as a desired unit, h9, hfit, or a
string-equivalent hypothesis in this component.
