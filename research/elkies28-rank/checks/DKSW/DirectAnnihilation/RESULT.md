# Direction A: direct split-place alternative to dyadic Fitting annihilation

## Verified outcome

`./replay.sh` rebuilds the three modules below with Lean 4.36.0 and exits
`M7_REPLAY_OK: 24 principal declarations; standard axioms only.`  Every printed
axiom list is a subset of `{propext, Classical.choice, Quot.sound}`.

This is a substantial bounded component, **not** a proof of general DKSW,
general nonsplit annihilation, normalized (9), or `DKSWDyadicUnits`.

### 1. Explicit integral group-ring factorization and annihilation

`DirectMinusAnnihilation.lean` proves, on the actual dyadic layer Galois group,
that if

```
∀ u, θ (u, 1) = θ (-u, -1)
```

then there is an integral group-ring element `A` with

```
inverseClassTheta b θ = (1 + of c) * A.
```

The proof uses `layerLabelEquiv`, splits the finite group into the two sign
fibres, and sums over one fibre.  It does not divide by two, take a Fitting
ideal, or pass to characters.  Consequently, on every genuine integral module
of that same group:

* the Stickelberger action belongs to `normImage c N`;
* its class in `N ⧸ normImage c N` is zero integrally;
* its pure `ℤ₂`-tensor class is zero.

The generic algebraic factorization is separately stated and audited as
`sum_single_eq_one_add_mul_of_involution` and
`sum_smul_of_eq_one_add_mul_of_involution`.

### 2. The integral one-real-place ray-class injection

`IntegralMinusInjection.lean` makes the integral map underlying the existing
`ℤ₂`-base-changed injection explicit:

```
(minusMap c rayClassInjection) ∘ coneClassRayMinusEquiv.symm.
```

`integralIdelicMinusClassMap_injective` uses the proved fixed-place
`minusMap_injective_of_place_sequence`, not a flatness or 2-adic argument.
`integralIdelicMinusClassMap_mk` evaluates the map on full idéle
representatives.  The one-real-place versions are
`realPlaceRayIntegralMap`, `realPlaceRayIntegralMap_injective`, and
`realPlaceRayIntegralMap_mk`.

Therefore `realPlaceRay_quotient_eq_zero_of_smul` descends any genuine cone
annihilation to the **integral full `S = ∅` ray-minus quotient**.  This is the
one-real-place setting used in DKSW Theorem 2.4 near Proposition 4.7, rather
than the separate `S₂`-localized route.

`DirectMinusAnnihilation.lean` specializes this to the signed inverse-class
word and gives the same zero on the identical full-ray representative after
`ℤ₂` and `Localization.Away (2 : ℤ)` tensoring.  The latter two statements are
immediate from the integral zero, not independent annihilation inputs.

### 3. Split and saturated physical layers

`SplitSignedCoefficients.lean` uses the actual analytic theorem
`DyadicSaturation.coefficients_eq_of_split` to prove the signed coefficient
identity.  Labels without a cyclotomic lift vanish by the existing
`theta_eq_zero_of_not_exists_layerClass`; this is the same dichotomy used in
the source's split-place character argument.

The resulting theorem
`full_rayClass_inverseClassTheta_quotient_eq_zero_of_split` gives full
integral ray-minus annihilation at a completely split dyadic place.  The file
also reproduces the previously private primitive-root/range calculation and
proves `exists_split_dyadic_of_saturated`.  Hence
`full_rayClass_inverseClassTheta_quotient_eq_zero_of_saturated` supplies the
same conclusion whenever

```
2 ^ b ∣ P.q₁ s.
```

No Fitting membership, `h9`, normalized `δ`, target unit, or desired endpoint
is assumed in these declarations.

## Exact remaining gaps

* **Normalization.** The annihilation proved here concerns the raw
  `inverseClassTheta θ`.  It does not construct DKSW's normalized
  `Θ / 2^(n−1)`.  A normalized conclusion must use the genuine archimedean
  Fitting-product normalization separately; it is not inferred by cancelling
  a power of two on a module.
* **Nonsplit layers.** The missing unmarked Ribet/Fitting inclusion remains
  needed outside the split case.  Saturation does not prove that inclusion.
* **Endpoint.** The raw zero must still be connected to normalized ideal-class
  (9), the divisor/unit transport, the exact `layerEulerReading`, and the
  `n ≥ 2` final power.  None of those is claimed here.  The separate classical
  `n = 1, F = ℚ` case is unaffected.

## Reproduction

Run `./replay.sh` in this directory.  It obtains `LEAN_PATH` from the pinned
Lake environment, uses the shared compile lock, rebuilds only the three new
modules, checks all 24 axiom rows and forbidden constructs, and writes
`result-sources.sha256`.  `DyadicSaturation.olean` was produced by the external
build already underway in the retained source tree; the split module was
itself directly rebuilt and audited here.
