# Split and saturated literal DKSW unit theorems

## Outcome

`SaturatedDyadicUnits.lean` proves new, unrestricted-by-odd-prime special cases
of the **actual endpoint proposition** `ERHLiteratureInputs.DKSWDyadicUnits`.
The principal theorem is

```lean
DKSW.SplitSaturated.dkswDyadicUnits_of_split
  (P : Parameters k) (s b : ℕ)
  (v : FinPlace (maximalRealSubfield (P.E s)))
  (hv : (2 : 𝓞 _) ∈ v.asIdeal)
  (hsplit : decompGroup Gal(Ω/_) (placeOver v) ≤
    (BrumerStark.layerPlusSubgroup 2 (P.E s) b).toSubgroup) :
  ERHLiteratureInputs.DKSWDyadicUnits (P.E s) b
```

and its corollary

```lean
DKSW.SplitSaturated.dkswDyadicUnits_of_saturated
  (P : Parameters k) (s b : ℕ) (hd : 2 ^ b ∣ P.q₁ s) :
  ERHLiteratureInputs.DKSWDyadicUnits (P.E s) b
```

The definition being proved is the untouched statement in
`New/LiteratureInputs/DyadicUnitStatement.lean`.  In particular, the result
retains the `HasUnitSubStar` implication, both odd primes `q,p`, every prime
`P'` over `p`, the free-orbit hypothesis, all finite places and embeddings,
all complex characters of the actual quotient, and the complete smoothing
congruence.  The witness is `1`.  No unit, `h9`, `h10`, Fitting membership,
full-dual membership, normalized annihilator, or `DKSWDyadicUnits` hypothesis
is taken.

## New coefficient and analytic facts

The proof uses a stronger consequence of the existing split theorem than the
R22 `(1+c)` factorization:

1. `DyadicSaturation.coefficients_eq_of_split` proves that the genuine smoothed
   integral coefficients are **constant on all of** `RibetLayerQuotient`, not
   merely equal on conjugate signed labels.
2. `DyadicEvenVanishing.sum_theta_eq_zero` says that their trivial-character
   sum is zero.  Since the quotient is finite and nonempty, the constant is
   zero.  This is
   `smoothedCoefficient_on_layer_eq_zero_of_split`.
3. Every signed `layerClass` label is represented in that quotient.  Off such
   labels, the existing `theta_eq_zero_of_not_exists_layerClass` applies.
   Therefore `smoothedCoefficient_eq_zero_of_split` proves **pointwise**
   `θ t = 0` for every signed label.  The saturated version has the same
   conclusion from `2^b ∣ P.q₁ s`.
4. `exists_isRelSymbol`, `exists_isDirichletValue_classCoeff`, and the
   unconditional global integrality producer `exists_stickelbergerInt`
   construct the actual analytic and integral data at each endpoint smoothing
   prime.  `dyadic_theta_all_complex_readings` then gives
   `layerEulerReading = 0` for every complex character.  For `u = 1`, all
   valuation sums, archimedean norms, off-prime valuations and the congruence
   are immediate from the unit/valuation API.

Saturation is used only through the already accepted genuine theorem
`exists_split_dyadic_of_saturated`.  The selected prime `P'` and its splitting
hypothesis are not confused with the depleted split dyadic place `v`.

## Scope and the first remaining general edge

This is a complete split/saturated endpoint theorem, not a proof for all CM
fields/layers.  It does not prove the general nonsplit Ribet/Fitting inclusion,
full-dual Strong Brumer–Stark, or the classical Jacobi development.  Outside
`hsplit`, `coefficients_eq_of_split` no longer applies and the coefficients need
not vanish; that is the first genuine missing edge for extending this argument.
No raw zero is cancelled by a power of two and no class-group normalization is
used.

## Verification

Run `./replay.sh` from this directory.  It invokes the required
`leanprover/lean4:v4.36.0`, takes `LEAN_PATH` from the pinned Lake environment,
uses the shared compile lock, rechecks the hashes of the three accepted R22
source dependencies against their independent retained copies, and recompiles
only the new module.  The actual successful output ends

```text
M3_REPLAY_OK: literal split/saturated DKSW units; 7 standard-axiom reports.
```

`SaturatedDyadicUnits.log` contains the real compile log and all seven
`#print axioms` reports.  Each contains only `propext`, `Classical.choice`, and
`Quot.sound`.  There is no `sorry`, `admit`, new `axiom`, `native_decide`,
`opaque`, or `unsafe`.  `Toolchain.log` records the compiler and
`ReplaySources.sha256` records the exact new and dependency source hashes.
