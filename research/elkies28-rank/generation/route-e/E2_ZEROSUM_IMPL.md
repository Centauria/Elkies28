# E2 zero-sum implementation notes

## task-19: finite zero divisor and genuine entire truncation (`xi-audit`)

Source: `proof/RouteE/ZeroSumDivisor.lean` (module `RouteE.ZeroSumDivisor`).

### Definitions and the removable-singularity convention

- `xiSignedMultiplicity F R ρ` is the integer analytic order of `completedXi F` at `ρ` when `completedXi F ρ = 0 ∧ dist ρ 1 ≤ R`, and is zero otherwise.
- `xiSignedMultiplicity_finite` proves finite support using discreteness of the zero set of the nonzero entire xi function and compactness of the closed ball. Thus `xiZeroSet F R` is a genuine `Finset ℂ`, with the exact membership theorem `xiZeroSet_spec`.
- `xiMultiplicity F ρ = analyticOrderNatAt (completedXi F) ρ` and
  `zeroDivisorFactor F ρ s = ((1 - ρ) / (s - ρ)) ^ xiMultiplicity F ρ`.
- `xiFactorizedRational F R = ∏ᶠ ρ, (· - ρ) ^ xiSignedMultiplicity F R ρ`.
- The actual truncation is
  `truncatedXi F R = (xiFactorizedRational F R 1 / completedXi F 1) • toMeromorphicNFOn ((xiFactorizedRational F R)⁻¹ • completedXi F) Set.univ`.
  The normal-form step is essential: the naive quotient has value zero at a cancelled zero because of Lean's zero-division convention, so it cannot itself be the required entire extension.

### Proved interface

`truncatedXi_differentiable` proves genuine entirety. The signed factorized-rational order exactly cancels the analytic order of xi; the meromorphic order of the raw quotient is therefore nonnegative, and conversion to normal form gives an analytic function. In the open ball `dist s 1 < R`, the order is exactly zero, which proves `truncatedXi_ne_zero`.

Off the finite zero set, `truncatedXi_apply_of_notMem` gives

```
truncatedXi F R s = completedXi F s / completedXi F 1 *
  ∏ ρ ∈ xiZeroSet F R, zeroDivisorFactor F ρ s.
```

`truncatedXi_norm_apply_of_notMem` is the corresponding norm identity for maximum-modulus estimates. `truncatedXi_one` proves the normalization `truncatedXi F R 1 = 1`.

The finite logarithmic-derivative identity is

```
logDeriv (truncatedXi F R) s = logDeriv (completedXi F) s -
  ∑ ρ ∈ xiZeroSet F R, (xiMultiplicity F ρ : ℂ) / (s - ρ)
```

when `completedXi F s ≠ 0` (`logDeriv_truncatedXi`).

### ERH reflection and the central parity issue

`truncatedXi_reflection` assumes only `CompletedXiERH F`. Its proof does not assert reflection of each naive factor separately. Instead:

1. The xi functional equation preserves analytic multiplicity under `ρ ↦ 1 - ρ`.
2. ERH puts every zero on `Re ρ = 1/2`, so the closed ball and finite zero set are invariant under reflection.
3. A general local-factor argument for a nonzero even entire function proves that its order at the symmetry center is even. Applied to `centeredXi`, this shows that `xiMultiplicity F (1/2)` is even.
4. A `ZMod 2` involution argument on the finite zero set proves that the total truncated multiplicity is even. The fixed-point case is exactly the central parity from step 3.
5. Reindexing the denominator product by reflection therefore removes the apparent `(-1)^N` sign. The naive formulas agree on `Re s > 1`, and analytic continuation gives the identity for every complex `s`.

Consequently `truncatedXi_deriv_half` gives `deriv (truncatedXi F R) (1/2) = 0`, and `logDeriv_truncatedXi_half` gives the corresponding logarithmic-derivative identity. `truncatedXi_half_ne_zero` supplies nonvanishing at `1/2` under the explicit geometric hypothesis `1/2 < R`.

### Verification

- `LEAN_NUM_THREADS=2 lake env lean proof/RouteE/ZeroSumDivisor.lean` exits successfully.
- No `sorry`, `admit`, or `native_decide` occurs in the source.
- Every public declaration has a printed signature and is covered by `assert_axioms_only`; all 18 declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## task-20: center-at-1 limit, positivity, and three-point inequality (`pl-audit`)

Sources: `proof/RouteE/ZeroSumEstimates.lean` and `proof/RouteE/ZeroSumLimit.lean`.

### Generic analytic estimates

`ZeroSumEstimates.lean` is independent of completed xi. It obtains a normalized logarithm on a ball by exactness of the holomorphic logarithmic-derivative form (`DifferentiableOn.isExactOn_ball`), rather than trying to prove that an arbitrarily chosen continuous logarithm is holomorphic. Borel–Carathéodory, Cauchy's estimate, and Schwarz's lemma then yield

```
‖logDeriv H s‖ ≤ 96 * A * dist s (1 / 2) / R ^ 2
```

under the explicit hypotheses of `norm_logDeriv_le_of_norm_le_exp`. The hypotheses include `2 < R`, entirety, normalization at `1`, nonvanishing on the inner ball, the exponential modulus bound, and vanishing of the logarithmic derivative at `1/2`. `tendsto_logDeriv_of_tendsto` turns `A R / R^2 → 0` into pointwise convergence to zero.

### Growth and the finite-zero limit

On `dist s 1 = 2 * R`, every finite divisor factor has norm at most one. Maximum modulus transports the resulting `xi_orderOneBound` estimate to the inner ball. With the explicit

```
xiTruncationLogBound F R =
  Real.log (xiTruncationConst F) + (1 + 2 * R) ^ (3 / 2) + 1,
```

`tendsto_xiTruncationLogBound_div_sq` proves the required `A R / R^2 → 0`. Combining this with `logDeriv_truncatedXi` gives the main acceptance theorem, with no paired-zero representation hypothesis:

```
theorem tendsto_xiZeroPartialSum (hERH : CompletedXiERH F) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    Tendsto (fun R : ℝ ↦ xiZeroPartialSum F R s) atTop (𝓝 (xiLogDeriv F s))
```

The more general `tendsto_xiZeroPartialSum_of_ne_zero` assumes only `completedXi F s ≠ 0` at the evaluation point.

### X and Y positivity

ERH puts every zero at real part `1/2`, so every finite summand has nonnegative real part in the open right half-plane. Taking the real-part limit proves `xiLogDeriv_re_nonneg_of_ERH`; `xiLogDeriv_re_nonneg_of_ERH_on` is the closed-half-plane version needed by the PL interface, and `xiLogDerivReal_nonneg_of_ERH` is the real-axis form.

For `Y`, the two sums are extended to the same finite union of zero sets. Terms added to either sum vanish because analytic order is zero at a nonzero point. The entire completed quotient gives `xiMultiplicity K ρ ≤ xiMultiplicity H ρ` via `analyticOrderNatAt_completedXi_le`; hence each difference term is nonnegative. The main interfaces are

```
xiLogDeriv_sub_re_nonneg_of_ERH B hB hB0 hfac hERHK hERHH hs
xiLogDeriv_sub_re_nonneg_of_ERH_on B hB hB0 hfac hERHK hERHH hb hs
xiLogDerivReal_sub_nonneg_of_ERH B hB hB0 hfac hERHK hERHH hσ
```

where `hfac` is the completed identity `completedXi H s = completedXi K s * B s` on `1 < s.re`. For the generation quotient, the following wrappers instead accept `hP : P_H = P_K * L` and the completed-gamma identity `hgamma` directly:

```
xiLogDeriv_sub_re_nonneg_of_P_of_ERH L B hB hB0 hP hgamma hERHK hERHH hs
xiLogDeriv_sub_re_nonneg_of_P_of_ERH_on L B hB hB0 hP hgamma hERHK hERHH hb hs
xiLogDerivReal_sub_nonneg_of_P_of_ERH L B hB hB0 hP hgamma hERHK hERHH hσ
```

### Three-point limit

The finite real sums first satisfy `threePoint_xiZeroPartialSumReal`. The proof scales each term by `x` before applying `threePoint_zero_gap`; this is essential because the gap applies to `x^2 / (x^2 + γ^2)`, not directly to `x / (x^2 + γ^2)`. `le_of_tendsto_of_tendsto` then preserves the inequality under the three real-axis limits:

```
theorem threePoint_xiLogDerivReal_of_ERH (hERH : CompletedXiERH F) :
    xiLogDerivReal F 1 ≤ (45 / 32) * xiLogDerivReal F (11 / 10) -
      (11 / 32) * xiLogDerivReal F (3 / 2)
```

### Verification and remaining hypotheses

- `LEAN_NUM_THREADS=2 lake env lean proof/RouteE/ZeroSumEstimates.lean` exits successfully.
- `LEAN_NUM_THREADS=2 lake env lean proof/RouteE/ZeroSumLimit.lean` exits successfully.
- No `sorry`, `admit`, `native_decide`, or new axioms occurs in either source.
- `assert_axioms_only` covers all 7 declarations in `ZeroSumEstimates` and all 45 in `ZeroSumLimit`; every one uses only `propext`, `Classical.choice`, and `Quot.sound`.
- The actual zero-sum results require only the explicitly stated `CompletedXiERH` hypotheses. The `Y` results additionally require the entire nonzero quotient and its completed (or `P` plus gamma) factorization. No `PairedZeroLogDerivRepresentation` or summability hypothesis remains in this chain.
- This closes the zero-sum/positivity/three-point portion of E2, not the separate Dirichlet-series identity, Q analyticity/tail bridge, or the ERH port itself.

## task-24: hB0-free Y positivity and the entire quotient (`pl-audit`)

Sources: `proof/RouteE/ZeroSumLimit.lean` and `proof/RouteE/EntireQuotient.lean`.

### Multiplicity comparison without global nonvanishing

The older `Y` wrappers are retained for compatibility, but the new primed wrappers do not assume `B s ≠ 0`. Instead, `analyticOrderNatAt_completedXi_le_of_differentiable` applies the `ℕ∞` order comparison, converts with `ENat.toNat_le_toNat`, and supplies the required finiteness from `completedXi_analyticOrderAt_ne_top`. The resulting interfaces are

```
xiLogDeriv_sub_re_nonneg_of_ERH' B hB hfac hERHK hERHH hs
xiLogDeriv_sub_re_nonneg_of_ERH_on' B hB hfac hERHK hERHH hb hs
xiLogDerivReal_sub_nonneg_of_ERH' B hB hfac hERHK hERHH hσ
xiLogDeriv_sub_re_nonneg_of_P_of_ERH' L B hB hP hgamma hERHK hERHH hs
xiLogDeriv_sub_re_nonneg_of_P_of_ERH_on' L B hB hP hgamma hERHK hERHH hb hs
xiLogDerivReal_sub_nonneg_of_P_of_ERH' L B hB hP hgamma hERHK hERHH hσ
```

Thus zeros of the actual Hecke factor on the critical line cause no difficulty.

### Generic entire quotient

`rawEntireQuotient K H L s = (zetaGammaFactor H s * L s) / zetaGammaFactor K s`. On `Re s > 0`, the gamma factors are nonvanishing and `rawEntireQuotient_hgamma` holds. If `P_H = P_K * L`, analytic continuation from `Re s > 1` proves `completedXi_eq_mul_rawEntireQuotient_of_pos` throughout the right half-plane.

The completed-xi reflection identity gives `rawEntireQuotient_reflection` on `0 < Re s < 1`. Its proof removes a possible zero of `completedXi K` by using isolated zeros and a punctured-neighborhood limit; it does not assume that the raw quotient or `L` is nonzero. The definition

```
entireQuotient K H L s =
  if 0 < s.re then rawEntireQuotient K H L s else rawEntireQuotient K H L (1 - s)
```

therefore patches two locally equal holomorphic functions. `differentiable_entireQuotient` proves entirety, while `completedXi_eq_mul_entireQuotient_of_pos` and `zetaGammaFactor_mul_entireQuotient_of_pos` provide the two right-half-plane identities. Finally,

```
entireQuotient_ne_zero_of_ERH L hL hP hERHK hERHH hs
```

proves nonvanishing for `Re s > 1/2`: vanishing of the quotient would force `completedXi H s = 0`, contrary to ERH for `H`. The proof does not require nonvanishing of `L`.

### Explicit quadratic raw formula

For a `QuadraticObstruction`, `rawQuadraticEntireQuotient` is exactly

```
(|discr K| : ℂ) ^ (s / 2) * Gammaℝ s ^ 3 * entireRayHeckeL K O.χ s.
```

`rawEntireQuotient_eq_rawQuadraticEntireQuotient` and `entireQuotient_eq_rawQuadraticEntireQuotient` identify this with the generic gamma quotient on `Re s > 0`. The proof uses total reality, `[H:K] = 2`, and `discr_eq_sq`; `Complex.natCast_mul_natCast_cpow` handles the positive discriminant bases without a general complex-cpow branch assumption.

### Verification

- `ZeroSumEstimates.olean`, `ZeroSumLimit.olean`, and `EntireQuotient.olean` were explicitly rebuilt with `lake env lean -o` in dependency order.
- The local algebra instance in `EntireQuotient` has the unique name `entireQuotientAlgebraKΩ`, avoiding the autogenerated-instance collision when `GenerationTheorem` and `EntireQuotient` are imported together.
- After that rebuild, `LEAN_NUM_THREADS=2 lake env lean proof/RouteE/DirichletBridge.lean` succeeds; in particular `k28GenerationAnalyticInput_of_entireQuotient` uses only `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorry`, `admit`, or `native_decide` occurs. All public declarations in the two implementation files are covered by `assert_axioms_only` and use only the same three standard axioms.
