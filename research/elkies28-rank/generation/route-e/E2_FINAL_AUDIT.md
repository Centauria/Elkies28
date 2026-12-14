# Route E — E2 final audit (generation chain to ordinary mod-two surjectivity)

**Auditor:** route-audit (independent subagent)
**Date:** 2026-12-15
**Repository / branch:** `D:\Spaces\Lean\Elkies28-line2`, `local/k28-erh-generation`, HEAD `20707a2d`
**Scope:** read-only audit of `proof/RouteE` (no `lake build`; no `proof/` edits). Evidence is the Lean source plus the existing logs in `research/elkies28-rank/generation/route-e/` (`compile-FinalGeneration.log`, `compile-GenerationSurjectivity.log`, `rebuild-*.log`, `E2_audit_check.log`, `E3_audit_check.log`), olean/mtime checks, and `k28rank-resume4.log`.

**Verdict:** the conditional E2 chain is closed as claimed. `twoSpan_smallPrimeClasses_501264_of_ERH` and `hgen_of_ERH` have exactly the three stated ERH hypotheses; `k28GenerationAnalyticInput_of_entireQuotient` needs nothing beyond them (plus `O.real_chi`, which is proved). Every `GenerationAnalyticInput` field is proved; normalization has no factor-of-2, `logD`, or sign error; the arithmetic ends at `708`; E3→E4 transport matches definitionally; no forbidden token, `sorry`, or extra axiom occurs. Three items remain outside E2 (E0 landing, root `K28OrdinaryRankGeneration` build, line1 non-scalar `OrdinaryPiOn 0 133640` aggregate); see §6.

## 1. External hypotheses and `GenerationAnalyticInput`

### 1.1 The two final generation theorems

- `Elkies28.RouteE.twoSpan_smallPrimeClasses_501264_of_ERH` — `proof/RouteE/FinalGeneration.lean:52-62`. Hypotheses at lines 53-56 are exactly:
  `hK : CompletedXiERH K28Cubic.K`, `hQ : CompletedXiERH ℚ`, `hH : ∀ O : QuadraticObstruction 501264, CompletedXiERH (K28Backward.classQuadraticH O.κ)`.
  Body lines 59-62 apply `twoSpan_smallPrimeClasses_501264_of_analytic` and construct each `K28GenerationAnalyticInput O` by
  `k28GenerationAnalyticInput_of_entireQuotient O (by norm_num) hK (hH O) hQ O.real_chi`.
- `Elkies28.RouteE.hgen_of_ERH` — `proof/RouteE/FinalGeneration.lean:66-75`. Same three hypotheses (lines 67-70); body lines 74-75 call `hgen_of_allSmallPrimeCover_and_twoSpan` (`FinalGeneration.lean:31-37`), which passes the proved `_root_.RouteE.Coverage.allSmallPrimeCover` (`proof/RouteE/Coverage/AllSmallPrimes.lean:177-180`) as coverage. No coverage hypothesis remains.
- `hgen_of_allSmallPrimeCover_and_twoSpan` (`FinalGeneration.lean:31-37`) and `hgen_of_analytic` (`FinalGeneration.lean:41-47`) only have the scalar two-span hypothesis (resp. `hcore`), and both compile (see §5).
- `CompletedXiERH F` is the genuine completed-xi ERH statement: `∀ {s}, 1/2 < s.re → completedXi F s ≠ 0` (`proof/RouteE/ZeroPositivity.lean:27-28`), where `completedXi` is defined from the theta pair and proved equal to the completed Dedekind xi normalization (`proof/RouteE/CompletedXi.lean:36`, `:100`, `:125`).

### 1.2 The analytic-input constructor

- `Elkies28.RouteE.k28GenerationAnalyticInput_of_entireQuotient` — `proof/RouteE/DirichletBridge.lean:976-994`:
  arguments are `(O : QuadraticObstruction T) (hT : 0 < T) (hERHK) (hERHH) (hERHQ) (hreal : ∀ v, (O.χ v.asIdeal).im = 0)`; return type is `K28GenerationAnalyticInput O` = `GenerationAnalyticInput T k28LogDiscriminant (fieldQ (classQuadraticH O.κ)) rationalQ` (`proof/RouteE/GenerationTheorem.lean:498-500`). It calls `k28GenerationAnalyticInput_of_ERH` (`DirichletBridge.lean:885-972`) with `B := entireQuotient K H L`, `L := New.entireRayHeckeL K O.χ`; differentiability of `B` is `differentiable_entireQuotient` (`proof/RouteE/EntireQuotient.lean:200-225`) and the gamma identity is `zetaGammaFactor_mul_entireQuotient_of_pos` (`EntireQuotient.lean:237-242`). No other hypothesis is used.
- `hreal` is not external: `FinalGeneration.lean:62` supplies `O.real_chi`, proved at `proof/RouteE/QuadraticObstruction.lean:100-114` from `O.prime_eq_class` and `O.sq`.
- `hT` is `0 < 501264`, discharged by `norm_num` (`FinalGeneration.lean:61`).

### 1.3 Every `GenerationAnalyticInput` field discharged

Fields are `proof/RouteE/GenerationTheorem.lean:447-460`; the constructor's field proofs are `DirichletBridge.lean:928-972`.

| Field | Value / proof | Reference |
|---|---|---|
| `X` | `xiLogDerivReal K28Cubic.K 1` | `DirichletBridge.lean:928` |
| `Y` | `xiLogDerivReal (classQuadraticH O.κ) 1 - xiLogDerivReal K28Cubic.K 1` | `DirichletBridge.lean:929-930` |
| `S_one` | `xiLogDerivReal (classQuadraticH O.κ) 1` (regular value at 1, not `S … 1`) | `DirichletBridge.lean:931`; `CompletedXi.lean:64` |
| `X_nonneg` | `xiLogDeriv_re_nonneg_of_ERH K hERHK` at `s=1` | `DirichletBridge.lean:909-910`; `ZeroSumLimit.lean:310-314` |
| `Y_nonneg` | `xiLogDeriv_sub_re_nonneg_of_P_of_ERH'` with `L`, `B`, `hP`, `hgamma`, `hERHK`, `hERHH` at `s=1` | `DirichletBridge.lean:911-915`; `ZeroSumLimit.lean:491-502` |
| `qH_nonneg` | `fieldQ_nonneg` (unconditional `tsum_nonneg`) | `DirichletBridge.lean:934`; `GenerationTheorem.lean:63-65` |
| `qH_le_six` | `fieldQ_le_six_rationalQ` with `classQuadraticH_finrank` and summability at `3/2` | `DirichletBridge.lean:940-942`; `GenerationTheorem.lean:154-160`; `DirichletBridge.lean:719-725`, `:95-115` |
| `rational_nonneg` | `xiLogDeriv_re_nonneg_of_ERH ℚ hERHQ` at `3/2`, rewritten by `rational_xiLogDerivReal_eq` to `P0+g-rationalQ` | `DirichletBridge.lean:943-946`, `:735-746` |
| `threePoint` | `threePoint_xiLogDerivReal_of_ERH H hERHH`, rewritten at `11/10`, `3/2` by `xiLogDerivReal_eq_S` | `DirichletBridge.lean:947-950`, `:482-489`; `ZeroSumLimit.lean:601-606` |
| `sum_eq` | `xiLogDerivReal_add_sub` (definitional arithmetic) | `DirichletBridge.lean:938`; `ZeroPositivity.lean:324-328` |
| `pl_at_one` | `pl_at_one_of_halfPlane` with all 8 hypotheses discharged | `DirichletBridge.lean:951-972`; `GenerationTheorem.lean:416-439` (see §3.3) |

Every referenced helper is covered by a three-axiom audit (local `assert_axioms_only`, or the top-level closures in `FinalGeneration` / `E2_audit_check`).

## 2. Normalization, `logD`, signs

- `S` is `logD + 6 * g σ + P0 σ - q σ` (`GenerationTheorem.lean:51-52`), with `g σ = ψ(σ/2)/2 - log π / 2` and `P0 σ = 1/σ + 1/(σ-1)` (`ExplicitConstants.lean:20`, `:26`).
- `xiLogDerivReal_eq_dirichlet`: `xiLogDerivReal F σ = fieldLogDiscriminant F / 2 + finrank ℚ F * g σ + P0 σ - fieldQ F σ` for `1 < σ` (`DirichletBridge.lean:425-455`). `fieldLogDiscriminant F = Real.log (|discr F|)` (`DirichletBridge.lean:178-179`).
- `xiLogDerivReal_eq_S`: degree `6` and `fieldLogDiscriminant F = 2 * logD` give `xiLogDerivReal F σ = S logD (fieldQ F) σ` (`DirichletBridge.lean:482-489`).
- Base field: `k28LogDiscriminant := Real.log (K28Cubic.Dfield : ℝ)` (`GenerationTheorem.lean:486`); `k28_fieldLogDiscriminant : fieldLogDiscriminant K = k28LogDiscriminant` (`DirichletBridge.lean:679-683`), using `Dfield_eq_numberField_discr` (`proof/K28MaximalClosure.lean:140-145`) and `Dfield > 0` (`K28Cubic.lean:61-62`).
- Quadratic field: `classQuadraticH_fieldLogDiscriminant : fieldLogDiscriminant H = 2 * k28LogDiscriminant` (`DirichletBridge.lean:686-716`), derived from `O.discr_eq_sq` (`QuadraticObstruction.lean:39-40`) and `Real.log_pow`; `classQuadraticH_finrank : finrank ℚ H = 6` (`DirichletBridge.lean:719-725`).
- **Factor-of-2 check (K vs H):** `xi_K = (logD)/2 + 3g + P0 - q_K` and `xi_H = logD + 6g + P0 - q_H`; hence `2ξ_K - ξ_H = P0 + q_H - 2q_K`. This is exactly the identity `hdifference` used in `qCayley_xi_eq_rayDifference` (`DirichletBridge.lean:637-642`). The two missing terms cancel because both `finrank` and `fieldLogDiscriminant` double; no factor-of-2 or `logD` mismatch.
- `qCayley` is `(1 - B² - B(x-y))/((a+x)(a+y))` (`CayleyHalfPlane.lean:106-107`). With `B=(σ-1)/σ`, `x=xi_K`, `y=xi_H-xi_K`, `B` times the pole term gives `1-B²` (`CayleyHalfPlane.lean:47-50`), so the numerator is `B*(2q_K-q_H) = B*(q_K-q_χ)`, matching `qCayley_xi_eq_rayDifference` (`DirichletBridge.lean:609-676`) and the tail signs in `k28_abs_rayDifferenceQ_le` (`GenerationTheorem.lean:187-222`). No sign error found.
- `qH = fieldQ H` and `qQ = rationalQ` (`GenerationTheorem.lean:498-500`); `fieldQ ℚ = rationalQ` is proved in `rational_xiLogDerivReal_eq` (`DirichletBridge.lean:735-746`).
- `S_one` is the regular value `xiLogDerivReal H 1`; `S logD qH 1` is never evaluated (poles of `P0` and `qH` at 1). `threePoint` (`GenerationTheorem.lean:456-457`) correctly puts `S_one` on the left and `S(11/10)`, `S(3/2)` on the right. No mismatch.

## 3. Inequalities, three-point, and PL at `s=1`

### 3.1 Dirichlet-region estimates

- `S_eleven_tenths_lt`: `S logD q (11/10) < logD + 5` (`GenerationTheorem.lean:226-231`), using `g_eleven_tenths_lt_neg_one` (`ExplicitConstants.lean:83-88`), `P0_eleven_tenths_lt` (`ExplicitConstants.lean:63-64`, `P0(11/10) < 11`), and `0 ≤ q(11/10)`. Arithmetic: `logD + 6(-1) + 11 - 0 = logD + 5`.
- `S_three_halves_lower`: `logD - 40/3 ≤ S logD qH (3/2)` (`GenerationTheorem.lean:235-242`), using `P0(3/2) = 8/3` (line 239), `qH(3/2) ≤ 6 qQ(3/2)` (`GenerationTheorem.lean:236`), and `0 ≤ P0(3/2)+g(3/2)-qQ(3/2)` (`:237`). This gives `g-qQ ≥ -8/3`, hence `S ≥ logD + 6(-8/3) + 8/3 = logD - 40/3`. Correct.

### 3.2 Three-point `(45/32, -11/32)`

- `threePoint_xiLogDerivReal_of_ERH` (`ZeroSumLimit.lean:601-606`) gives
  `xiLogDerivReal F 1 ≤ (45/32) * xiLogDerivReal F (11/10) - (11/32) * xiLogDerivReal F (3/2)`
  for any `CompletedXiERH F`.
- Its source is the finite zero-sum inequality `threePoint_xiZeroPartialSumReal` (`ZeroSumLimit.lean:77-110`), obtained from the limit `threePoint_xiLogDeriv_re_of_ERH` (`ZeroSumLimit.lean:585-598`) and the exact pointwise gap `threePoint_zero_gap` (`proof/RouteE/ThreePointConcavity.lean:15-30`). Constants check: with `A(x)=x·L(1/2+x)`, `threePoint_zero_gap` gives `A(3/5) - (64/75)A(1/2) - (11/75)A(1) ≥ 0`; substituting `A(1/2)=L(1)/2`, `A(3/5)=(3/5)L(11/10)`, `A(1)=L(3/2)` and multiplying by `75/32` gives the displayed `45/32`, `-11/32` inequality. Correct.
- `DirichletBridge.lean:947-950` instantiates `F = classQuadraticH O.κ` with `hERHH` and rewrites `11/10` and `3/2` via `hS` (`xiLogDerivReal_eq_S`, `DirichletBridge.lean:899-904`, `:482-489`). The left side is `S_one` definitionally. Correct.

### 3.3 `S_one_lt_350`, `sqrt_lt_708`, and `T = 501264`

- `GenerationAnalyticInput.S_one_lt_350` (`GenerationTheorem.lean:468-473`) applies the top-level `Elkies28.RouteE.S_one_lt_350` (`ExplicitConstants.lean:91-97`) with `S_eleven_tenths_lt`, `S_three_halves_lower`, `A.threePoint`, and `hlogD`. Numerically `(45/32)(317+5) - (11/32)(317-40/3) ≈ 348.427 < 350`. Correct.
- `k28LogDiscriminant_lt_317` (`GenerationTheorem.lean:489-493`) uses `K28BDFConstantCertificate.log_K28_discriminant_upper` (`proof/K28BDFConstantCertificate.lean:150-155`), `log Dfield < 395725724441/1250000000 ≈ 316.58058 < 317`.
- `GenerationAnalyticInput.sqrt_lt_708` (`GenerationTheorem.lean:477-481`) calls `Elkies28.RouteE.sqrt_lt_708` (`ExplicitConstants.lean:102-129`) with `X+Y = S_one < 350` (`rw [A.sum_eq]`).
  Arithmetic: `(1/175 + 2/175²) * 350² = 700 + 8 = 708`; `(175+X)(175+Y) ≤ (175+(X+Y)/2)² < 350²` by AM-GM and `X,Y ≥ 0, X+Y < 350`. Strict `< 708` follows. Correct.
- `no_quadraticObstruction_501264` (`GenerationTheorem.lean:513-523`) rewrites `Real.sqrt 501264 = Real.sqrt (708²) = 708` and derives `False` from `708 < 708`. `708² = 501264` verified.
- `T = 501264` flows through `twoSpan_smallPrimeClasses_501264_of_analytic` (`GenerationTheorem.lean:527-534`) and `K28GenerationAnalyticInput`; `K28GenerationAnalyticInput O` is exactly `GenerationAnalyticInput 501264 k28LogDiscriminant (fieldQ H) rationalQ` after substitution (`GenerationTheorem.lean:498-500`, `FinalGeneration.lean:32-33`, `:57-58`).

### 3.4 `pl_at_one_of_halfPlane` discharge (`DirichletBridge.lean:951-972`)

`pl_at_one_of_halfPlane` (`GenerationTheorem.lean:416-439`) is invoked at `DirichletBridge.lean:951-956` with
`B s = (s-1)/s`, `Xf s = xiLogDeriv K s`, `Yf s = xiLogDeriv H s - xiLogDeriv K s`, `T`, `X = xiLogDerivReal K 1`, `Y = xiLogDerivReal H 1 - xiLogDerivReal K 1`.
All hypotheses are discharged:

| Argument | Discharge | Reference |
|---|---|---|
| `hB1 : B 1 = 0` | `by norm_num` (`(1-1)/1 = 0`) | `DirichletBridge.lean:956` |
| `hX1` | `xiLogDeriv_ofReal_eq_cast K 1` | `DirichletBridge.lean:916-917`, `:728-732` |
| `hY1` | `xiLogDeriv_ofReal_eq_cast` for `H`, `K`, `push_cast; rfl` | `DirichletBridge.lean:918-926` |
| `hQdiff` | `diffContOnCl_qCayley_xi_of_ERH` (`DirichletBridge.lean:797-817`), using `differentiableAt_qCayley_xi_of_ERH` (`:762-793`) and `differentiableAt_xiLogDeriv_of_ERH` (`:750-759`); `hY` from `xiLogDeriv_sub_re_nonneg_of_P_of_ERH'` | `DirichletBridge.lean:957-961` |
| `hB` | `norm_sub_one_div_self_le_one` (`CayleyHalfPlane.lean:32-43`) | `DirichletBridge.lean:962-963` |
| `hXf` | `xiLogDeriv_re_nonneg_of_ERH K hERHK` (`ZeroSumLimit.lean:310-314`) | `DirichletBridge.lean:964-965` |
| `hYf` | `xiLogDeriv_sub_re_nonneg_of_P_of_ERH'` (`ZeroSumLimit.lean:491-502`) | `DirichletBridge.lean:966-969` |
| `hreal` | `k28_isBoundedUnder_exp_mul_qCayley_ray` (`DirichletBridge.lean:821-878`) | `DirichletBridge.lean:970-972` |

The chain from `hreal` to `pl_at_one` is: `k28_isBoundedUnder_exp_mul_qCayley_ray` uses `isBoundedUnder_exp_mul_of_tail_two` (`GenerationTheorem.lean:293-321`), `k28_norm_qCayley_ray_tail_le` (`:267-289`), `k28_abs_rayDifferenceQ_le` (`:187-222`), `norm_qCayley_le_abs_of_eq` (`:246-262`), `qCayley_xi_eq_rayDifference` (`DirichletBridge.lean:609-676`), and `O.vonMangoldt_eq`; it is uniform in `b ∈ (1/2,1)` because `Q` and the `T^(2-σ)` tail bound do not depend on `b`. Then `pl_at_one_of_halfPlane` (`GenerationTheorem.lean:416-439`) → `exp_mul_norm_qCayley_at_one` (`:390-411`) → `exp_mul_norm_qCayley_le` (`ExponentialGapQ.lean:16-31`) → `exp_mul_norm_le_of_right_half_plane` (`PhragmenLindelofExponentialGap.lean:24-84`), which calls Mathlib's `PhragmenLindelof.right_half_plane_of_bounded_on_real` at `:81-82`. Correct.

- Note `dirichletQ` uses an unsummed `tsum` in `fieldQ_nonneg` (`GenerationTheorem.lean:56-65`), which is safe (`tsum_nonneg`); actual sums at `3/2`, `2` use `summable_dirichletTerm_fieldQ` / `summable_dirichletTerm_rationalQ` (`DirichletBridge.lean:95-99`, `:109-115`), requiring only `1 < σ`.

## 4. E3 → E4 transport

- E3 coverage theorem: `RouteE.Coverage.allSmallPrimeCover` (`proof/RouteE/Coverage/AllSmallPrimes.lean:177-180`):
  `∀ v : HeightOneSpectrum (𝓞 K28Cubic.K), v.asIdeal.absNorm < 501264 → v.asIdeal.absNorm.Prime → ∃ j : Fin 92638, ordinaryClass j = ordinaryClassOfPrime v`.
  Cutoff is strict `< 501264` and the prime-norm hypothesis is `v.asIdeal.absNorm.Prime`, matching both `GenerationSurjectivity.lean:66-71` and `GenerationWiring.lean:27-31`. `AllSmallPrimes.olean` exists (219,920 B, 01:34:56); `E3_audit_check.log` records 3-axiom checks for `covered_allPrimes`, `primeCover_of_prime_lt`, `allSmallPrimeCover`.
- `smallPrimeClasses_subset_range_ordinaryClass_of_cover` (`GenerationSurjectivity.lean:34-46`) proves
  `Additive.ofMul '' K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K 501264 ⊆ Set.range K28OrdinaryPresentation.ordinaryClass`.
  `primeNormSmallPrimeClasses` is `v.classGroupMk` for `N v < T ∧ Prime (N v)` (`proof/K28CubicCoverage.lean:24-27`), so the subset statement matches E3 exactly.
- `twoSpan_range_ordinaryClass_eq_top_of_twoSpan_primeNorm` (`GenerationSurjectivity.lean:50-62`) and `twoSpan_eq_top_of_subset` (`:25-30`) transport the prime-norm two-span to `Set.range ordinaryClass`.
- `hgen_of_cover_and_analytic` (`GenerationSurjectivity.lean:66-83`): (i) rewrites `BDFExact.smallPrimeClasses` to `primeNormSmallPrimeClasses` using `OrdinaryGeneration.k28_twoSpan_smallPrimeClasses_eq_primeNorm 501264` (`proof/OrdinaryMinkowskiGeneration.lean:106-111`); (ii) applies `K28OrdinarySemanticCompat.produced_surjective_ordinaryPiModTwo_iff_twoSpan` (`proof/K28OrdinarySemanticCompat.lean:296-302`, whose right side is `F2Duality.twoSpan … (Set.range K28OrdinaryPresentation.ordinaryClass) = ⊤`). Exact match.
- `ordinaryClass` is `fun j => Additive.ofMul (ordinaryPrime j).classGroupMk` (`proof/K28OrdinaryPresentation.lean:30-34`). `ordinaryClassOfPrime` has two aliases with the same body `Additive.ofMul v.classGroupMk`: `proof/RouteE/PrimeIdealRootBridge.lean:25-26` and `proof/K28OrdinarySemanticCompat.lean:31-33`. E3's `allSmallPrimeCover` produces the former; `GenerationSurjectivity` expects the latter (`:39`, `:55`, `:71`); they are definitionally equal, and `FinalGeneration.lean:37` passes `allSmallPrimeCover` directly to `hgen_of_cover_and_analytic`, which compiled exit 0. No mismatch.
- `FinalRank.lean:23-28` and `:32-40` plug `hgen_of_analytic` / `hgen_of_ERH` into `K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective` (`proof/K28OrdinaryRankGeneration.lean:133-140`), which uses `K28LocalizedFiveEndpoint.rank_elkies28_of_rows_and_zero_evaluationKernel` (`proof/K28LocalizedFiveEndpoint.lean:48-55`) and `characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective` (`K28OrdinaryRankGeneration.lean:45`). `GenerationWiring.lean:25-38` is the same wiring with explicit `hrows`; `FullData.A i` and `FullData.A.row i` are definitionally the same row (`proof/K28OrdinarySemanticCompat.lean:306-316`; `E4_WIRING.md:45-46`).

## 5. Forbidden-token and axiom audit

- Recursive word-boundary grep over `proof/RouteE/**/*.lean` for `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern` returns **one** match, and it is a doc-comment sentence: `proof/RouteE/Coverage/PrimeCompleteness.lean:19` ("No `native_decide`, no `sorry`, only `decide +kernel` block checks."). There is no declaration-level use of any of these tokens.
- Broad substring matches are exclusively the audit infrastructure: `K28Audit.AxiomCheck` imports, `assert_axioms_only`, and `#print axioms`. `assert_axioms_only` permits only `[propext, Classical.choice, Quot.sound]` (`proof/K28Audit/AxiomCheck.lean:14-26`).
- Log evidence: `compile-FinalGeneration.log` lists all four declarations and four `axioms ok` lines (3-axiom); `compile-GenerationSurjectivity.log` lists all four and four `axioms ok` lines; `rebuild-GenerationTheorem.log`, `rebuild-DirichletBridge.log`, `rebuild-EntireQuotient.log`, `rebuild-QuadraticObstruction.log`, `rebuild-ERHCompletedBridge.log` all show `axioms ok` and no errors; `E2_audit_check.log` records 12 key E2/E0 bridge theorems as 3-axiom; `E3_audit_check.log` records the three coverage theorems as 3-axiom. No `sorry`/`admit`/extra axiom in the audited closures.

## 6. Residual gaps (adversarial)

E2 itself has **no** remaining mathematical hypothesis beyond `CompletedXiERH` for `K28Cubic.K`, `ℚ`, and `classQuadraticH O.κ`. The only remaining Route E inputs are:

1. **E0 entire ERH witnesses.** `proof/RouteE/OAIERH.lean` (untracked) is prepared to turn `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` into `EntireERHWitness F` (`:30-34`) and then `CompletedXiERH` (`:37-49`), yielding `hgen_routeE_unconditional` (`:62-67`). It does **not** currently build in-tree: `proof/OAI/` does not exist, `OAIERH.lean` is not registered in `lakefile.toml` (no `OAI` entry), and the scratch port was still at 1057/1080 oleans with `Main` unverified (`PROGRESS.md:560-565`). The E0→E2 bridge itself (`CompletedXiERH_of_entireWitness`, `P_ne_zero_of_entire_erh_witness`) is proved and 3-axiom audited (`ERHCompletedBridge.lean:113-136`; `ERHZeroFreeBridge.lean:45-61`). **Flag:** `FinalGeneration.lean:13` says the ERH hypotheses "are discharged in `RouteE.OAIERH`"; that is forward-looking and false in the current tree.
2. **Root `K28OrdinaryRankGeneration` build.** `K28OrdinaryRankGeneration.olean`, `RouteE/FinalRank.olean`, and `RouteE/GenerationWiring.olean` were absent at audit time; `k28rank-resume4.log` was at `[22375/22387]`, still building `EvenShards`. `FinalRank.lean` and `GenerationWiring.lean` are in `lakefile.toml` (`:37-39`) but cannot be compiled until the root olean lands. (`RouteE.Coverage.AllSmallPrimes.olean` does exist; a formal `lake build` trace for it may still be pending, but `FinalGeneration` already compiled against it.)
3. **Complete ordinary row relations `hrows` from line1.** `FinalRank.lean:24,33` and `GenerationWiring.lean:26` take `hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0` as an explicit hypothesis. On this branch `proof/NonScalar` and `K28OrdinaryAggregateBridge.lean` are absent; line1's `proof/K28OrdinaryAggregateBridge.lean:30-35` derives `hrows` from `Elkies28.NonScalar.OrdinaryPiOn 0 133640` plus `ordinaryPi_A_allScalarRows`, and `:49-54` combines it with ordinary mod-two surjectivity to conclude rank 28. The prompt's `ordinaryPiOn_0_133640` is the same aggregate/plan name (`PLAN_PHASE2.md:150-154`; `PROGRESS.md:566-569`).

Other adversarial notes (non-gaps):
- `QuadraticObstruction` (`QuadraticObstruction.lean:26-54`) carries fields not needed by the contradiction (`zeroFree`, `unramified`, `small_primes`, `primePowerSum_eq`); this only strengthens the obstruction record. Its construction (`:58-97`) uses the pre-existing `BDFExact.k28_twoSpan_or_quadraticClassCharacter` (`proof/K28BDFQuadraticSelector.lean:96-110`) and is 3-axiom audited (`QuadraticObstruction.lean:116-119`).
- `E4_WIRING.md:130-132` is stale in saying `FinalGeneration` needs lakefile registration: it is registered (`lakefile.toml:49`) and compiled. `FinalGeneration.lean:50-51`'s claim that character real-valuedness and the entire gamma quotient are proved (not hypotheses) is correct: `O.real_chi` (`QuadraticObstruction.lean:100-114`) and `entireQuotient`/`differentiable_entireQuotient` (`EntireQuotient.lean:182-185`, `:200-225`).
- `T = 501264 = 708²`; `k28LogDiscriminant_lt_317` uses the verified rational bound `395725724441/1250000000 < 317`. The `S` estimates are strict where needed (`< logD+5`, `≤` for the lower bound), and `sqrt_lt_708` is strict (`< 708`), so `no_quadraticObstruction` properly contradicts `sqrt T < 708` at `T = 708²`.

**Bottom line:** subject only to (1) landing the E0 `EntireERHWitness`/`CompletedXiERH` witnesses, (2) finishing the root `K28OrdinaryRankGeneration` build so `GenerationWiring`/`FinalRank` compile, and (3) supplying the line1 `OrdinaryPiOn 0 133640` aggregate (plus scalar tail) as `hrows`, the Route E chain to the rank theorem is complete, kernel-checked, and axiom-clean.
