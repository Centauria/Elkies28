# P4 final audit — degree-`d` class-character route to integer generation of `Cl(𝓞 K28)`

**Status: FINAL (2026-12-15 11:00) — PASS; Lean chain closed.**
Auditor: `route-audit` (task-31). Method: independent re-derivation from `P4_PLAN.md` and the Lean
sources; read-only on `proof/`; only this report was written; no `lake build`; single-file
`lake env lean` checks and one temp scratch file for a proposed bridge. `xi-audit` independently
produced `P4_AUDIT_XI.md` (PASS for `CharacterField` + first 4 `IntegralGeneration` declarations);
lead's independent sheet `research/elkies28-rank/generation/route-e/P4_audit_check.lean` compiled
exit 0 (40 key decls 3-axiom).

**Final theorem (exact end type):**

```lean
theorem surjective_ordinaryPi_routeE :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi
```
`proof/RouteE/IntegralGeneration.lean:152-159`; root olean `RouteE/IntegralGeneration.olean`
153,664 B at 10:53:37; all 5 public declarations `[propext, Classical.choice, Quot.sound]`, no
`sorryAx`.

**Verdict.** (1) The P4 scheme is mathematically valid for **every** `d := Nat.card κ.range ≥ 2`
with the constants `175`, `350`, `708`, `501264 = 708²` **unchanged** (the Round-6 `PROGRESS.md`
remark that `708`/`501264` is quadratic-specific is outdated and wrong; `P4_PLAN.md` supersedes it).
(2) The only external hypotheses of `surjective_ordinaryPi_routeE` are: OAI ERH witnesses for
`K28Cubic.K`, for `ℚ`, and for `K28Backward.classQuadraticH κ` for each nontrivial class character
`κ`, plus the E3 cover `RouteE.Coverage.allSmallPrimeCover` and the E3 cubic class-group closure
`K28CubicCoverage.smallPrimeClasses_subset_closure_primeNorm`. No `QuadraticObstruction` fields are
used. (3) No `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`, no hidden
hypothesis, no factor-of-2/`logD`/sign/cutoff mismatch. Residual items are integration-only (§11).

## 0. Final module inventory (all independently re-checked by read-only `lake env lean`)

| File | Lines / bytes / mtime | Root olean | Decls | Axioms |
|---|---|---|---|---|
| `proof/RouteE/CharacterField.lean` | 418 / 19,467 / 10:28:45 | 622,576 B, 10:29:15 | 21 | 3-axiom each; 0 errors, 21 ok |
| `proof/RouteE/CharacterSeries.lean` | 454 / 21,989 / 10:48:03 | 511,528 B, 10:48:31 | 21 | 3-axiom each; 0 errors, 21 ok |
| `proof/RouteE/CharacterAnalytic.lean` | 753 / 36,551 / 10:51:41 | 1,183,736 B, 10:52:10 | 36 in assert block | 3-axiom each; 0 errors, 36 ok |
| `proof/RouteE/IntegralGeneration.lean` | 175 / 7,429 / 10:50:21 | 153,664 B, 10:53:37 | 5 | 3-axiom each; 0 errors, 5 ok |

All four files are new (`git status`: untracked) and `lakefile.toml` adds the four `RouteE.*` globs.
`P4_audit_check.lean` is lead's audit sheet, not part of the proof. Total 83 audited declarations.

## 1. Target and logical route

- Target: `Elkies28.RouteE.surjective_ordinaryPi_routeE : Function.Surjective
  K28OrdinaryPresentation.ordinaryPi`. `ordinaryPi : (Fin 92638 → ℤ) →ₗ[ℤ] Additive (ClassGroup
  (𝓞 K28Cubic.K))` is `∑ j, (proj j).smulRight (ordinaryClass j)` with
  `ordinaryClass j := Additive.ofMul (ordinaryPrime j).classGroupMk` and `ordinaryPrime j := rawPrime
  (FullData.keep j)` (`K28OrdinaryPresentation.lean:30-43`). It maps onto the **genuine** class group,
  not a quotient, so surjectivity is exactly integer generation by the 92,638 retained prime classes.
- Proof chain (`IntegralGeneration.lean`):
  1. `surjective_ordinaryPi_of_forall_classChar` (`:110-117`): if every `κ ≠ 1` killing all retained
     prime classes is impossible, `ordinaryPi` is surjective.
  2. `exists_classChar_of_not_surjective_ordinaryPi` (`:69-106`): `¬ Surjective` gives a proper
     closed subgroup `B := closure(range retained classGroupMk)`, then `C/B` nontrivial finite;
     `New.card_hom_mulQZ` gives `|Hom(C/B, Q/Z)| = |C/B| > 1`; choose `ψ ≠ 1`, `κ := ψ ∘ mk'`.
  3. `hsmall_of_allSmallPrimeCover` (`:121-140`): E3 cover + cubic degree-2/3 closure upgrades
     "κ kills the 92,638 retained primes" to `hsmall : ∀ v : New.FinPlace K28Cubic.K,
     v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1`.
  4. `completedXiERH_classQuadraticH_character_of_oai` (`:143-150`): `H := classQuadraticH κ` has
     `CompletedXiERH H` from OAI for arbitrary `κ` (no `O` needed); OAIERH also supplies ERH for
     `K28Cubic.K` and `ℚ` (`OAIERH.lean:41,45`).
  5. `classCharGenerationAnalyticInput` (`CharacterAnalytic.lean:661-679`) constructs
     `GenerationAnalyticInput 501264 k28LogDiscriminant (classCharacterQStarS κ) rationalQ`;
     `no_classCharacterObstruction_501264` (`:682-696`) derives `False` from `sqrt_lt_708`
     (`GenerationTheorem.lean:477-481`) and `k28LogDiscriminant_lt_317` (`:489-493`).
  6. `surjective_ordinaryPi_routeE` (`:152-159`) combines 1–5.

## 2. Check (1) — field properties for arbitrary `κ`, `d ≥ 2`

All in `CharacterField.lean`, importing the general form of the existing quadratic machinery:

| Property | Declaration (`CharacterField.lean`) | Notes |
|---|---|---|
| `d := Nat.card κ.range`, `d ≥ 2` if `κ ≠ 1` | `classCharacterDegree` `:27`, `classCharacterDegree_ge_two` `:32` | `κ.range` finite; nontrivial subgroup of finite `QZ` group has card ≥ 2 |
| `finrank K H = d` | `finrank_classQuadraticH_eq` `:50-80` | `H := fixedFieldOf (classQuadraticU κ).toSubgroup`; uses `Subgroup.index_ker` and `New.index_ker_abelianLift_comp_artinMap`, generalizing `index_ker_eq_two` (`K28QuadraticDegree.lean:27-54`) |
| `finrank ℚ H = 3d` | `finrank_rat_classQuadraticH` `:82-91` | `finrank ℚ ℚ = 1`, `finrank K = 3` (`K28Cubic.finrank_K`) |
| `|D_H| = |D_K|^d` | `natAbs_discr_classQuadraticH_pow` `:93-103` | `differentIdeal_classQuadraticH = ⊤` (`RouteE/QuadraticDiscriminant.lean:56-71`, arbitrary `κ`) + tower discriminant formula; no `hκ²` needed |
| `fieldLogDiscriminant H = d * k28LogDiscriminant` | `fieldLogDiscriminant_classQuadraticH` `:117-130` | `k28LogDiscriminant = Real.log (K28Cubic.Dfield : ℝ)`; bridge `k28_fieldLogDiscriminant` (`DirichletBridge.lean:679-683`) |
| `H` totally real | `isTotallyReal_classQuadraticH` `:105-115` | arbitrary `κ`; needs `[NumberField.IsTotallyReal K]` (global instance for `K28Cubic.K`) |
| `H` finite-unramified | `classQuadraticH_ramificationIdx_eq_one`, `differentIdeal_classQuadraticH` | `RouteE/QuadraticDiscriminant.lean:41-71` (inertia `≤ ker`) |
| `P H = P K * classCharacterL κ` | `classCharacter_P_factorization` `:188-195` | via `ElkiesQuadraticLandauBridge.P_eq_P_mul_prod_artinHeckeL (classQuadraticU κ)` (`QuadraticLandauBridge.lean:46-80`); local instances `CharacterField.lean:129-149` + `classQuadraticU_isMulCommutative` (`K28QuadraticDegree.lean:95-102`); **instance completeness verified by clean compile** |
| `classCharacterL = ∏_{ψ≠1} artinHeckeL(pullback ψ)` | `classCharacterL` `:159`, `differentiable_classCharacterL` `:178` | product over `classCharNontrivial κ` |
| `(classCharNontrivial κ).card = d - 1` | `card_classCharNontrivial` `:199-215` | via `New.card_hom_mulQZ`, `|G/U| = finrank K H = d` |
| Ray dictionary: modulus `⊤`, `classCharRay` nonprincipal, `‖χ(I)‖ ≤ 1`, `artinHeckeL(pullback ψ) = entireRayHeckeL(classCharRay κ ψ)` | `classCharRayMod_eq_top` `:280`, `classCharRay_nonprincipal` `:296`, `norm_classCharRay_le_one` `:306`, `artinHeckeL_pullback_eq_entireRayHeckeL` `:314` | built on `QZChar.exists_rayClassChar` (`AbelianDedekindZeta.lean:1857-1863`), `pullbackQZChar` `:2344`, `rayClass_modulus_eq_top` (`K28QuadraticFrobenius.lean:68-85`) |
| Splitting at `v`: `κ(v.classGroupMk) = 1 ⇒ classCharRay κ ψ v.asIdeal = 1` | `classCharRay_apply_of_kappa_eq_one` `:324-358` | arbitrary `κ`, any `ψ`; works at ramified places because inertia `≤ ker`; stronger than plan (no `hψ`) |
| `n < T` + `hsmall` ⇒ `vonMangoldtRay = vonMangoldtK` | `classCharRay_vonMangoldt_eq_of_small` `:362-372` | uses `K28BDFPrimePower.vonMangoldtRay_eq_vonMangoldtK_of_small` (`K28BDFPrimePower.lean:27-51`) |

**General-`d` Frobenius correction (no bug in P4).** `artinHeckeChar_prime_eq_classCharacter`
(`K28QuadraticFrobenius.lean:35-65`) requires `κ² = 1`: for general `κ` the local relation is
`(galoisQZOfClassCharacter_apply)`-compatible `(galoisHom κ φ)⁻¹ = κ(v.classGroupMk)` (`:51`), so
`χ(v.asIdeal) = qzToComplex(ψ(φU))` has `κ(v)⁻¹` inside, not `κ(v)`. Since `κ(v)=1 ⇔ κ(v)⁻¹=1`,
the value-one lemma `classCharRay_apply_of_kappa_eq_one` is valid for arbitrary `κ`; no general-`d`
declaration asserts `χ(v.asIdeal) = qzToComplex(κ(v))` without the inverse. `P H = P K * L` and
`card = d - 1` hold for arbitrary `κ` (including `d = 2`).

## 3. Check (2) — normalization and `qS`/`qR` identities

- Definitions (`CharacterAnalytic.lean:44-66`): `X := xiLogDerivReal K`, `Z := xiLogDerivReal H`,
  `Y := normalizedXiYReal K H d = (Z - X)/((d:ℝ)-1)`, `combinedXiSReal K H d = (((d:ℝ)-2)X + Z)/((d:ℝ)-1)`,
  `combinedQStarS K H d = (((d:ℝ)-2) q_K + q_H)/((d:ℝ)-1)`,
  `combinedQStarR K H d = ((d:ℝ) q_K - q_H)/((d:ℝ)-1)`.
- Exact single-field formula: `xiLogDerivReal F σ = fieldLogDiscriminant F / 2 + (finrank ℚ F) g σ +
  P0 σ - fieldQ F σ` (`xiLogDerivReal_eq_dirichlet`, `DirichletBridge.lean:425-430`, proved for real
  `σ`). With `finrank K = 3`,
  `finrank H = 3d`, `fieldLogDiscriminant H = d * fieldLogDiscriminant K = d * k28LogDiscriminant`:
  `X = (1/2)logD + 3g + P0 - q_K`, `Z = (d/2)logD + 3dg + P0 - q_H`.
  Hence `Y = (1/2)logD + 3g + (q_K - q_H)/(d-1)`, `X + Y = logD + 6g + P0 - qS`,
  `P0 - X + Y = (d q_K - q_H)/(d-1) = qR`. **No factor-of-2, `logD`, or sign error**: `logD`
  coefficient in `X+Y` is `1` (`(d-2)/2/(d-1) + d/2/(d-1) = 1`); the Gamma coefficient is `6`
  (`3 + 3`); `P0 - X + Y` is checked algebraically and in Lean at
  `qCayley_normalizedXiY_eq_combinedQStarR` (`CharacterAnalytic.lean:256-308`, with
  `hdifference : X - Y = P0 - qR` at `:273-279` and `1 - B² - B(X-Y) = B qR` at `:290-306`).
- Lean identities: `combinedXiSReal_eq_S` (`:177-192`: `combinedXiSReal K H d σ = S logD
  (combinedQStarS K H d) σ` for `1 < σ`, given `hd`, `hdegK`, `hdegH`, `hlogK`, `hlogH`);
  `classCharacterS_eq_S` (`:528-536`); `xiLogDerivReal_classCharacterH_eq_dirichlet` (`:514-525`:
  single field `xiLogDerivReal H σ = d logD/2 + 3d g + P0 - q_H`).
- **`qS` vs `qR`:** distinct for `d > 2` (`qS - qR = 2(q_H - q_K)/(d-1)`); `qS` is used for `S`
  bounds and three-point, `qR` for the PL Cayley numerator `P0 - X + Y`. Code does exactly this.
- **Flag (wording, not a proof bug):** "`Y = xiLogDerivReal H 1 - X`" and "`X+Y = ξ_H'/ξ_H`" hold
  only for `d = 2`. For `d > 2`, `ξ_H'/ξ_H = (d/2)logD + 3dg + P0 - q_H ≠ S`. The
  `GenerationAnalyticInput` `S_one` is `combinedXiSReal K H d 1 = X+Y`, and `threePoint` is
  `threePoint_combinedXiSReal`, so only `combinedXiSReal = S logD combinedQStarS` is required and
  proved. No Lean declaration asserts the false general-`d` single-field identity (an early draft
  helper was removed; the remaining single-field lemma `:514-525` is correct).
- `qS ≥ 0` and `qS(3/2) ≤ 6 qℚ(3/2)` are proved by convex combination, not termwise:
  `classCharacterQStarS_nonneg` (`:539-548`) and `classCharacterQStarS_le_six` (`:551-574`, uses
  `fieldQ_le_finrank_rationalQ` for `K` with `finrank K = 3` and for `H` with `finrank H = 3d`;
  `div_le_iff₀`; explicitly `(d-2)q_K(3/2) + q_H(3/2) ≤ ((d-2)·3 + 3d) qℚ(3/2) =
  6(d-1) qℚ(3/2)`). The plan's prose "each `q_ψ ≥ 0` and `q_ψ ≤ q_K`" is imprecise (`Re λ_ψ` can be
  negative; only `|Re λ_ψ| ≤ Λ_K` and `q_ψ ≤ q_K` are true), but the Lean implementation uses the
  correct convex-combination argument. `d = 2` is supported throughout.

## 4. Check (3) — `hreal`-free Dirichlet series and the `qR` tail

`CharacterSeries.lean` (21 declarations, all 3-axiom) replaces the `hreal`-dependent `DirichletBridge`
ray series with real-part versions:

- `rayReCoeff K χ n := (New.vonMangoldtRay K χ n).re` (`:24`); `rayReCoeff_eq_rayRealCoeff` (`:29`);
  `LSeries_term_re_eq_dirichletTerm_rayReCoeff` (`:35`); `hasSum_dirichletTerm_rayReCoeff` (`:52`)
  uses `Complex.hasSum_re` of `LSeriesHasSum_vonMangoldtRay` (nonprincipal kills the pole term);
  `summable_dirichletTerm_rayReCoeff` (`:68`); `rayRealQ_eq_re_logDeriv` (`:78`);
  `dirichletQ_rayReCoeff_eq_re_logDeriv` (`:89`). **No `hreal` / no `ψ` real-valuedness.**
- `rayReCoeff_abs_le` (`:99`), `rayReCoeff_le_vonMangoldtK` (`:107`), `rayReCoeff_eq_of_vonMangoldt_eq`
  (`:116`); `fieldQ_eq_add_rayRealQ_of_factorization_finset` (`:124`) and `_prod` (`:190`) give
  `q_H = q_K + ∑_ψ Re q_ψ` from the product factorization (no `hreal`); `summable_dirichletTerm_sum_rayReCoeff`
  (`:206`), `dirichletQ_sum_rayReCoeff` (`:219`).
- `combinedCoeff K c χ n := vonMangoldtK K n - c * ∑ i, (vonMangoldtRay K (χ i) n).re` (`:231-234`);
  `dirichletQ_combinedCoeff` (`:237-260`); `combinedCoeff_weight_eq_one` (`:264-277`);
  `abs_combinedCoeff_le` (`:280-321`: `|coeff n| ≤ 2 * vonMangoldtK K n` using `rayReCoeff_abs_le`
  and `c * card = 1`); `combinedCoeff_eq_zero_of_degree_lt` (`:324-344`),
  `combinedCoeff_eq_zero_of_lt` (`:347-366`); `abs_dirichletQ_combinedCoeff_le` (`:370-408`):
  for `hdegree : finrank ℚ K = 3`, `hd : 2 ≤ d`, `hc : c = 1/(d-1)`, `hcard : card ι = d-1`,
  `hnorm`, `hT : 1 ≤ T`, `hσ : 2 ≤ σ`, `hsmall : ∀ i n, n < T → vonMangoldtRay = vonMangoldtK`,
  `hK2`, `hQ2`: `|dirichletQ (combinedCoeff K c χ) σ| ≤ 6 * rationalQ 2 * T^(2-σ)`.
  Proof chain: `2 Λ_K` majorant → `abs_dirichletQ_le_shift` → `2 fieldQ K 2 T^(2-σ)` →
  `fieldQ_le_finrank_rationalQ` (`finrank K = 3`) → `6 qℚ(2) T^(2-σ)`. Uses `hK2`, `hQ2` summability;
  supplied at `σ=2` by `summable_dirichletTerm_fieldQ` / `_rationalQ` (`by norm_num`).
- Instantiation (`CharacterAnalytic.lean`): `classCharacterRCoeff` (`:466-469`) uses
  `c = 1/(classCharacterDegree κ - 1)` and the family `ψ ↦ classCharRay κ ψ.1` over
  `classCharNontrivial κ` (`card = d-1` from `card_classCharNontrivial`).
  `classCharacterQStarR_eq_dirichletQ` (`:597-633`) proves `classCharacterQStarR κ σ =
  dirichletQ (classCharacterRCoeff κ) σ` for `1 < σ`; the `change ElkiesAnalyticInterface.P ...`
  at `:616-619` bridges `dedekindP` and `ElkiesAnalyticInterface.P` (same body, definitionally equal
  but not syntactically; without it `rw` failed and introduced `sorryAx` in an intermediate version —
  fixed in final 10:51:41 file). `classCharacterQStarR_tail` (`:636-658`) proves the exact tail
  `|classCharacterQStarR κ σ| ≤ 6 * rationalQ 2 * (501264 : ℝ)^(2-σ)` for `2 ≤ σ`, given
  `hsmall : ∀ v : New.FinPlace K28Cubic.K, v.asIdeal.absNorm < T → κ v.classGroupMk = 1`; `hzero`
  from `classCharRay_vonMangoldt_eq_of_small`, `hK2/hQ2` from `summable_dirichletTerm_fieldQ/_rationalQ`.
- **Denominator/factor/cutoff checks:** denominator `d - 1` (not `d`); factor `2` in `|coeff| ≤ 2Λ_K`
  (not `1`) and `2·3 = 6`; cutoff `n < T`; majorant `6 qℚ(2) T^(2-σ)`; `2 ≤ σ`. All confirmed in code.
  No ramified/prime-power exception: `hsmall` holds for all finite places; support of `vonMangoldtRay` at
  `n<T` only sees primes of norm `≤ n < T`.

## 5. Checks (4)–(5) — three-point inequality and `Y ≥ 0`

- **Three-point for `S`:** `threePoint_xiLogDerivReal_of_ERH` (`ZeroSumLimit.lean:601-606`) gives
  `L(1) ≤ (45/32) L(11/10) - (11/32) L(3/2)` for each `ξ` on `Re > 1/2`.
  `threePoint_combinedXiZeroPartialSumReal` (`CharacterAnalytic.lean:76-90`) applies it termwise to
  the finite partial sums and combines with nonnegative weights `(d-2)/(d-1)` and `1/(d-1)`;
  `threePoint_combinedXiSReal` (`:102-130`) takes the limit through
  `tendsto_xiZeroPartialSumReal` (`ZeroSumLimit.lean:300-306`). **No `m_K ≤ m_H` assumption**
  (the limit is taken separately for `K` and `H`; weights are `≥ 0`); `d = 2` reduces to the `H`
  inequality (`(d-2)=0`). `threePoint_classCharacter` (`:503-510`). The `GenerationAnalyticInput.threePoint`
  field is filled in `generationAnalyticInput_of_combined` (`:444-446`) by rewriting `hS` at
  `11/10` and `3/2` (the `S logD qS σ` form) — exact match.

- **`Y ≥ 0`:** `normalizedXiY_re_nonneg` (`CharacterAnalytic.lean:132-150`) and
  `normalizedXiYReal_nonneg` (`:152-163`) apply `xiLogDeriv_sub_re_nonneg_of_P_of_ERH'`
  (`ZeroSumLimit.lean:491-502`) with `L = classCharacterL κ`, `B = entireQuotient K H L`, using
  `differentiable_classCharacterL` (`CharacterField.lean:178`), `classCharacter_P_factorization`
  (`:188`), `hgamma` from `zetaGammaFactor_mul_entireQuotient_of_pos` (`EntireQuotient.lean:237-242`,
  no field/degree hypotheses), and `CompletedXiERH K`, `CompletedXiERH H`; **no `B ≠ 0` and no
  `m_K ≤ m_H`** assumption. `classCharacterY_re_nonneg` (`:577-584`),
  `classCharacterYReal_nonneg` (`:587-594`); `normalizedXiY_ofReal` (`:166-174`) gives the real-cast
  compatibility used at `σ = 1` in PL.

## 6. Check (6) — `classCharGenerationAnalyticInput` and the contradiction

- `classCharGenerationAnalyticInput` (`CharacterAnalytic.lean:661-679`) has signature
  `(κ) (hκ : κ ≠ 1) (hsmall : ∀ v : New.FinPlace K28Cubic.K, v.asIdeal.absNorm < 501264 →
  κ v.classGroupMk = 1) (hERHK : CompletedXiERH K28Cubic.K)
  (hERHH : CompletedXiERH (classQuadraticH κ)) (hERHQ : CompletedXiERH ℚ) :
  GenerationAnalyticInput 501264 k28LogDiscriminant (classCharacterQStarS κ) rationalQ`.
  It sets `letI := isTotallyReal_classQuadraticH κ` locally (`:669`) — no `[IsTotallyReal H]`
  argument leaks — and instantiates `generationAnalyticInput_of_combined` (`:400-446`) with
  `L := classCharacterL κ`, `d := classCharacterDegree κ`, `logD := k28LogDiscriminant`,
  `hdegK := K28Cubic.finrank_K`, `hdegH := finrank_rat_classQuadraticH κ`,
  `hlogK := k28_fieldLogDiscriminant`, `hlogH := fieldLogDiscriminant_classQuadraticH κ`,
  `T := 501264`, and `hqR := classCharacterQStarR_tail ...`.
- `generationAnalyticInput_of_combined` (`:400-446`) field-by-field: `X := xiLogDerivReal K 1`,
  `Y := normalizedXiYReal K H d 1`, `S_one := combinedXiSReal K H d 1`, `X_nonneg` from ERH `K`
  (`xiLogDeriv_re_nonneg_of_ERH` at `Re 1 > 1/2`), `Y_nonneg` from `normalizedXiYReal_nonneg`,
  `qH_nonneg := hqS0`, `qH_le_six := hqS6`, `rational_nonneg` from ERH `ℚ` at `3/2` via
  `xiLogDeriv_re_nonneg_of_ERH ℚ` + `rational_xiLogDerivReal_eq` (`:440-443`),
  `threePoint` from `threePoint_combinedXiSReal` + `hS` (`:444-446`),
  `sum_eq := xiLogDerivReal_add_normalizedXiYReal` (`:93-100`), `pl_at_one :=
  pl_at_one_normalizedXiY`.
- `no_classCharacterObstruction_501264` (`:682-696`): takes `(κ) (hκ) (hsmall) (hERHK) (hERHH)
  (hERHQ)` and derives `(classCharGenerationAnalyticInput κ hκ hsmall hERHK hERHH hERHQ).sqrt_lt_708
  k28LogDiscriminant_lt_317`, rewrites `Real.sqrt (501264 : ℝ) = 708` (since `708² = 501264`) and
  closes by `lt_irrefl 708`. No extra numeric side conditions.
- `k28LogDiscriminant_lt_317` (`GenerationTheorem.lean:489-493`) uses
  `K28BDFConstantCertificate.log_K28_discriminant_upper`; `k28LogDiscriminant = Real.log (Dfield:ℝ)`
  (`:486`). `S_one_lt_350` and `sqrt_lt_708` (`GenerationTheorem.lean:468-481`) consume
  `GenerationAnalyticInput` directly; `sqrt_lt_708` uses only `X_nonneg`, `Y_nonneg`, `sum_eq`,
  `S_one_lt_350`, `pl_at_one`, with `Elkies28.RouteE.sqrt_lt_708` (`ExplicitConstants.lean:102-129`)
  doing `(1/175 + 2/175²)*350² = 708` and AM-GM with strict `X+Y<350`.
- `surjective_ordinaryPi_routeE` (`IntegralGeneration.lean:152-159`) passes
  `hsmall_of_allSmallPrimeCover hretained`, `completedXiERH_K28_of_oai`,
  `completedXiERH_classQuadraticH_character_of_oai κ`, `completedXiERH_rat_of_oai` in the exact
  order `(κ)(hκ)(hsmall)(hERHK)(hERHH)(hERHQ)`. Compiled and checked.

## 7. Check (7) — PL at `T = 501264 = 708²`

- `S_eleven_tenths_lt` (`GenerationTheorem.lean:226-231`) uses `g_eleven_tenths_lt_neg_one`
  (`ExplicitConstants.lean:83-88`) and `P0_eleven_tenths_lt` (`:63-64`): `S(11/10) < logD + 5`
  from `0 ≤ q(11/10)`. `S_three_halves_lower` (`:235-242`) uses `P0(3/2) = 8/3` and
  `qH(3/2) ≤ 6 qℚ(3/2)` and `0 ≤ P0(3/2)+g(3/2)-qℚ(3/2)` to get `logD - 40/3 ≤ S(3/2)`.
  These are supplied by `qH_nonneg`, `qH_le_six`, `rational_nonneg` of the record; `S_one_lt_350`
  (`:468-473`) combines them with `threePoint`. `S(1) ≤ (45/32)(logD+5) - (11/32)(logD-40/3) =
  logD + 1115/96 < 317 + 11.615 < 350` for **every** `d`; no `d`-dependent constant enters.
- `pl_at_one_of_halfPlane` (`GenerationTheorem.lean:416-439`) hypotheses are discharged in
  `pl_at_one_normalizedXiY` (`CharacterAnalytic.lean:355-396`) with `B(s)=(s-1)/s`,
  `X(c)=xiLogDeriv K c`, `Y(c)=normalizedXiY K H d c`, `a=175`:
  - `hXnon/hYnon` (`:372-375`), `hB1` (`by norm_num` at `:383`; `B 1 = 0`), `hX1/hY1` from
    `xiLogDeriv_ofReal_eq_cast` / `normalizedXiY_ofReal` (`:376-379`);
  - `hQdiff` (`:384-387`) from `diffContOnCl_qCayley_normalizedXiY_of_ERH` (`:231-254`);
  - `hB` (`:388-389`) from `norm_sub_one_div_self_le_one` (`CayleyHalfPlane.lean:32-43`);
  - `hXf` (`:390-391`) from `xiLogDeriv_re_nonneg_of_ERH`; `hYf` (`:392-393`) from
    `normalizedXiY_re_nonneg`;
  - `hreal` (`:394-396`) from `isBoundedUnder_exp_mul_qCayley_normalizedXiY` (`:311-353`), which
    uses `isBoundedUnder_exp_mul_of_tail_two` (`GenerationTheorem.lean:293-321`) and the `qR` tail
    `6 qℚ(2) T^(2-σ)` with `C = 6 qℚ(2)/175²`; the Cayley numerator identity
    `qCayley = B * qR / ((175+X)(175+Y))` is `qCayley_normalizedXiY_eq_combinedQStarR` (`:256-308`);
    `norm_qCayley_le_abs_of_eq` (`GenerationTheorem.lean:246-264`) and `norm_inv_add_sub_inv_add_le`
    (`CayleyHalfPlane.lean:53-89`) give the `1/175²` factor.
  The conclusion is `sqrt T * 1/((175+X)(175+Y)) ≤ 1/175 + 2/175²`; `ExplicitConstants.sqrt_lt_708`
  (`ExplicitConstants.lean:102-129`) proves `sqrt T < 708` from `X,Y ≥ 0`, `X+Y < 350` and this PL
  bound via AM-GM `(175+X)(175+Y) ≤ (175+(X+Y)/2)² < 350²` and
  `(1/175 + 2/175²) * 350² = 708` (`norm_num` at `:129`). All hypotheses of
  `pl_at_one_of_halfPlane` are discharged (not assumed); no manual numeric step is missing.
- `GenerationAnalyticInput.pl_at_one` is filled by `pl_at_one_normalizedXiY` in
  `generationAnalyticInput_of_combined` (`:438-439`); `sqrt_lt_708` then yields `sqrt 501264 < 708`,
  contradicting `sqrt 501264 = 708`.

## 8. Check (8) — duality and `E3 → hsmall`

- `surjective_ordinaryPi_iff_closure` (`IntegralGeneration.lean:38-65`): `Surjective ordinaryPi ↔
  Subgroup.closure (range (fun j => (ordinaryPrime j).classGroupMk)) = ⊤` (through
  `Fintype.range_linearCombination`, `Submodule.span_int_eq_addSubgroupClosure`).
- `exists_classChar_of_not_surjective_ordinaryPi` (`:69-106`): for any finite abelian class group,
  no 2-torsion assumption; quotient `C/B`, `New.card_hom_mulQZ`, `exists_ne`, `κ := ψ ∘ mk'`;
  `κ ≠ 1` and kills every retained class (`:99-106`). Compiled.
- `hsmall_of_allSmallPrimeCover` (`:121-140`) has exact shape `∀ v : New.FinPlace K28Cubic.K,
  v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1`. Proof: E3
  `RouteE.Coverage.allSmallPrimeCover` (`Coverage/AllSmallPrimes.lean:177-180`) covers every
  `HeightOneSpectrum` `v` with `Nv < 501264` and `Nv.Prime`; `ordinaryClassOfPrime v =
  Additive.ofMul v.classGroupMk` (`RouteE/PrimeIdealRootBridge.lean:25-26`), so
  `congrArg Additive.toMul hj` gives the class equality (`:128-135`). Then
  `BDFExact.smallPrimeClasses K 501264 ⊆ closure(primeNormSmallPrimeClasses)` by
  `K28CubicCoverage.smallPrimeClasses_subset_closure_primeNorm` (`K28CubicCoverage.lean:113-151`):
  for `Nv = q^k` (`k ≤ 3`), `k = 1` is prime-norm, `k = 2` gives `[v] = [w]⁻¹` for a prime-norm
  `w` of norm `q < T` (from `q² < T`), `k = 3` gives `[v] = 1` (from `(q) = v`), `k = 0` impossible.
  Only `v ∣ (q)` and norm multiplicativity are used, so **ramified and discriminant-dividing primes
  are included** with no separate bad-prime case; degree-2/3 primes are included. `New.FinPlace` is
  definitionally `HeightOneSpectrum (𝓞 K)` (`proof/Lib/Adelic/Adeles/Basic.lean:91`, namespace
  `New`; also `Defs.lean:42`), so the conclusion covers all small finite places as needed by
  `classCharRay_vonMangoldt_eq_of_small` / `vonMangoldtRay_eq_vonMangoldtK_of_small`.
- `completedXiERH_classQuadraticH_character_of_oai` (`IntegralGeneration.lean:143-150`): for
  arbitrary `κ`, sets `letI : IsTotallyReal (classQuadraticH κ) :=
  k28_isTotallyReal_classQuadraticH κ`, then `CompletedXiERH_of_entireWitness (F := classQuadraticH κ)`
  + `entireERHWitness_of_oai (classQuadraticH κ)`. This gives exactly
  `CompletedXiERH (K28Backward.classQuadraticH κ)`, not the `QuadraticObstruction`-indexed version
  (`OAIERH.lean:50`). `OAIERH` also gives `completedXiERH_K28_of_oai : CompletedXiERH K28Cubic.K`
  (`:41`) and `completedXiERH_rat_of_oai : CompletedXiERH ℚ` (`:45`).

## 9. Check (9) — final theorem vs integer generation and wiring

- `Surjective ordinaryPi` is genuine integer generation of `Cl(𝓞 K28)` by the retained prime classes
  (`ordinaryPi : (Fin 92638 → ℤ) →ₗ[ℤ] Additive (ClassGroup (𝓞 K28Cubic.K))`); no quotient is
  hidden. `surjective_ordinaryPi_routeE` has the exact expected type and is 3-axiom.
- **Mod-two bridge (verified in scratch; recommend adding).** The rank theorem
  `K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective`
  (`K28OrdinaryRankGeneration.lean:133-139`) consumes `Function.Surjective
  (K28OrdinarySemanticCompat.ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)`, not integer
  surjectivity. The bridge is elementary and I verified the following snippet in a temp file against
  the final oleans: **0 errors, `[propext, Classical.choice, Quot.sound]`**:

```lean
import RouteE.IntegralGeneration
import K28OrdinarySemanticCompat
open scoped NumberField Classical
open Elkies28

theorem surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
    (h : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Function.Surjective (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime) := by
  rw [K28OrdinarySemanticCompat.produced_surjective_ordinaryPiModTwo_iff_twoSpan,
    F2Duality.twoSpan_eq_top_iff_forall_char]
  intro χ hχ
  apply AddMonoidHom.ext
  intro c
  obtain ⟨x, rfl⟩ := h c
  rw [K28OrdinaryPresentation.ordinaryPi_apply, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul]
  have hxj : χ (K28OrdinaryPresentation.ordinaryClass j) = 0 :=
    hχ _ ⟨j, rfl⟩
  rw [hxj, zsmul_zero]
```
  This is worth adding (e.g. at the end of `IntegralGeneration.lean` or a tiny `RouteE.P4Wiring`
  module) if P4 is to feed the rank endpoint; `K28OrdinarySemanticCompat.olean` and
  `K28OrdinaryPresentation.olean` are present. P4's target itself is integer surjectivity; the
  bridge does not change that.
- **E4 wiring note (not a P4 gap):** current `RouteE/FinalRank.lean` (`:40-85`) and untracked
  `RouteE/FinalAssembly.lean` still use the E2/E0 path (`hgen_of_analytic` / `hgen_of_ERH` /
  `hgen_routeE_unconditional`) plus line1's non-scalar aggregate
  `NonScalar.GeneratedAggregates.R000000R133640` (`FinalAssembly.lean` imports it; R0..R133640 was
  being built by line1). P4's `surjective_ordinaryPi_routeE` is not yet referenced there. Whether to
  replace E2's `hgen` with the P4 route or keep both is a lead integration decision; if P4 is wired
  into the rank theorem, use the bridge above (no other gap). The row input `hrows` also comes from
  line1's aggregate and is separate from P4.

## 10. Forbidden-token and axiom audit

- `Select-String -Pattern '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b'` over
  all four P4 files (`CharacterField`, `CharacterSeries`, `CharacterAnalytic`, `IntegralGeneration`):
  **no matches**. (`assert_axioms_only` does not match the word-boundary `axiom` pattern; no hits at
  all.)
- Axiom blocks: `CharacterField` 21, `CharacterSeries` 21, `CharacterAnalytic` 36,
  `IntegralGeneration` 5 — every declaration reports `[propext, Classical.choice, Quot.sound]` only
  (my four read-only `lake env lean` runs: 0 errors each; counts 21/21/36/5). No `sorryAx` in any
  final file (the intermediate `sorryAx` from the `dedekindP`/`P` rewrite at 10:50 is gone in the
  10:51:41 file; re-checked). `K28Audit/AxiomCheck.lean:14-26` allows exactly those three axioms.
- `RouteE/OAIERH.lean` supplies ERH via the in-tree OAI port; P4 uses only
  `completedXiERH_K28_of_oai`, `completedXiERH_rat_of_oai`,
  `completedXiERH_classQuadraticH_character_of_oai`, `entireERHWitness_of_oai`. Auditing OAI itself
  is E0 scope (not this audit).

## 11. Residual gaps / adversarial checklist

1. **Wiring, not mathematics:** add the mod-two bridge above and decide whether `FinalRank` /
   `FinalAssembly` consume `surjective_ordinaryPi_routeE` or the existing E2 `hgen`. Current
   `FinalRank`/`FinalAssembly` do not reference P4; `FinalAssembly` still needs line1's
   `R000000R133640` aggregate.
2. **Repository state:** the four P4 modules, `P4_PLAN.md`, `P4_AUDIT.md`, `P4_AUDIT_XI.md` are
   untracked; `lakefile.toml` is modified to include the four `RouteE.*` globs. Lead should commit
   these (and not commit `P4_audit_check.lean` unless intended; it is lead's audit sheet).
3. **Build scope:** P4 modules were compiled with single-file `lake env lean -o` (root oleans
   10:29:15, 10:48:31, 10:52:10, 10:53:37) and my read-only `lake env lean` checks; a full root
   `lake build` including them has not been run in this audit (lead said root build/others are in
   flight). Recommend a root build before final merge; no import cycle: `CharacterField` →
   `K28Quadratic*`; `CharacterSeries` → `DirichletBridge`? (verified by compile); `CharacterAnalytic`
   → `CharacterSeries`; `IntegralGeneration` → `OAIERH` + `CharacterAnalytic` + `Coverage`; none of
   them imports `IntegralGeneration` back (OAIERH does not).
4. **External inputs remaining:** (i) OAI ERH witnesses for `K28Cubic.K`, `ℚ`, and each selected
   `classQuadraticH κ`; (ii) E3 `RouteE.Coverage.allSmallPrimeCover` at `501264`; (iii) E3
   `K28CubicCoverage.smallPrimeClasses_subset_closure_primeNorm`; (iv) `K28OrdinaryPresentation`
   definitions/`Fin 92638` row set; (v) at the rank endpoint, line1's `R000000R133640` non-scalar
   aggregate and `hrows` (E4 scope). P4 needs no `QuadraticObstruction`, no `2`-torsion, no
   unramifiedness of `K28`, and no `m_K ≤ m_H`.
5. **No mathematical gap found.** The only inaccuracies are prose in `P4_PLAN.md` (individual
   `q_ψ ≥ 0`; single-field `ξ_H'/ξ_H = S` for `d>2`), neither used by the Lean proof; the
   single-field lemma `xiLogDerivReal_classCharacterH_eq_dirichlet` (`CharacterAnalytic.lean:514-525`)
   is correctly restricted to `d`-weighted `H`; the `d=2` special case is included in all results.
6. **Minor hygiene:** `classCharacterQStarS_nonneg` is stated for all `σ` (stronger than needed at
   `11/10`); `classCharacterQStarS_le_six` is at `σ=3/2` (fixed from an earlier type mismatch);
   `classCharacterL_eq_prod_ray` is private and uses `Finset.prod_attach`; `dedekindP` vs
   `ElkiesAnalyticInterface.P` requires the explicit `change` seen at `CharacterAnalytic.lean:616-619`.
   These are cosmetic/robustness notes, not gaps.
7. **What would invalidate the audit:** any change to the four P4 source files after the 10:29–10:53
   mtimes above, or to `GenerationTheorem`/`ExplicitConstants`/`DirichletBridge`/`ZeroSumLimit`/
   `K28CubicCoverage`/`AllSmallPrimes`/`OAIERH` after the audited oleans. Re-run the four read-only
   checks and the scratch bridge if any of those move; otherwise this report is final.
