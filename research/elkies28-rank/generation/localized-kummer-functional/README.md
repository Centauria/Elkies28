# Localized Kummer functional — verified production

## Lead validation

The final source is `proof/K28LocalizedKummerFunctional.lean` (322 lines), with SHA-256
`55AD092D010CF0074EA0BCC58C6D6BA33457F3F6C0D94054E0B99212EF94586A`.
The lead independently read the complete source, ran the whole file with
`lake env lean -j1`, and obtained RC=0 in 33799.0185 ms. All nine declarations
passed `assert_axioms_only` using only
`propext`, `Classical.choice`, and `Quot.sound`.

The registered `K28LocalizedKummerFunctional:leanArts` build also returned 0
in 153831.4974 ms on the same source hash. Its log confirms all nine strict
axiom checks and ends `Build completed successfully (36487 jobs)`, including
cached dependency replay.

The producer's two earlier attempts had already fixed the quotient and
class-transport interfaces. The remaining ordinary-function equalities needed
ordinary function extensionality. The final corrected branch is exactly:

```lean
funext j
exact (characterEvaluation_kummerFunctional_eq_zero_iff
  a ha hodd heven hsq j).2 (hsquares j)
```

The lead's replay established the two remaining dependent declarations as well as
the earlier seven declarations. The earlier source SHA
`B318866DE463042A407DF94A3B88641ADC44F6D9B127BDED0B208A1D032B92F9`
and failed intermediate checks are not the final verification evidence.
The frozen ordinary recovery source has SHA-256
`A13CDFF5F5706B0285CDD3622DF7AF6B222568B5A719D6E001F0CE3FD87CAC00`
and remains unchanged. The small `KernelExtProbe` is not being used as a
replacement for the successful full production replay.

Replay command from `D:\Spaces\Lean\Elkies28-line1`:

```powershell
lake env lean -j1 `
  -o research/elkies28-rank/generation/localized-kummer-functional/K28LocalizedKummerFunctional.olean `
  -i research/elkies28-rank/generation/localized-kummer-functional/K28LocalizedKummerFunctional.ilean `
  proof/K28LocalizedKummerFunctional.lean
```

All nine declarations have actual `#print sig` commands and `assert_axioms_only` checks. Attempt 2 printed all nine signatures. Its explicit successful axiom output for the following seven declarations is exactly `uses [propext, Classical.choice, Quot.sound]`:

- `quadraticLift_ordinaryPullbackClassCharacter`
- `ordinaryPullbackClassCharacter_eq_ordinaryCharacter`
- `kummerFunctional_modTwoQuot_ordinaryToSmall`
- `kummerFunctional_eq_of_galoisQZOfClassCharacter_eq`
- `characterEvaluation_kummerFunctional`
- `ordinaryCharacter_ordinaryPrime_eq_one_iff_isSquare`
- `characterEvaluation_kummerFunctional_eq_zero_iff`

The checker correctly rejected `kummerFunctional_mem_ker_characterEvaluation_iff` and `exists_kummerFunctional_of_mem_ker` in that failed run because Lean's error recovery inserted `sorryAx`. The final source has no `sorry`, `admit`, `native_decide`, `opaque`, or `axiom`; these two declarations require the independent final replay for clean axiom evidence.

## Complete public inputs and exact results

Let `S` throughout this summary abbreviate the explicit set `Elkies28.K28ActualKummerCharacter.smallKPlaces`. The Kummer parameters are exactly:

```lean
(a : K28Cubic.Kˣ)
(ha : New.IsTotallyPositive a.val)
(hodd : ∀ v ∉ S, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
(heven : ∀ v ∉ S, Even (v.valuation K28Cubic.K a.val).log)
(hsq : ∀ v ∈ S, IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
```

Everything is in namespace `Elkies28.K28LocalizedKummerFunctional`.

1. `quadraticLift_ordinaryPullbackClassCharacter (χ : Character)`:
   ```lean
   K28Backward.quadraticLift (ordinaryPullbackClassCharacter χ) =
     ordinaryQuadraticCharacter χ
   ```
   The proof is extensionality plus `rfl`.

2. `ordinaryPullbackClassCharacter_eq_ordinaryCharacter (χ) (a) (ha) (hodd) (heven) (hsq) (hgal)`, where
   ```lean
   hgal : galoisQZOfClassCharacter (ordinaryQuadraticCharacter χ) =
     New.quadQZChar a
   ```
   concludes
   ```lean
   ordinaryPullbackClassCharacter χ =
     K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
   ```
   This directly uses the frozen `K28Backward.eq_quadClassCharacter_of_galoisQZOfClassCharacter_quadraticLift_eq` theorem and the displayed lift conversion.

3. `kummerFunctional_modTwoQuot_ordinaryToSmall (a) (ha) (hodd) (heven) (hsq) (z)`:
   ```lean
   K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq
       (ClassRankMatrix.modTwoQuot _ (ordinaryToSmall z)) =
     Multiplicative.toAdd
       (K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
         (Additive.toMul z))
   ```
   The proof unfolds exactly `localizedClassGroupFunctional`, `localizedCharacter`, `descendExtended_extendedHom`, `factorCharacter`, and `factorClassGroupEquiv_K28.symm_apply_apply`. It uses no prime-family generation.

4. `kummerFunctional_eq_of_galoisQZOfClassCharacter_eq (χ) (a) (ha) (hodd) (heven) (hsq) (hgal)`:
   ```lean
   K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq = χ
   ```
   Extensionality eliminates the true `modTwoQuot` quotient via `QuotientAddGroup.mk'_surjective`, then pulls the representative back via `ordinaryToSmall_surjective`, and finally uses (2) and (3).

5. `characterEvaluation_kummerFunctional (a) (ha) (hodd) (heven) (hsq) (j)`:
   ```lean
   characterEvaluation (kummerFunctional a ha hodd heven hsq) j =
     Multiplicative.toAdd
       (K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
         (ordinaryPrime j).classGroupMk)
   ```

6. `ordinaryCharacter_ordinaryPrime_eq_one_iff_isSquare (a) (ha) (hodd) (heven) (hsq) (j)`:
   ```lean
   K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
       (ordinaryPrime j).classGroupMk = 1 ↔
     IsSquare (algebraMap K28Cubic.K
       (New.LocField (ordinaryPrime j)) a.val)
   ```
   The forward implication uses `hsq` if the retained prime lies in `S`; otherwise it uses the actual odd/even data and `New.hilbertSymbol_uniformizer_eq_one_iff`. The reverse implication uses local-square triviality of the uniformizer Hilbert symbol.

7. `characterEvaluation_kummerFunctional_eq_zero_iff (a) (ha) (hodd) (heven) (hsq) (j)`:
   ```lean
   characterEvaluation (kummerFunctional a ha hodd heven hsq) j = 0 ↔
     IsSquare (algebraMap K28Cubic.K
       (New.LocField (ordinaryPrime j)) a.val)
   ```

8. `kummerFunctional_mem_ker_characterEvaluation_iff (a) (ha) (hodd) (heven) (hsq)`:
   ```lean
   kummerFunctional a ha hodd heven hsq ∈ LinearMap.ker characterEvaluation ↔
     ∀ j : Fin 92638,
       IsSquare (algebraMap K28Cubic.K
         (New.LocField (ordinaryPrime j)) a.val)
   ```
   This requires the final independent replay described above.

9. `exists_kummerFunctional_of_mem_ker (χ) (hχ : χ ≠ 0) (hχker : χ ∈ LinearMap.ker characterEvaluation)` produces
   ```lean
   ∃ (a : K28Cubic.Kˣ) (ha) (hodd) (heven) (hsq),
     kummerFunctional a ha hodd heven hsq = χ ∧
     kummerFunctional a ha hodd heven hsq ≠ 0 ∧
     kummerFunctional a ha hodd heven hsq ∈ LinearMap.ker characterEvaluation
   ```
   Its proof fixes `κ = ordinaryQuadraticCharacter χ`, uses the genuine radical/root and positivity/local-square components, then invokes the full-functional equality and retained-square iff. The given nonzero kernel membership remains a real input. This declaration also requires the final replay.

## Remaining global gap

This module proves transport and exact Kummer/Hilbert descriptions. It does not prove that a nonzero evaluation-kernel character exists, that the kernel is zero, `ordinaryPiModTwo` surjectivity, `hrows`, ordinary class generation, rank 28, independence from residue matrices, or ordinary integral relations. It does not replace the generation defect `δ = 0` by local-square data.
