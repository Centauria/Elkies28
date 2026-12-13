# Ordinary CFT/Kummer recovery

## Source and replay

- Branch: `local/k28-localized-mod2`.
- Source: `proof/K28OrdinaryKummerRecovery.lean` (202 lines, 9888 bytes).
- Source SHA-256: `A13CDFF5F5706B0285CDD3622DF7AF6B222568B5A719D6E001F0CE3FD87CAC00`.
- Lead independently read the full final source and rebuilt the registered module:
  `ORDINARY_RECOVERY_REGISTERED_RC=0`, elapsed `31674.4126 ms`, with the same hash.
  All eleven declarations pass `assert_axioms_only` using only the standard
  three axioms, and the build ends `Build completed successfully (29585 jobs)`.
  This is lead replay, not merely reliance on the producer. The lead replay
  `.txt` files remain local and are not part of the commit.
- No commit was made.
- Working directory for replay: `D:\Spaces\Lean\Elkies28-line1`.

Replay command (the exact successful command, with explicit outputs):

```powershell
lake env lean -j1 `
  -o research/elkies28-rank/generation/ordinary-kummer-recovery/K28OrdinaryKummerRecovery.olean `
  -i research/elkies28-rank/generation/ordinary-kummer-recovery/K28OrdinaryKummerRecovery.ilean `
  proof/K28OrdinaryKummerRecovery.lean
```

The source was compiled exactly twice under the resource cap. Attempt 1 returned RC=1 for an out-of-scope `EmbeddedNumberField` and an incorrect simplification. Attempt 2, after adding `open New` and replacing that simplification with `exact hc`, returned `LEAN_RC=0`. Logs are `compile-attempt-1.log` and `compile-attempt-2.log`. The successful artifacts have sizes 181960 bytes (`.olean`) and 26843 bytes (`.ilean`).

## Complete mathematical input

Every Kummer construction/result is for arbitrary `{K : Type} [Field K] [EmbeddedNumberField K]`, with:

```lean
(S : Set (New.FinPlace K)) (a : Kˣ)
(ha : New.IsTotallyPositive a.val)
(hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
(heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
(hsq : ∀ v ∈ S, IsSquare (algebraMap K (New.LocField v) a.val))
```

No further positivity, parity, local-square, generation, integral-relation, row, or residue hypotheses are used.

## Exact declarations and signatures

The source contains genuine `#print sig` commands for all declarations below; their complete elaborated output is in `compile-attempt-2.log`.

1. `K28Backward.quadraticLift {C : Type*} [CommGroup C] (χ : C →* Multiplicative (ZMod 2)) : C →* Multiplicative New.QZ`.
   It is `((New.QZ.ofZMod 2).comp χ.toAdditiveLeft).toMultiplicativeRight`.

2. `K28Backward.quadraticLift_apply ... (c : C)`:
   `quadraticLift χ c = Multiplicative.ofAdd (New.QZ.ofZMod 2 (χ c).toAdd)`.

3. `K28Backward.quadraticLift_injective {C : Type*} [CommGroup C] : Function.Injective (@quadraticLift C _)`.

4. `K28Backward.galoisQZOfClassCharacter_injective {K : Type} [Field K] [EmbeddedNumberField K] : Function.Injective (@galoisQZOfClassCharacter K _ _)`.
   Its proof uses ordinary idele-class surjectivity, quotient representatives for the Artin value, the application theorem, and `Multiplicative.toAdd.injective`.

5. `K28Backward.ordinaryKummerClassCharacter ... : ClassGroup (𝓞 K) →* Multiplicative New.QZ`.
   It is exactly `quadraticLift (Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq)`.

6. `K28Backward.ordinaryKummerClassCharacter_apply ... (c : ClassGroup (𝓞 K))`:
   the lifted value is `Multiplicative.ofAdd (New.QZ.ofZMod 2 (quadClassCharacter ... c).toAdd)` definitionally.

7. Main recovery:
   `K28Backward.galoisQZOfClassCharacter_ordinaryKummerClassCharacter ... : galoisQZOfClassCharacter (ordinaryKummerClassCharacter S a ha hodd heven hsq) = New.quadQZChar a`.
   This is equality on the whole Galois group. It uses `New.artinMap_surjective`, `galoisQZOfClassCharacter_apply`, the two definitionally equal idele-class maps, `ordinaryClassCharacter_ideleClassHom`, `ofZMod_quadraticIdeleCharacter`, and `New.QZChar.abelianLift_mk`.

8. Localized compatibility:
   `K28Backward.descendExtended_quadClassCharacter ... (hdesc : ∀ v ∈ S, quadClassCharacter ... v.classGroupMk = 1) : descendExtended S (quadClassCharacter ...) hdesc = quadLocalizedClassCharacter S a ha hodd heven hsq`.
   The proof is `rfl` by proof irrelevance and the existing definition. The descent remains in `ZMod 2`; lifting remains explicit before descent.

9. `K28Backward.eq_ordinaryKummerClassCharacter_of_galoisQZOfClassCharacter_eq ... {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ : galoisQZOfClassCharacter κ = New.quadQZChar a) : κ = ordinaryKummerClassCharacter S a ha hodd heven hsq`.

10. `K28Backward.eq_quadClassCharacter_of_galoisQZOfClassCharacter_quadraticLift_eq ... {χ : ClassGroup (𝓞 K) →* Multiplicative (ZMod 2)} (hχ : galoisQZOfClassCharacter (quadraticLift χ) = New.quadQZChar a) : χ = quadClassCharacter S a ha hodd heven hsq`.

11. Pointwise underlying-character comparison:
    `K28Backward.quadClassCharacter_apply_eq_of_galoisQZOfClassCharacter_quadraticLift_eq ... (hχ : ...) (c : ClassGroup (𝓞 K)) : χ c = quadClassCharacter S a ha hodd heven hsq c`.

For the actual K28 data, `Elkies28.K28ActualKummerCharacter.ordinaryCharacter` is definitionally the input `quadClassCharacter smallKPlaces ...`, and `localizedCharacter` is definitionally its `descendExtended`; hence the generic recovery and localized-compatibility theorems specialize without any new K28 assumption.

## Axiom audit

Every declaration above passed a real `assert_axioms_only` command. The successful compiler printed, for each declaration:

```text
axioms ok: <declaration> uses [propext, Classical.choice, Quot.sound]
```

No source occurrence of `sorry`, `admit`, `native_decide`, `opaque`, or `axiom` exists. The RC=1 first log's mention of `sorryAx` is Lean's error-recovery artifact for the failed first proof, not a source declaration in the successful build.

## Remaining global gap

This file proves only ordinary CFT/Kummer transport, injectivity, uniqueness, and localized compatibility. It does **not** prove `ordinaryPiModTwo` surjectivity, an `hrows` certificate, class generation, rank 28, independence from residue matrices, or any ordinary integral relation. It does not rename or replace the generation defect `δ = 0`.
