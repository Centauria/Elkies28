import K28DatumRawResidue

/-!
# Detect signed nonsquares using a left inverse of a character matrix

Each row uses the residue map from the integer ring at an actual K28 datum.
A field square of an integral element has an integral square root, so reduction
at that datum preserves squareness. The same row detects both signs because
its rational prime is 1 modulo 4. The character entries and the left inverse
are inputs; this file does not assert a particular table.
-/

open NumberField Matrix
open K28Cubic (K)

namespace Elkies28.K28ShortCharacterRank

open K28ClassTwoTorsionBridge K28RootDatum

/-- Reduce a square only after descending its root to the integer ring. -/
private lemma residue_isSquare (d : Datum) {a : 𝓞 K}
    (h : IsSquare (algebraMap (𝓞 K) K a)) : IsSquare (d.residueMap a) := by
  obtain ⟨y, hy⟩ := h
  have hi : IsIntegral (𝓞 K) (y ^ 2) :=
    IsIntegrallyClosed.isIntegral_iff.mpr ⟨a, by rwa [pow_two]⟩
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  apply IsSquare.map d.residueMap
  refine ⟨u, ?_⟩
  apply IsFractionRing.injective (R := 𝓞 K) (K := K)
  rwa [map_mul, hu]

private def paritySign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private lemma paritySign_add (a b : ZMod 2) :
    paritySign (a + b) = paritySign a * paritySign b := by decide +revert

variable {ι : Type*}

/-- A row of character values on the factors evaluates a binary product by
its mod-two dot product with the coefficient vector. -/
private lemma character_product (d : Datum) (z : ι → 𝓞 K) (m c : ι → ZMod 2)
    (hm : ∀ i, quadraticChar (ZMod d.rationalPrime) (d.residueMap (z i)) =
      if m i = 0 then 1 else -1) (s : Finset ι) :
    quadraticChar (ZMod d.rationalPrime)
        (d.residueMap (∏ i ∈ s, if c i = 0 then 1 else z i)) =
      paritySign (∑ i ∈ s, m i * c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [paritySign]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, map_mul, map_mul, ih, paritySign_add]
    have hbit (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert
    rcases hbit (c i) with h | h <;> simp [h, hm, paritySign]

private lemma binaryElement_coe [Fintype ι] (z : ι → 𝓞 K) (x : ι → Kˣ)
    (hx : ∀ i, (x i : K) = algebraMap (𝓞 K) K (z i)) (c : ι → ZMod 2) :
    (binaryElement x c : K) =
      algebraMap (𝓞 K) K (∏ i, if c i = 0 then 1 else z i) := by
  simp only [binaryElement, familyElement, Units.coe_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : c i = 0 <;> simp [binaryExponent, h, hx]

/-- A checked left inverse gives a detecting row for each nonzero vector.
The residue of `-1` is a square, so this one row excludes both signs. -/
theorem nonsquares_of_character_inverse
    (z : Fin 22 → 𝓞 K) (x : Fin 22 → Kˣ)
    (hx : ∀ i, (x i : K) = algebraMap (𝓞 K) K (z i))
    (D : Fin 22 → Datum) (h4 : ∀ j, (D j).rationalPrime % 4 = 1)
    (M N : Matrix (Fin 22) (Fin 22) (ZMod 2)) (hinv : N * M = 1)
    (hM : ∀ j i, quadraticChar (ZMod (D j).rationalPrime) ((D j).residueMap (z i)) =
      if M j i = 0 then 1 else -1) :
    ∀ c : Fin 22 → ZMod 2, c ≠ 0 →
      ¬ IsSquare (binaryElement x c : K) ∧ ¬ IsSquare (-(binaryElement x c : K)) := by
  intro c hc
  have hMc : M *ᵥ c ≠ 0 := by
    intro hz
    apply hc
    have h := congrArg (fun v => N *ᵥ v) hz
    simpa only [mulVec_mulVec, hinv, one_mulVec, mulVec_zero] using h
  obtain ⟨j, hj⟩ : ∃ j, (M *ᵥ c) j ≠ 0 := Function.ne_iff.mp hMc
  let a : 𝓞 K := ∏ i, if c i = 0 then 1 else z i
  have heval : quadraticChar (ZMod (D j).rationalPrime) ((D j).residueMap a) = -1 := by
    calc
      _ = paritySign ((M *ᵥ c) j) := character_product (D j) z (M j) c (hM j) Finset.univ
      _ = -1 := by simp [paritySign, hj]
  have hbad := quadraticChar_neg_one_iff_not_isSquare.mp heval
  have hsign : IsSquare (-1 : ZMod (D j).rationalPrime) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card, h4 j]
    decide
  rw [binaryElement_coe z x hx, ← map_neg]
  refine ⟨fun h => hbad (residue_isSquare (D j) h), fun h => hbad ?_⟩
  simpa only [map_neg, neg_mul_neg, one_mul] using hsign.mul (residue_isSquare (D j) h)

#print sig nonsquares_of_character_inverse
#print axioms nonsquares_of_character_inverse
assert_axioms_only nonsquares_of_character_inverse

end Elkies28.K28ShortCharacterRank
