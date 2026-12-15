import K28RetainedQuadratic
import K28ResidueLocalBridge
import K28Audit.AxiomCheck

/-!
# Retained residue rank from local squareness

A signed local square at every checked retained prime is enough to make the
short-character vector vanish.  The hidden Kummer factor is handled by the
next module; this file only supplies the finite-field linear-algebra step.
-/

open NumberField Matrix IsDedekindDomain
open K28Cubic (K)
open scoped BigOperators nonZeroDivisors

namespace Elkies28.K28RetainedLocalRank

open K28ClassTwoTorsionBridge K28RootDatum K28RetainedQuadratic
open K28ActualTwoTorsionShort K28IntegralTriple
open K28ResidueLocalBridge

noncomputable section

private def paritySign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private lemma paritySign_add (a b : ZMod 2) :
    paritySign (a + b) = paritySign a * paritySign b := by decide +revert

private lemma character_product (d : Datum) (z : Fin 22 → 𝓞 K) (m c : Fin 22 → ZMod 2)
    (hm : ∀ i, quadraticChar (ZMod d.rationalPrime) (d.residueMap (z i)) =
      if m i = 0 then 1 else -1) (s : Finset (Fin 22)) :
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

private lemma binaryElement_coe (z : Fin 22 → 𝓞 K) (x : Fin 22 → Kˣ)
    (hx : ∀ i, (x i : K) = algebraMap (𝓞 K) K (z i)) (c : Fin 22 → ZMod 2) :
    (binaryElement x c : K) =
      algebraMap (𝓞 K) K (∏ i, if c i = 0 then 1 else z i) := by
  simp only [binaryElement, familyElement, Units.coe_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : c i = 0 <;> simp [binaryExponent, h, hx]

/-- A signed square in every checked completion has zero retained character
vector.  The sign is allowed independently at each place; `p = 1 mod 4`
turns the negative case back into the positive residue case. -/
theorem eq_zero_of_signed_local_squares_of_character_inverse
    (z : Fin 22 → 𝓞 K) (x : Fin 22 → Kˣ)
    (hx : ∀ i, (x i : K) = algebraMap (𝓞 K) K (z i))
    (D : Fin 22 → Datum) (h4 : ∀ j, (D j).rationalPrime % 4 = 1)
    (M N : Matrix (Fin 22) (Fin 22) (ZMod 2)) (hinv : N * M = 1)
    (hM : ∀ j i, quadraticChar (ZMod (D j).rationalPrime) ((D j).residueMap (z i)) =
      if M j i = 0 then 1 else -1)
    (c : Fin 22 → ZMod 2)
    (hsq : ∀ j, IsSquare (algebraMap K (New.LocField (D j).primeIdeal)
        (binaryElement x c : K)) ∨
      IsSquare (algebraMap K (New.LocField (D j).primeIdeal)
        (-(binaryElement x c : K)))) : c = 0 := by
  classical
  by_contra hc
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
  apply hbad
  have hsign : IsSquare (-1 : ZMod (D j).rationalPrime) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card, h4 j]
    decide
  have ha : (a : K) = (binaryElement x c : K) := by
    dsimp [a]
    exact (binaryElement_coe z x hx c).symm
  have hna : ((-a : 𝓞 K) : K) = -(binaryElement x c : K) := by
    simp only [map_neg, ha]
  rcases hsq j with hs | hs
  · apply isSquare_residueMap_of_isSquare_algebraMap (D j) a
    rw [ha]
    exact hs
  · have hn : IsSquare ((D j).residueMap (-a)) := by
      apply isSquare_residueMap_of_isSquare_algebraMap (D j) (-a)
      rw [hna]
      exact hs
    simpa [map_neg] using hn.div hsign

/-- The actual retained matrix detects every signed local square class of the
22 short integral representatives. -/
theorem retained_short_eq_zero_of_signed_local_squares (c : Fin 22 → ZMod 2)
    (hsq : ∀ j, IsSquare (algebraMap K (New.LocField (retainedDatum j).primeIdeal)
        (binaryElement shortUnit c : K)) ∨
      IsSquare (algebraMap K (New.LocField (retainedDatum j).primeIdeal)
        (-(binaryElement shortUnit c : K)))) : c = 0 :=
  eq_zero_of_signed_local_squares_of_character_inverse
    (fun i => eval (shortZ i)) shortUnit (fun _ => rfl)
    retainedDatum retained_four retainedMatrix retainedInverse
    retained_character_inverse retained_character_values c hsq

end

#print sig eq_zero_of_signed_local_squares_of_character_inverse
#print sig retained_short_eq_zero_of_signed_local_squares
#print axioms eq_zero_of_signed_local_squares_of_character_inverse
#print axioms retained_short_eq_zero_of_signed_local_squares
assert_axioms_only eq_zero_of_signed_local_squares_of_character_inverse
  retained_short_eq_zero_of_signed_local_squares

end Elkies28.K28RetainedLocalRank
