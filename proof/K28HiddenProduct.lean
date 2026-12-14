import K28HiddenKummerData
import K28SquareProduct
import K28Audit.AxiomCheck

open scoped NumberField Classical BigOperators nonZeroDivisors
open New NumberField IsDedekindDomain

noncomputable section

namespace Elkies28.K28HiddenProduct

open Elkies28.K28HiddenCharacterBasis
open Elkies28.K28HiddenKummerData
open Elkies28.K28RetainedQuadratic
open Elkies28.K28ClassTwoTorsionBridge

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- The chosen Kummer unit attached to a hidden basis vector. -/
def hiddenUnit (i : Fin hiddenDim) : K28Cubic.Kˣ :=
  (hiddenKummerData (hiddenBasis i)).a

/-- Each hidden basis unit is totally positive. -/
theorem hiddenUnit_positive (i : Fin hiddenDim) :
    New.IsTotallyPositive (hiddenUnit i).val :=
  hiddenKummerData_positive (hiddenBasis i)

/-- Each hidden basis unit is a square in every retained finite completion. -/
theorem hiddenUnit_localSquare (i : Fin hiddenDim) (j : Fin 22) :
    IsSquare (algebraMap K28Cubic.K
      (New.LocField (retainedDatum j).primeIdeal) (hiddenUnit i).val) :=
  hiddenKummerData_localSquare (hiddenBasis i) j

/-- The chosen fractional ideal is a genuine square root of each basis unit's span. -/
theorem hiddenUnit_spanSquare (i : Fin hiddenDim) :
    FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (hiddenUnit i : K28Cubic.K) =
      ((hiddenKummerData (hiddenBasis i)).J :
        FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ 2 :=
  hiddenKummerData_spanSquare (hiddenBasis i)

/-- The Galois character attached to a hidden basis unit. -/
theorem hiddenUnit_galois (i : Fin hiddenDim) :
    K28Backward.galoisQZOfClassCharacter (hiddenQZ (hiddenBasis i)) =
      New.quadQZChar (hiddenUnit i) :=
  hiddenKummerData_galois (hiddenBasis i)

/-- Every binary product of hidden basis units is locally square at all retained primes. -/
theorem hidden_binary_localSquare (c : Fin hiddenDim → ZMod 2) (j : Fin 22) :
    IsSquare (algebraMap K28Cubic.K
      (New.LocField (retainedDatum j).primeIdeal)
      (binaryElement hiddenUnit c : K28Cubic.K)) := by
  apply K28SquareProduct.isSquare_binaryElement_map
    (algebraMap K28Cubic.K (New.LocField (retainedDatum j).primeIdeal)) hiddenUnit
  intro i
  exact hiddenUnit_localSquare i j

/-- Every binary product of hidden basis units is totally positive. -/
theorem hidden_binary_positive (c : Fin hiddenDim → ZMod 2) :
    New.IsTotallyPositive (binaryElement hiddenUnit c : K28Cubic.K) := by
  intro φ
  simp only [binaryElement, familyElement, Units.coe_prod, map_prod]
  apply Finset.prod_pos
  intro i _
  by_cases hc : c i = 0
  · simp [binaryExponent, hc]
  · simpa [binaryExponent, hc] using hiddenUnit_positive i φ

/-- The binary-to-`ℚ/ℤ` lift is additive in the hidden character. -/
theorem hiddenQZ_add (χ η : hiddenCharacters) :
    hiddenQZ (χ + η) = hiddenQZ χ * hiddenQZ η := by
  ext c
  change New.QZ.ofZMod 2
      (χ.1 (Additive.ofMul c) + η.1 (Additive.ofMul c)) =
    New.QZ.ofZMod 2 (χ.1 (Additive.ofMul c)) +
      New.QZ.ofZMod 2 (η.1 (Additive.ofMul c))
  exact map_add _ _ _

/-- The lift turns every finite sum of hidden characters into a product. -/
theorem hiddenQZ_sum_on {ι : Type*} (s : Finset ι) (f : ι → hiddenCharacters) :
    hiddenQZ (∑ i ∈ s, f i) = ∏ i ∈ s, hiddenQZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, hiddenQZ_add, ih]

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  decide +revert

/-- The lift of a binary linear combination is the corresponding binary product. -/
theorem hiddenQZ_sum (c : Fin hiddenDim → ZMod 2) :
    hiddenQZ (∑ i, c i • hiddenBasis i) =
      ∏ i, hiddenQZ (hiddenBasis i) ^ binaryExponent c i := by
  rw [hiddenQZ_sum_on]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hc : c i = 0
  · simp [binaryExponent, hc]
  · have hc1 : c i = 1 := (zmodTwo_eq_zero_or_one (c i)).resolve_left hc
    simp [binaryExponent, hc1]

private theorem quadQZChar_one :
    New.quadQZChar (1 : K28Cubic.Kˣ) = 0 :=
  (New.quadQZChar_eq_zero_iff_isSquare 1).2 ⟨1, by simp⟩

private theorem galoisQZ_hidden_term (c : Fin hiddenDim → ZMod 2) (i : Fin hiddenDim) :
    K28Backward.galoisQZOfClassCharacter
      (hiddenQZ (hiddenBasis i) ^ binaryExponent c i) =
    New.quadQZChar (hiddenUnit i ^ binaryExponent c i) := by
  by_cases hc : c i = 0
  · simp [binaryExponent, hc, K28Backward.galoisQZOfClassCharacter_one, quadQZChar_one]
  · have hc1 : c i = 1 := (zmodTwo_eq_zero_or_one (c i)).resolve_left hc
    simpa [binaryExponent, hc, hc1] using hiddenUnit_galois i

private theorem galoisQZ_hidden_prod_on (c : Fin hiddenDim → ZMod 2)
    (s : Finset (Fin hiddenDim)) :
    K28Backward.galoisQZOfClassCharacter
      (∏ i ∈ s, hiddenQZ (hiddenBasis i) ^ binaryExponent c i) =
    New.quadQZChar (∏ i ∈ s, hiddenUnit i ^ binaryExponent c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      rw [K28Backward.galoisQZOfClassCharacter_one, quadQZChar_one]
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      rw [K28Backward.galoisQZOfClassCharacter_mul, ih,
        galoisQZ_hidden_term, New.quadQZChar_mul]

/-- The Galois character of a binary hidden product is its quadratic Kummer character. -/
theorem galoisQZ_hidden_binary (c : Fin hiddenDim → ZMod 2) :
    K28Backward.galoisQZOfClassCharacter
      (∏ i, hiddenQZ (hiddenBasis i) ^ binaryExponent c i) =
    New.quadQZChar (binaryElement hiddenUnit c) := by
  simpa [binaryElement, familyElement] using galoisQZ_hidden_prod_on c Finset.univ

/-- A square binary product of hidden basis units has zero coefficient vector. -/
theorem hidden_binary_eq_zero_of_isSquare (c : Fin hiddenDim → ZMod 2)
    (hs : IsSquare (binaryElement hiddenUnit c : K28Cubic.K)) : c = 0 := by
  have hunit : IsSquare (binaryElement hiddenUnit c) := Units.isSquare_coe_iff.mp hs
  have hquad : New.quadQZChar (binaryElement hiddenUnit c) = 0 :=
    (New.quadQZChar_eq_zero_iff_isSquare _).2 hunit
  have hprod : (∏ i, hiddenQZ (hiddenBasis i) ^ binaryExponent c i) = 1 := by
    apply K28Backward.galoisQZOfClassCharacter_injective
    rw [galoisQZ_hidden_binary, K28Backward.galoisQZOfClassCharacter_one]
    exact hquad
  apply hidden_sum_eq_zero c
  apply (hiddenQZ_eq_one_iff _).1
  rw [hiddenQZ_sum]
  exact hprod

/-- No binary product of totally positive hidden basis units has square negative. -/
theorem hidden_binary_not_neg_square (c : Fin hiddenDim → ZMod 2) :
    ¬ IsSquare (-(binaryElement hiddenUnit c : K28Cubic.K)) := by
  obtain ⟨r₁, r₂, r₃, h₁₂, h₂₃, h₁, h₂, h₃⟩ := K28Cubic.hR_three_roots
  let φ := K28TotallyReal.realEmb r₁ h₁
  rintro ⟨z, hz⟩
  have hmap := congrArg φ hz
  have hpos := hidden_binary_positive c φ
  simp only [map_neg, map_mul] at hmap
  nlinarith [sq_nonneg (φ z)]

/-- A nonzero binary hidden product is neither a square nor the negative of a square. -/
theorem hidden_binary_nonsquares (c : Fin hiddenDim → ZMod 2) (hc : c ≠ 0) :
    ¬ IsSquare (binaryElement hiddenUnit c : K28Cubic.K) ∧
      ¬ IsSquare (-(binaryElement hiddenUnit c : K28Cubic.K)) := by
  exact ⟨fun hs => hc (hidden_binary_eq_zero_of_isSquare c hs),
    hidden_binary_not_neg_square c⟩

#print sig hiddenUnit
#print sig hiddenUnit_positive
#print sig hiddenUnit_localSquare
#print sig hiddenUnit_spanSquare
#print sig hiddenUnit_galois
#print sig hidden_binary_localSquare
#print sig hidden_binary_positive
#print sig hiddenQZ_add
#print sig hiddenQZ_sum_on
#print sig hiddenQZ_sum
#print sig galoisQZ_hidden_binary
#print sig hidden_binary_eq_zero_of_isSquare
#print sig hidden_binary_not_neg_square
#print sig hidden_binary_nonsquares

#print axioms hiddenUnit
#print axioms hiddenUnit_positive
#print axioms hiddenUnit_localSquare
#print axioms hiddenUnit_spanSquare
#print axioms hiddenUnit_galois
#print axioms hidden_binary_localSquare
#print axioms hidden_binary_positive
#print axioms hiddenQZ_add
#print axioms hiddenQZ_sum_on
#print axioms hiddenQZ_sum
#print axioms galoisQZ_hidden_binary
#print axioms hidden_binary_eq_zero_of_isSquare
#print axioms hidden_binary_not_neg_square
#print axioms hidden_binary_nonsquares

assert_axioms_only hiddenUnit hiddenUnit_positive hiddenUnit_localSquare
assert_axioms_only hiddenUnit_spanSquare hiddenUnit_galois
assert_axioms_only hidden_binary_localSquare hidden_binary_positive
assert_axioms_only hiddenQZ_add hiddenQZ_sum_on hiddenQZ_sum galoisQZ_hidden_binary
assert_axioms_only hidden_binary_eq_zero_of_isSquare hidden_binary_not_neg_square
assert_axioms_only hidden_binary_nonsquares

end Elkies28.K28HiddenProduct
