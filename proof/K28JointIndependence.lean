import K28HiddenProduct
import K28RetainedLocalRank
import K28SquareProduct
import K28ShortSquareRank
import K28Audit.AxiomCheck

/-!
# Joint retained/hidden square-class independence

A joint relation is first projected to the short coordinates using the actual
retained local characters.  The remaining hidden product is totally positive;
if it is a signed square it is therefore a square, and the Kummer/Artin
injectivity theorem makes its character vector zero.  The resulting family of
fractional ideal square roots is an actual input to the existing two-rank
kernel estimate, not an assertion of ordinary generation.
-/

open NumberField IsDedekindDomain
open K28Cubic (K)
open scoped BigOperators nonZeroDivisors

namespace Elkies28.K28JointIndependence

open K28ClassTwoTorsionBridge K28ActualTwoTorsionShort K28RetainedQuadratic
open K28HiddenCharacterBasis K28HiddenKummerData K28HiddenProduct
open K28RetainedLocalRank K28SquareProduct K28ShortSquareRank
open K28IntegralKernelObstruction

noncomputable section

/-- The union of the short radicands and the hidden Kummer radicands. -/
def jointUnit : (Fin 22 ⊕ Fin hiddenDim) → Kˣ :=
  Sum.elim shortUnit hiddenUnit

/-- Their genuine fractional-ideal square roots. -/
def hiddenIdeal (i : Fin hiddenDim) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (hiddenKummerData (hiddenBasis i)).J

/-- Their genuine fractional-ideal square roots. -/
def jointIdeal : (Fin 22 ⊕ Fin hiddenDim) → (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Sum.elim shortIdeal hiddenIdeal

 theorem jointIdeal_sq (i : Fin 22 ⊕ Fin hiddenDim) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (jointUnit i : K) =
      (jointIdeal i : FractionalIdeal (𝓞 K)⁰ K) ^ 2 := by
  cases i with
  | inl i => exact shortIdeal_sq i
  | inr i => exact hiddenUnit_spanSquare i

/-- The retained local characters kill the short part of any signed joint square. -/
theorem joint_short_eq_zero_of_signedSquare (c : Fin 22 ⊕ Fin hiddenDim → ZMod 2)
    (hs : SignedSquare (binaryElement jointUnit c : K)) : c ∘ Sum.inl = 0 := by
  apply retained_short_eq_zero_of_signed_local_squares
  intro j
  let L := New.LocField (retainedDatum j).primeIdeal
  have hs' := SignedSquare.map (algebraMap K L) hs
  rw [jointUnit, binaryElement_sum] at hs'
  simp only [Units.val_mul, map_mul] at hs'
  have hh := hidden_binary_localSquare (c ∘ Sum.inr) j
  have hh0 : algebraMap K L (binaryElement hiddenUnit (c ∘ Sum.inr) : K) ≠ 0 := by
    exact (map_ne_zero (algebraMap K L)).2 (Units.ne_zero _)
  have hres := SignedSquare.of_mul_right hs' hh hh0
  simpa only [SignedSquare, map_neg] using hres

/-- A signed joint square has no nonzero coefficient vector. -/
theorem joint_eq_zero_of_signedSquare (c : Fin 22 ⊕ Fin hiddenDim → ZMod 2)
    (hs : SignedSquare (binaryElement jointUnit c : K)) : c = 0 := by
  have hshort := joint_short_eq_zero_of_signedSquare c hs
  have hsplit := binaryElement_sum shortUnit hiddenUnit c
  have hshortElem : binaryElement shortUnit (c ∘ Sum.inl) = 1 := by
    rw [hshort]
    simp [binaryElement, familyElement, binaryExponent]
  have hhiddenSigned : SignedSquare (binaryElement hiddenUnit (c ∘ Sum.inr) : K) := by
    change SignedSquare (binaryElement (Sum.elim shortUnit hiddenUnit) c : K) at hs
    rw [hsplit, hshortElem, one_mul] at hs
    exact hs
  have hhiddenSquare : IsSquare (binaryElement hiddenUnit (c ∘ Sum.inr) : K) := by
    rcases hhiddenSigned with h | h
    · exact h
    · exact (hidden_binary_not_neg_square (c ∘ Sum.inr) h).elim
  have hhidden := hidden_binary_eq_zero_of_isSquare (c ∘ Sum.inr) hhiddenSquare
  funext i
  cases i with
  | inl i => exact congrFun hshort i
  | inr i => exact congrFun hhidden i

/-- Signed independence of the actual joint radicand family. -/
theorem joint_nonsquares : ∀ c : Fin 22 ⊕ Fin hiddenDim → ZMod 2, c ≠ 0 →
    ¬ IsSquare (binaryElement jointUnit c : K) ∧
      ¬ IsSquare (-(binaryElement jointUnit c : K)) := by
  intro c hc
  constructor
  · intro hs
    apply hc
    exact joint_eq_zero_of_signedSquare c (Or.inl hs)
  · intro hs
    apply hc
    exact joint_eq_zero_of_signedSquare c (Or.inr hs)

/-- The joint family gives the AB1 dimension inequality. -/
theorem twentytwo_add_hiddenDim_le_twoRank_add_two :
    22 + hiddenDim ≤ ClassCount.twoRank OrdinaryClassGroup28 + 2 := by
  have h := card_le_twoRank_add_two jointIdeal jointUnit jointIdeal_sq joint_nonsquares
  simpa [Fintype.card_sum, Fintype.card_fin] using h

/-- Equivalently, the hidden dimension plus twenty is a lower bound for the
ordinary two-rank.  This is not an exact class-number assertion. -/
theorem twenty_add_hiddenDim_le_twoRank :
    20 + hiddenDim ≤ ClassCount.twoRank OrdinaryClassGroup28 := by
  have h := twentytwo_add_hiddenDim_le_twoRank_add_two
  omega

end

#print sig jointUnit
#print sig jointIdeal
#print sig jointIdeal_sq
#print sig joint_short_eq_zero_of_signedSquare
#print sig joint_eq_zero_of_signedSquare
#print sig joint_nonsquares
#print sig twentytwo_add_hiddenDim_le_twoRank_add_two
#print sig twenty_add_hiddenDim_le_twoRank
#print axioms jointUnit
#print axioms jointIdeal
#print axioms jointIdeal_sq
#print axioms joint_short_eq_zero_of_signedSquare
#print axioms joint_eq_zero_of_signedSquare
#print axioms joint_nonsquares
#print axioms twentytwo_add_hiddenDim_le_twoRank_add_two
#print axioms twenty_add_hiddenDim_le_twoRank
assert_axioms_only jointUnit jointIdeal jointIdeal_sq joint_short_eq_zero_of_signedSquare
  joint_eq_zero_of_signedSquare joint_nonsquares twentytwo_add_hiddenDim_le_twoRank_add_two
  twenty_add_hiddenDim_le_twoRank

end Elkies28.K28JointIndependence
