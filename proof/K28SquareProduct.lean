import K28ClassTwoTorsionBridge
import K28Audit.AxiomCheck

open scoped BigOperators

namespace Elkies28.K28SquareProduct

open K28ClassTwoTorsionBridge

noncomputable section

variable {F L : Type*} [Field F] [Field L]

/-- A square or its negative, useful for the signed unit correction. -/
def SignedSquare (a : L) : Prop := IsSquare a ∨ IsSquare (-a)

lemma SignedSquare.map (f : F →+* L) {a : F} (h : SignedSquare a) :
    SignedSquare (f a) := by
  rcases h with h | h
  · exact Or.inl (h.map f)
  · exact Or.inr (by simpa only [map_neg] using h.map f)

lemma SignedSquare.of_mul_right {s h : L} (hs : SignedSquare (s * h))
    (hh : IsSquare h) (hh0 : h ≠ 0) : SignedSquare s := by
  rcases hs with hs | hs
  · left
    simpa only [mul_div_cancel_right₀ _ hh0] using hs.div hh
  · right
    simpa only [neg_mul, neg_div, mul_div_cancel_right₀ _ hh0] using hs.div hh

lemma isSquare_binaryElement_map {ι : Type*} [Fintype ι]
    (f : F →+* L) (x : ι → Fˣ) (h : ∀ i, IsSquare (f (x i : F))) (c : ι → ZMod 2) :
    IsSquare (f (binaryElement x c : F)) := by
  simp only [binaryElement, familyElement, Units.coe_prod, map_prod]
  apply Finset.isSquare_prod
  intro i _
  by_cases hc : c i = 0
  · simp [binaryExponent, hc]
  · simpa [binaryExponent, hc] using h i

lemma binaryElement_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → Fˣ) (y : κ → Fˣ) (c : ι ⊕ κ → ZMod 2) :
    binaryElement (Sum.elim x y) c =
      binaryElement x (c ∘ Sum.inl) * binaryElement y (c ∘ Sum.inr) := by
  apply Units.ext
  simp only [binaryElement, familyElement, Units.val_mul, Units.coe_prod]
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    by_cases h : c (Sum.inl i) = 0 <;> simp [binaryExponent, h]
  · apply Finset.prod_congr rfl
    intro i _
    by_cases h : c (Sum.inr i) = 0 <;> simp [binaryExponent, h]

end

#print sig SignedSquare
#print sig SignedSquare.map
#print sig SignedSquare.of_mul_right
#print sig isSquare_binaryElement_map
#print sig binaryElement_sum
#print axioms SignedSquare
#print axioms SignedSquare.map
#print axioms SignedSquare.of_mul_right
#print axioms isSquare_binaryElement_map
#print axioms binaryElement_sum
assert_axioms_only SignedSquare SignedSquare.map SignedSquare.of_mul_right
  isSquare_binaryElement_map binaryElement_sum

end Elkies28.K28SquareProduct
