import New.Congruences.FirstOrder.RibetLayerMinus

/-!
# Non-vacuity controls for the realized cyclotomic layer

These are reverse checks on the objects used by the literal DKSW endpoint.  In
particular, the layer Galois group is never trivial (also when `b = 0`), and a
prime with trivial decomposition group has a genuinely nontrivial orbit.
No unit-existence or annihilation statement is assumed.
-/

noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.SemanticAudit

variable (p : ℕ) [ThePrime p] (E : Type) [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] (b : ℕ)

local notation "F" => maximalRealSubfield E
local notation "H" => layerField p E b
local notation "G" => RibetLayerGroup p E b

/-- Complex conjugation is a nontrivial element of the actual layer Galois
group, uniformly in the cyclotomic depth.  The proof uses its sign character,
so it does not rely on a possibly-vacuous finite-quotient argument. -/
theorem layerConjugation_ne_one : layerConjugation p E b ≠ 1 := by
  intro h
  have hs := layerSign_action p E b ℤ (1 : Gal(Ω/E)) true
  change (layerSign p E b ℤ (layerConjugation p E b) : ℤ) = -1 at hs
  rw [h] at hs
  norm_num [layerSign] at hs

/-- The nontrivial conjugation is an involution. -/
theorem layerConjugation_order_two_data :
    layerConjugation p E b * layerConjugation p E b = 1 ∧
      layerConjugation p E b ≠ 1 :=
  ⟨layerConj_sq b, layerConjugation_ne_one p E b⟩

/-- The native sign character, with complex coefficients. -/
abbrev layerComplexSign : G →* ℂˣ := layerSign p E b ℂ

/-- This explicit complex character is odd at genuine complex conjugation. -/
theorem layerComplexSign_conj :
    (layerComplexSign p E b (layerConjugation p E b) : ℂ) = -1 :=
  layerSign_action p E b ℂ (1 : Gal(Ω/E)) true

/-- In particular, the actual finite layer always has an odd complex
character; the odd-character family in the analytic reading is not empty. -/
theorem exists_odd_complex_character :
    ∃ χ : G →* ℂˣ, (χ (layerConjugation p E b) : ℂ) = -1 :=
  ⟨layerComplexSign p E b, layerComplexSign_conj p E b⟩

/-- Complete splitting (trivial stabilizer) forces complex conjugation to move
the selected finite prime.  Thus the orbit used in the character identity is
not a one-point or otherwise degenerate orbit. -/
theorem conjugation_moves_of_trivial_stabilizer
    (P : FinPlace H)
    (hsplit : ∀ g : G, g • P = P → g = 1) :
    layerConjugation p E b • P ≠ P := by
  intro hfix
  exact layerConjugation_ne_one p E b (hsplit _ hfix)

/-- Package the preceding control as two explicit distinct places in the same
Galois orbit. -/
theorem exists_ne_in_orbit_of_trivial_stabilizer
    (P : FinPlace H)
    (hsplit : ∀ g : G, g • P = P → g = 1) :
    ∃ g : G, g • P ≠ P :=
  ⟨layerConjugation p E b, conjugation_moves_of_trivial_stabilizer p E b P hsplit⟩

#print axioms layerConjugation_ne_one
#print axioms layerConjugation_order_two_data
#print axioms layerComplexSign_conj
#print axioms exists_odd_complex_character
#print axioms conjugation_moves_of_trivial_stabilizer
#print axioms exists_ne_in_orbit_of_trivial_stabilizer

end DKSW.SemanticAudit
