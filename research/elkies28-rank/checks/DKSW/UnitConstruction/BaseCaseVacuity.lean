import Lib.General.NumberTheory.LatticeCovolumes

/-!
# The `HasUnitSubStar` hypothesis excludes the rational-real-base case

For a CM field `E`, the already-proved Minkowski-bound theorem
`HasUnitSubStar.two_le_numInfPlaces` gives at least two infinite places.  Since
`E / maximalRealSubfield E` is quadratic and `E` is totally complex, this is
exactly the assertion that the maximal real subfield has degree at least two
over `Q`.  In particular, the `n = 1` case cannot occur in the literal DKSW
endpoint under its `HasUnitSubStar E` implication.  This is a scope/non-vacuity
control, not a proof of the Brumer--Stark unit theorem.
-/

noncomputable section
open scoped Classical
open NumberField

namespace DKSW.SemanticAudit

variable (E : Type) [Field E] [NumberField E] [IsCMField E]
  [New.HasUnitSubStar E]

/-- The real-base degree is at least two under `HasUnitSubStar`. -/
theorem two_le_finrank_maximalRealSubfield :
    2 ≤ Module.finrank ℚ (maximalRealSubfield E) := by
  let : New.CMType E := ⟨⟩
  have hp := New.HasUnitSubStar.two_le_numInfPlaces (E := E)
  have hquad : Module.finrank (maximalRealSubfield E) E = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E
  have hmul := Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E
  rw [hquad] at hmul
  have hcomplex := New.finrank_eq_two_mul_card_infinitePlace E
  change 2 ≤ New.Core.numInfPlaces E at hp
  omega

/-- In particular `n = [E⁺ : Q] = 1` is impossible with the literal
endpoint's `HasUnitSubStar E` hypothesis. -/
theorem finrank_maximalRealSubfield_ne_one :
    Module.finrank ℚ (maximalRealSubfield E) ≠ 1 := by
  have h := two_le_finrank_maximalRealSubfield E
  omega

#print axioms two_le_finrank_maximalRealSubfield
#print axioms finrank_maximalRealSubfield_ne_one

end DKSW.SemanticAudit
