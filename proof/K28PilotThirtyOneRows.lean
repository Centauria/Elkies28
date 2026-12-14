import K28PilotTwentySevenRows
import K28ResidualRowBatchSix
import K28Audit.AxiomCheck

/-!
# Thirty-one explicitly proved localized certified-row evaluation instances

The twenty-seven earlier positions are followed by positions 83459 through
83462 from `K28ResidualRowBatchSix`.  The last four include one source already
covered by the scalar-tail theorem (138691); it is not called a new non-scalar
raw-principal certificate.  No completeness or global generation is asserted.
-/

open Polynomial NumberField IsDedekindDomain
open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel

namespace Elkies28.K28PilotThirtyOneRows

noncomputable section
open scoped Classical

/-- The exact finite family, not a claim about the other certified positions. -/
def pilotThirtyOnePositions : Fin 31 → Fin 92618 :=
  Fin.append Elkies28.K28PilotTwentySevenRows.pilotTwentySevenPositions
    ![83459, 83460, 83461, 83462]

theorem localizedRows_at_pilotThirtyOnePositions (χ : Character) (j : Fin 31) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotThirtyOnePositions j)) = 0 := by
  refine Fin.addCases (m := 27) (n := 4)
    (motive := fun j : Fin (27 + 4) =>
      Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotThirtyOnePositions j)) = 0) ?_ ?_ j
  · intro j
    simpa only [pilotThirtyOnePositions, Fin.append_left] using
      Elkies28.K28PilotTwentySevenRows.localizedRows_at_pilotTwentySevenPositions χ j
  · intro j
    simp only [pilotThirtyOnePositions, Fin.append_right]
    fin_cases j
    · exact Elkies28.K28ResidualRowBatchSix.Source47998.localizedResidualRow47998_at_certifiedIndex χ
    · exact Elkies28.K28ResidualRowBatchSix.Source32431.localizedResidualRow32431_at_certifiedIndex χ
    · exact Elkies28.K28ResidualRowBatchSix.Source138691.localizedResidualRow138691_at_certifiedIndex χ
    · exact Elkies28.K28ResidualRowBatchSix.Source70985.localizedResidualRow70985_at_certifiedIndex χ

/-- The conclusion is restricted explicitly to this finite range. -/
theorem localizedRows_on_pilotThirtyOneRange (χ : Character) {k : Fin 92618}
    (hk : k ∈ Set.range pilotThirtyOnePositions) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0 := by
  obtain ⟨j, rfl⟩ := hk
  exact localizedRows_at_pilotThirtyOnePositions χ j

assert_axioms_only localizedRows_at_pilotThirtyOnePositions
assert_axioms_only localizedRows_on_pilotThirtyOneRange
#print sig localizedRows_at_pilotThirtyOnePositions
#print sig localizedRows_on_pilotThirtyOneRange

end
end Elkies28.K28PilotThirtyOneRows
