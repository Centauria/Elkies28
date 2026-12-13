import K28PilotThreeRows
import K28LocalizedResidualRow
import K28Audit.AxiomCheck

/-! # Four concrete certified localized rows, including residual slot zero

The set of labelled positions is finite and explicit.  This does not assert
that the certified non-scalar source-row family is exhausted.  It also makes
no claim about ordinary square-class generation or the original rank target.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28PilotFourRows
noncomputable section
open scoped Classical

open Elkies28.K28LocalizedMod2Characters Elkies28.K28TwoLocal
open Elkies28.K28CertifiedRowKernel Elkies28.K28PilotThreeRows

/-- Three previously certified source rows and the first residual-side row. -/
def pilotFourPositions : Fin 4 → Fin 92618 := ![11730, 57766, 4720, 83418]

/-- The four actual source equations, with no premise on other row relations. -/
theorem localizedRows_at_pilotFourPositions (χ : Character) (j : Fin 4) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotFourPositions j)) = 0 := by
  fin_cases j
  · exact Elkies28.K28PilotLocalizedRows.localizedRowZero_at_certifiedIndex χ
  · exact Elkies28.K28PilotLocalizedRows.localizedRowOne_at_certifiedIndex χ
  · exact Elkies28.K28LocalizedNextRow.localizedNextRow_at_certifiedIndex χ
  · exact Elkies28.K28LocalizedResidualRow.localizedResidualRowZero_at_certifiedIndex χ

/-- All four source indices are in the non-scalar source range.  This concerns
only these four labelled cases, not the complete certified non-scalar family. -/
theorem pilotFourPositions_nonScalar (j : Fin 4) :
    (certifiedRow (pilotFourPositions j)).val < 133640 := by
  fin_cases j
  · change (certifiedRow (11730 : Fin 92618)).val < 133640
    rw [Elkies28.K28PilotIndices.certifiedRow_11730]
    norm_num
  · change (certifiedRow (57766 : Fin 92618)).val < 133640
    rw [Elkies28.K28PilotIndices.certifiedRow_57766]
    norm_num
  · change (certifiedRow (4720 : Fin 92618)).val < 133640
    rw [Elkies28.K28LocalizedNextRow.certifiedRow_4720]
    norm_num
  · change (certifiedRow (83418 : Fin 92618)).val < 133640
    rw [Elkies28.K28LocalizedResidualRow.certifiedRow_83418]
    norm_num

/-- The same four statements take the form needed in the eventual non-scalar
source-row family.  The remaining universal finite-index obligation is explicit. -/
theorem localizedNonScalarRows_at_pilotFourPositions (χ : Character) (j : Fin 4)
    (_ : (certifiedRow (pilotFourPositions j)).val < 133640) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotFourPositions j)) = 0 :=
  localizedRows_at_pilotFourPositions χ j

#print sig localizedRows_at_pilotFourPositions
#print sig pilotFourPositions_nonScalar
#print sig localizedNonScalarRows_at_pilotFourPositions
assert_axioms_only localizedRows_at_pilotFourPositions
assert_axioms_only pilotFourPositions_nonScalar
assert_axioms_only localizedNonScalarRows_at_pilotFourPositions

end
end Elkies28.K28PilotFourRows
