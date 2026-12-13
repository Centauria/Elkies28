import K28LocalizedNextRow
import K28LocalizedResidualRow
import K28ResidualRow109300
import K28ResidualRow31408
import K28ResidualRow89675
import K28PilotLocalizedRows
import K28CertifiedLocalizedRowEndpoint
import K28Audit.AxiomCheck

/-!
# Seven explicitly known localized certified positions

This is only a finite seven-case wrapper around separately proved relations.
It does not supply the remaining certified non-scalar family, ordinary
modulo-square generation, or the original rank theorem.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000

open Elkies28.K28LocalizedMod2Characters Elkies28.K28TwoLocal
open Elkies28.K28CertifiedRowKernel

namespace Elkies28.K28PilotSevenRows

/-- Exactly the seven proved source rows 0, 1, 2, 34672, 109300, 31408, 89675. -/
def pilotSevenPositions : Fin 7 → Fin 92618 :=
  ![11730, 57766, 4720, 83418, 83436, 83419, 83421]

/-- The actual localized row equations at exactly these seven positions. -/
theorem localizedRows_at_pilotSevenPositions (χ : Character) (j : Fin 7) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotSevenPositions j)) = 0 := by
  fin_cases j
  · exact Elkies28.K28PilotLocalizedRows.localizedRowZero_at_certifiedIndex χ
  · exact Elkies28.K28PilotLocalizedRows.localizedRowOne_at_certifiedIndex χ
  · exact Elkies28.K28LocalizedNextRow.localizedNextRow_at_certifiedIndex χ
  · exact Elkies28.K28LocalizedResidualRow.localizedResidualRowZero_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRow109300.localizedResidualRow109300_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRow31408.localizedResidualRow31408_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRow89675.localizedResidualRow89675_at_certifiedIndex χ

/-- All seven actual source indices are in the non-scalar segment. -/
theorem pilotSevenPositions_nonScalar (j : Fin 7) :
    (certifiedRow (pilotSevenPositions j)).val < 133640 := by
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
  · change (certifiedRow (83436 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRow109300.certifiedRow_83436]
    norm_num
  · change (certifiedRow (83419 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRow31408.certifiedRow_83419]
    norm_num
  · change (certifiedRow (83421 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRow89675.certifiedRow_83421]
    norm_num

/-- Membership in this finite range supplies no equations at any other index. -/
theorem localizedRows_on_pilotSevenRange (χ : Character)
    {k : Fin 92618} (hk : k ∈ Set.range pilotSevenPositions) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0 := by
  obtain ⟨j, rfl⟩ := hk
  exact localizedRows_at_pilotSevenPositions χ j

end Elkies28.K28PilotSevenRows

#print sig Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions
#print sig Elkies28.K28PilotSevenRows.pilotSevenPositions_nonScalar
#print sig Elkies28.K28PilotSevenRows.localizedRows_on_pilotSevenRange
assert_axioms_only Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions
assert_axioms_only Elkies28.K28PilotSevenRows.pilotSevenPositions_nonScalar
assert_axioms_only Elkies28.K28PilotSevenRows.localizedRows_on_pilotSevenRange
