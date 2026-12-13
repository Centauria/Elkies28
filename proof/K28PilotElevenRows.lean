import K28PilotSevenRows
import K28ResidualRowBatchOne
import K28Audit.AxiomCheck

/-!
# Eleven explicitly instantiated localized row relations

This file covers only the seven earlier literal certified positions and the
four positions in `K28ResidualRowBatchOne`. It makes no assertion about the
other certified rows or ordinary class-group generation.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28PilotElevenRows

noncomputable section
open scoped Classical

open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel

/-- The eleven literal positions whose source-row relations are already proved. -/
def pilotElevenPositions : Fin 11 → Fin 92618 :=
  ![11730, 57766, 4720, 83418, 83436, 83419, 83421, 83437, 83438, 83439, 83440]

/-- Each of these eleven localized matrix relations on the actual character evaluation. -/
theorem localizedRows_at_pilotElevenPositions (χ : Character) (j : Fin 11) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotElevenPositions j)) = 0 := by
  fin_cases j
  · exact Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions χ 0
  · exact Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions χ 1
  · exact Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions χ 2
  · exact Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions χ 3
  · exact Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions χ 4
  · exact Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions χ 5
  · exact Elkies28.K28PilotSevenRows.localizedRows_at_pilotSevenPositions χ 6
  · exact Elkies28.K28ResidualRowBatchOne.Source100165.localizedResidualRow100165_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchOne.Source67279.localizedResidualRow67279_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchOne.Source62450.localizedResidualRow62450_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchOne.Source86721.localizedResidualRow86721_at_certifiedIndex χ

/-- Each of the eleven covered source indices really is non-scalar. -/
theorem pilotElevenPositions_nonScalar (j : Fin 11) :
    (certifiedRow (pilotElevenPositions j)).val < 133640 := by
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
  · change (certifiedRow (83437 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchOne.Source100165.certifiedRow_83437]
    norm_num
  · change (certifiedRow (83438 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchOne.Source67279.certifiedRow_83438]
    norm_num
  · change (certifiedRow (83439 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchOne.Source62450.certifiedRow_83439]
    norm_num
  · change (certifiedRow (83440 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchOne.Source86721.certifiedRow_83440]
    norm_num

/-- The same finite-range statement, without claiming any other certified position. -/
theorem localizedRows_on_pilotElevenRange (χ : Character) {k : Fin 92618}
    (hk : k ∈ Set.range pilotElevenPositions) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0 := by
  obtain ⟨j, rfl⟩ := hk
  exact localizedRows_at_pilotElevenPositions χ j

assert_axioms_only localizedRows_at_pilotElevenPositions
assert_axioms_only pilotElevenPositions_nonScalar
assert_axioms_only localizedRows_on_pilotElevenRange

#print sig localizedRows_at_pilotElevenPositions
#print sig pilotElevenPositions_nonScalar
#print sig localizedRows_on_pilotElevenRange
#print axioms localizedRows_at_pilotElevenPositions
#print axioms pilotElevenPositions_nonScalar
#print axioms localizedRows_on_pilotElevenRange

end
end Elkies28.K28PilotElevenRows
