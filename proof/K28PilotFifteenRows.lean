import K28PilotElevenRows
import K28ResidualRowBatchTwo
import K28Audit.AxiomCheck

/-!
# Fifteen explicitly instantiated localized row relations

This file packages only the eleven earlier literal certified positions and
those proved in `K28ResidualRowBatchTwo`. It does not assert any other
certified-row relation or ordinary modulo-square generation.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28PilotFifteenRows

noncomputable section
open scoped Classical

open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel

/-- The fifteen literal positions whose source-row relations have separate proofs. -/
def pilotFifteenPositions : Fin 15 → Fin 92618 :=
  ![11730, 57766, 4720, 83418, 83436, 83419, 83421, 83437, 83438, 83439, 83440,
    83441, 83442, 83443, 83444]

/-- Each statement uses the actual localized character evaluation and certified row. -/
theorem localizedRows_at_pilotFifteenPositions (χ : Character) (j : Fin 15) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotFifteenPositions j)) = 0 := by
  fin_cases j
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 0
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 1
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 2
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 3
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 4
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 5
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 6
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 7
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 8
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 9
  · exact Elkies28.K28PilotElevenRows.localizedRows_at_pilotElevenPositions χ 10
  · exact Elkies28.K28ResidualRowBatchTwo.Source38399.localizedResidualRow38399_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchTwo.Source39369.localizedResidualRow39369_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchTwo.Source73163.localizedResidualRow73163_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchTwo.Source110028.localizedResidualRow110028_at_certifiedIndex χ

/-- Every source row named by this finite family is in the non-scalar interval. -/
theorem pilotFifteenPositions_nonScalar (j : Fin 15) :
    (certifiedRow (pilotFifteenPositions j)).val < 133640 := by
  fin_cases j
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 0
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 1
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 2
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 3
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 4
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 5
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 6
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 7
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 8
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 9
  · exact Elkies28.K28PilotElevenRows.pilotElevenPositions_nonScalar 10
  · change (certifiedRow (83441 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchTwo.Source38399.certifiedRow_83441]
    norm_num
  · change (certifiedRow (83442 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchTwo.Source39369.certifiedRow_83442]
    norm_num
  · change (certifiedRow (83443 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchTwo.Source73163.certifiedRow_83443]
    norm_num
  · change (certifiedRow (83444 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchTwo.Source110028.certifiedRow_83444]
    norm_num

/-- The finite-range statement, without any assertion on the other certified rows. -/
theorem localizedRows_on_pilotFifteenRange (χ : Character) {k : Fin 92618}
    (hk : k ∈ Set.range pilotFifteenPositions) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0 := by
  obtain ⟨j, rfl⟩ := hk
  exact localizedRows_at_pilotFifteenPositions χ j

assert_axioms_only localizedRows_at_pilotFifteenPositions
assert_axioms_only pilotFifteenPositions_nonScalar
assert_axioms_only localizedRows_on_pilotFifteenRange

#print sig localizedRows_at_pilotFifteenPositions
#print sig pilotFifteenPositions_nonScalar
#print sig localizedRows_on_pilotFifteenRange
#print axioms localizedRows_at_pilotFifteenPositions
#print axioms pilotFifteenPositions_nonScalar
#print axioms localizedRows_on_pilotFifteenRange

end
end Elkies28.K28PilotFifteenRows
