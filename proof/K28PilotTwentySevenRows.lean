import K28PilotTwentyThreeRows
import K28ResidualRowBatchFive
import K28Audit.AxiomCheck

/-!
# Twenty-seven explicitly instantiated localized row relations

Only the twenty-three earlier certified positions and the four independently
proved positions from `K28ResidualRowBatchFive` are included.  The remaining
certified-row arithmetic and ordinary modulo-square generation are not asserted.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28PilotTwentySevenRows

noncomputable section
open scoped Classical

open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel

/-- The twenty-seven literal positions separately proved on actual certified rows. -/
def pilotTwentySevenPositions : Fin 27 → Fin 92618 :=
  ![11730, 57766, 4720, 83418, 83436, 83419, 83421, 83437, 83438, 83439, 83440,
    83441, 83442, 83443, 83444, 83445, 83446, 83447, 83448,
    83449, 83452, 83453, 83454, 83455, 83456, 83457, 83458]

/-- Each expression is evaluated at the actual localized matrix row. -/
theorem localizedRows_at_pilotTwentySevenPositions (χ : Character) (j : Fin 27) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotTwentySevenPositions j)) = 0 := by
  fin_cases j
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 0
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 1
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 2
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 3
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 4
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 5
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 6
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 7
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 8
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 9
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 10
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 11
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 12
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 13
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 14
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 15
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 16
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 17
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 18
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 19
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 20
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 21
  · exact Elkies28.K28PilotTwentyThreeRows.localizedRows_at_pilotTwentyThreePositions χ 22
  · exact Elkies28.K28ResidualRowBatchFive.Source125816.localizedResidualRow125816_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchFive.Source31132.localizedResidualRow31132_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchFive.Source94637.localizedResidualRow94637_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchFive.Source111209.localizedResidualRow111209_at_certifiedIndex χ

/-- Every source named in this finite family is in the non-scalar range. -/
theorem pilotTwentySevenPositions_nonScalar (j : Fin 27) :
    (certifiedRow (pilotTwentySevenPositions j)).val < 133640 := by
  fin_cases j
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 0
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 1
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 2
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 3
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 4
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 5
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 6
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 7
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 8
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 9
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 10
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 11
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 12
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 13
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 14
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 15
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 16
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 17
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 18
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 19
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 20
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 21
  · exact Elkies28.K28PilotTwentyThreeRows.pilotTwentyThreePositions_nonScalar 22
  · change (certifiedRow (83455 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchFive.Source125816.certifiedRow_83455]
    norm_num
  · change (certifiedRow (83456 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchFive.Source31132.certifiedRow_83456]
    norm_num
  · change (certifiedRow (83457 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchFive.Source94637.certifiedRow_83457]
    norm_num
  · change (certifiedRow (83458 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchFive.Source111209.certifiedRow_83458]
    norm_num

/-- The conclusion is restricted explicitly to this finite range. -/
theorem localizedRows_on_pilotTwentySevenRange (χ : Character) {k : Fin 92618}
    (hk : k ∈ Set.range pilotTwentySevenPositions) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0 := by
  obtain ⟨j, rfl⟩ := hk
  exact localizedRows_at_pilotTwentySevenPositions χ j

assert_axioms_only localizedRows_at_pilotTwentySevenPositions
assert_axioms_only pilotTwentySevenPositions_nonScalar
assert_axioms_only localizedRows_on_pilotTwentySevenRange

#print sig localizedRows_at_pilotTwentySevenPositions
#print sig pilotTwentySevenPositions_nonScalar
#print sig localizedRows_on_pilotTwentySevenRange
#print axioms localizedRows_at_pilotTwentySevenPositions
#print axioms pilotTwentySevenPositions_nonScalar
#print axioms localizedRows_on_pilotTwentySevenRange

end
end Elkies28.K28PilotTwentySevenRows
