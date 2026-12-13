import K28PilotNineteenRows
import K28ResidualRowBatchFour
import K28Audit.AxiomCheck

/-!
# Twenty-three explicitly instantiated localized row relations

Only the nineteen earlier certified positions and the four separately proved
positions from `K28ResidualRowBatchFour` are included. The remaining
certified-row input and ordinary modulo-square generation are not asserted.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28PilotTwentyThreeRows

noncomputable section
open scoped Classical

open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel

/-- The twenty-three literal positions separately proved on actual certified rows. -/
def pilotTwentyThreePositions : Fin 23 → Fin 92618 :=
  ![11730, 57766, 4720, 83418, 83436, 83419, 83421, 83437, 83438, 83439, 83440,
    83441, 83442, 83443, 83444, 83445, 83446, 83447, 83448,
    83449, 83452, 83453, 83454]

/-- Each expression is evaluated at the actual localized matrix row. -/
theorem localizedRows_at_pilotTwentyThreePositions (χ : Character) (j : Fin 23) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotTwentyThreePositions j)) = 0 := by
  fin_cases j
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 0
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 1
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 2
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 3
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 4
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 5
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 6
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 7
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 8
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 9
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 10
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 11
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 12
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 13
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 14
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 15
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 16
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 17
  · exact Elkies28.K28PilotNineteenRows.localizedRows_at_pilotNineteenPositions χ 18
  · exact Elkies28.K28ResidualRowBatchFour.Source70298.localizedResidualRow70298_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchFour.Source56179.localizedResidualRow56179_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchFour.Source38939.localizedResidualRow38939_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchFour.Source124919.localizedResidualRow124919_at_certifiedIndex χ

/-- Every source named in this finite family is in the non-scalar range. -/
theorem pilotTwentyThreePositions_nonScalar (j : Fin 23) :
    (certifiedRow (pilotTwentyThreePositions j)).val < 133640 := by
  fin_cases j
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 0
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 1
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 2
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 3
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 4
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 5
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 6
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 7
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 8
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 9
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 10
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 11
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 12
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 13
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 14
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 15
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 16
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 17
  · exact Elkies28.K28PilotNineteenRows.pilotNineteenPositions_nonScalar 18
  · change (certifiedRow (83449 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchFour.Source70298.certifiedRow_83449]
    norm_num
  · change (certifiedRow (83452 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchFour.Source56179.certifiedRow_83452]
    norm_num
  · change (certifiedRow (83453 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchFour.Source38939.certifiedRow_83453]
    norm_num
  · change (certifiedRow (83454 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchFour.Source124919.certifiedRow_83454]
    norm_num

/-- The conclusion is restricted explicitly to this finite range. -/
theorem localizedRows_on_pilotTwentyThreeRange (χ : Character) {k : Fin 92618}
    (hk : k ∈ Set.range pilotTwentyThreePositions) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0 := by
  obtain ⟨j, rfl⟩ := hk
  exact localizedRows_at_pilotTwentyThreePositions χ j

assert_axioms_only localizedRows_at_pilotTwentyThreePositions
assert_axioms_only pilotTwentyThreePositions_nonScalar
assert_axioms_only localizedRows_on_pilotTwentyThreeRange

#print sig localizedRows_at_pilotTwentyThreePositions
#print sig pilotTwentyThreePositions_nonScalar
#print sig localizedRows_on_pilotTwentyThreeRange
#print axioms localizedRows_at_pilotTwentyThreePositions
#print axioms pilotTwentyThreePositions_nonScalar
#print axioms localizedRows_on_pilotTwentyThreeRange

end
end Elkies28.K28PilotTwentyThreeRows
