import K28PilotFifteenRows
import K28ResidualRowBatchThree
import K28Audit.AxiomCheck

/-!
# Nineteen explicitly instantiated localized row relations

Only the fifteen earlier certified positions and the four separately proved
positions from `K28ResidualRowBatchThree` are included. The remaining
certified-row input and ordinary modulo-square generation are not asserted.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28PilotNineteenRows

noncomputable section
open scoped Classical

open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel

/-- The nineteen literal positions separately proved on actual certified rows. -/
def pilotNineteenPositions : Fin 19 → Fin 92618 :=
  ![11730, 57766, 4720, 83418, 83436, 83419, 83421, 83437, 83438, 83439, 83440,
    83441, 83442, 83443, 83444, 83445, 83446, 83447, 83448]

/-- Each relation is evaluated at the real localized matrix row. -/
theorem localizedRows_at_pilotNineteenPositions (χ : Character) (j : Fin 19) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotNineteenPositions j)) = 0 := by
  fin_cases j
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 0
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 1
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 2
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 3
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 4
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 5
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 6
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 7
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 8
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 9
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 10
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 11
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 12
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 13
  · exact Elkies28.K28PilotFifteenRows.localizedRows_at_pilotFifteenPositions χ 14
  · exact Elkies28.K28ResidualRowBatchThree.Source84352.localizedResidualRow84352_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchThree.Source105124.localizedResidualRow105124_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchThree.Source99399.localizedResidualRow99399_at_certifiedIndex χ
  · exact Elkies28.K28ResidualRowBatchThree.Source32615.localizedResidualRow32615_at_certifiedIndex χ

/-- The actual source indices named in this finite family are all non-scalar. -/
theorem pilotNineteenPositions_nonScalar (j : Fin 19) :
    (certifiedRow (pilotNineteenPositions j)).val < 133640 := by
  fin_cases j
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 0
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 1
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 2
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 3
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 4
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 5
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 6
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 7
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 8
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 9
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 10
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 11
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 12
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 13
  · exact Elkies28.K28PilotFifteenRows.pilotFifteenPositions_nonScalar 14
  · change (certifiedRow (83445 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchThree.Source84352.certifiedRow_83445]
    norm_num
  · change (certifiedRow (83446 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchThree.Source105124.certifiedRow_83446]
    norm_num
  · change (certifiedRow (83447 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchThree.Source99399.certifiedRow_83447]
    norm_num
  · change (certifiedRow (83448 : Fin 92618)).val < 133640
    rw [Elkies28.K28ResidualRowBatchThree.Source32615.certifiedRow_83448]
    norm_num

/-- Nothing is claimed at positions outside this explicit finite range. -/
theorem localizedRows_on_pilotNineteenRange (χ : Character) {k : Fin 92618}
    (hk : k ∈ Set.range pilotNineteenPositions) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0 := by
  obtain ⟨j, rfl⟩ := hk
  exact localizedRows_at_pilotNineteenPositions χ j

assert_axioms_only localizedRows_at_pilotNineteenPositions
assert_axioms_only pilotNineteenPositions_nonScalar
assert_axioms_only localizedRows_on_pilotNineteenRange

#print sig localizedRows_at_pilotNineteenPositions
#print sig pilotNineteenPositions_nonScalar
#print sig localizedRows_on_pilotNineteenRange
#print axioms localizedRows_at_pilotNineteenPositions
#print axioms pilotNineteenPositions_nonScalar
#print axioms localizedRows_on_pilotNineteenRange

end
end Elkies28.K28PilotNineteenRows
