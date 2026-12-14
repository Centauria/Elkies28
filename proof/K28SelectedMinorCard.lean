import K28ActualOddPrimary
import K28SelectedRowLattice
import K28Audit.AxiomCheck

/-! # A selected-minor interface for the global presentation cardinal

This file isolates a simpler sufficient numerical input for the global index:
a single selected `92638 × 92638` minor whose absolute determinant is below
`2 ^ 21` (or exactly `2 ^ 20`).  No primitive row relation is required.

The result follows from
`K28SelectedRowLattice.natCard_fullMatrixRelations_dvd_selected_det`, which
says every selected maximal minor is divisible by the full quotient cardinal,
and from `K28ActualOddPrimary.literal_presented_card_of_lt_two_pow_21`.

Like `K28PresentedIntegerCard`, this is only a conditional bridge; the
numerical determinant certificate itself is not supplied here. -/

namespace Elkies28.K28SelectedMinorCard

open Elkies28.K28ActualOddPrimary
open Elkies28.K28IntegralKernelObstruction
open Elkies28.K28ModFourConsequence
open Elkies28.K28SelectedRowLattice

noncomputable section

/-- A selected maximal minor with absolute determinant below `2 ^ 21` forces
the actual global presentation cardinal to be `2 ^ 20`. -/
theorem presented_card_of_selected_minor_lt_two_pow_21
    (s : Fin 92638 → Fin 149155)
    (hdet : (selectedMatrix s).det ≠ 0)
    (hupper : (selectedMatrix s).det.natAbs < 2 ^ 21) :
    Nat.card Presented = 2 ^ 20 := by
  apply K28ActualOddPrimary.literal_presented_card_of_lt_two_pow_21
  have hdiv : Nat.card Presented ∣ (selectedMatrix s).det.natAbs :=
    natCard_fullMatrixRelations_dvd_selected_det s
      (B := selectedMatrix s) rfl hdet
  have hpos : 0 < (selectedMatrix s).det.natAbs :=
    Int.natAbs_pos.mpr hdet
  exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdiv) hupper

/-- The special case where a selected maximal minor has absolute determinant
exactly `2 ^ 20`. -/
theorem presented_card_of_selected_minor_eq_two_pow_twenty
    (s : Fin 92638 → Fin 149155)
    (hdet : (selectedMatrix s).det ≠ 0)
    (hcard : (selectedMatrix s).det.natAbs = 2 ^ 20) :
    Nat.card Presented = 2 ^ 20 := by
  apply presented_card_of_selected_minor_lt_two_pow_21 s hdet
  rw [hcard]
  norm_num

#print sig presented_card_of_selected_minor_lt_two_pow_21
#print sig presented_card_of_selected_minor_eq_two_pow_twenty
#print axioms presented_card_of_selected_minor_lt_two_pow_21
#print axioms presented_card_of_selected_minor_eq_two_pow_twenty
assert_axioms_only presented_card_of_selected_minor_lt_two_pow_21
  presented_card_of_selected_minor_eq_two_pow_twenty

end

end Elkies28.K28SelectedMinorCard
