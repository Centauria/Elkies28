import K28ActualArithmetic
import K28OddPrimaryClosure
import K28PrimitiveRowIndex
import K28ActualModFourMath
import K28Audit.AxiomCheck

/-! # Consequences of the actual K28 mod-four certificate

The mod-four data identify the 2-primary part of the real all-row quotient.
This file does not assume a selected nonzero minor or its strict bound.
Those remain explicit in the global-index deduction below.
No class-number assumption or ordinary generation theorem is introduced. -/
namespace Elkies28.K28ActualOddPrimary

open K28IntegralKernelObstruction
open K28ModFourConsequence
open K28PrimitiveRowIndex
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 16000

/-- The actual literal mod-four certificate pins down the 2-primary card. -/
theorem literal_two_primary_card :
    Nat.card (AddCommGroup.primaryComponent Presented 2) = 2 ^ 20 :=
  K28ActualModFourMath.literal_twoPrimary_card

/-- In the actual finite quotient, this card divides the global index. -/
theorem literal_two_pow_dvd_global_index :
    2 ^ 20 ∣ Nat.card Presented := by
  let H := AddCommGroup.primaryComponent Presented 2
  have hd : Nat.card H ∣ Nat.card Presented :=
    AddSubgroup.card_addSubgroup_dvd_card H
  rwa [literal_two_primary_card] at hd

/-- Only the strict upper bound is now needed for the global index. -/
theorem literal_presented_card_of_lt_two_pow_21
    (hupper : Nat.card Presented < 2 ^ 21) :
    Nat.card Presented = 2 ^ 20 := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hd := literal_two_pow_dvd_global_index
  have hpos : Nat.card Presented ≠ 0 := Nat.card_pos.ne'
  exact Nat.eq_of_dvd_of_lt_two_mul hpos hd hupper

/-- The same conclusion, using the exact selected-row primitive interface.
This is an auxiliary theorem with an integer minor certificate as input, not
an assertion that the external determinant data have already been replayed in
Lean. -/
theorem literal_presented_card_of_minor_bound
    (s : Fin 92638 → Fin 149155) (r : Fin 149155) (c : OrdinaryCoordinates) {d : ℤ}
    (hB : (K28SelectedRowLattice.selectedMatrix s).det ≠ 0)
    (hrel : c ᵥ* K28SelectedRowLattice.selectedMatrix s = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ, u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (hupper : (K28SelectedRowLattice.selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Nat.card Presented = 2 ^ 20 := by
  apply literal_presented_card_of_lt_two_pow_21
  have hdiv := natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det s r c hB hrel hprimitive hd
  exact Nat.lt_of_mul_lt_mul_right
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hB) hdiv).trans_lt hupper)

#print sig literal_two_primary_card
#print sig literal_two_pow_dvd_global_index
#print sig literal_presented_card_of_lt_two_pow_21
#print sig literal_presented_card_of_minor_bound
#print axioms literal_two_primary_card
#print axioms literal_two_pow_dvd_global_index
#print axioms literal_presented_card_of_lt_two_pow_21
#print axioms literal_presented_card_of_minor_bound
assert_axioms_only literal_two_primary_card literal_two_pow_dvd_global_index
  literal_presented_card_of_lt_two_pow_21 literal_presented_card_of_minor_bound

end
end Elkies28.K28ActualOddPrimary
