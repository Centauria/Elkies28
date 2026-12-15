import K28ActualOddPrimary
import K28AB11ExponentTwo
import K28OddPrimaryClosure
import K28SelectedRowLattice
import K28Audit.AxiomCheck

/-! # A row-combination interface for the global presentation cardinal

The selected-minor interface only accepts literal rows of `FullData.A`.
This module accepts any square integer combination of rows whose determinant
is below `2 ^ 21`.  Such a matrix is the natural output of an unimodular row
reduction or a small Hermite-normal-form certificate.
-/

namespace Elkies28.K28AB26RowCombination

open scoped Matrix BigOperators
open Module
open Elkies28.K28IntegralKernelObstruction
open Elkies28.K28ModFourConsequence
open Elkies28.K28SelectedRowLattice

noncomputable section

/-- The lattice spanned by the rows of a square integer matrix. -/
def relationsMatrix (H : Matrix (Fin 92638) (Fin 92638) ℤ) :
    Submodule ℤ OrdinaryCoordinates :=
  Submodule.span ℤ (Set.range fun i => H i)

lemma linearIndependent_rows_of_det_ne_zero'
    (H : Matrix (Fin 92638) (Fin 92638) ℤ) (hdet : H.det ≠ 0) :
    LinearIndependent ℤ (fun i => H i) :=
  Matrix.linearIndependent_rows_of_det_ne_zero hdet

/-- A basis of the row lattice of `H`, indexed by the rows. -/
def basisRelations (H : Matrix (Fin 92638) (Fin 92638) ℤ)
    (hdet : H.det ≠ 0) : Basis (Fin 92638) ℤ (relationsMatrix H) :=
  Basis.span (linearIndependent_rows_of_det_ne_zero' H hdet)

lemma coe_basisRelations (H : Matrix (Fin 92638) (Fin 92638) ℤ)
    (hdet : H.det ≠ 0) (i : Fin 92638) :
    ((basisRelations H hdet i : relationsMatrix H) : OrdinaryCoordinates) = H i :=
  Basis.coe_span_apply (linearIndependent_rows_of_det_ne_zero' H hdet) i

theorem basisFun_toMatrix_coe_basisRelations
    (H : Matrix (Fin 92638) (Fin 92638) ℤ) (hdet : H.det ≠ 0) :
    (Pi.basisFun ℤ (Fin 92638)).toMatrix
      ((↑) ∘ (basisRelations H hdet)) = Hᵀ := by
  ext i j
  simp [Basis.toMatrix_apply, Pi.basisFun_repr, coe_basisRelations,
    Matrix.transpose_apply]

theorem basisFun_det_coe_basisRelations
    (H : Matrix (Fin 92638) (Fin 92638) ℤ) (hdet : H.det ≠ 0) :
    (Pi.basisFun ℤ (Fin 92638)).det
      ((↑) ∘ (basisRelations H hdet)) = H.det := by
  rw [Basis.det_apply, basisFun_toMatrix_coe_basisRelations, Matrix.det_transpose]

/-- The quotient by the row lattice of `H` has cardinal `|det H|`. -/
theorem natCard_quotient_relationsMatrix
    (H : Matrix (Fin 92638) (Fin 92638) ℤ) (hdet : H.det ≠ 0) :
    Nat.card (OrdinaryCoordinates ⧸ relationsMatrix H) = H.det.natAbs := by
  rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin 92638))
    (relationsMatrix H) (basisRelations H hdet),
    basisFun_det_coe_basisRelations]

/-- Rows of a product `U * FullData.A` lie in the actual full row lattice. -/
theorem relationsMatrix_le_fullMatrixRelations
    (U : Matrix (Fin 92638) (Fin 149155) ℤ)
    (H : Matrix (Fin 92638) (Fin 92638) ℤ)
    (hH : H = U * FullData.A) :
    relationsMatrix H ≤ fullMatrixRelations := by
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  have hrow : H i ∈ fullMatrixRelations := by
    have hi : H i = ∑ k : Fin 149155, U i k • FullData.A k := by
      ext j
      simp [hH, Matrix.mul_apply, Finset.sum_apply]
    rw [hi]
    refine Submodule.sum_mem _ (fun k _ => ?_)
    exact Submodule.smul_mem _ (U i k)
      (Submodule.subset_span (Set.mem_range_self k))
  exact hrow

/-- A full-rank submodule of the actual row lattice whose quotient has cardinal
below `2 ^ 21` determines the actual presented cardinal. -/
theorem presented_card_of_submodule_le_of_card_lt_two_pow_21
    (S : Submodule ℤ OrdinaryCoordinates)
    (hS : S ≤ fullMatrixRelations)
    (hfin : Finite (OrdinaryCoordinates ⧸ S))
    (hupper : Nat.card (OrdinaryCoordinates ⧸ S) < 2 ^ 21) :
    Nat.card Presented = 2 ^ 20 := by
  apply K28ActualOddPrimary.literal_presented_card_of_lt_two_pow_21
  have hdiv : Nat.card Presented ∣ Nat.card (OrdinaryCoordinates ⧸ S) := by
    change Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) ∣
      Nat.card (OrdinaryCoordinates ⧸ S)
    exact AddSubgroup.index_dvd_of_le
      (show S.toAddSubgroup ≤ fullMatrixRelations.toAddSubgroup from hS)
  have hpos : 0 < Nat.card (OrdinaryCoordinates ⧸ S) := by
    haveI : Finite (OrdinaryCoordinates ⧸ S) := hfin
    exact Nat.card_pos
  exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdiv) hupper

/-- The same submodule bound identifies the full presented group with
`(ZMod 2)^20`. -/
noncomputable def presented_equiv_twoPow_of_submodule_le_of_card_lt_two_pow_21
    (S : Submodule ℤ OrdinaryCoordinates)
    (hS : S ≤ fullMatrixRelations)
    (hfin : Finite (OrdinaryCoordinates ⧸ S))
    (hupper : Nat.card (OrdinaryCoordinates ⧸ S) < 2 ^ 21) :
    Presented ≃+ (Fin 20 → ZMod 2) := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hcard := presented_card_of_submodule_le_of_card_lt_two_pow_21 S hS hfin hupper
  apply K28OddPrimaryClosure.elementaryAddEquivOfCard (n := 20) ?_ hcard
  intro y
  obtain ⟨x, rfl⟩ := fullMatrixRelations.mkQ_surjective y
  change (2 : ℕ) • (Submodule.Quotient.mk x : Presented) = 0
  rw [← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.mk_eq_zero fullMatrixRelations).mpr
    (K28AB11ExponentTwo.two_nsmul_mem_fullMatrixRelations_of_presented_card hcard x)

/-- It is enough that the rows of `H` are known to lie in the actual row lattice. -/
theorem presented_card_of_rowCombination_mem_lt_two_pow_21
    (H : Matrix (Fin 92638) (Fin 92638) ℤ)
    (hHrow : ∀ i, H i ∈ fullMatrixRelations)
    (hdet : H.det ≠ 0)
    (hupper : H.det.natAbs < 2 ^ 21) :
    Nat.card Presented = 2 ^ 20 := by
  apply presented_card_of_submodule_le_of_card_lt_two_pow_21 (relationsMatrix H)
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hHrow i
  · apply Nat.finite_of_card_ne_zero
    rw [natCard_quotient_relationsMatrix H hdet]
    exact Int.natAbs_ne_zero.mpr hdet
  · rw [natCard_quotient_relationsMatrix H hdet]
    exact hupper

/-- A full-rank integer combination of actual rows with small determinant
forces the actual presented cardinal to be `2 ^ 20`. -/
theorem presented_card_of_rowCombination_lt_two_pow_21
    (U : Matrix (Fin 92638) (Fin 149155) ℤ)
    (H : Matrix (Fin 92638) (Fin 92638) ℤ)
    (hH : H = U * FullData.A)
    (hdet : H.det ≠ 0)
    (hupper : H.det.natAbs < 2 ^ 21) :
    Nat.card Presented = 2 ^ 20 := by
  apply K28ActualOddPrimary.literal_presented_card_of_lt_two_pow_21
  have hdiv : Nat.card Presented ∣ H.det.natAbs := by
    change Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) ∣ H.det.natAbs
    rw [← natCard_quotient_relationsMatrix H hdet]
    exact AddSubgroup.index_dvd_of_le
      (show (relationsMatrix H).toAddSubgroup ≤ fullMatrixRelations.toAddSubgroup from
        relationsMatrix_le_fullMatrixRelations U H hH)
  have hpos : 0 < H.det.natAbs := Int.natAbs_pos.mpr hdet
  exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdiv) hupper

/-- The row-combination bound also yields the full structure of the literal
presented group. -/
noncomputable def presented_equiv_twoPow_of_rowCombination_lt_two_pow_21
    (U : Matrix (Fin 92638) (Fin 149155) ℤ)
    (H : Matrix (Fin 92638) (Fin 92638) ℤ)
    (hH : H = U * FullData.A)
    (hdet : H.det ≠ 0)
    (hupper : H.det.natAbs < 2 ^ 21) :
    Presented ≃+ (Fin 20 → ZMod 2) := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hcard := presented_card_of_rowCombination_lt_two_pow_21 U H hH hdet hupper
  apply K28OddPrimaryClosure.elementaryAddEquivOfCard (n := 20) ?_ hcard
  intro y
  obtain ⟨x, rfl⟩ := fullMatrixRelations.mkQ_surjective y
  change (2 : ℕ) • (Submodule.Quotient.mk x : Presented) = 0
  rw [← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.mk_eq_zero fullMatrixRelations).mpr
    (K28AB11ExponentTwo.two_nsmul_mem_fullMatrixRelations_of_presented_card hcard x)

/-- The exact determinant version of the row-combination interface. -/
theorem presented_card_of_rowCombination_eq_two_pow_twenty
    (U : Matrix (Fin 92638) (Fin 149155) ℤ)
    (H : Matrix (Fin 92638) (Fin 92638) ℤ)
    (hH : H = U * FullData.A)
    (hdet : H.det ≠ 0)
    (hcard : H.det.natAbs = 2 ^ 20) :
    Nat.card Presented = 2 ^ 20 := by
  apply presented_card_of_rowCombination_lt_two_pow_21 U H hH hdet
  rw [hcard]
  norm_num

#print sig relationsMatrix
#print sig natCard_quotient_relationsMatrix
#print sig relationsMatrix_le_fullMatrixRelations
#print sig presented_card_of_submodule_le_of_card_lt_two_pow_21
#print sig presented_equiv_twoPow_of_submodule_le_of_card_lt_two_pow_21
#print sig presented_card_of_rowCombination_mem_lt_two_pow_21
#print sig presented_card_of_rowCombination_lt_two_pow_21
#print sig presented_equiv_twoPow_of_rowCombination_lt_two_pow_21
#print sig presented_card_of_rowCombination_eq_two_pow_twenty
#print axioms natCard_quotient_relationsMatrix
#print axioms relationsMatrix_le_fullMatrixRelations
#print axioms presented_card_of_submodule_le_of_card_lt_two_pow_21
#print axioms presented_equiv_twoPow_of_submodule_le_of_card_lt_two_pow_21
#print axioms presented_card_of_rowCombination_mem_lt_two_pow_21
#print axioms presented_card_of_rowCombination_lt_two_pow_21
#print axioms presented_equiv_twoPow_of_rowCombination_lt_two_pow_21
#print axioms presented_card_of_rowCombination_eq_two_pow_twenty
assert_axioms_only natCard_quotient_relationsMatrix
  relationsMatrix_le_fullMatrixRelations
  presented_card_of_submodule_le_of_card_lt_two_pow_21
  presented_equiv_twoPow_of_submodule_le_of_card_lt_two_pow_21
  presented_card_of_rowCombination_mem_lt_two_pow_21
  presented_card_of_rowCombination_lt_two_pow_21
  presented_equiv_twoPow_of_rowCombination_lt_two_pow_21
  presented_card_of_rowCombination_eq_two_pow_twenty

end
end Elkies28.K28AB26RowCombination
