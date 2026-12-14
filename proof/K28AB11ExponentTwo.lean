import K28AB2TwoPrimary
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB11: the exponent-two form of the presented cardinality

The literal mod-four certificate gives
`Nat.card (primaryComponent Presented 2) = 2 ^ 20`.  This file records the
equivalent exponent-two condition on the actual row lattice:

`Nat.card Presented = 2 ^ 20` iff every coordinate vector `x` satisfies
`2 • x ∈ fullMatrixRelations`.

The forward direction uses only the already-proved elementary two-primary
structure.  The reverse direction uses the structure of the primary component
and the quotient map.  Neither direction needs the all-row ordinary relations
or ordinary generation.

As a certificate interface, a matrix `C` with
`C * FullData.A = 2 • 1` directly supplies the coefficients of every doubled
row, so it proves the exponent-two condition and hence the presented
cardinality.
-/

namespace Elkies28.K28AB11ExponentTwo

open K28IntegralKernelObstruction K28ModFourConsequence
open scoped Matrix BigOperators

noncomputable section

/-- Every coordinate vector becomes a literal row relation after multiplication
by two whenever the presented quotient has cardinality `2 ^ 20`. -/
theorem two_nsmul_mem_fullMatrixRelations_of_presented_card
    (hcard : Nat.card Presented = 2 ^ 20) :
    ∀ x : OrdinaryCoordinates, (2 : ℕ) • x ∈ fullMatrixRelations := by
  intro x
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have htop : AddCommGroup.primaryComponent Presented 2 = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [K28ActualModFourMath.literal_twoPrimary_card, hcard]
  have hx2 : (Submodule.Quotient.mk x : Presented) ∈
      AddCommGroup.primaryComponent Presented 2 := by
    rw [htop]
    exact AddSubgroup.mem_top _
  let y : AddCommGroup.primaryComponent Presented 2 :=
    ⟨Submodule.Quotient.mk x, hx2⟩
  have hy := K28AB2TwoPrimary.presented_twoPrimary_exp_two y
  have hzero : (2 : ℕ) • (Submodule.Quotient.mk x : Presented) = 0 := by
    simpa using congrArg Subtype.val hy
  have hmk : (Submodule.Quotient.mk ((2 : ℕ) • x) : Presented) = 0 := by
    rw [Submodule.Quotient.mk_smul]
    exact hzero
  exact (Submodule.Quotient.mk_eq_zero fullMatrixRelations).mp hmk

/-- If every coordinate vector is killed by two in the presented quotient, then
the whole quotient is killed by two, so its cardinality is the known
two-primary cardinality `2 ^ 20`. -/
theorem presented_card_of_two_nsmul_mem
    (h2 : ∀ x : OrdinaryCoordinates, (2 : ℕ) • x ∈ fullMatrixRelations) :
    Nat.card Presented = 2 ^ 20 := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have h2P : ∀ y : Presented, (2 : ℕ) • y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := fullMatrixRelations.mkQ_surjective y
    change (2 : ℕ) • (Submodule.Quotient.mk x : Presented) = 0
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero fullMatrixRelations).mpr (h2 x)
  have htop : AddCommGroup.primaryComponent Presented 2 = ⊤ := by
    apply le_antisymm le_top
    intro y _
    exact AddCommGroup.mem_primaryComponent.mpr ⟨1, by simpa using h2P y⟩
  have hcard2 : Nat.card (AddCommGroup.primaryComponent Presented 2) =
      Nat.card Presented := by
    calc
      Nat.card (AddCommGroup.primaryComponent Presented 2) =
          Nat.card (⊤ : AddSubgroup Presented) := by rw [htop]
      _ = Nat.card Presented := AddSubgroup.card_top
  rw [← hcard2, K28ActualModFourMath.literal_twoPrimary_card]

/-- The cardinality of the literal presentation is `2 ^ 20` exactly when every
coordinate vector is a row relation after multiplication by two. -/
theorem presented_card_eq_two_pow_twenty_iff_two_nsmul :
    Nat.card Presented = 2 ^ 20 ↔
      ∀ x : OrdinaryCoordinates, (2 : ℕ) • x ∈ fullMatrixRelations :=
  ⟨two_nsmul_mem_fullMatrixRelations_of_presented_card,
    presented_card_of_two_nsmul_mem⟩

/-- A right-inverse matrix for the literal rows modulo two kills every
coordinate vector modulo the row lattice.  The row coefficients for `2 • x`
are `x ᵥ* C`. -/
theorem two_nsmul_mem_fullMatrixRelations_of_rightInverse
    (C : Matrix (Fin 92638) (Fin 149155) ℤ)
    (hC : C * FullData.A =
      (2 : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) :
    ∀ x : OrdinaryCoordinates, (2 : ℕ) • x ∈ fullMatrixRelations := by
  intro x
  let y : Fin 149155 → ℤ := x ᵥ* C
  have hy : y ᵥ* FullData.A = (2 : ℤ) • x := by
    calc
      y ᵥ* FullData.A = x ᵥ* (C * FullData.A) := by
        rw [Matrix.vecMul_vecMul]
      _ = x ᵥ* ((2 : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) := by
        rw [hC]
      _ = (2 : ℤ) • x := by
        rw [Matrix.vecMul_smul, Matrix.vecMul_one]
  have hmem : y ᵥ* FullData.A ∈ fullMatrixRelations := by
    rw [fullMatrixRelations]
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨y, ?_⟩
    ext j
    simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hy' : y ᵥ* FullData.A = (2 : ℕ) • x := by
    rw [hy]
    exact natCast_zsmul x 2
  rwa [hy'] at hmem

/-- A right inverse of the literal row matrix modulo two proves
`Nat.card Presented = 2 ^ 20`. -/
theorem presented_card_eq_two_pow_twenty_of_rightInverse
    (C : Matrix (Fin 92638) (Fin 149155) ℤ)
    (hC : C * FullData.A =
      (2 : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) :
    Nat.card Presented = 2 ^ 20 :=
  presented_card_of_two_nsmul_mem
    (two_nsmul_mem_fullMatrixRelations_of_rightInverse C hC)

#print sig two_nsmul_mem_fullMatrixRelations_of_presented_card
#print sig presented_card_of_two_nsmul_mem
#print sig presented_card_eq_two_pow_twenty_iff_two_nsmul
#print sig two_nsmul_mem_fullMatrixRelations_of_rightInverse
#print sig presented_card_eq_two_pow_twenty_of_rightInverse

#print axioms two_nsmul_mem_fullMatrixRelations_of_presented_card
#print axioms presented_card_of_two_nsmul_mem
#print axioms presented_card_eq_two_pow_twenty_iff_two_nsmul
#print axioms two_nsmul_mem_fullMatrixRelations_of_rightInverse
#print axioms presented_card_eq_two_pow_twenty_of_rightInverse

assert_axioms_only two_nsmul_mem_fullMatrixRelations_of_presented_card
  presented_card_of_two_nsmul_mem
  presented_card_eq_two_pow_twenty_iff_two_nsmul
  two_nsmul_mem_fullMatrixRelations_of_rightInverse
  presented_card_eq_two_pow_twenty_of_rightInverse

end

end Elkies28.K28AB11ExponentTwo
