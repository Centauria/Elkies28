import K28AB2TwoPrimary
import K28AB4TwoPrimarySplit
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB6: the integral relation kernel from the presented cardinality

Under the all-row relations `hrows` and the single cardinality hypothesis
`Nat.card Presented = 2 ^ 20`, the actual integer row lattice is exactly the
integral kernel of the real ordinary class-group map.

The proof uses the complete two-primary structure of `Presented` (already
proved by the literal mod-four certificate) and the injectivity of the actual
presented two-primary map (AB4).  No integral generation, class-number value,
global index, or odd-primary assertion is assumed.

Without the cardinality hypothesis, any element of the integral kernel is
killed modulo the row lattice by a single odd natural number.
-/

namespace Elkies28.K28AB6IntegralKernel

open K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat K28AB4TwoPrimarySplit

noncomputable section

/-- **AB6 main theorem.** If the actual signed presentation has cardinality
`2^20`, then its two-primary component is the whole presentation, and the
actual presented map to the real ordinary class group is injective.  Hence the
literal integer row lattice is exactly the kernel of the real ordinary map. -/
theorem fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20) :
    fullMatrixRelations = LinearMap.ker K28OrdinaryPresentation.ordinaryPi := by
  apply le_antisymm (K28AB2TwoPrimary.fullRelations_le_ker_of_raw_relations hrows)
  intro x hx
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have htop : AddCommGroup.primaryComponent Presented 2 = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [K28ActualModFourMath.literal_twoPrimary_card, hcard]
  have hx2 : (Submodule.Quotient.mk x : Presented) ∈
      AddCommGroup.primaryComponent Presented 2 := by
    rw [htop]
    exact AddSubgroup.mem_top _
  have hf0 : K28AB2TwoPrimary.presentedToOrdinary hrows
      (Submodule.Quotient.mk x) = 0 := by
    rw [presentedToOrdinary_mkQ hrows x]
    exact hx
  have hzero : (⟨(Submodule.Quotient.mk x : Presented), hx2⟩ :
      AddCommGroup.primaryComponent Presented 2) = 0 := by
    apply twoPrimaryToOrdinary_injective hrows
    rw [map_zero, twoPrimaryToOrdinary_apply]
    exact hf0
  have hmk : (Submodule.Quotient.mk x : Presented) = 0 :=
    congrArg Subtype.val hzero
  exact (Submodule.Quotient.mk_eq_zero fullMatrixRelations).mp hmk

/-- Without the cardinality hypothesis, every genuine integral relation is
congruent to a literal row relation after multiplication by one odd number.
Equivalently, the missing part of the integral kernel is purely odd-primary in
the presentation quotient. -/
theorem exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    {x : OrdinaryCoordinates}
    (hx : x ∈ LinearMap.ker K28OrdinaryPresentation.ordinaryPi) :
    ∃ d : ℕ, Odd d ∧ d • x ∈ fullMatrixRelations := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  let d : ℕ := ordCompl[2] (Nat.card Presented)
  refine ⟨d, ordCompl_two_odd, ?_⟩
  have hf0 : K28AB2TwoPrimary.presentedToOrdinary hrows
      (Submodule.Quotient.mk x) = 0 := by
    rw [presentedToOrdinary_mkQ hrows x]
    exact hx
  have hmem : d • (Submodule.Quotient.mk x : Presented) ∈
      AddCommGroup.primaryComponent Presented 2 := by
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨(Nat.card Presented).factorization 2, ?_⟩
    rw [smul_smul, Nat.ordProj_mul_ordCompl_eq_self, card_nsmul_eq_zero']
  have hzero : (⟨d • (Submodule.Quotient.mk x : Presented), hmem⟩ :
      AddCommGroup.primaryComponent Presented 2) = 0 := by
    apply twoPrimaryToOrdinary_injective hrows
    rw [map_zero, twoPrimaryToOrdinary_apply]
    rw [map_nsmul, hf0, smul_zero]
  have hmk : d • (Submodule.Quotient.mk x : Presented) = 0 :=
    congrArg Subtype.val hzero
  rw [← Submodule.Quotient.mk_smul _ d x] at hmk
  exact (Submodule.Quotient.mk_eq_zero fullMatrixRelations).mp hmk

#print sig fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card
#print sig exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker

#print axioms fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card
#print axioms exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker

assert_axioms_only fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card
  exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker

end

end Elkies28.K28AB6IntegralKernel
