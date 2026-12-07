import K28Discriminant
import Mathlib.GroupTheory.Perm.Cycle.Type

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

set_option maxRecDepth 8000

namespace Elkies28.K28MaximalOrder

noncomputable section

open Elkies28.K28IndexCertificate

/-- The additive index of the explicit candidate lattice in the full maximal
order, expressed using two bases of the same rational vector space. -/
def candidateIndex : ℕ := lattice.relIndex chosenIntegralLattice

theorem discr_chosenIntegralBasis :
    Algebra.discr ℚ chosenIntegralBasis = (NumberField.discr K28Cubic.K : ℚ) := by
  dsimp only [chosenIntegralBasis]
  rw [Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]

theorem candidateIndex_eq_abs_det :
    (candidateIndex : ℚ) = |chosenIntegralBasis.det maximalBasis| := by
  exact AddSubgroup.relIndex_eq_abs_det lattice chosenIntegralLattice
    lattice_le_chosenIntegralLattice maximalBasis chosenIntegralBasis rfl rfl

/-- The candidate discriminant differs from the maximal-order discriminant by
exactly the square of their relative additive index. -/
theorem discr_eq_fieldDiscr_mul_candidateIndex_sq :
    K28Cubic.Dfield = NumberField.discr K28Cubic.K * (candidateIndex : ℤ) ^ 2 := by
  have hchange : Algebra.discr ℚ maximalBasis =
      (chosenIntegralBasis.toMatrix maximalBasis).det ^ 2 *
        Algebra.discr ℚ chosenIntegralBasis := by
    nth_rw 1 [← chosenIntegralBasis.toMatrix_map_vecMul maximalBasis]
    rw [Algebra.discr_of_matrix_vecMul]
  have hQ : (K28Cubic.Dfield : ℚ) =
      ((NumberField.discr K28Cubic.K * (candidateIndex : ℤ) ^ 2 : ℤ) : ℚ) := by
    calc
      (K28Cubic.Dfield : ℚ) =
          (chosenIntegralBasis.toMatrix maximalBasis).det ^ 2 *
            (NumberField.discr K28Cubic.K : ℚ) := by
        rw [← discr_maximalBasis, hchange, discr_chosenIntegralBasis]
      _ = (candidateIndex : ℚ) ^ 2 * (NumberField.discr K28Cubic.K : ℚ) := by
        rw [candidateIndex_eq_abs_det, ← Basis.det_apply, sq_abs]
      _ = ((NumberField.discr K28Cubic.K * (candidateIndex : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        ring
  exact_mod_cast hQ

theorem candidateIndex_ne_zero : candidateIndex ≠ 0 := by
  intro hzero
  have hdiscr := discr_eq_fieldDiscr_mul_candidateIndex_sq
  rw [hzero] at hdiscr
  norm_num [K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hdiscr

theorem candidateIndex_sq_dvd_Dfield :
    (candidateIndex : ℤ) ^ 2 ∣ K28Cubic.Dfield := by
  refine ⟨NumberField.discr K28Cubic.K, ?_⟩
  rw [discr_eq_fieldDiscr_mul_candidateIndex_sq]
  ring

/-- Every prime divisor of the candidate index is forced to be two.  The
other six possibilities contradict square divisibility of the explicit
`Dfield`; this does not use any external maximal-order computation. -/
theorem eq_two_of_prime_dvd_candidateIndex {p : ℕ} (hp : p.Prime)
    (hpI : p ∣ candidateIndex) : p = 2 := by
  have hpIZ : (p : ℤ) ∣ (candidateIndex : ℤ) := by exact_mod_cast hpI
  have hp2Z : (p : ℤ) ^ 2 ∣ K28Cubic.Dfield :=
    (pow_dvd_pow_of_dvd hpIZ 2).trans candidateIndex_sq_dvd_Dfield
  have hpPoly : (p : ℤ) ^ 2 ∣ K28Cubic.c1 ^ 2 * K28Cubic.Dfield :=
    dvd_mul_of_dvd_right hp2Z _
  have hmem := mem_indexPrimeCandidates_of_prime_sq_dvd hp hpPoly
  simp only [indexPrimeCandidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · exact h
  · subst p
    norm_num [K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hp2Z
  · subst p
    norm_num [K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hp2Z
  · subst p
    norm_num [K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hp2Z
  · subst p
    norm_num [K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hp2Z
  · subst p
    norm_num [K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hp2Z
  · subst p
    norm_num [K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hp2Z

/-- An even relative index would give an integral nontrivial dyadic coset,
contrary to `dyadic_saturated`. -/
theorem two_not_dvd_candidateIndex : ¬ 2 ∣ candidateIndex := by
  intro htwo
  let N : AddSubgroup chosenIntegralLattice := lattice.addSubgroupOf chosenIntegralLattice
  have hN : N.index ≠ 0 := candidateIndex_ne_zero
  letI : Fintype (chosenIntegralLattice ⧸ N) := AddSubgroup.fintypeOfIndexNeZero hN
  have hdvd : 2 ∣ Fintype.card (chosenIntegralLattice ⧸ N) := by
    rw [← Nat.card_eq_fintype_card]
    exact htwo
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd
  have hqne : q ≠ 0 := by
    intro hq0
    subst q
    simp at hq
  have hq2 : 2 • q = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hq]
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective N q
  have hymem : 2 • y ∈ N := by
    apply (QuotientAddGroup.eq_zero_iff (2 • y)).mp
    change 2 • (QuotientAddGroup.mk' N y) = 0
    rw [hy]
    exact hq2
  have hx2 : 2 * ((y : chosenIntegralLattice) : K28Cubic.K) ∈ lattice := by
    have hymem' := (AddSubgroup.mem_addSubgroupOf).mp hymem
    simpa [two_nsmul, two_mul] using hymem'
  have hxint : IsIntegral ℤ ((y : chosenIntegralLattice) : K28Cubic.K) :=
    isIntegral_of_mem_chosenIntegralLattice y.property
  have hx : ((y : chosenIntegralLattice) : K28Cubic.K) ∈ lattice :=
    dyadic_saturated hxint hx2
  have hyN : y ∈ N := AddSubgroup.mem_addSubgroupOf.mpr hx
  apply hqne
  rw [← hy]
  exact (QuotientAddGroup.eq_zero_iff y).mpr hyN

theorem candidateIndex_eq_one : candidateIndex = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hpI
  have hp2 := eq_two_of_prime_dvd_candidateIndex hp hpI
  subst p
  exact two_not_dvd_candidateIndex hpI

/-- The explicit candidate lattice is the entire maximal order. -/
theorem lattice_eq_chosenIntegralLattice : lattice = chosenIntegralLattice := by
  apply le_antisymm lattice_le_chosenIntegralLattice
  exact AddSubgroup.relIndex_eq_one.mp candidateIndex_eq_one

/-- The externally named integer is in fact the genuine number-field
 discriminant. -/
theorem Dfield_eq_numberField_discr :
    K28Cubic.Dfield = NumberField.discr K28Cubic.K := by
  have h := discr_eq_fieldDiscr_mul_candidateIndex_sq
  rw [candidateIndex_eq_one] at h
  norm_num at h ⊢
  exact h

/-- Integrality in the actual K28 field is exactly membership in the integral
span of the explicit basis `1, alpha, eta`. -/
theorem isIntegral_iff_mem_lattice {x : K28Cubic.K} :
    IsIntegral ℤ x ↔ x ∈ lattice := by
  rw [lattice_eq_chosenIntegralLattice]
  exact ⟨mem_chosenIntegralLattice_of_isIntegral, isIntegral_of_mem_chosenIntegralLattice⟩


/-- The additive equivalence between the genuine ring of integers and the
explicit lattice, now known on the nose rather than merely by discriminant
comparison. -/
def ringOfIntegersEquivLattice : (𝓞 K28Cubic.K) ≃+ lattice where
  toFun x := ⟨x, isIntegral_iff_mem_lattice.mp x.property⟩
  invFun y := ⟨y, isIntegral_iff_mem_lattice.mpr y.property⟩
  left_inv x := RingOfIntegers.ext rfl
  right_inv y := rfl
  map_add' x y := rfl

/-- A literal integral `Z`-basis of the genuine maximal order, obtained from
`(1, alpha, eta)` without changing its field elements. -/
noncomputable def maximalIntBasis : Basis (Fin 3) ℤ (𝓞 K28Cubic.K) :=
  (maximalBasis.addSubgroupOfClosure lattice rfl).map
    ringOfIntegersEquivLattice.symm.toIntLinearEquiv

theorem coe_maximalIntBasis (i : Fin 3) :
    ((maximalIntBasis i : 𝓞 K28Cubic.K) : K28Cubic.K) = maximalBasis i := by
  change (((maximalBasis.addSubgroupOfClosure lattice rfl) i : lattice) : K28Cubic.K) =
    maximalBasis i
  exact maximalBasis.addSubgroupOfClosure_apply lattice rfl i

/-- The element `eta` as an actual member of the maximal order. -/
def etaO : (𝓞 K28Cubic.K) := ⟨eta, isIntegral_eta⟩

theorem maximalIntBasis_zero : maximalIntBasis 0 = 1 := by
  apply RingOfIntegers.ext
  rw [coe_maximalIntBasis, maximalBasis_zero]
  rfl

theorem maximalIntBasis_one : maximalIntBasis 1 = K28IndexCertificate.theta := by
  apply RingOfIntegers.ext
  rw [coe_maximalIntBasis, maximalBasis_one]
  rfl

theorem maximalIntBasis_two : maximalIntBasis 2 = etaO := by
  apply RingOfIntegers.ext
  rw [coe_maximalIntBasis, maximalBasis_two]
  rfl

/-- The explicit integral basis has exactly the genuine field discriminant. -/
theorem discr_maximalIntBasis : Algebra.discr ℤ maximalIntBasis = K28Cubic.Dfield := by
  rw [NumberField.discr_eq_discr K28Cubic.K maximalIntBasis]
  exact Dfield_eq_numberField_discr.symm

end
end Elkies28.K28MaximalOrder

#print axioms Elkies28.K28MaximalOrder.discr_eq_fieldDiscr_mul_candidateIndex_sq
#print axioms Elkies28.K28MaximalOrder.eq_two_of_prime_dvd_candidateIndex
#print axioms Elkies28.K28MaximalOrder.two_not_dvd_candidateIndex
#print axioms Elkies28.K28MaximalOrder.candidateIndex_eq_one
#print axioms Elkies28.K28MaximalOrder.lattice_eq_chosenIntegralLattice
#print axioms Elkies28.K28MaximalOrder.Dfield_eq_numberField_discr
#print axioms Elkies28.K28MaximalOrder.isIntegral_iff_mem_lattice
#print axioms Elkies28.K28MaximalOrder.coe_maximalIntBasis
#print axioms Elkies28.K28MaximalOrder.maximalIntBasis_zero
#print axioms Elkies28.K28MaximalOrder.maximalIntBasis_one
#print axioms Elkies28.K28MaximalOrder.maximalIntBasis_two
#print axioms Elkies28.K28MaximalOrder.discr_maximalIntBasis
