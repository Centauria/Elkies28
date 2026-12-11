import K28Audit.Independence
import K28AnalyticClassNumber
import K28IntegralKernelObstruction
import K28Audit.AxiomCheck
import ClassLocalization

/-!
# A divisor of the actual ordinary K28 class number

The two already verified small-localized characters pull back to independent
ordinary characters because extension to the small S-integer ring is onto.
No relation matrix, ordinary prime generation, or analytic estimate enters.
-/

namespace Elkies28.K28ActualClassDivisibility

open NumberField IsDedekindDomain
open FactorRingTransport K28Final LargeRamifiedDimTwo LargeRamifiedFactorCover
open K28IntegralKernelObstruction

noncomputable section

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

private def localize : OrdinaryClassGroup28 →+
    Additive (ClassGroup (smallPlaces.integer FactorField)) :=
  (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)).toAdditive.comp
    factorClassGroupEquiv_K28.symm.toAdditive.toAddMonoidHom

private theorem localize_surjective : Function.Surjective localize :=
  (IsDedekindDomain.SInteger.extendedHom_surjective FactorField smallPlaces).comp
    factorClassGroupEquiv_K28.symm.surjective

private def reduceLocalized : OrdinaryClassGroup28 →+ ModTwoClassGroup :=
  (ClassRankMatrix.modTwoQuot _).comp localize

private theorem reduceLocalized_surjective : Function.Surjective reduceLocalized :=
  (QuotientAddGroup.mk'_surjective _).comp localize_surjective

private def localizedPair : ModTwoClassGroup →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
  chi110_actualFunctional.prod chi101_actualFunctional

private theorem localizedPair_surjective : Function.Surjective localizedPair := by
  intro p
  obtain ⟨w, hw⟩ := K28Audit.Independence.pairFunctional_surjective p
  exact ⟨w.val, hw⟩

/-- The actual ordinary class group has a quotient of type `ZMod 2 × ZMod 2`. -/
def classPair : OrdinaryClassGroup28 →+ (ZMod 2 × ZMod 2) :=
  localizedPair.toAddMonoidHom.comp reduceLocalized

theorem classPair_surjective : Function.Surjective classPair :=
  localizedPair_surjective.comp reduceLocalized_surjective

/-- The independence gives an ordinary two-rank lower bound, not just a
numerical divisibility that could hold for a cyclic group of order four. -/
theorem two_le_ordinary_twoRank : 2 ≤ ClassCount.twoRank OrdinaryClassGroup28 := by
  have ht : ClassCount.twoTorsion (ZMod 2 × ZMod 2) = ⊤ := by
    ext p
    change (2 : ℤ) • p = 0 ↔ p ∈ (⊤ : AddSubgroup (ZMod 2 × ZMod 2))
    simp only [AddSubgroup.mem_top, iff_true]
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  have hc := ClassCount.card_twoTorsion_eq_pow (C := ZMod 2 × ZMod 2)
  rw [ht, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_prod] at hc
  simp only [Nat.card_zmod] at hc
  have he : ClassCount.twoRank (ZMod 2 × ZMod 2) = 2 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) hc.symm
  simpa only [he] using ClassLocalization.twoRank_le_of_surjective classPair classPair_surjective

/-- An exact numerical divisor of the true ordinary class number, not its value. -/
theorem four_dvd_classNumber : 4 ∣ NumberField.classNumber K28Cubic.K := by
  have h := AddSubgroup.card_dvd_of_surjective (f := classPair) classPair_surjective
  rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup, Nat.card_prod, Nat.card_zmod] at h
  exact h

#print sig classPair
#print sig classPair_surjective
#print sig two_le_ordinary_twoRank
#print sig four_dvd_classNumber
#print axioms classPair
#print axioms classPair_surjective
#print axioms two_le_ordinary_twoRank
#print axioms four_dvd_classNumber
assert_axioms_only classPair classPair_surjective two_le_ordinary_twoRank four_dvd_classNumber

end
end Elkies28.K28ActualClassDivisibility
