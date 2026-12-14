import K28AB1Final
import K28ActualModFourMath
import K28OddPrimaryClosure
import K28FiniteTwoPrimarySurjection
import K28Audit.AxiomCheck

/-!
# AB2: the real ordinary two-primary component

Under precisely the existing all-row and ordinary-surjectivity premises, the
quotient presentation surjects onto the real ordinary class group.  A finite-
group argument restricts this surjection to two-primary components.  The actual
mod-four certificate and the AB1 rank theorem then identify the real two-primary
component.  No global index, class number, odd-primary conclusion or exactness
statement is assumed or proved here.
-/

namespace Elkies28.K28AB2TwoPrimary

open K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat

noncomputable section

set_option maxRecDepth 1000000

/-- All actual signed rows make the full relation lattice a sublattice of the
ordinary kernel.  This is not the reverse inclusion or exactness. -/
theorem fullRelations_le_ker_of_raw_relations
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    fullMatrixRelations ≤ LinearMap.ker K28OrdinaryPresentation.ordinaryPi := by
  rw [fullMatrixRelations, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  exact hrows i

/-- The induced map from the actual signed presentation to the real class group. -/
noncomputable def presentedToOrdinary
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Presented →+ OrdinaryClassGroup28 :=
  (fullMatrixRelations.liftQ K28OrdinaryPresentation.ordinaryPi
    (fullRelations_le_ker_of_raw_relations hrows)).toAddMonoidHom

theorem presentedToOrdinary_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Function.Surjective (presentedToOrdinary hrows) := by
  intro c
  obtain ⟨x, rfl⟩ := hpi c
  refine ⟨fullMatrixRelations.mkQ x, ?_⟩
  exact fullMatrixRelations.liftQ_apply K28OrdinaryPresentation.ordinaryPi
    (h := fullRelations_le_ker_of_raw_relations hrows) x

/-- The restriction of the actual quotient map to two-primary components. -/
noncomputable def ordinaryTwoPrimaryMap
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    AddCommGroup.primaryComponent Presented 2 →+
      AddCommGroup.primaryComponent OrdinaryClassGroup28 2 :=
  K28FiniteTwoPrimarySurjection.twoPrimaryMap (presentedToOrdinary hrows)

theorem ordinaryTwoPrimaryMap_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Function.Surjective (ordinaryTwoPrimaryMap hrows) := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  exact K28FiniteTwoPrimarySurjection.twoPrimaryMap_surjective
    (presentedToOrdinary hrows) (presentedToOrdinary_surjective hrows hpi)

/-- This form of the actual mod-four consequence exposes exponent two without
reopening the private selected-column proof. -/
theorem presented_twoPrimary_exp_two
    (x : AddCommGroup.primaryComponent Presented 2) : (2 : ℕ) • x = 0 := by
  have he : (2 : ℕ) • K28ActualModFourMath.literal_twoPrimary_equiv x = 0 := by
    funext j
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  have he' := congrArg K28ActualModFourMath.literal_twoPrimary_equiv.symm he
  simpa only [map_nsmul, map_zero, AddEquiv.symm_apply_apply] using he'

/-- Surjectivity from an elementary two-primary presentation forces the real
ordinary two-primary component to have exponent two as well. -/
theorem ordinary_twoPrimary_exp_two
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi)
    (x : AddCommGroup.primaryComponent OrdinaryClassGroup28 2) :
    (2 : ℕ) • x = 0 := by
  obtain ⟨y, rfl⟩ := ordinaryTwoPrimaryMap_surjective hrows hpi x
  rw [← map_nsmul, presented_twoPrimary_exp_two, map_zero]

/-- The real two-primary component has exactly `2^20` elements.  The upper
bound comes from the actual presented two-primary surjection; the lower bound
comes from its subgroup `C[2]` and the AB1 two-rank theorem. -/
theorem ordinary_twoPrimary_card
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) = 2 ^ 20 := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  letI : Fintype OrdinaryClassGroup28 := Fintype.ofFinite OrdinaryClassGroup28
  have hupper : Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) ≤
      2 ^ 20 := by
    calc
      _ ≤ Nat.card (AddCommGroup.primaryComponent Presented 2) :=
        Nat.card_le_card_of_surjective (ordinaryTwoPrimaryMap hrows)
          (ordinaryTwoPrimaryMap_surjective hrows hpi)
      _ = 2 ^ 20 := K28ActualModFourMath.literal_twoPrimary_card
  let inclusion : ClassCount.twoTorsion OrdinaryClassGroup28 →
      AddCommGroup.primaryComponent OrdinaryClassGroup28 2 := fun x =>
    ⟨x, AddCommGroup.mem_primaryComponent.mpr ⟨1, by
      rw [pow_one]
      rw [← AddSubgroup.torsionBy.nsmul_iff]
      exact x.property⟩⟩
  have hinjective : Function.Injective inclusion := by
    intro a b hab
    apply Subtype.ext
    exact congrArg
      (fun y : AddCommGroup.primaryComponent OrdinaryClassGroup28 2 =>
        (y : OrdinaryClassGroup28)) hab
  have hlower : 2 ^ 20 ≤
      Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) := by
    have hc := Nat.card_le_card_of_injective inclusion hinjective
    rw [ClassCount.card_twoTorsion_eq_pow] at hc
    have hr := K28AB1Final.ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective
      hrows hpi
    change ClassCount.twoRank OrdinaryClassGroup28 = 20 at hr
    rw [hr] at hc
    exact hc
  exact Nat.le_antisymm hupper hlower

/-- Complete structure of the real ordinary two-primary component, conditional
only on the original `hrows/hpi`; odd-primary components remain unconstrained. -/
noncomputable def ordinary_twoPrimary_equiv
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    AddCommGroup.primaryComponent OrdinaryClassGroup28 2 ≃+ (Fin 20 → ZMod 2) :=
  K28OddPrimaryClosure.elementaryAddEquivOfCard
    (ordinary_twoPrimary_exp_two hrows hpi) (ordinary_twoPrimary_card hrows hpi)

#print sig fullRelations_le_ker_of_raw_relations
#print sig presentedToOrdinary
#print sig presentedToOrdinary_surjective
#print sig ordinaryTwoPrimaryMap
#print sig ordinaryTwoPrimaryMap_surjective
#print sig presented_twoPrimary_exp_two
#print sig ordinary_twoPrimary_exp_two
#print sig ordinary_twoPrimary_card
#print sig ordinary_twoPrimary_equiv
#print axioms fullRelations_le_ker_of_raw_relations
#print axioms presentedToOrdinary
#print axioms presentedToOrdinary_surjective
#print axioms ordinaryTwoPrimaryMap
#print axioms ordinaryTwoPrimaryMap_surjective
#print axioms presented_twoPrimary_exp_two
#print axioms ordinary_twoPrimary_exp_two
#print axioms ordinary_twoPrimary_card
#print axioms ordinary_twoPrimary_equiv
assert_axioms_only fullRelations_le_ker_of_raw_relations presentedToOrdinary
  presentedToOrdinary_surjective ordinaryTwoPrimaryMap ordinaryTwoPrimaryMap_surjective
  presented_twoPrimary_exp_two ordinary_twoPrimary_exp_two ordinary_twoPrimary_card
  ordinary_twoPrimary_equiv

end
end Elkies28.K28AB2TwoPrimary
