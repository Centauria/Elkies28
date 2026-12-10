import K28ExactCRTIndex
import K28AnalyticClassNumber
import K28OddPrimaryClosure
import DirectFinalProof
import Mathlib.Algebra.Group.TypeTags.Finite
import K28Audit.AxiomCheck

/-!
# Structure of the actual full signed relation presentation

The arithmetic inputs are an exact global-index certificate and a separately
checked right-kernel minor. No
class-number equation, row relation, or ordinary surjectivity is assumed.
-/

namespace Elkies28.K28PresentedStructure

open K28IntegralKernelObstruction
open K28ModFourConsequence
open K28FiniteTwoIndex

noncomputable section

/-- The lower bound and the dimension give the elementary upper bound `92638`.
It is *not* the exact rank: the exact upper bound needs the separate right-kernel
certificate in `K28PackedParityKernel`. -/
theorem rank_le_width_actual : (FullData.A.map (Int.castRingHom (ZMod 2))).rank ≤ 92638 :=
  (FullData.A.map (Int.castRingHom (ZMod 2))).rank_le_width

/-- The generic kernel/minor checker does not need a separate candidate scan
in its logical interface. -/
theorem rank_exact_of_right_kernel (mask : Nat → Nat) (free : Fin 20 → Fin 92638)
    (h : K28PackedParityKernel.Amod * K28PackedParityKernel.Nmod mask = 0)
    (hminor : (K28PackedParityKernel.Nmod mask).submatrix free id = 1) :
    (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618 :=
  K28PackedParityKernel.rank_eq_92618_of_certificate mask free h hminor

variable (hr : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)

/-- The finite exact mod-two cardinality from a kernel-bound certificate. -/
theorem modTwoCard (hr : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618) : Nat.card (ModTwoQuotient FullData.A) = 2 ^ 20 := by
  rw [K28FiniteTwoIndex.modTwoQuotient_card_of_rank, hr, Fintype.card_fin]

/-- Explicit complete presentation once the independently verified global
cardinality and rank certificate are supplied. -/
theorem equivalence (hr : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hc : Nat.card Presented = 2 ^ 20) :
    Nonempty (Presented ≃+ (Fin 20 → ZMod 2)) :=
  ⟨K28ExactCRTIndex.presented_equiv_of_card_and_rank hc hr⟩

/-- Every odd primary component is subingleton, since every group element has
order exactly dividing `2 ^ 20`. -/
theorem oddPrimary (hc : Nat.card Presented = 2 ^ 20)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Subsingleton (AddCommGroup.primaryComponent Presented p) := by
  letI : Finite Presented := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have htwo : ∀ x : Presented, (2 ^ 20 : ℕ) • x = 0 := fun x => by
    rw [← hc]
    exact card_nsmul_eq_zero'
  exact K28OddPrimaryClosure.oddPrimary_subsingleton hp hodd htwo

/-- The two-primary component is the whole presentation. -/
theorem twoPrimary_eq_top (hc : Nat.card Presented = 2 ^ 20) :
    AddCommGroup.primaryComponent Presented 2 = ⊤ := by
  letI : Finite Presented := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  apply K28OddPrimaryClosure.twoPrimary_eq_top
  intro x
  rw [← hc]
  exact card_nsmul_eq_zero'

/-- The target cardinality equality, before computing the independently
required class number; deliberately not an unconditional theorem. -/
theorem card_eq_actual_class_card
    (hpresented : Nat.card Presented = 2 ^ 20)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Nat.card Presented = Nat.card OrdinaryClassGroup28 := by
  rw [hpresented, K28AnalyticClassNumber.natCard_ordinaryClassGroup, hclass]

#print sig rank_le_width_actual
#print sig rank_exact_of_right_kernel
#print sig modTwoCard
#print sig equivalence
#print sig oddPrimary
#print sig twoPrimary_eq_top
#print sig card_eq_actual_class_card
#print axioms rank_le_width_actual
#print axioms rank_exact_of_right_kernel
#print axioms modTwoCard
#print axioms equivalence
#print axioms oddPrimary
#print axioms twoPrimary_eq_top
#print axioms card_eq_actual_class_card
assert_axioms_only rank_le_width_actual rank_exact_of_right_kernel modTwoCard equivalence oddPrimary twoPrimary_eq_top
  card_eq_actual_class_card

end
end Elkies28.K28PresentedStructure
