import K28AB10ClassNumber
import K28AB17UpperBoundEndpoint
import K28AB18KernelAndEquiv
import K28Audit.AxiomCheck

/-!
# AB19: conditional bijection and trivial retraction kernel

Under all-row relations and the class-number upper bound, the actual presented
map is surjective.  Combined with the class-number upper bound, the actual
two-primary equivalence, and the presented cardinality, this gives:

- the presented map is bijective exactly when the presented cardinality is
  `2^20`;
- under that cardinality, the actual presentation is isomorphic to the real
  ordinary class group;
- the actual two-primary retraction has trivial kernel.

No integral generation, global index, or determinant certificate is assumed.
-/

namespace Elkies28.K28AB19ConditionalEquiv

open K28OrdinaryPresentation K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat

noncomputable section

/-- Under all-row relations and the class-number upper bound, the actual
presented map is bijective exactly when the presented cardinality is `2^20`. -/
theorem presentedToOrdinary_bijective_iff_presented_card_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Bijective (K28AB2TwoPrimary.presentedToOrdinary hrows) ↔
      Nat.card Presented = 2 ^ 20 := by
  constructor
  · intro hbij
    let e := AddEquiv.ofBijective (K28AB2TwoPrimary.presentedToOrdinary hrows) hbij
    calc
      Nat.card Presented = Nat.card OrdinaryClassGroup28 :=
        Nat.card_congr e.toEquiv
      _ = 2 ^ 20 :=
        K28AB17UpperBoundEndpoint.ordinaryClassGroup_card_eq_two_pow_twenty hrows hlt
  · intro hcard
    exact ⟨K28AB10ClassNumber.presentedToOrdinary_injective_of_raw_relations_and_presented_card
        hrows hcard,
      K28AB18KernelAndEquiv.presentedToOrdinary_surjective_of_raw_relations_lt_two_pow_succ
        hrows hlt⟩

/-- Under all-row relations and the class-number upper bound, injectivity of
the actual presented map is equivalent to the presented cardinality being
`2^20`. -/
theorem presentedToOrdinary_injective_iff_presented_card_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Injective (K28AB2TwoPrimary.presentedToOrdinary hrows) ↔
      Nat.card Presented = 2 ^ 20 := by
  constructor
  · intro hinj
    exact (presentedToOrdinary_bijective_iff_presented_card_of_raw_relations_lt_two_pow_succ
      hrows hlt).mp
      ⟨hinj,
        K28AB18KernelAndEquiv.presentedToOrdinary_surjective_of_raw_relations_lt_two_pow_succ
          hrows hlt⟩
  · intro hcard
    exact ((presentedToOrdinary_bijective_iff_presented_card_of_raw_relations_lt_two_pow_succ
      hrows hlt).mpr hcard).1

/-- The kernel of the actual presented map is trivial exactly when the
presented cardinality is `2^20`, under all-row relations and the
class-number upper bound. -/
theorem presentedToOrdinary_ker_eq_bot_iff_presented_card_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    (K28AB2TwoPrimary.presentedToOrdinary hrows).ker = ⊥ ↔
      Nat.card Presented = 2 ^ 20 :=
  (AddMonoidHom.ker_eq_bot_iff (K28AB2TwoPrimary.presentedToOrdinary hrows)).trans
    (presentedToOrdinary_injective_iff_presented_card_of_raw_relations_lt_two_pow_succ
      hrows hlt)

/-- Under all-row relations, presented cardinality `2^20`, and the
class-number upper bound, the actual presentation is isomorphic to the real
ordinary class group. -/
noncomputable def presentedEquivOrdinary_of_raw_relations_card_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Presented ≃+ OrdinaryClassGroup28 :=
  AddEquiv.ofBijective (K28AB2TwoPrimary.presentedToOrdinary hrows)
    ((presentedToOrdinary_bijective_iff_presented_card_of_raw_relations_lt_two_pow_succ
      hrows hlt).mpr hcard)

/-- Under all-row relations and the class-number upper bound, the kernel of
the actual two-primary retraction is trivial. -/
theorem twoPrimaryRetraction_ker_eq_bot_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker = ⊥ := by
  let r := K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows
  have hsurj : Function.Surjective
      (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows) :=
    (K28AB18KernelAndEquiv.twoPrimaryToOrdinary_equiv_of_raw_relations_lt_two_pow_succ
      hrows hlt).surjective
  apply le_antisymm _ bot_le
  intro c hc
  rw [AddSubgroup.mem_bot]
  obtain ⟨x, hx⟩ := hsurj c
  have hrc : r c = 0 := hc
  rw [← hx] at hrc
  rw [K28AB4TwoPrimarySplit.twoPrimaryRetraction_leftInverse] at hrc
  rw [← hx, hrc, map_zero]

#print sig presentedToOrdinary_bijective_iff_presented_card_of_raw_relations_lt_two_pow_succ
#print sig presentedToOrdinary_injective_iff_presented_card_of_raw_relations_lt_two_pow_succ
#print sig presentedToOrdinary_ker_eq_bot_iff_presented_card_of_raw_relations_lt_two_pow_succ
#print sig presentedEquivOrdinary_of_raw_relations_card_lt_two_pow_succ
#print sig twoPrimaryRetraction_ker_eq_bot_of_raw_relations_lt_two_pow_succ
#print axioms presentedToOrdinary_bijective_iff_presented_card_of_raw_relations_lt_two_pow_succ
#print axioms presentedToOrdinary_injective_iff_presented_card_of_raw_relations_lt_two_pow_succ
#print axioms presentedToOrdinary_ker_eq_bot_iff_presented_card_of_raw_relations_lt_two_pow_succ
#print axioms presentedEquivOrdinary_of_raw_relations_card_lt_two_pow_succ
#print axioms twoPrimaryRetraction_ker_eq_bot_of_raw_relations_lt_two_pow_succ
assert_axioms_only presentedToOrdinary_bijective_iff_presented_card_of_raw_relations_lt_two_pow_succ
  presentedToOrdinary_injective_iff_presented_card_of_raw_relations_lt_two_pow_succ
  presentedToOrdinary_ker_eq_bot_iff_presented_card_of_raw_relations_lt_two_pow_succ
  presentedEquivOrdinary_of_raw_relations_card_lt_two_pow_succ
  twoPrimaryRetraction_ker_eq_bot_of_raw_relations_lt_two_pow_succ

end

end Elkies28.K28AB19ConditionalEquiv
