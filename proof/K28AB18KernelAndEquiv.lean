import K28AB2TwoPrimary
import K28AB4TwoPrimarySplit
import K28AB15ClassGroupStructure
import K28AB17UpperBoundEndpoint
import K28Audit.AxiomCheck

/-!
# AB18: the actual presented kernel is odd, and a conditional equivalence

Under all-row relations, the kernel of the actual presented map
`Presented →+ OrdinaryClassGroup28` has odd cardinality.  Consequently the
only possible presentation obstruction is its two-primary part.  Under the
class-number upper bound `classNumber < 2^21`, the actual presented map is
surjective and its restriction identifies the two-primary component with the
whole ordinary class group.

No mod-two generation, integral generation, global index, or determinant
certificate is assumed.
-/

namespace Elkies28.K28AB18KernelAndEquiv

open K28OrdinaryPresentation K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat

noncomputable section

/-- Under all-row relations, the kernel of the actual presented map is odd.

If a nonzero element of order two existed in the kernel, it would lie in the
presented two-primary component, where AB4 proves the actual map is injective. -/
theorem presentedToOrdinary_ker_odd
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Odd (Nat.card (K28AB2TwoPrimary.presentedToOrdinary hrows).ker) := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  let f := K28AB2TwoPrimary.presentedToOrdinary hrows
  let K := f.ker
  letI : Fintype K := Fintype.ofFinite K
  have hnot : ¬ 2 ∣ Nat.card K := by
    intro hdvd
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd' : 2 ∣ Fintype.card K := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd'
    have hxne : x ≠ 0 := by
      intro hx0
      subst x
      simp at hx
    have hx2 : (2 : ℕ) • x = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
    let xP : Presented := x
    have hxP2 : (2 : ℕ) • xP = 0 := by
      simpa [xP] using congrArg Subtype.val hx2
    have hxPmem : xP ∈ AddCommGroup.primaryComponent Presented 2 := by
      apply AddCommGroup.mem_primaryComponent.mpr
      refine ⟨1, ?_⟩
      rw [pow_one]
      exact hxP2
    let x2 : AddCommGroup.primaryComponent Presented 2 := ⟨xP, hxPmem⟩
    have hmap : K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows x2 = 0 := by
      rw [K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_apply]
      exact x.property
    have hx2zero : x2 = 0 := by
      apply K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_injective hrows
      simpa using hmap
    have hxP0 : xP = 0 := congrArg Subtype.val hx2zero
    apply hxne
    exact Subtype.ext hxP0
  have hEven : ¬ Even (Nat.card K) := by
    simpa [even_iff_two_dvd] using hnot
  exact Nat.not_even_iff_odd.mp hEven

/-- Under all-row relations and the class-number upper bound, the actual
presented map is surjective. -/
theorem presentedToOrdinary_surjective_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective (K28AB2TwoPrimary.presentedToOrdinary hrows) := by
  intro c
  obtain ⟨x, hx⟩ :=
    K28AB17UpperBoundEndpoint.ordinaryPi_surjective hrows hlt c
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  rw [K28AB4TwoPrimarySplit.presentedToOrdinary_mkQ hrows x]
  exact hx

/-- Under all-row relations and the class-number upper bound, the actual
two-primary component is identified with the whole ordinary class group. -/
noncomputable def twoPrimaryToOrdinary_equiv_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    AddCommGroup.primaryComponent Presented 2 ≃+ OrdinaryClassGroup28 := by
  have hclass := K28AB17UpperBoundEndpoint.ordinary_classNumber_eq_two_pow_twenty hlt
  exact AddEquiv.ofBijective (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows)
    ⟨K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_injective hrows,
      K28AB15ClassGroupStructure.twoPrimaryToOrdinary_surjective_of_raw_relations_classNumber
        hrows hclass⟩

/-- Under all-row relations and the class-number upper bound, the cardinality
of the presentation is `2^20` times the odd cardinality of the kernel of the
actual presented map. -/
theorem presented_card_eq_two_pow_twenty_mul_ker_card_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Nat.card Presented =
      2 ^ 20 * Nat.card (K28AB2TwoPrimary.presentedToOrdinary hrows).ker := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  let f := K28AB2TwoPrimary.presentedToOrdinary hrows
  have hf : Function.Surjective f :=
    presentedToOrdinary_surjective_of_raw_relations_lt_two_pow_succ hrows hlt
  have hrange : f.range = ⊤ := by
    apply AddSubgroup.ext
    intro c
    simp only [AddSubgroup.mem_top, iff_true]
    exact hf c
  have hquot : Nat.card (Presented ⧸ f.ker) = Nat.card OrdinaryClassGroup28 := by
    calc
      Nat.card (Presented ⧸ f.ker) = Nat.card f.range :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
      _ = Nat.card OrdinaryClassGroup28 := by
        rw [hrange, AddSubgroup.card_top]
  have hcard : Nat.card Presented
      = Nat.card (Presented ⧸ f.ker) * Nat.card f.ker := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    simpa using h
  rw [hcard, hquot, K28AB17UpperBoundEndpoint.ordinaryClassGroup_card_eq_two_pow_twenty
    hrows hlt]

#print sig presentedToOrdinary_ker_odd
#print sig presentedToOrdinary_surjective_of_raw_relations_lt_two_pow_succ
#print sig twoPrimaryToOrdinary_equiv_of_raw_relations_lt_two_pow_succ
#print sig presented_card_eq_two_pow_twenty_mul_ker_card_of_raw_relations_lt_two_pow_succ
#print axioms presentedToOrdinary_ker_odd
#print axioms presentedToOrdinary_surjective_of_raw_relations_lt_two_pow_succ
#print axioms twoPrimaryToOrdinary_equiv_of_raw_relations_lt_two_pow_succ
#print axioms presented_card_eq_two_pow_twenty_mul_ker_card_of_raw_relations_lt_two_pow_succ
assert_axioms_only presentedToOrdinary_ker_odd
  presentedToOrdinary_surjective_of_raw_relations_lt_two_pow_succ
  twoPrimaryToOrdinary_equiv_of_raw_relations_lt_two_pow_succ
  presented_card_eq_two_pow_twenty_mul_ker_card_of_raw_relations_lt_two_pow_succ

end

end Elkies28.K28AB18KernelAndEquiv
