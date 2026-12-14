import K28AB20OddCokernel
import K28Audit.AxiomCheck

/-!
# AB21: mod-two generation is equivalent to an odd range quotient

Under all-row relations, the actual presented map
`Presented →+ OrdinaryClassGroup28` has an odd range quotient exactly when its
mod-two reduction is surjective.  This packages AB20's implication and proves
the converse by writing every class as a value of the presented map plus a
double.

No integral generation, presentation cardinality, determinant, global-index,
or class-number hypothesis is used.
-/

namespace Elkies28.K28AB21ModTwoGenerationIff

open K28OrdinaryPresentation K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat

noncomputable section

/-- A finite additive group of odd order has surjective doubling. -/
private theorem double_surjective_of_odd_card
    {D : Type*} [AddCommGroup D] [Finite D]
    (hodd : Odd (Nat.card D)) :
    ∀ d : D, ∃ e : D, (2 : ℕ) • e = d := by
  classical
  letI : Fintype D := Fintype.ofFinite D
  have hnot2 : ¬ 2 ∣ Nat.card D := by
    intro htwo
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := htwo
    omega
  have hdbl_inj : Function.Injective (fun d : D => (2 : ℕ) • d) := by
    intro a b hab
    change (2 : ℕ) • a = (2 : ℕ) • b at hab
    have h2 : (2 : ℕ) • (a - b) = 0 := by
      rw [smul_sub, hab, sub_self]
    have hord2 : addOrderOf (a - b) ∣ 2 := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact h2
    have hordCard : addOrderOf (a - b) ∣ Nat.card D :=
      addOrderOf_dvd_natCard (a - b)
    have hord_not2 : ¬ 2 ∣ addOrderOf (a - b) := by
      intro htwo
      exact hnot2 (dvd_trans htwo hordCard)
    have hord1 : addOrderOf (a - b) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hord2 with h1 | h2eq
      · exact h1
      · exfalso
        exact hord_not2 (by simpa [h2eq] using dvd_refl 2)
    have hzero : a - b = 0 :=
      AddMonoid.addOrderOf_eq_one_iff.mp hord1
    exact sub_eq_zero.mp hzero
  have hdbl_surj : Function.Surjective (fun d : D => (2 : ℕ) • d) :=
    Finite.surjective_of_injective hdbl_inj
  intro d
  exact hdbl_surj d

/-- Under the actual all-row relation, mod-two generation is equivalent to the
quotient by the range of the actual presented map having odd order. -/
theorem ordinaryPiModTwo_surjective_iff_range_quotient_odd
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective
        (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime) ↔
      Odd (Nat.card (OrdinaryClassGroup28 ⧸
        (K28AB2TwoPrimary.presentedToOrdinary hrows).range)) := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  let f := K28AB2TwoPrimary.presentedToOrdinary hrows
  let H : AddSubgroup OrdinaryClassGroup28 := f.range
  constructor
  · intro hgen
    exact K28AB20OddCokernel.presentedToOrdinary_range_quotient_odd hrows hgen
  · intro hodd
    have hQsurj : ∀ d : OrdinaryClassGroup28 ⧸ H,
        ∃ e : OrdinaryClassGroup28 ⧸ H, (2 : ℕ) • e = d :=
      double_surjective_of_odd_card hodd
    have hcover : ∀ c : OrdinaryClassGroup28,
        ∃ p : Presented, ∃ u : OrdinaryClassGroup28,
          c = f p + (2 : ℕ) • u := by
      intro c
      obtain ⟨e, he⟩ := hQsurj (QuotientAddGroup.mk' H c)
      obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective H e
      have hEq : QuotientAddGroup.mk' H ((2 : ℕ) • u) =
          QuotientAddGroup.mk' H c := by
        rw [map_nsmul, hu]
        exact he
      have h0 : QuotientAddGroup.mk' H (c - (2 : ℕ) • u) = 0 := by
        rw [map_sub, hEq, sub_self]
      have hmem : c - (2 : ℕ) • u ∈ H :=
        (QuotientAddGroup.eq_zero_iff (c - (2 : ℕ) • u)).mp h0
      rcases hmem with ⟨p, hp⟩
      refine ⟨p, u, ?_⟩
      rw [hp]
      abel
    have htwo_quot : ∀ y : OrdinaryClassGroup28 ⧸
        (TwoRankQuotient.twoMap OrdinaryClassGroup28).range,
        (2 : ℕ) • y = 0 := by
      intro y
      induction y using QuotientAddGroup.induction_on with
      | H c =>
          rw [← QuotientAddGroup.mk_nsmul]
          exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨c, rfl⟩
    intro y
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective
      ((TwoRankQuotient.twoMap OrdinaryClassGroup28).range) y
    obtain ⟨p, u, hcu⟩ := hcover c
    obtain ⟨v, hv0⟩ := fullMatrixRelations.mkQ_surjective p
    have hv : Submodule.Quotient.mk v = p := by
      change Submodule.Quotient.mk v = p at hv0
      exact hv0
    have hq : ClassRankMatrix.modTwoQuot OrdinaryClassGroup28 c =
        ClassRankMatrix.modTwoQuot OrdinaryClassGroup28 (f p) := by
      rw [hcu, map_add, map_nsmul,
        htwo_quot (ClassRankMatrix.modTwoQuot OrdinaryClassGroup28 u), add_zero]
    have hqeq : ClassRankMatrix.modTwoQuot OrdinaryClassGroup28 (f p) =
        ordinaryPiModTwo ordinaryPrime (rawRowModTwo v) := by
      rw [← hv]
      exact K28AB4TwoPrimarySplit.modTwoQuot_presentedToOrdinary_mkQ hrows v
    refine ⟨rawRowModTwo v, ?_⟩
    calc
      ordinaryPiModTwo ordinaryPrime (rawRowModTwo v)
          = ClassRankMatrix.modTwoQuot OrdinaryClassGroup28 (f p) := hqeq.symm
      _ = ClassRankMatrix.modTwoQuot OrdinaryClassGroup28 c := hq.symm
      _ = y := by
        rw [ClassRankMatrix.modTwoQuot_apply]
        exact hc

#print sig ordinaryPiModTwo_surjective_iff_range_quotient_odd
#print axioms ordinaryPiModTwo_surjective_iff_range_quotient_odd
assert_axioms_only ordinaryPiModTwo_surjective_iff_range_quotient_odd

end

end Elkies28.K28AB21ModTwoGenerationIff
