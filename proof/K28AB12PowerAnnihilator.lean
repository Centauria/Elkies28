import K28AB11ExponentTwo
import K28AB10ClassNumber
import K28AB4TwoPrimarySplit
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB12: power-of-two annihilators and the odd part of the presented quotient

This file records three consequences of the verified two-primary structure of
the literal presentation.

* The cardinality is `2^20` exactly when the quotient is killed by some power
  of two (`K28AB12PowerAnnihilator.presented_card_eq_two_pow_twenty_iff_exists_two_pow_nsmul`).
  As in AB11, a matrix right inverse modulo `2^K` is a sufficient certificate.
* Unconditionally, the actual presentation cardinality has the form
  `2^20 * m` with `m` odd.
* Under the real row relations and `Nat.card Presented = 2^20`, ordinary
  integral generation and the class number `2^20` are equivalent.
-/

namespace Elkies28.K28AB12PowerAnnihilator

open K28IntegralKernelObstruction K28ModFourConsequence
open scoped Matrix BigOperators

noncomputable section

/-- The quotient of a finite additive group by its two-primary component has
odd order. -/
private theorem not_two_dvd_card_quotient_primaryComponent
    {G : Type*} [AddCommGroup G] [Finite G] :
    ¬ 2 ∣ Nat.card (G ⧸ AddCommGroup.primaryComponent G 2) := by
  intro htwo
  let H := AddCommGroup.primaryComponent G 2
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hdvd : 2 ∣ Fintype.card (G ⧸ H) := by
    rw [← Nat.card_eq_fintype_card]
    exact htwo
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd
  have hqne : q ≠ 0 := by
    intro hq0
    subst q
    simp at hq
  have hq2 : (2 : ℕ) • q = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hq]
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective H q
  have hc2 : (2 : ℕ) • c ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff ((2 : ℕ) • c)).mp
    change (2 : ℕ) • (QuotientAddGroup.mk' H c) = 0
    rw [hc]
    exact hq2
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hc2
  have hcH : c ∈ H := by
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨k + 1, ?_⟩
    rw [pow_succ]
    simpa [smul_smul] using hk
  have hq0 : q = 0 := by
    rw [← hc]
    exact (QuotientAddGroup.eq_zero_iff c).mpr hcH
  exact hqne hq0

/-- The actual presentation cardinality is `2^20` times an odd number. -/
theorem presented_card_eq_two_pow_twenty_mul_odd :
    ∃ m : ℕ, Odd m ∧ Nat.card Presented = 2 ^ 20 * m := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  let H := AddCommGroup.primaryComponent Presented 2
  let Q := Presented ⧸ H
  have hQnot : ¬ 2 ∣ Nat.card Q :=
    not_two_dvd_card_quotient_primaryComponent (G := Presented)
  have hQodd : Odd (Nat.card Q) := by
    apply Nat.not_even_iff_odd.mp
    simpa [even_iff_two_dvd] using hQnot
  have hcard : Nat.card Presented = 2 ^ 20 * Nat.card Q := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    change Nat.card Presented = Nat.card Q * Nat.card H at h
    rw [show Nat.card H = 2 ^ 20 from
      K28ActualModFourMath.literal_twoPrimary_card] at h
    rw [h, Nat.mul_comm]
  exact ⟨Nat.card Q, hQodd, hcard⟩

/-- A power-of-two annihilator of the literal presentation gives the exact
cardinality `2^20`. -/
theorem presented_card_of_two_pow_nsmul_mem (K : ℕ)
    (hpow : ∀ x : OrdinaryCoordinates,
      (2 ^ K : ℕ) • x ∈ fullMatrixRelations) :
    Nat.card Presented = 2 ^ 20 := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hPpow : ∀ y : Presented, (2 ^ K : ℕ) • y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := fullMatrixRelations.mkQ_surjective y
    change (2 ^ K : ℕ) • (Submodule.Quotient.mk x : Presented) = 0
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero fullMatrixRelations).mpr (hpow x)
  have htop : AddCommGroup.primaryComponent Presented 2 = ⊤ := by
    apply le_antisymm le_top
    intro y _
    exact AddCommGroup.mem_primaryComponent.mpr ⟨K, hPpow y⟩
  have hcard : Nat.card (AddCommGroup.primaryComponent Presented 2) =
      Nat.card Presented := by
    calc
      Nat.card (AddCommGroup.primaryComponent Presented 2) =
          Nat.card (⊤ : AddSubgroup Presented) := by rw [htop]
      _ = Nat.card Presented := AddSubgroup.card_top
  rw [← hcard, K28ActualModFourMath.literal_twoPrimary_card]

/-- A right inverse for the actual row matrix modulo `2^K` kills every
coordinate vector in the presented quotient. -/
theorem two_pow_nsmul_mem_fullMatrixRelations_of_rightInverse
    (K : ℕ) (C : Matrix (Fin 92638) (Fin 149155) ℤ)
    (hC : C * FullData.A =
      ((2 ^ K : ℕ) : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) :
    ∀ x : OrdinaryCoordinates,
      (2 ^ K : ℕ) • x ∈ fullMatrixRelations := by
  intro x
  let y : Fin 149155 → ℤ := x ᵥ* C
  have hy : y ᵥ* FullData.A = ((2 ^ K : ℕ) : ℤ) • x := by
    calc
      y ᵥ* FullData.A = x ᵥ* (C * FullData.A) := by
        rw [Matrix.vecMul_vecMul]
      _ = x ᵥ* (((2 ^ K : ℕ) : ℤ) •
          (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) := by
        rw [hC]
      _ = ((2 ^ K : ℕ) : ℤ) • x := by
        rw [Matrix.vecMul_smul, Matrix.vecMul_one]
  have hmem : y ᵥ* FullData.A ∈ fullMatrixRelations := by
    rw [fullMatrixRelations]
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨y, ?_⟩
    ext j
    simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hy' : y ᵥ* FullData.A = (2 ^ K : ℕ) • x := by
    rw [hy]
    exact natCast_zsmul x (2 ^ K)
  rwa [hy'] at hmem

/-- A right inverse modulo some power of two proves the presented cardinality. -/
theorem presented_card_eq_two_pow_twenty_of_rightInverse_pow
    (K : ℕ) (C : Matrix (Fin 92638) (Fin 149155) ℤ)
    (hC : C * FullData.A =
      ((2 ^ K : ℕ) : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) :
    Nat.card Presented = 2 ^ 20 :=
  presented_card_of_two_pow_nsmul_mem K
    (two_pow_nsmul_mem_fullMatrixRelations_of_rightInverse K C hC)

/-- The presented cardinality is `2^20` exactly when some power of two kills
the entire presented quotient. -/
theorem presented_card_eq_two_pow_twenty_iff_exists_two_pow_nsmul :
    Nat.card Presented = 2 ^ 20 ↔
      ∃ K : ℕ, ∀ x : OrdinaryCoordinates,
        (2 ^ K : ℕ) • x ∈ fullMatrixRelations := by
  constructor
  · intro hcard
    refine ⟨1, ?_⟩
    simpa using
      K28AB11ExponentTwo.two_nsmul_mem_fullMatrixRelations_of_presented_card hcard
  · rintro ⟨K, hpow⟩
    exact presented_card_of_two_pow_nsmul_mem K hpow

/-- Conversely, a power-of-two annihilator of the presented quotient produces
an explicit matrix certificate `C * FullData.A = 2^K • 1`. -/
theorem exists_rightInverse_pow_of_two_pow_nsmul_mem
    (K : ℕ)
    (hpow : ∀ x : OrdinaryCoordinates,
      (2 ^ K : ℕ) • x ∈ fullMatrixRelations) :
    ∃ C : Matrix (Fin 92638) (Fin 149155) ℤ,
      C * FullData.A =
        ((2 ^ K : ℕ) : ℤ) •
          (1 : Matrix (Fin 92638) (Fin 92638) ℤ) := by
  classical
  have hex : ∀ j : Fin 92638, ∃ c : Fin 149155 → ℤ,
      ∑ i, c i • FullData.A i =
        ((2 ^ K : ℕ) : ℤ) • (Pi.single j (1 : ℤ)) := by
    intro j
    have hmem : ((2 ^ K : ℕ) : ℤ) • (Pi.single j (1 : ℤ)) ∈
        fullMatrixRelations := by
      rw [natCast_zsmul]
      exact hpow (Pi.single j (1 : ℤ))
    rw [fullMatrixRelations] at hmem
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  let C : Matrix (Fin 92638) (Fin 149155) ℤ :=
    fun j i => Classical.choose (hex j) i
  refine ⟨C, ?_⟩
  have hrow : ∀ j : Fin 92638,
      C j ᵥ* FullData.A =
        ((2 ^ K : ℕ) : ℤ) • (Pi.single j (1 : ℤ)) := by
    intro j
    have hc := Classical.choose_spec (hex j)
    ext k
    have hk := congrArg (fun v : Fin 92638 → ℤ => v k) hc
    simpa [C, Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using hk
  apply Matrix.ext
  intro j k
  rw [Matrix.mul_apply]
  change (C j ᵥ* FullData.A) k =
    (((2 ^ K : ℕ) : ℤ) •
      (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) j k
  rw [hrow j]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- The exact presented cardinality is equivalent to the existence of an
explicit matrix right inverse for some power of two. -/
theorem presented_card_eq_two_pow_twenty_iff_exists_rightInverse_pow :
    Nat.card Presented = 2 ^ 20 ↔
      ∃ (K : ℕ) (C : Matrix (Fin 92638) (Fin 149155) ℤ),
        C * FullData.A =
          ((2 ^ K : ℕ) : ℤ) •
            (1 : Matrix (Fin 92638) (Fin 92638) ℤ) := by
  constructor
  · intro hcard
    have h2 :=
      K28AB11ExponentTwo.two_nsmul_mem_fullMatrixRelations_of_presented_card hcard
    refine ⟨1, ?_⟩
    exact exists_rightInverse_pow_of_two_pow_nsmul_mem 1 (by simpa using h2)
  · rintro ⟨K, C, hC⟩
    exact presented_card_eq_two_pow_twenty_of_rightInverse_pow K C hC

/-- Surjectivity of the actual presented map is equivalent to surjectivity of
the ordinary presentation map. -/
theorem ordinaryPi_surjective_of_presentedToOrdinary_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hf : Function.Surjective (K28AB2TwoPrimary.presentedToOrdinary hrows)) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi := by
  intro c
  obtain ⟨p, hp⟩ := hf c
  obtain ⟨v, hv⟩ := fullMatrixRelations.mkQ_surjective p
  change (Submodule.Quotient.mk v : Presented) = p at hv
  refine ⟨v, ?_⟩
  calc
    K28OrdinaryPresentation.ordinaryPi v =
        K28AB2TwoPrimary.presentedToOrdinary hrows (Submodule.Quotient.mk v) :=
      (K28AB4TwoPrimarySplit.presentedToOrdinary_mkQ hrows v).symm
    _ = K28AB2TwoPrimary.presentedToOrdinary hrows p := by
      rw [hv]
    _ = c := hp

theorem presentedToOrdinary_surjective_iff_ordinaryPi_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective (K28AB2TwoPrimary.presentedToOrdinary hrows) ↔
      Function.Surjective K28OrdinaryPresentation.ordinaryPi :=
  ⟨ordinaryPi_surjective_of_presentedToOrdinary_surjective hrows,
    K28AB2TwoPrimary.presentedToOrdinary_surjective hrows⟩

/-- Under the actual row relations and `Nat.card Presented = 2^20`, ordinary
integral generation is equivalent to the class number being `2^20`. -/
theorem ordinary_classNumber_eq_two_pow_twenty_iff_ordinaryPi_surjective_of_raw_relations_presented_card
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20 ↔
      Function.Surjective K28OrdinaryPresentation.ordinaryPi := by
  constructor
  · intro hclass
    letI : Finite Presented := K28ActualModFourMath.finite_literal
    let f := K28AB2TwoPrimary.presentedToOrdinary hrows
    have hfinj : Function.Injective f :=
      K28AB10ClassNumber.presentedToOrdinary_injective_of_raw_relations_and_presented_card
        hrows hcard
    have hCcard : Nat.card OrdinaryClassGroup28 = 2 ^ 20 := by
      rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup]
      exact hclass
    classical
    letI : Fintype Presented := Fintype.ofFinite Presented
    letI : Fintype OrdinaryClassGroup28 := Fintype.ofFinite OrdinaryClassGroup28
    have hcardF : Fintype.card Presented = Fintype.card OrdinaryClassGroup28 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hCcard]
    have hfsurj : Function.Surjective f := by
      by_contra hns
      have hlt :=
        Fintype.card_lt_of_injective_not_surjective f hfinj hns
      omega
    exact (presentedToOrdinary_surjective_iff_ordinaryPi_surjective hrows).mp hfsurj
  · intro hpi
    exact K28AB10ClassNumber.ordinary_classNumber_eq_two_pow_twenty_of_raw_relations_card_surjective
      hrows hcard hpi

#print sig presented_card_eq_two_pow_twenty_mul_odd
#print sig presented_card_of_two_pow_nsmul_mem
#print sig two_pow_nsmul_mem_fullMatrixRelations_of_rightInverse
#print sig presented_card_eq_two_pow_twenty_of_rightInverse_pow
#print sig presented_card_eq_two_pow_twenty_iff_exists_two_pow_nsmul
#print sig exists_rightInverse_pow_of_two_pow_nsmul_mem
#print sig presented_card_eq_two_pow_twenty_iff_exists_rightInverse_pow
#print sig ordinaryPi_surjective_of_presentedToOrdinary_surjective
#print sig presentedToOrdinary_surjective_iff_ordinaryPi_surjective
#print sig ordinary_classNumber_eq_two_pow_twenty_iff_ordinaryPi_surjective_of_raw_relations_presented_card

#print axioms presented_card_eq_two_pow_twenty_mul_odd
#print axioms presented_card_of_two_pow_nsmul_mem
#print axioms two_pow_nsmul_mem_fullMatrixRelations_of_rightInverse
#print axioms presented_card_eq_two_pow_twenty_of_rightInverse_pow
#print axioms presented_card_eq_two_pow_twenty_iff_exists_two_pow_nsmul
#print axioms exists_rightInverse_pow_of_two_pow_nsmul_mem
#print axioms presented_card_eq_two_pow_twenty_iff_exists_rightInverse_pow
#print axioms ordinaryPi_surjective_of_presentedToOrdinary_surjective
#print axioms presentedToOrdinary_surjective_iff_ordinaryPi_surjective
#print axioms ordinary_classNumber_eq_two_pow_twenty_iff_ordinaryPi_surjective_of_raw_relations_presented_card

assert_axioms_only
  presented_card_eq_two_pow_twenty_mul_odd
  presented_card_of_two_pow_nsmul_mem
  two_pow_nsmul_mem_fullMatrixRelations_of_rightInverse
  presented_card_eq_two_pow_twenty_of_rightInverse_pow
  presented_card_eq_two_pow_twenty_iff_exists_two_pow_nsmul
  exists_rightInverse_pow_of_two_pow_nsmul_mem
  presented_card_eq_two_pow_twenty_iff_exists_rightInverse_pow
  ordinaryPi_surjective_of_presentedToOrdinary_surjective
  presentedToOrdinary_surjective_iff_ordinaryPi_surjective
  ordinary_classNumber_eq_two_pow_twenty_iff_ordinaryPi_surjective_of_raw_relations_presented_card

end

end Elkies28.K28AB12PowerAnnihilator
