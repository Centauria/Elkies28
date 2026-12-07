import K28PrimeSeven
import ClassRankMatrix

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28SmallResidueTwo

noncomputable section

open scoped Classical

open Elkies28.K28PrimeThree

namespace Seven

open Elkies28.K28PrimeSeven

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

local instance : (Ideal.span {(7 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 7

/-- Integral lift of the degree-one factor modulo seven. -/
def Qone : ℤ[X] := X + C 4

/-- Integral lift of the degree-two factor modulo seven. -/
def Qtwo : ℤ[X] := X ^ 2 + C 4 * X + C 1

lemma Qone_map : Qone.map (Int.castRingHom (ZMod 7)) = X + C 4 := by
  simp [Qone, C_ofNat]

lemma Qtwo_map : Qtwo.map (Int.castRingHom (ZMod 7)) = sevenQuadratic := by
  simp [Qtwo, sevenQuadratic, C_ofNat]

lemma Qone_mem : Qone.map (Int.castRingHom (ZMod 7)) ∈
    RingOfIntegers.monicFactorsMod eta 7 := by
  change Qone.map (Int.castRingHom (ZMod 7)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 7)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_seven, Qone_map]
  simp [sevenFactors]

lemma Qtwo_mem : Qtwo.map (Int.castRingHom (ZMod 7)) ∈
    RingOfIntegers.monicFactorsMod eta 7 := by
  change Qtwo.map (Int.castRingHom (ZMod 7)) ∈
    (normalizedFactors ((minpoly ℤ eta).map (Int.castRingHom (ZMod 7)))).toFinset
  rw [minpoly_eta, normalizedFactors_q_map_seven, Qtwo_map]
  simp [sevenFactors]

/-- The genuine maximal-order prime attached to the linear factor modulo seven. -/
noncomputable def primeOne : (Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (primesOverSevenEquiv).symm ⟨Qone.map (Int.castRingHom (ZMod 7)), Qone_mem⟩

/-- The genuine maximal-order prime attached to the quadratic factor modulo seven. -/
noncomputable def primeTwo : (Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (primesOverSevenEquiv).symm ⟨Qtwo.map (Int.castRingHom (ZMod 7)), Qtwo_mem⟩

noncomputable def vOne : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeOne.1
  isPrime := primeOne.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeOne.2

noncomputable def vTwo : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := primeTwo.1
  isPrime := primeTwo.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) primeTwo.2

lemma vOne_eq_span : vOne.asIdeal = Ideal.span
    {(7 : 𝓞 K28Cubic.K), aeval eta Qone} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_seven_dvd_exponent_eta Qone_mem

lemma vTwo_eq_span : vTwo.asIdeal = Ideal.span
    {(7 : 𝓞 K28Cubic.K), aeval eta Qtwo} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_seven_dvd_exponent_eta Qtwo_mem

lemma vOne_inertia : vOne.asIdeal.inertiaDeg ℤ = 1 := by
  change ((primeOne.1 : Ideal (𝓞 K28Cubic.K))).inertiaDeg ℤ = 1
  dsimp only [primeOne, primesOverSevenEquiv]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seven_dvd_exponent_eta Qone_mem, Qone_map, natDegree_X_add_C]

lemma vTwo_inertia : vTwo.asIdeal.inertiaDeg ℤ = 2 := by
  change ((primeTwo.1 : Ideal (𝓞 K28Cubic.K))).inertiaDeg ℤ = 2
  dsimp only [primeTwo, primesOverSevenEquiv]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seven_dvd_exponent_eta Qtwo_mem, Qtwo_map, sevenQuadratic_natDegree]

lemma primeOne_ne_primeTwo : primeOne ≠ primeTwo := by
  intro h
  have hi := congrArg (fun P : (Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (P.1 : Ideal (𝓞 K28Cubic.K)).inertiaDeg ℤ) h
  change vOne.asIdeal.inertiaDeg ℤ = vTwo.asIdeal.inertiaDeg ℤ at hi
  rw [vOne_inertia, vTwo_inertia] at hi
  omega

lemma q_map_ne_zero : q.map (Int.castRingHom (ZMod 7)) ≠ 0 :=
  (q_monic.map _).ne_zero

lemma one_ne_two_factor : (X + C 4 : (ZMod 7)[X]) ≠ sevenQuadratic := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  have hlin : (X + C 4 : (ZMod 7)[X]).natDegree = 1 := by compute_degree!
  rw [hlin, sevenQuadratic_natDegree] at hd
  omega

lemma two_ne_one_factor : sevenQuadratic ≠ (X + C 4 : (ZMod 7)[X]) :=
  one_ne_two_factor.symm

lemma vOne_ramification : vOne.asIdeal.ramificationIdx ℤ = 1 := by
  change ((primeOne.1 : Ideal (𝓞 K28Cubic.K))).ramificationIdx ℤ = 1
  dsimp only [primeOne, primesOverSevenEquiv]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seven_dvd_exponent_eta Qone_mem, minpoly_eta, Qone_map,
    multiplicity_eq_count_normalizedFactors
      (by simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-4 : ZMod 7))),
    normalizedFactors_q_map_seven, (monic_X_add_C (4 : ZMod 7)).normalize_eq_self]
  simp [sevenFactors, one_ne_two_factor, two_ne_one_factor]

lemma vTwo_ramification : vTwo.asIdeal.ramificationIdx ℤ = 1 := by
  change ((primeTwo.1 : Ideal (𝓞 K28Cubic.K))).ramificationIdx ℤ = 1
  dsimp only [primeTwo, primesOverSevenEquiv]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seven_dvd_exponent_eta Qtwo_mem, minpoly_eta, Qtwo_map,
    multiplicity_eq_count_normalizedFactors sevenQuadratic_irreducible,
    normalizedFactors_q_map_seven, sevenQuadratic_monic.normalize_eq_self]
  simp [sevenFactors, one_ne_two_factor, two_ne_one_factor,
    (monic_X_add_C (4 : ZMod 7)).normalize_eq_self]

lemma primeOne_ideal_ne_primeTwo_ideal :
    (primeOne.1 : Ideal (𝓞 K28Cubic.K)) ≠ primeTwo.1 := by
  intro h
  exact primeOne_ne_primeTwo (Subtype.ext h)

lemma primesOverSeven_eq_pair :
    ((Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K) : Set (Ideal (𝓞 K28Cubic.K))) =
      {primeOne.1, primeTwo.1} := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact primeOne.2
    · exact primeTwo.2
  · rw [← Nat.card_coe_set_eq, card_primesOver_seven,
      Set.ncard_pair primeOne_ideal_ne_primeTwo_ideal]
  · exact IsDedekindDomain.primesOver_finite (Ideal.span {(7 : ℤ)}) (𝓞 K28Cubic.K)

/-- The actual maximal-order decomposition above seven. -/
theorem seven_ideal_factorization :
    Ideal.span {(7 : 𝓞 K28Cubic.K)} = vOne.asIdeal * vTwo.asIdeal := by
  have h := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(7 : ℤ)}) (by simp)
  have hfin : ((Ideal.span {(7 : ℤ)}).primesOver
      (𝓞 K28Cubic.K)).toFinset = {primeOne.1, primeTwo.1} := by
    ext P
    rw [Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (Set.ext_iff.mp primesOverSeven_eq_pair P)
  rw [hfin] at h
  simp only [ Finset.prod_insert, Finset.mem_singleton,
    primeOne_ideal_ne_primeTwo_ideal, not_false_eq_true, Finset.prod_singleton] at h
  change Ideal.map (algebraMap ℤ (𝓞 K28Cubic.K)) (Ideal.span {(7 : ℤ)}) =
    vOne.asIdeal ^ vOne.asIdeal.ramificationIdx ℤ *
      vTwo.asIdeal ^ vTwo.asIdeal.ramificationIdx ℤ at h
  rw [vOne_ramification, vTwo_ramification, pow_one] at h
  simpa [Ideal.map_span] using h

/-- Consequently the two actual prime-ideal classes have product one. -/
theorem seven_classGroup_relation : vOne.classGroupMk * vTwo.classGroupMk = 1 := by
  rw [HeightOneSpectrum.classGroupMk, HeightOneSpectrum.classGroupMk, ← map_mul]
  apply (ClassGroup.mk0_eq_one_iff _).2
  rw [← seven_ideal_factorization]
  exact Ideal.span_singleton_mem_isPrincipalSubmonoid 7

/-- The residue-degree-two class is redundant modulo squares once the
 degree-one class is retained. -/
theorem seven_vTwo_mem_twoSpan_vOne :
    Additive.ofMul vTwo.classGroupMk ∈
      F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        {Additive.ofMul vOne.classGroupMk} := by
  have h : Additive.ofMul vOne.classGroupMk + Additive.ofMul vTwo.classGroupMk = 0 := by
    change Additive.ofMul (vOne.classGroupMk * vTwo.classGroupMk) = 0
    rw [seven_classGroup_relation]
    rfl
  have hy : Additive.ofMul vTwo.classGroupMk = -Additive.ofMul vOne.classGroupMk := by
    calc
      _ = 0 + Additive.ofMul vTwo.classGroupMk := (zero_add _).symm
      _ = (-Additive.ofMul vOne.classGroupMk + Additive.ofMul vOne.classGroupMk) +
          Additive.ofMul vTwo.classGroupMk := by rw [neg_add_cancel]
      _ = -Additive.ofMul vOne.classGroupMk +
          (Additive.ofMul vOne.classGroupMk + Additive.ofMul vTwo.classGroupMk) :=
        add_assoc _ _ _
      _ = -Additive.ofMul vOne.classGroupMk := by rw [h, add_zero]
  rw [hy]
  exact AddSubgroup.neg_mem _ (F2Duality.subset_twoSpan _ (Set.mem_singleton _))

end Seven

end
end Elkies28.K28SmallResidueTwo

#print sig Elkies28.K28SmallResidueTwo.Seven.vOne_inertia
#print sig Elkies28.K28SmallResidueTwo.Seven.vTwo_inertia
#print sig Elkies28.K28SmallResidueTwo.Seven.seven_ideal_factorization
#print sig Elkies28.K28SmallResidueTwo.Seven.seven_classGroup_relation
#print sig Elkies28.K28SmallResidueTwo.Seven.seven_vTwo_mem_twoSpan_vOne
#print axioms Elkies28.K28SmallResidueTwo.Seven.vOne_inertia
#print axioms Elkies28.K28SmallResidueTwo.Seven.vTwo_inertia
#print axioms Elkies28.K28SmallResidueTwo.Seven.seven_ideal_factorization
#print axioms Elkies28.K28SmallResidueTwo.Seven.seven_classGroup_relation
#print axioms Elkies28.K28SmallResidueTwo.Seven.seven_vTwo_mem_twoSpan_vOne
