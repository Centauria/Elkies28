import K28FibreRelations
import K28ScalarCSR
import K28ScalarFibre
import K28RawLookup
import K28ScalarIndex

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Exceptional scalar rows on the literal ordinary family

The three exceptional split primes and the two small ramified primes are
proved from the actual special raw columns. Row 133640 at two is treated in a
separate file because there is no Kummer--Dedekind exponent certificate there.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarSpecialEasy

noncomputable section

open Elkies28.K28OrdinaryPresentation Elkies28.K28ScalarCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex Elkies28.K28FibreRelations Elkies28.PackedCSR
open Elkies28.K28Column Elkies28.K28GlobalPrime Elkies28.GeneralKummer

/-- Identify the actual raw class represented by any literal special column. -/
theorem rawClass_ofColumn_of_mem (c : Column) (hc : c ∈ rawData)
    (i : Fin 92945) (hi : c.rawColumn = i.val) :
    rawClass i = Additive.ofMul c.prime.classGroupMk := by
  change Additive.ofMul (rawPrime i).classGroupMk = _
  rw [rawPrime_of_mem hc i hi]

private lemma mem000 (c : Column)
    (h : c ∈ Elkies28.K28C000.rawData) : c ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))))

private lemma mem024 (c : Column)
    (h : c ∈ Elkies28.K28C024.rawData) : c ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

namespace Three

open Elkies28.K28PrimeThree Elkies28.K28Special

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def split : Elkies28.K28ScalarFibre.SplitData 3 where
  t0 := 2
  t1 := 1
  t2 := 0
  exponent := not_three_dvd_exponent
  root0 := by decide
  root1 := by decide
  root2 := by decide
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

/-- Literal scalar row 133641, above three. -/
theorem ordinaryPi_row133641 : ordinaryPi (FullData.A.row (rowFin 133641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133641) = [(2, 2), (3, 2), (4, 2)]
    decide +kernel
  · rw [rawClass_ofColumn_of_mem column002 (mem000 _ (by simp [Elkies28.K28C000.rawData]))
        ⟨2, by decide⟩ (by rfl),
      rawClass_ofColumn_of_mem column003 (mem000 _ (by simp [Elkies28.K28C000.rawData]))
        ⟨3, by decide⟩ (by rfl),
      rawClass_ofColumn_of_mem column004 (mem000 _ (by simp [Elkies28.K28C000.rawData]))
        ⟨4, by decide⟩ (by rfl)]
    exact split.class_relation

end Three


namespace Five

open Elkies28.K28PrimeFive Elkies28.K28Special Elkies28.K28FibreRelations

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma poly42 : (X + C 4 : (ZMod 5)[X]) ≠ X + C 2 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  exact (by decide : (4 : ZMod 5) ≠ 2) (by simpa using h0)
lemma poly43 : (X + C 4 : (ZMod 5)[X]) ≠ X + C 3 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  exact (by decide : (4 : ZMod 5) ≠ 3) (by simpa using h0)
lemma poly24 : (X + C 2 : (ZMod 5)[X]) ≠ X + C 4 := poly42.symm
lemma poly23 : (X + C 2 : (ZMod 5)[X]) ≠ X + C 3 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  exact (by decide : (2 : ZMod 5) ≠ 3) (by simpa using h0)
lemma poly34 : (X + C 3 : (ZMod 5)[X]) ≠ X + C 4 := poly43.symm
lemma poly32 : (X + C 3 : (ZMod 5)[X]) ≠ X + C 2 := poly23.symm

noncomputable def P4 : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ eta 5 (Qadd 4) not_five_dvd_exponent_eta K28Special.Five.mem4
noncomputable def P2 : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ eta 5 (Qadd 2) not_five_dvd_exponent_eta K28Special.Five.mem2
noncomputable def P3 : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ eta 5 (Qadd 3) not_five_dvd_exponent_eta K28Special.Five.mem3

lemma ne42 : P4.1 ≠ P2.1 := by
  apply primeOverQ_ne_of_map_ne
  simpa only [Qadd_map, Nat.cast_ofNat, C_ofNat] using poly42
lemma ne43 : P4.1 ≠ P3.1 := by
  apply primeOverQ_ne_of_map_ne
  simpa only [Qadd_map, Nat.cast_ofNat, C_ofNat] using poly43
lemma ne23 : P2.1 ≠ P3.1 := by
  apply primeOverQ_ne_of_map_ne
  simpa only [Qadd_map, Nat.cast_ofNat, C_ofNat] using poly23

lemma ramification4 : P4.1.ramificationIdx ℤ = 1 := by
  have hirr : Irreducible ((Qadd 4).map (Int.castRingHom (ZMod 5))) := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    simpa only [C_ofNat, sub_eq_add_neg, C_neg, neg_neg] using
      (irreducible_X_sub_C (-4 : ZMod 5))
  have hmon : ((Qadd 4).map (Int.castRingHom (ZMod 5))).Monic := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    exact monic_X_add_C _
  dsimp only [P4, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_five_dvd_exponent_eta K28Special.Five.mem4,
    multiplicity_eq_count_normalizedFactors hirr,
    minpoly_eta, normalizedFactors_q_map_five, hmon.normalize_eq_self, Qadd_map, Nat.cast_ofNat]
  simp only [fiveFactors]
  rw [Multiset.count_cons_of_ne poly42, Multiset.count_cons_of_ne poly43,
    Multiset.count_cons_self, Multiset.count_zero]
lemma ramification2 : P2.1.ramificationIdx ℤ = 1 := by
  have hirr : Irreducible ((Qadd 2).map (Int.castRingHom (ZMod 5))) := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    simpa only [C_ofNat, sub_eq_add_neg, C_neg, neg_neg] using
      (irreducible_X_sub_C (-2 : ZMod 5))
  have hmon : ((Qadd 2).map (Int.castRingHom (ZMod 5))).Monic := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    exact monic_X_add_C _
  dsimp only [P2, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_five_dvd_exponent_eta K28Special.Five.mem2,
    multiplicity_eq_count_normalizedFactors hirr,
    minpoly_eta, normalizedFactors_q_map_five, hmon.normalize_eq_self, Qadd_map, Nat.cast_ofNat]
  simp only [fiveFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne poly23,
    Multiset.count_cons_of_ne poly24, Multiset.count_zero]
lemma ramification3 : P3.1.ramificationIdx ℤ = 1 := by
  have hirr : Irreducible ((Qadd 3).map (Int.castRingHom (ZMod 5))) := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    simpa only [C_ofNat, sub_eq_add_neg, C_neg, neg_neg] using
      (irreducible_X_sub_C (-3 : ZMod 5))
  have hmon : ((Qadd 3).map (Int.castRingHom (ZMod 5))).Monic := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    exact monic_X_add_C _
  dsimp only [P3, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_five_dvd_exponent_eta K28Special.Five.mem3,
    multiplicity_eq_count_normalizedFactors hirr,
    minpoly_eta, normalizedFactors_q_map_five, hmon.normalize_eq_self, Qadd_map, Nat.cast_ofNat]
  simp only [fiveFactors]
  rw [Multiset.count_cons_of_ne poly32, Multiset.count_cons_self,
    Multiset.count_cons_of_ne poly34, Multiset.count_zero]

theorem class_relation :
    (1 : ℤ) • Additive.ofMul (primeOverV P4).classGroupMk +
      (1 : ℤ) • Additive.ofMul (primeOverV P2).classGroupMk +
        (1 : ℤ) • Additive.ofMul (primeOverV P3).classGroupMk = 0 :=
  split_class_relation 5 P4 P2 P3
    (primesOver_eq_triple_of_card 5 P4 P2 P3 card_primesOver_five ne42 ne43 ne23)
    ramification4 ramification2 ramification3 ne42 ne43 ne23

/-- Literal scalar row 133642, above five. -/
theorem ordinaryPi_row133642 : ordinaryPi (FullData.A.row (rowFin 133642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133642) = [(5, 2), (6, 2), (7, 2)]
    decide +kernel
  · rw [rawClass_ofColumn_of_mem K28Special.column005
        (mem000 _ (by simp [Elkies28.K28C000.rawData])) ⟨5, by decide⟩ (by rfl),
      rawClass_ofColumn_of_mem K28Special.column006
        (mem000 _ (by simp [Elkies28.K28C000.rawData])) ⟨6, by decide⟩ (by rfl),
      rawClass_ofColumn_of_mem K28Special.column007
        (mem000 _ (by simp [Elkies28.K28C000.rawData])) ⟨7, by decide⟩ (by rfl)]
    exact class_relation

end Five


namespace Seventeen

open Elkies28.IntermediatePrimes Elkies28.K28Special Elkies28.K28FibreRelations

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

lemma poly49 : (X + C 4 : (ZMod 17)[X]) ≠ X + C 9 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  exact (by decide : (4 : ZMod 17) ≠ 9) (by simpa using h0)

noncomputable def P4 : (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ delta 17 (Qadd 4) not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem4
noncomputable def P9 : (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ delta 17 (Qadd 9) not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem9

lemma ne49 : P4.1 ≠ P9.1 := by
  apply primeOverQ_ne_of_map_ne
  simpa only [Qadd_map, Nat.cast_ofNat, C_ofNat] using poly49

lemma ramification4 : P4.1.ramificationIdx ℤ = 2 := by
  have hirr : Irreducible ((Qadd 4).map (Int.castRingHom (ZMod 17))) := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    simpa only [C_ofNat, sub_eq_add_neg, C_neg, neg_neg] using
      (irreducible_X_sub_C (-4 : ZMod 17))
  have hmon : ((Qadd 4).map (Int.castRingHom (ZMod 17))).Monic := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    exact monic_X_add_C _
  dsimp only [P4, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem4,
    multiplicity_eq_count_normalizedFactors hirr,
    minpoly_delta, normalizedFactors_deltaPoly_seventeen,
    hmon.normalize_eq_self, Qadd_map, Nat.cast_ofNat]
  simp only [seventeenFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_self,
    Multiset.count_cons_of_ne poly49, Multiset.count_zero]

lemma ramification9 : P9.1.ramificationIdx ℤ = 1 := by
  have hirr : Irreducible ((Qadd 9).map (Int.castRingHom (ZMod 17))) := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    simpa only [C_ofNat, sub_eq_add_neg, C_neg, neg_neg] using
      (irreducible_X_sub_C (-9 : ZMod 17))
  have hmon : ((Qadd 9).map (Int.castRingHom (ZMod 17))).Monic := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    exact monic_X_add_C _
  dsimp only [P9, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem9,
    multiplicity_eq_count_normalizedFactors hirr,
    minpoly_delta, normalizedFactors_deltaPoly_seventeen,
    hmon.normalize_eq_self, Qadd_map, Nat.cast_ofNat]
  simp only [seventeenFactors]
  rw [Multiset.count_cons_of_ne poly49.symm, Multiset.count_cons_of_ne poly49.symm,
    Multiset.count_cons_self, Multiset.count_zero]

theorem class_relation :
    (2 : ℤ) • Additive.ofMul (primeOverV P4).classGroupMk +
      (1 : ℤ) • Additive.ofMul (primeOverV P9).classGroupMk = 0 :=
  ramified21_class_relation 17 P4 P9
    (primesOver_eq_pair_of_card 17 P4 P9 card_primesOver_seventeen ne49)
    ramification4 ramification9 ne49

/-- Literal scalar row 133643, above seventeen. -/
theorem ordinaryPi_row133643 : ordinaryPi (FullData.A.row (rowFin 133643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_two ⟨11, by decide⟩ ⟨12, by decide⟩ 2 1
  · decide
  · change decode 131072 32 (FullData.rowCode 133643) = [(11, 4), (12, 2)]
    decide +kernel
  · rw [rawClass_ofColumn_of_mem K28Special.column011
        (mem000 _ (by simp [Elkies28.K28C000.rawData])) ⟨11, by decide⟩ (by rfl),
      rawClass_ofColumn_of_mem K28Special.column012
        (mem000 _ (by simp [Elkies28.K28C000.rawData])) ⟨12, by decide⟩ (by rfl)]
    exact class_relation

end Seventeen


namespace Nineteen

open Elkies28.IntermediatePrimes Elkies28.K28Special Elkies28.K28FibreRelations

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

lemma poly418 : (X + C 4 : (ZMod 19)[X]) ≠ X + C 18 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  exact (by decide : (4 : ZMod 19) ≠ 18) (by simpa using h0)

noncomputable def P18 : (Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ delta 19 (Qadd 18) not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem18
noncomputable def P4 : (Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ delta 19 (Qadd 4) not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem4

lemma ne184 : P18.1 ≠ P4.1 := by
  apply primeOverQ_ne_of_map_ne
  simpa only [Qadd_map, Nat.cast_ofNat, C_ofNat] using poly418.symm

lemma ramification18 : P18.1.ramificationIdx ℤ = 2 := by
  have hirr : Irreducible ((Qadd 18).map (Int.castRingHom (ZMod 19))) := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    simpa only [C_ofNat, sub_eq_add_neg, C_neg, neg_neg] using
      (irreducible_X_sub_C (-18 : ZMod 19))
  have hmon : ((Qadd 18).map (Int.castRingHom (ZMod 19))).Monic := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    exact monic_X_add_C _
  dsimp only [P18, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem18,
    multiplicity_eq_count_normalizedFactors hirr,
    minpoly_delta, normalizedFactors_deltaPoly_nineteen,
    hmon.normalize_eq_self, Qadd_map, Nat.cast_ofNat]
  simp only [nineteenFactors]
  rw [Multiset.count_cons_of_ne poly418.symm, Multiset.count_cons_self,
    Multiset.count_cons_self, Multiset.count_zero]

lemma ramification4 : P4.1.ramificationIdx ℤ = 1 := by
  have hirr : Irreducible ((Qadd 4).map (Int.castRingHom (ZMod 19))) := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    simpa only [C_ofNat, sub_eq_add_neg, C_neg, neg_neg] using
      (irreducible_X_sub_C (-4 : ZMod 19))
  have hmon : ((Qadd 4).map (Int.castRingHom (ZMod 19))).Monic := by
    rw [Qadd_map, Nat.cast_ofNat, C_ofNat]
    exact monic_X_add_C _
  dsimp only [P4, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem4,
    multiplicity_eq_count_normalizedFactors hirr,
    minpoly_delta, normalizedFactors_deltaPoly_nineteen,
    hmon.normalize_eq_self, Qadd_map, Nat.cast_ofNat]
  simp only [nineteenFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne poly418,
    Multiset.count_cons_of_ne poly418, Multiset.count_zero]

/-- The relation first gives `2 [ramified] + [simple]`; the literal row has
commuted support, with coefficients `[simple] + 2 [ramified]`. -/
theorem class_relation :
    (1 : ℤ) • Additive.ofMul (primeOverV P4).classGroupMk +
      (2 : ℤ) • Additive.ofMul (primeOverV P18).classGroupMk = 0 := by
  have h := ramified21_class_relation 19 P18 P4
    (primesOver_eq_pair_of_card 19 P18 P4 card_primesOver_nineteen ne184)
    ramification18 ramification4 ne184
  simpa only [add_comm] using h

/-- Literal scalar row 133644, above nineteen. -/
theorem ordinaryPi_row133644 : ordinaryPi (FullData.A.row (rowFin 133644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_two ⟨13, by decide⟩ ⟨14, by decide⟩ 1 2
  · decide
  · change decode 131072 32 (FullData.rowCode 133644) = [(13, 2), (14, 4)]
    decide +kernel
  · rw [rawClass_ofColumn_of_mem K28Special.column013
        (mem000 _ (by simp [Elkies28.K28C000.rawData])) ⟨13, by decide⟩ (by rfl),
      rawClass_ofColumn_of_mem K28Special.column014
        (mem000 _ (by simp [Elkies28.K28C000.rawData])) ⟨14, by decide⟩ (by rfl)]
    exact class_relation

end Nineteen


namespace Big48463

open Elkies28.K28RepeatedRoots Elkies28.K28Special Elkies28.K28FibreRelations
open Elkies28.K28PrimeThree

local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

lemma mapR : (linearLift 5956).map (Int.castRingHom (ZMod 48463)) =
    X - C (5956 : ZMod 48463) := linearLift_map 48463 5956
lemma mapS : (linearLift 36551).map (Int.castRingHom (ZMod 48463)) =
    X + C (2 * (5956 : ZMod 48463)) := by
  rw [linearLift_map]
  change X - C (36551 : ZMod 48463) = X + C (2 * (5956 : ZMod 48463))
  rw [show (36551 : ZMod 48463) = -(2 * (5956 : ZMod 48463)) by decide]
  simp only [C_neg, sub_eq_add_neg, neg_neg]

lemma polyRS : (X - C (5956 : ZMod 48463)) ≠ X + C (2 * (5956 : ZMod 48463)) := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  exact (by decide : (-(5956 : ZMod 48463)) ≠ 2 * (5956 : ZMod 48463)) (by
    simpa only [eval_sub, eval_add, eval_X, eval_C, zero_sub, zero_add] using h0)

noncomputable def PR : (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ theta 48463 (linearLift 5956) K28RepeatedRoots.Big48463.not_dvd_exponent
    (linearLift_mem 48463 5956 (by decide))
noncomputable def PS : (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOverQ theta 48463 (linearLift 36551) K28RepeatedRoots.Big48463.not_dvd_exponent
    (linearLift_mem 48463 36551 (by decide))

lemma neRS : PR.1 ≠ PS.1 := by
  apply primeOverQ_ne_of_map_ne
  rw [mapR, mapS]
  exact polyRS

lemma ramificationR : PR.1.ramificationIdx ℤ = 2 := by
  have hirr : Irreducible ((linearLift 5956).map (Int.castRingHom (ZMod 48463))) := by
    rw [mapR]
    exact irreducible_X_sub_C _
  have hmon : ((linearLift 5956).map (Int.castRingHom (ZMod 48463))).Monic := by
    rw [mapR]
    exact monic_X_sub_C _
  dsimp only [PR, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    K28RepeatedRoots.Big48463.not_dvd_exponent (linearLift_mem 48463 5956 (by decide)),
    multiplicity_eq_count_normalizedFactors hirr, minpoly_theta,
    normalizedFactors_h_map_repeated (r := (5956 : ZMod 48463)) (by decide) (by decide),
    hmon.normalize_eq_self, mapR]
  simp only [repeatedFactors]
  rw [Multiset.count_cons_self, Multiset.count_cons_self,
    Multiset.count_cons_of_ne polyRS, Multiset.count_zero]

lemma ramificationS : PS.1.ramificationIdx ℤ = 1 := by
  have hirr : Irreducible ((linearLift 36551).map (Int.castRingHom (ZMod 48463))) := by
    rw [mapS]
    simpa only [sub_eq_add_neg, C_neg, neg_neg] using
      (irreducible_X_sub_C (-(2 * (5956 : ZMod 48463))))
  have hmon : ((linearLift 36551).map (Int.castRingHom (ZMod 48463))).Monic := by
    rw [mapS]
    exact monic_X_add_C _
  dsimp only [PS, primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    K28RepeatedRoots.Big48463.not_dvd_exponent (linearLift_mem 48463 36551 (by decide)),
    multiplicity_eq_count_normalizedFactors hirr, minpoly_theta,
    normalizedFactors_h_map_repeated (r := (5956 : ZMod 48463)) (by decide) (by decide),
    hmon.normalize_eq_self, mapS]
  simp only [repeatedFactors]
  rw [Multiset.count_cons_of_ne polyRS.symm, Multiset.count_cons_of_ne polyRS.symm,
    Multiset.count_cons_self, Multiset.count_zero]

theorem class_relation :
    (2 : ℤ) • Additive.ofMul (primeOverV PR).classGroupMk +
      (1 : ℤ) • Additive.ofMul (primeOverV PS).classGroupMk = 0 :=
  ramified21_class_relation 48463 PR PS
    (primesOver_eq_pair_of_card 48463 PR PS K28RepeatedRoots.Big48463.card_primesOver neRS)
    ramificationR ramificationS neRS

/-- Literal scalar row 134447, above 48463. -/
theorem ordinaryPi_row134447 : ordinaryPi (FullData.A.row (rowFin 134447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_two ⟨4899, by decide⟩ ⟨4900, by decide⟩ 2 1
  · decide
  · change decode 131072 32 (FullData.rowCode 134447) = [(4899, 4), (4900, 2)]
    decide +kernel
  · rw [rawClass_ofColumn_of_mem K28Special.column4899
        (mem024 _ (by simp [Elkies28.K28C024.rawData])) ⟨4899, by decide⟩ (by rfl),
      rawClass_ofColumn_of_mem K28Special.column4900
        (mem024 _ (by simp [Elkies28.K28C024.rawData])) ⟨4900, by decide⟩ (by rfl)]
    exact class_relation

end Big48463

end
end Elkies28.K28ScalarSpecialEasy

#print sig Elkies28.K28ScalarSpecialEasy.Three.ordinaryPi_row133641
#print axioms Elkies28.K28ScalarSpecialEasy.Three.ordinaryPi_row133641
#print sig Elkies28.K28ScalarSpecialEasy.Five.ordinaryPi_row133642
#print axioms Elkies28.K28ScalarSpecialEasy.Five.ordinaryPi_row133642
#print sig Elkies28.K28ScalarSpecialEasy.Seventeen.ordinaryPi_row133643
#print axioms Elkies28.K28ScalarSpecialEasy.Seventeen.ordinaryPi_row133643
#print sig Elkies28.K28ScalarSpecialEasy.Nineteen.ordinaryPi_row133644
#print axioms Elkies28.K28ScalarSpecialEasy.Nineteen.ordinaryPi_row133644
#print sig Elkies28.K28ScalarSpecialEasy.Big48463.ordinaryPi_row134447
#print axioms Elkies28.K28ScalarSpecialEasy.Big48463.ordinaryPi_row134447
