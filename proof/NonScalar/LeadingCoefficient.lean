import K28Special
import K28MaximalClosure
import ScalarFactorization
import K28SmallResidueTwo
import K28SmallResidueEleven
import K28SmallResidueThirteen
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# Factorization of the leading coefficient

The leading coefficient of the integral cubic model is
`64023127168000 = 2^10 * 5^3 * 7^2 * 11 * 13^2 * 17^2 * 19`.
This file gives an explicit factorization of its principal ideal in the full
ring of integers.  The proofs at split primes use absolute norms and
distinctness; at 17 and 19 they use the certified repeated factors of the
intermediate generator `delta`.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.NonScalar

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28PrimeTwo
open Elkies28.K28Special.Two
open Elkies28.K28DyadicRelation
open Elkies28.GeneralKummer Elkies28.IntermediatePrimes

local instance : dyadicThetaIdeal.IsPrime := isPrime_dyadicThetaIdeal
local instance : thetaAddOneIdeal.IsPrime := thetaAddOneIdeal_mem.1

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 2
local instance : (Ideal.span {(17 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 17
local instance : (Ideal.span {(19 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 19

/-- The two degree-one primes above two are distinct. -/
private theorem dyadicThetaIdeal_ne_thetaAddOneIdeal :
    dyadicThetaIdeal ≠ thetaAddOneIdeal := by
  intro h
  have ht : theta ∈ thetaAddOneIdeal := by
    rw [← h]
    exact theta_mem_dyadicThetaIdeal
  have hsub := thetaAddOneIdeal.sub_mem thetaAddOne_mem ht
  have hone : (1 : 𝓞 K28Cubic.K) ∈ thetaAddOneIdeal := by simpa using hsub
  exact thetaAddOnePrime.isPrime.ne_top (thetaAddOneIdeal.eq_top_iff_one.mpr hone)

/-- Exactly the two displayed primes lie above two. -/
private theorem primesOver_two_eq_dyadic_pair :
    ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) : Set (Ideal (𝓞 K28Cubic.K))) =
      {dyadicThetaIdeal, thetaAddOneIdeal} := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact dyadicThetaIdeal_mem_primesOver_two
    · exact thetaAddOneIdeal_mem
  · rw [← Nat.card_coe_set_eq, Elkies28.K28PrimeTwo.card_primesOver_two,
      Set.ncard_pair dyadicThetaIdeal_ne_thetaAddOneIdeal]
  · exact IsDedekindDomain.primesOver_finite (Ideal.span {(2 : ℤ)}) (𝓞 K28Cubic.K)

/-- The simple dyadic prime is unramified. -/
private theorem dyadicTheta_isUnramifiedAt : Algebra.IsUnramifiedAt ℤ dyadicThetaIdeal := by
  apply (not_dvd_differentIdeal_iff (A := ℤ) (B := 𝓞 K28Cubic.K)).mp
  intro hdvd
  have hnot : aeval theta (derivative (minpoly ℤ theta)) ∉ dyadicThetaIdeal := by
    intro hd
    have hdeq : aeval theta (derivative (minpoly ℤ theta)) =
        3 * theta ^ 2 + (K28Cubic.cubA : 𝓞 K28Cubic.K) := by
      apply RingOfIntegers.coe_injective
      change ((aeval theta (derivative (minpoly ℤ theta)) : 𝓞 K28Cubic.K) : K28Cubic.K) = _
      rw [coe_aeval_derivative_theta]
      simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, theta_coe]
    rw [hdeq] at hd
    have hA : (K28Cubic.cubA : 𝓞 K28Cubic.K) ∈ dyadicThetaIdeal := by
      have ht2 : theta ^ 2 ∈ dyadicThetaIdeal := by
        rw [pow_two]
        exact mul_mem theta_mem_dyadicThetaIdeal theta_mem_dyadicThetaIdeal
      have ht : 3 * theta ^ 2 ∈ dyadicThetaIdeal :=
        dyadicThetaIdeal.mul_mem_left 3 ht2
      have hs := dyadicThetaIdeal.sub_mem hd ht
      simpa using hs
    have h2 : (2 : 𝓞 K28Cubic.K) ∈ dyadicThetaIdeal := two_mem_dyadicThetaIdeal
    have hodd : K28Cubic.cubA =
        2 * (-17838011036067134742251740630523149111937982499714628002) + 1 := by
      norm_num [K28Cubic.cubA]
    have hodd' : (K28Cubic.cubA : 𝓞 K28Cubic.K) =
        2 * (-17838011036067134742251740630523149111937982499714628002 : 𝓞 K28Cubic.K) + 1 := by
      exact_mod_cast hodd
    rw [hodd'] at hA
    have hz : (2 : 𝓞 K28Cubic.K) *
        (-17838011036067134742251740630523149111937982499714628002 : 𝓞 K28Cubic.K) ∈
        dyadicThetaIdeal := dyadicThetaIdeal.mul_mem_right _ h2
    have hs := dyadicThetaIdeal.sub_mem hA hz
    have hone : (1 : 𝓞 K28Cubic.K) ∈ dyadicThetaIdeal := by simpa using hs
    exact isPrime_dyadicThetaIdeal.ne_top (dyadicThetaIdeal.eq_top_iff_one.mpr hone)
  exact hnot (Ideal.dvd_iff_le.mp hdvd
    (aeval_derivative_mem_differentIdeal ℤ ℚ K28Cubic.K theta theta_generates))

private theorem dyadicTheta_ramification : dyadicThetaIdeal.ramificationIdx ℤ = 1 := by
  letI : Algebra.IsUnramifiedAt ℤ dyadicThetaIdeal := dyadicTheta_isUnramifiedAt
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

/-- The shifted dyadic prime is ramified since the field discriminant is even. -/
private theorem thetaAddOne_not_unramifiedAt :
    ¬ Algebra.IsUnramifiedAt ℤ thetaAddOneIdeal := by
  intro hu
  have hn : ¬ (2 : ℤ) ∣ NumberField.discr K28Cubic.K := by
    apply (NumberField.not_dvd_discr_iff_forall_mem K28Cubic.K (𝓞 K28Cubic.K)
      (by norm_num : Prime (2 : ℤ))).mpr
    intro R hR h2
    have hm : R ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
      ⟨hR, (Ideal.liesOver_span_iff hR.ne_top (by norm_num)).mpr h2⟩
    rw [primesOver_two_eq_dyadic_pair] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact dyadicTheta_isUnramifiedAt
    · exact hu
  apply hn
  rw [← Elkies28.K28MaximalOrder.Dfield_eq_numberField_discr]
  norm_num [K28Cubic.Dfield]

private theorem thetaAddOne_ramification : thetaAddOneIdeal.ramificationIdx ℤ = 2 := by
  have hfactor : Ideal.span {(2 : 𝓞 K28Cubic.K)} =
      dyadicThetaIdeal ^ dyadicThetaIdeal.ramificationIdx ℤ *
        thetaAddOneIdeal ^ thetaAddOneIdeal.ramificationIdx ℤ := by
    have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
      (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(2 : ℤ)}) (by simp)
    rw [Ideal.map_span] at hmap
    simp only [Set.image_singleton, map_ofNat] at hmap
    simpa [primesOver_two_eq_dyadic_pair, dyadicThetaIdeal_ne_thetaAddOneIdeal] using hmap
  have hn := congrArg Ideal.absNorm hfactor
  rw [← Nat.cast_ofNat] at hn
  letI : thetaAddOneIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := thetaAddOneIdeal_mem.2
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, K28Cubic.finrank_K,
    map_mul, map_pow, map_pow, absNorm_dyadicThetaIdeal,
    ← Ideal.pow_inertiaDeg 2 thetaAddOneIdeal, ← pow_mul, ← pow_add] at hn
  have he : 1 + thetaAddOneIdeal.inertiaDeg ℤ *
      thetaAddOneIdeal.ramificationIdx ℤ = 3 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa [dyadicTheta_ramification] using hn.symm
  have hprod : thetaAddOneIdeal.inertiaDeg ℤ *
      thetaAddOneIdeal.ramificationIdx ℤ = 2 := by omega
  have hrle : thetaAddOneIdeal.ramificationIdx ℤ ≤ 2 := by
    apply Nat.le_of_dvd (by decide : 0 < 2)
    exact ⟨thetaAddOneIdeal.inertiaDeg ℤ, by rw [mul_comm]; exact hprod.symm⟩
  have hrne : thetaAddOneIdeal.ramificationIdx ℤ ≠ 1 := by
    intro hr
    letI : Algebra.IsUnramifiedAt ℤ thetaAddOneIdeal := by
      apply (Ideal.ramificationIdx_eq_one_iff (q := thetaAddOneIdeal) (R := ℤ)).mp
      rw [hr]
    exact thetaAddOne_not_unramifiedAt inferInstance
  have hr0 : thetaAddOneIdeal.ramificationIdx ℤ ≠ 0 := by
    intro hr
    rw [hr, mul_zero] at hprod
    norm_num at hprod
  omega

/-- The exact rational-prime ideal decomposition above two. -/
theorem span_two_eq_sq_mul : Ideal.span {(2 : 𝓞 K28Cubic.K)} =
    thetaAddOneIdeal ^ 2 * dyadicThetaIdeal := by
  have hfactor : Ideal.span {(2 : 𝓞 K28Cubic.K)} =
      dyadicThetaIdeal ^ dyadicThetaIdeal.ramificationIdx ℤ *
        thetaAddOneIdeal ^ thetaAddOneIdeal.ramificationIdx ℤ := by
    have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
      (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(2 : ℤ)}) (by simp)
    rw [Ideal.map_span] at hmap
    simp only [Set.image_singleton, map_ofNat] at hmap
    simpa [primesOver_two_eq_dyadic_pair, dyadicThetaIdeal_ne_thetaAddOneIdeal] using hmap
  rw [dyadicTheta_ramification, thetaAddOne_ramification] at hfactor
  simp only [pow_one] at hfactor
  rw [hfactor]
  ac_rfl

/-- Distinct modular factors give distinct Kummer--Dedekind primes. -/
private theorem primeQ_ne_of_map_ne {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q R : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p)
    (hR : R.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p)
    (hne : Q.map (Int.castRingHom (ZMod p)) ≠ R.map (Int.castRingHom (ZMod p))) :
    primeQ θ p Q hexp hQ ≠ primeQ θ p R hexp hR := by
  intro heq
  apply hne
  have hs : primeOverQ θ p Q hexp hQ = primeOverQ θ p R hexp hR := by
    apply Subtype.ext
    exact congrArg HeightOneSpectrum.asIdeal heq
  have he' := congrArg (fun z : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp z : (ZMod p)[X])) hs
  simpa only [GeneralKummer.primeOverQ, Equiv.apply_symm_apply] using he'

/-- Three distinct norm-five primes exhaust the fibre above five.
The columns 006, 007, 005 are respectively the earlier `vTwo`, `vThree`,
and `vFour` primes, definitionally. -/
theorem span_five_eq_mul_three :
    Ideal.span {(5 : 𝓞 K28Cubic.K)} =
      Elkies28.K28Special.column006.prime.asIdeal *
        Elkies28.K28Special.column007.prime.asIdeal *
          Elkies28.K28Special.column005.prime.asIdeal := by
  have h06 : Elkies28.K28Special.column006.prime.asIdeal.absNorm = 5 := by
    exact primeQ_absNorm_of_degree_one Elkies28.K28PrimeFive.eta 5
      (Elkies28.K28Special.Qadd 2) Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
      Elkies28.K28Special.Five.mem2 (by simp [Elkies28.K28Special.Qadd_map])
  have h07 : Elkies28.K28Special.column007.prime.asIdeal.absNorm = 5 := by
    exact primeQ_absNorm_of_degree_one Elkies28.K28PrimeFive.eta 5
      (Elkies28.K28Special.Qadd 3) Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
      Elkies28.K28Special.Five.mem3 (by simp [Elkies28.K28Special.Qadd_map])
  have h05 : Elkies28.K28Special.column005.prime.asIdeal.absNorm = 5 := by
    exact primeQ_absNorm_of_degree_one Elkies28.K28PrimeFive.eta 5
      (Elkies28.K28Special.Qadd 4) Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
      Elkies28.K28Special.Five.mem4 (by simp [Elkies28.K28Special.Qadd_map])
  have h67 : Elkies28.K28Special.column006.prime ≠ Elkies28.K28Special.column007.prime := by
    exact primeQ_ne_of_map_ne Elkies28.K28PrimeFive.eta 5
      (Elkies28.K28Special.Qadd 2) (Elkies28.K28Special.Qadd 3)
      Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
      Elkies28.K28Special.Five.mem2 Elkies28.K28Special.Five.mem3 (by
        rw [Elkies28.K28Special.Qadd_map, Elkies28.K28Special.Qadd_map]
        intro h
        have h0 := congrArg (Polynomial.eval 0) h
        exact (by decide : (2 : ZMod 5) ≠ 3) (by simpa using h0))
  have h65 : Elkies28.K28Special.column006.prime ≠ Elkies28.K28Special.column005.prime := by
    exact primeQ_ne_of_map_ne Elkies28.K28PrimeFive.eta 5
      (Elkies28.K28Special.Qadd 2) (Elkies28.K28Special.Qadd 4)
      Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
      Elkies28.K28Special.Five.mem2 Elkies28.K28Special.Five.mem4 (by
        rw [Elkies28.K28Special.Qadd_map, Elkies28.K28Special.Qadd_map]
        intro h
        have h0 := congrArg (Polynomial.eval 0) h
        exact (by decide : (2 : ZMod 5) ≠ 4) (by simpa using h0))
  have h75 : Elkies28.K28Special.column007.prime ≠ Elkies28.K28Special.column005.prime := by
    exact primeQ_ne_of_map_ne Elkies28.K28PrimeFive.eta 5
      (Elkies28.K28Special.Qadd 3) (Elkies28.K28Special.Qadd 4)
      Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
      Elkies28.K28Special.Five.mem3 Elkies28.K28Special.Five.mem4 (by
        rw [Elkies28.K28Special.Qadd_map, Elkies28.K28Special.Qadd_map]
        intro h
        have h0 := congrArg (Polynomial.eval 0) h
        exact (by decide : (3 : ZMod 5) ≠ 4) (by simpa using h0))
  exact Elkies28.K28ScalarFactorization.span_natCast_eq_mul_three 5
    Elkies28.K28Special.column006.prime Elkies28.K28Special.column007.prime
    Elkies28.K28Special.column005.prime
    Elkies28.K28Special.column006.mem_primesOver
    Elkies28.K28Special.column007.mem_primesOver
    Elkies28.K28Special.column005.mem_primesOver h06 h07 h05 h67 h65 h75

private theorem seventeen_factors_ne : (X + C 4 : (ZMod 17)[X]) ≠ X + C 9 := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
  exact (by decide : (4 : ZMod 17) ≠ 9) h'

private theorem seventeen_w_ramification :
    Elkies28.K28Special.column011.prime.asIdeal.ramificationIdx ℤ = 2 := by
  change ((primeOverQ delta 17 (Elkies28.K28Special.Qadd 4)
    not_seventeen_dvd_exponent_delta Elkies28.K28Special.Seventeen.mem4).1 :
      Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 2
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta Elkies28.K28Special.Seventeen.mem4,
    Elkies28.K28Special.Qadd_map, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-((4 : ℕ) : ZMod 17)))),
    normalizedFactors_deltaPoly_seventeen,
    (monic_X_add_C ((4 : ℕ) : ZMod 17)).normalize_eq_self]
  simp [seventeenFactors] <;> decide

private theorem seventeen_u_ramification :
    Elkies28.K28Special.column012.prime.asIdeal.ramificationIdx ℤ = 1 := by
  change ((primeOverQ delta 17 (Elkies28.K28Special.Qadd 9)
    not_seventeen_dvd_exponent_delta Elkies28.K28Special.Seventeen.mem9).1 :
      Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 1
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta Elkies28.K28Special.Seventeen.mem9,
    Elkies28.K28Special.Qadd_map, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-((9 : ℕ) : ZMod 17)))),
    normalizedFactors_deltaPoly_seventeen,
    (monic_X_add_C ((9 : ℕ) : ZMod 17)).normalize_eq_self]
  simp [seventeenFactors, seventeen_factors_ne.symm]

private theorem seventeen_w_ne_u :
    Elkies28.K28Special.column011.prime.asIdeal ≠
      Elkies28.K28Special.column012.prime.asIdeal := by
  intro h
  have he := congrArg (fun I : Ideal (𝓞 K28Cubic.K) => I.ramificationIdx ℤ) h
  rw [seventeen_w_ramification, seventeen_u_ramification] at he
  omega

/-- The exact rational-prime ideal decomposition above seventeen. -/
theorem span_seventeen_eq_ramified_sq_mul_simple :
    Ideal.span {(17 : 𝓞 K28Cubic.K)} =
      Elkies28.K28Special.column011.prime.asIdeal ^ 2 *
        Elkies28.K28Special.column012.prime.asIdeal := by
  have hpair : (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {Elkies28.K28Special.column011.prime.asIdeal,
        Elkies28.K28Special.column012.prime.asIdeal} := by
    have hcard : ((Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K)).ncard = 2 := by
      rw [← Nat.card_coe_set_eq]
      exact card_primesOver_seventeen
    symm
    apply Set.eq_of_subset_of_ncard_le
    · intro P hP
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      rcases hP with rfl | rfl
      · exact Elkies28.K28Special.column011.mem_primesOver
      · exact Elkies28.K28Special.column012.mem_primesOver
    · rw [hcard, Set.ncard_pair seventeen_w_ne_u]
    · exact IsDedekindDomain.primesOver_finite _ _
  have hfactor := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (p := Ideal.span {(17 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hfactor
  simp only [Set.image_singleton] at hfactor
  simp only [hpair] at hfactor
  simpa [seventeen_w_ne_u, seventeen_w_ramification, seventeen_u_ramification] using hfactor

private theorem nineteen_factors_ne : (X + C 4 : (ZMod 19)[X]) ≠ X + C 18 := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
  exact (by decide : (4 : ZMod 19) ≠ 18) h'

private theorem nineteen_w_ramification :
    Elkies28.K28Special.column014.prime.asIdeal.ramificationIdx ℤ = 2 := by
  change ((primeOverQ delta 19 (Elkies28.K28Special.Qadd 18)
    not_nineteen_dvd_exponent_delta Elkies28.K28Special.Nineteen.mem18).1 :
      Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 2
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta Elkies28.K28Special.Nineteen.mem18,
    Elkies28.K28Special.Qadd_map, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-((18 : ℕ) : ZMod 19)))),
    normalizedFactors_deltaPoly_nineteen,
    (monic_X_add_C ((18 : ℕ) : ZMod 19)).normalize_eq_self]
  simp [nineteenFactors, nineteen_factors_ne.symm] <;> norm_num

private theorem nineteen_u_ramification :
    Elkies28.K28Special.column013.prime.asIdeal.ramificationIdx ℤ = 1 := by
  change ((primeOverQ delta 19 (Elkies28.K28Special.Qadd 4)
    not_nineteen_dvd_exponent_delta Elkies28.K28Special.Nineteen.mem4).1 :
      Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 1
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta Elkies28.K28Special.Nineteen.mem4,
    Elkies28.K28Special.Qadd_map, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-((4 : ℕ) : ZMod 19)))),
    normalizedFactors_deltaPoly_nineteen,
    (monic_X_add_C ((4 : ℕ) : ZMod 19)).normalize_eq_self]
  have hne : (4 : ZMod 19) ≠ 18 := by decide
  simp [nineteenFactors, hne, hne.symm]

private theorem nineteen_w_ne_u :
    Elkies28.K28Special.column014.prime.asIdeal ≠
      Elkies28.K28Special.column013.prime.asIdeal := by
  intro h
  have he := congrArg (fun I : Ideal (𝓞 K28Cubic.K) => I.ramificationIdx ℤ) h
  rw [nineteen_w_ramification, nineteen_u_ramification] at he
  omega

/-- The exact rational-prime ideal decomposition above nineteen. -/
theorem span_nineteen_eq_ramified_sq_mul_simple :
    Ideal.span {(19 : 𝓞 K28Cubic.K)} =
      Elkies28.K28Special.column014.prime.asIdeal ^ 2 *
        Elkies28.K28Special.column013.prime.asIdeal := by
  have hpair : (Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {Elkies28.K28Special.column014.prime.asIdeal,
        Elkies28.K28Special.column013.prime.asIdeal} := by
    have hcard : ((Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K)).ncard = 2 := by
      rw [← Nat.card_coe_set_eq]
      exact card_primesOver_nineteen
    symm
    apply Set.eq_of_subset_of_ncard_le
    · intro P hP
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      rcases hP with rfl | rfl
      · exact Elkies28.K28Special.column014.mem_primesOver
      · exact Elkies28.K28Special.column013.mem_primesOver
    · rw [hcard, Set.ncard_pair nineteen_w_ne_u]
    · exact IsDedekindDomain.primesOver_finite _ _
  have hfactor := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (p := Ideal.span {(19 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hfactor
  simp only [Set.image_singleton] at hfactor
  simp only [hpair] at hfactor
  simpa [nineteen_w_ne_u, nineteen_w_ramification, nineteen_u_ramification] using hfactor

/-- The full factorization of the principal ideal generated by `c1`. -/
theorem span_c1_factorization :
    Ideal.span {(K28Cubic.c1 : 𝓞 K28Cubic.K)} =
      thetaAddOneIdeal ^ 20 * dyadicThetaIdeal ^ 10 *
      Elkies28.K28Special.column006.prime.asIdeal ^ 3 *
      Elkies28.K28Special.column007.prime.asIdeal ^ 3 *
      Elkies28.K28Special.column005.prime.asIdeal ^ 3 *
      Elkies28.K28SmallResidueTwo.Seven.vOne.asIdeal ^ 2 *
      Elkies28.K28SmallResidueTwo.Seven.vTwo.asIdeal ^ 2 *
      Elkies28.K28SmallResidueTwo.Eleven.vOne.asIdeal *
      Elkies28.K28SmallResidueTwo.Eleven.vTwo.asIdeal *
      Elkies28.K28SmallResidueTwo.Thirteen.vOne.asIdeal ^ 2 *
      Elkies28.K28SmallResidueTwo.Thirteen.vTwo.asIdeal ^ 2 *
      Elkies28.K28Special.column011.prime.asIdeal ^ 4 *
      Elkies28.K28Special.column012.prime.asIdeal ^ 2 *
      Elkies28.K28Special.column014.prime.asIdeal ^ 2 *
      Elkies28.K28Special.column013.prime.asIdeal := by
  have hc1 : (K28Cubic.c1 : 𝓞 K28Cubic.K) =
      (2 : 𝓞 K28Cubic.K) ^ 10 * (5 : 𝓞 K28Cubic.K) ^ 3 *
      (7 : 𝓞 K28Cubic.K) ^ 2 * (11 : 𝓞 K28Cubic.K) *
      (13 : 𝓞 K28Cubic.K) ^ 2 * (17 : 𝓞 K28Cubic.K) ^ 2 *
      (19 : 𝓞 K28Cubic.K) := by
    norm_num [K28Cubic.c1]
  have hfive := span_five_eq_mul_three
  rw [hc1]
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
  rw [span_two_eq_sq_mul, hfive,
    Elkies28.K28SmallResidueTwo.Seven.seven_ideal_factorization,
    Elkies28.K28SmallResidueTwo.Eleven.eleven_ideal_factorization,
    Elkies28.K28SmallResidueTwo.Thirteen.thirteen_ideal_factorization,
    span_seventeen_eq_ramified_sq_mul_simple,
    span_nineteen_eq_ramified_sq_mul_simple]
  ring

end

end Elkies28.NonScalar

#print axioms Elkies28.NonScalar.span_c1_factorization
