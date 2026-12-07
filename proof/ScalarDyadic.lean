import SparseScalarProducer
import Mathlib.RingTheory.DedekindDomain.Different
import K28MaximalClosure

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarFactorization.Dyadic

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28PrimeTwo Elkies28.K28DyadicRelation
open Elkies28.K28Special
open Elkies28.K28OrdinaryPresentation Elkies28.K28SparseRowAssembly
open Elkies28.PackedCSR

local instance : dyadicThetaIdeal.IsPrime := isPrime_dyadicThetaIdeal
local instance : Two.thetaAddOneIdeal.IsPrime := Two.thetaAddOneIdeal_mem.1

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (2 : ℤ))).isMaximal (by simp)

/-- The two accepted dyadic primes are distinct. -/
theorem dyadicThetaPrime_ne_thetaAddOnePrime : dyadicThetaPrime ≠ Two.thetaAddOnePrime := by
  intro h
  have hi : dyadicThetaIdeal = Two.thetaAddOneIdeal := congrArg HeightOneSpectrum.asIdeal h
  have ht : theta ∈ Two.thetaAddOneIdeal := by
    rw [← hi]
    exact theta_mem_dyadicThetaIdeal
  have hsub := Two.thetaAddOneIdeal.sub_mem Two.thetaAddOne_mem ht
  have hone : (1 : 𝓞 K28Cubic.K) ∈ Two.thetaAddOneIdeal := by simpa using hsub
  exact Two.thetaAddOnePrime.isPrime.ne_top (Two.thetaAddOneIdeal.eq_top_iff_one.mpr hone)

theorem dyadicThetaIdeal_ne_thetaAddOneIdeal : dyadicThetaIdeal ≠ Two.thetaAddOneIdeal := by
  intro h
  apply dyadicThetaPrime_ne_thetaAddOnePrime
  apply HeightOneSpectrum.ext
  exact h

/-- Exactly the two accepted primes lie above two. -/
theorem primesOver_two_eq_dyadic_pair :
    ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) : Set (Ideal (𝓞 K28Cubic.K))) =
      {dyadicThetaIdeal, Two.thetaAddOneIdeal} := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact dyadicThetaIdeal_mem_primesOver_two
    · exact Two.thetaAddOneIdeal_mem
  · rw [← Nat.card_coe_set_eq, Elkies28.K28PrimeTwo.card_primesOver_two,
      Set.ncard_pair dyadicThetaIdeal_ne_thetaAddOneIdeal]
  · exact IsDedekindDomain.primesOver_finite (Ideal.span {(2 : ℤ)}) (𝓞 K28Cubic.K)

/-- The canonical dyadic prime is unramified: its derivative is not in the prime,
while the derivative of the minimal polynomial belongs to the different. -/
theorem dyadicTheta_isUnramifiedAt : Algebra.IsUnramifiedAt ℤ dyadicThetaIdeal := by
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

/-- The canonical dyadic prime has ramification index one. -/
theorem dyadicTheta_ramification : dyadicThetaIdeal.ramificationIdx ℤ = 1 := by
  letI : Algebra.IsUnramifiedAt ℤ dyadicThetaIdeal := dyadicTheta_isUnramifiedAt
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

/-- The shifted dyadic prime is ramified because the field discriminant is even
and the other dyadic prime is unramified. -/
theorem thetaAddOne_not_unramifiedAt :
    ¬ Algebra.IsUnramifiedAt ℤ Two.thetaAddOneIdeal := by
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

/-- The shifted dyadic prime has ramification index two and inertia degree one. -/
theorem thetaAddOne_ramification : Two.thetaAddOneIdeal.ramificationIdx ℤ = 2 := by
  have hfactor : Ideal.span {(2 : 𝓞 K28Cubic.K)} =
      dyadicThetaIdeal ^ dyadicThetaIdeal.ramificationIdx ℤ *
        Two.thetaAddOneIdeal ^ Two.thetaAddOneIdeal.ramificationIdx ℤ := by
    have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
      (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(2 : ℤ)}) (by simp)
    rw [Ideal.map_span] at hmap
    simp only [Set.image_singleton, map_ofNat] at hmap
    simpa [primesOver_two_eq_dyadic_pair, dyadicThetaIdeal_ne_thetaAddOneIdeal] using hmap
  have hn := congrArg Ideal.absNorm hfactor
  rw [← Nat.cast_ofNat] at hn
  letI : Two.thetaAddOneIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    Two.thetaAddOneIdeal_mem.2
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, K28Cubic.finrank_K,
    map_mul, map_pow, map_pow, absNorm_dyadicThetaIdeal,
    ← Ideal.pow_inertiaDeg 2 Two.thetaAddOneIdeal, ← pow_mul, ← pow_add] at hn
  have he : 1 + Two.thetaAddOneIdeal.inertiaDeg ℤ *
      Two.thetaAddOneIdeal.ramificationIdx ℤ = 3 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa [dyadicTheta_ramification] using hn.symm
  have hprod : Two.thetaAddOneIdeal.inertiaDeg ℤ *
      Two.thetaAddOneIdeal.ramificationIdx ℤ = 2 := by omega
  have hrle : Two.thetaAddOneIdeal.ramificationIdx ℤ ≤ 2 := by
    apply Nat.le_of_dvd (by decide : 0 < 2)
    exact ⟨Two.thetaAddOneIdeal.inertiaDeg ℤ, by rw [mul_comm]; exact hprod.symm⟩
  have hrne : Two.thetaAddOneIdeal.ramificationIdx ℤ ≠ 1 := by
    intro hr
    letI : Algebra.IsUnramifiedAt ℤ Two.thetaAddOneIdeal := by
      apply (Ideal.ramificationIdx_eq_one_iff (q := Two.thetaAddOneIdeal) (R := ℤ)).mp
      rw [hr]
    exact thetaAddOne_not_unramifiedAt inferInstance
  have hr0 : Two.thetaAddOneIdeal.ramificationIdx ℤ ≠ 0 := by
    intro hr
    rw [hr, mul_zero] at hprod
    norm_num at hprod
  omega

/-- The exact scalar ideal decomposition above two, in raw-column order. -/
theorem span_two_eq_sq_mul : Ideal.span {(2 : 𝓞 K28Cubic.K)} =
    Two.thetaAddOneIdeal ^ 2 * dyadicThetaIdeal := by
  have hfactor : Ideal.span {(2 : 𝓞 K28Cubic.K)} =
      dyadicThetaIdeal ^ dyadicThetaIdeal.ramificationIdx ℤ *
        Two.thetaAddOneIdeal ^ Two.thetaAddOneIdeal.ramificationIdx ℤ := by
    have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
      (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(2 : ℤ)}) (by simp)
    rw [Ideal.map_span] at hmap
    simp only [Set.image_singleton, map_ofNat] at hmap
    simpa [primesOver_two_eq_dyadic_pair, dyadicThetaIdeal_ne_thetaAddOneIdeal] using hmap
  rw [dyadicTheta_ramification, thetaAddOne_ramification] at hfactor
  simp only [pow_one] at hfactor
  rw [hfactor]
  ac_rfl

/-- Actual scalar CSR row 133640. -/
theorem ordinaryPi_A_row_133640 : ordinaryPi (FullData.A.row (133640 : Fin 149155)) = 0 := by
  have hdecode : decode 131072 32 (FullData.rowCode 133640) = [(0, 4), (1, 2)] := by
    decide +kernel
  have hu : UniqueCols [(0, 4), (1, 2)] := by decide
  have hb : ∀ e ∈ [(0, 4), (1, 2)], e.1 < 92945 := by decide
  have ht0 : rawEntryTerm (0, 4) =
      (2 : ℤ) • Additive.ofMul Two.thetaAddOnePrime.classGroupMk := by rfl
  have ht1 : rawEntryTerm (1, 2) =
      (1 : ℤ) • Additive.ofMul dyadicThetaPrime.classGroupMk := by rfl
  have hprod : Two.thetaAddOnePrime.classGroupMk ^ 2 * dyadicThetaPrime.classGroupMk = 1 := by
    change (ClassGroup.mk0 ⟨Two.thetaAddOneIdeal,
      mem_nonZeroDivisors_of_ne_zero Two.thetaAddOnePrime.ne_bot⟩) ^ 2 *
      ClassGroup.mk0 ⟨dyadicThetaIdeal,
      mem_nonZeroDivisors_of_ne_zero dyadicThetaIdeal_ne_bot⟩ = 1
    rw [← map_pow, ← map_mul, ClassGroup.mk0_eq_one_iff]
    change (Two.thetaAddOneIdeal ^ 2 * dyadicThetaIdeal).IsPrincipal
    rw [← span_two_eq_sq_mul]
    infer_instance
  have hzero : (2 : ℤ) • Additive.ofMul Two.thetaAddOnePrime.classGroupMk +
      ((1 : ℤ) • Additive.ofMul dyadicThetaPrime.classGroupMk + 0) = 0 := by
    calc
      _ = (2 : ℤ) • Additive.ofMul Two.thetaAddOnePrime.classGroupMk +
          (1 : ℤ) • Additive.ofMul dyadicThetaPrime.classGroupMk := by abel
      _ = Additive.ofMul (Two.thetaAddOnePrime.classGroupMk ^ 2 *
          dyadicThetaPrime.classGroupMk) := by simp [two_zsmul, pow_two]
      _ = Additive.ofMul 1 := congrArg Additive.ofMul hprod
      _ = 0 := rfl
  have hrel : ([(0, 4), (1, 2)].map rawEntryTerm).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1]
    exact hzero
  exact ordinaryPi_A_of_decoded_entry_sum (133640 : Fin 149155) _ hdecode hu hb hrel

end
end Elkies28.K28ScalarFactorization.Dyadic

#print sig Elkies28.K28ScalarFactorization.Dyadic.thetaAddOne_not_unramifiedAt
#print sig Elkies28.K28ScalarFactorization.Dyadic.dyadicTheta_isUnramifiedAt
#print sig Elkies28.K28ScalarFactorization.Dyadic.thetaAddOne_ramification
#print sig Elkies28.K28ScalarFactorization.Dyadic.span_two_eq_sq_mul
#print sig Elkies28.K28ScalarFactorization.Dyadic.ordinaryPi_A_row_133640
#print axioms Elkies28.K28ScalarFactorization.Dyadic.thetaAddOne_not_unramifiedAt
#print axioms Elkies28.K28ScalarFactorization.Dyadic.dyadicTheta_isUnramifiedAt
#print axioms Elkies28.K28ScalarFactorization.Dyadic.thetaAddOne_ramification
#print axioms Elkies28.K28ScalarFactorization.Dyadic.span_two_eq_sq_mul
#print axioms Elkies28.K28ScalarFactorization.Dyadic.ordinaryPi_A_row_133640
