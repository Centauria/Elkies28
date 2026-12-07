import K28PrimeTwo
import K28SimpleTwoPlace
import K28SquareAtPrecision

noncomputable section
open Polynomial NumberField IsDedekindDomain WithZero Ideal
open scoped NumberField
namespace Elkies28.RamifiedTwoRepair
open K28Cubic IntermediatePrimes

local notation "O" => NumberField.RingOfIntegers K28Cubic.K
local notation "pTwo" => Ideal.span {(2 : Int)}
local notation "deltaO" => IntermediatePrimes.delta

private instance spanTwoPrime : Ideal.IsPrime pTwo :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)
private instance pTwoMax : Ideal.IsMaximal pTwo :=
  Int.ideal_span_isMaximal_of_prime 2

def delta_mem (P : Ideal.primesOver pTwo O) :
    deltaO ∈ (P : Ideal O) :=
  K28PrimeTwo.delta_mem_of_mem_primesOver P.2

lemma coprime_of_ne (P Q : Ideal.primesOver pTwo O) (hne : P ≠ Q) :
    IsCoprime (P : Ideal O) (Q : Ideal O) := by
  exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne
    (inferInstance : (P : Ideal O).IsMaximal) (inferInstance : (Q : Ideal O).IsMaximal)
    (fun hpq => hne (SetCoe.ext hpq)))

lemma mul_dvd_delta (P Q : Ideal.primesOver pTwo O) (hne : P ≠ Q) :
    (P : Ideal O) * (Q : Ideal O) ∣ Ideal.span {deltaO} := by
  apply (coprime_of_ne P Q hne).mul_dvd
  · exact Ideal.dvd_span_singleton.mpr (delta_mem P)
  · exact Ideal.dvd_span_singleton.mpr (delta_mem Q)

lemma norm_product_has_two_adic_valuation_at_most_two (P Q : Ideal.primesOver pTwo O)
    (hne : P ≠ Q) :
    (P : Ideal O).inertiaDeg Int + (Q : Ideal O).inertiaDeg Int ≤ 2 := by
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (mul_dvd_delta P Q hne))
  rw [map_mul, Ideal.absNorm_span_singleton] at hnorm
  have hd8 : ¬ 8 ∣ (Algebra.norm Int deltaO).natAbs := by
    rw [K28PrimeTwo.norm_delta]
    norm_num [IntermediatePrimes.deltaC]
  have hnot : ¬ 8 ∣ (P : Ideal O).absNorm * (Q : Ideal O).absNorm :=
    fun h => hd8 (h.trans hnorm)
  rw [← Ideal.natAbs_pow_inertiaDeg (2 : Int) (P : Ideal O),
    ← Ideal.natAbs_pow_inertiaDeg (2 : Int) (Q : Ideal O), ← pow_add] at hnot
  by_contra h
  apply hnot
  show 8 ∣ 2 ^ ((P : Ideal O).inertiaDeg Int + (Q : Ideal O).inertiaDeg Int)
  convert pow_dvd_pow 2 (show 3 ≤ (P : Ideal O).inertiaDeg Int +
    (Q : Ideal O).inertiaDeg Int by omega) using 1 <;> norm_num

lemma inertiaDeg_eq_one (P : Ideal.primesOver pTwo O) (hN : (P : Ideal O).absNorm = 2) :
    (P : Ideal O).inertiaDeg Int = 1 := by
  have h2 := Ideal.natAbs_pow_inertiaDeg (2 : Int) (P : Ideal O)
  norm_num [hN] at h2
  exact Nat.pow_right_injective (by norm_num) h2

lemma norm_eq_two (P Q : Ideal.primesOver pTwo O) (hne : P ≠ Q) :
    (P : Ideal O).absNorm = 2 ∧ (Q : Ideal O).absNorm = 2 := by
  letI : (P : Ideal O).IsPrime := P.2.1
  letI : (Q : Ideal O).IsPrime := Q.2.1
  have hp := Ideal.inertiaDeg_pos (P : Ideal O) Int
  have hq := Ideal.inertiaDeg_pos (Q : Ideal O) Int
  have hs := norm_product_has_two_adic_valuation_at_most_two P Q hne
  have hfp : (P : Ideal O).inertiaDeg Int = 1 := by omega
  have hfq : (Q : Ideal O).inertiaDeg Int = 1 := by omega
  constructor
  · rw [← Ideal.natAbs_pow_inertiaDeg (2 : Int) (P : Ideal O), hfp]
    norm_num
  · rw [← Ideal.natAbs_pow_inertiaDeg (2 : Int) (Q : Ideal O), hfq]
    norm_num

noncomputable def integerTwo : HeightOneSpectrum Int :=
  ⟨pTwo, inferInstance, by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot] using (by norm_num : (2 : Int) ≠ 0)⟩

lemma integerTwo_valuation : integerTwo.intValuation (2 : Int) = exp (-1 : Int) :=
  HeightOneSpectrum.intValuation_singleton (v := integerTwo) (by norm_num) rfl

noncomputable def simpleFiber : Ideal.primesOver pTwo O :=
  ⟨Classical.choose K28PrimeTwo.exists_prime_two_theta,
    (Classical.choose_spec K28PrimeTwo.exists_prime_two_theta).1⟩

noncomputable def simplePlace : HeightOneSpectrum O :=
  ⟨simpleFiber, simpleFiber.2.1,
    (Ideal.prime_of_mem_primesOver (by simp) simpleFiber.2).ne_zero⟩

lemma simpleFiber_eq : (simpleFiber : Ideal O) = K28SimpleTwoPlace.simpleTwo := by
  have h := K28SimpleTwoPlace.eq_simpleTwo simplePlace simpleFiber.2.2
    (Classical.choose_spec K28PrimeTwo.exists_prime_two_theta).2
  exact congrArg HeightOneSpectrum.asIdeal h

lemma exists_unique_other : ∃! Q : Ideal.primesOver pTwo O, Q ≠ simpleFiber :=
  (Nat.card_eq_two_iff' simpleFiber).mp K28PrimeTwo.card_primesOver_two

noncomputable def ramifiedTwoOver : Ideal.primesOver pTwo O := Classical.choose exists_unique_other

lemma ramifiedTwoOver_ne_simple : ramifiedTwoOver ≠ simpleFiber :=
  (Classical.choose_spec exists_unique_other).1

lemma every_other_eq (Q : Ideal.primesOver pTwo O) (hQ : Q ≠ simpleFiber) : Q = ramifiedTwoOver :=
  (Classical.choose_spec exists_unique_other).2 Q hQ

lemma primesOver_univ : ({ramifiedTwoOver, simpleFiber} : Finset (Ideal.primesOver pTwo O)) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hc : Nat.card (Ideal.primesOver pTwo O) = 2 := K28PrimeTwo.card_primesOver_two
  rw [Nat.card_eq_fintype_card] at hc
  simpa [hc, ramifiedTwoOver_ne_simple]

lemma fiber_inertia_one (P : Ideal.primesOver pTwo O) : (P : Ideal O).inertiaDeg Int = 1 := by
  by_cases hP : P = simpleFiber
  · subst P
    exact inertiaDeg_eq_one simpleFiber (norm_eq_two simpleFiber ramifiedTwoOver
      ramifiedTwoOver_ne_simple.symm).1
  · rw [every_other_eq P hP]
    exact inertiaDeg_eq_one ramifiedTwoOver (norm_eq_two simpleFiber ramifiedTwoOver
      ramifiedTwoOver_ne_simple.symm).2

lemma ramification_sum_two :
    (simpleFiber : Ideal O).ramificationIdx Int + (ramifiedTwoOver : Ideal O).ramificationIdx Int = 3 := by
  have h := Ideal.sum_ramification_inertia_eq_finrank pTwo O
  have hfin : Module.finrank Int O = 3 := by
    rw [RingOfIntegers.rank, K28Cubic.finrank_K]
  rw [hfin, ← primesOver_univ] at h
  rw [Finset.sum_pair ramifiedTwoOver_ne_simple, add_comm
    ((ramifiedTwoOver : Ideal O).ramificationIdx Int * (ramifiedTwoOver : Ideal O).inertiaDeg Int)
    ((simpleFiber : Ideal O).ramificationIdx Int * (simpleFiber : Ideal O).inertiaDeg Int)] at h
  simpa only [fiber_inertia_one, mul_one] using h

lemma ramification_simple_one : (simpleFiber : Ideal O).ramificationIdx Int = 1 := by
  let w : HeightOneSpectrum O := simplePlace
  have hw_eq : w = K28SimpleTwoPlace.simpleTwo := by
    apply HeightOneSpectrum.ext
    exact simpleFiber_eq
  letI : w.asIdeal.LiesOver integerTwo.asIdeal := by
    rw [hw_eq]
    simpa [integerTwo, K28SimpleTwoPlace.simpleTwo] using K28SimpleTwoPlace.simpleTwo_liesOver
  have hw := HeightOneSpectrum.intValuation_liesOver integerTwo w (2 : Int)
  rw [integerTwo_valuation] at hw
  have hw2 : w.intValuation (algebraMap Int O (2 : Int)) = exp (-1 : Int) := by
    rw [hw_eq]
    simpa only [map_ofNat] using K28SimpleTwoPlace.intValuation_two K28SimpleTwoPlace.simpleTwo
      K28SimpleTwoPlace.simpleTwo_liesOver K28SimpleTwoPlace.theta_mem_simpleTwo
  rw [hw2, ← exp_nsmul] at hw
  have he := exp_inj.mp hw
  rw [hw_eq] at he
  have he' : ((simpleFiber : Ideal O).ramificationIdx Int : Int) = 1 := by
    simp only [nsmul_eq_mul, mul_neg, mul_one] at he
    rw [← simpleFiber_eq] at he
    change -((simpleFiber : Ideal O).ramificationIdx Int : Int) = -1 at he
    omega
  exact_mod_cast he'

lemma ramification_ramified_two : (ramifiedTwoOver : Ideal O).ramificationIdx Int = 2 := by
  have h := ramification_sum_two
  rw [ramification_simple_one] at h
  omega

noncomputable def ramifiedTwo : HeightOneSpectrum O where
  asIdeal := (ramifiedTwoOver : Ideal O)
  isPrime := ramifiedTwoOver.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by
    change Ideal.span {(2 : ℤ)} ≠ (⊥ : Ideal ℤ)
    simp) ramifiedTwoOver.property

lemma ramifiedTwo_asIdeal : ramifiedTwo.asIdeal = (ramifiedTwoOver : Ideal O) := rfl

private instance ramifiedTwoPrime : ramifiedTwo.asIdeal.IsPrime := ramifiedTwoOver.2.1
private instance ramifiedTwoLiesOver : ramifiedTwo.asIdeal.LiesOver integerTwo.asIdeal := by
  change (ramifiedTwoOver : Ideal O).LiesOver pTwo
  exact ramifiedTwoOver.2.2

lemma intValuation_two_ramified : ramifiedTwo.intValuation (2 : O) = WithZero.exp (-2 : ℤ) := by
  have h := IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver integerTwo ramifiedTwo (2 : ℤ)
  rw [integerTwo_valuation] at h
  have hr : ramifiedTwo.asIdeal = (ramifiedTwoOver : Ideal O) := rfl
  rw [hr, ramification_ramified_two] at h
  convert h.symm using 1 <;> norm_num [← map_mul]

lemma two_mem_ramifiedTwo_asIdeal : (2 : O) ∈ ramifiedTwo.asIdeal := by
  change (2 : O) ∈ (ramifiedTwoOver : Ideal O)
  have h := (ramifiedTwoOver : Ideal O).mem_of_liesOver pTwo (2 : ℤ)
  simpa only [map_ofNat] using h.mp (by change 2 ∈ Ideal.span {(2:ℤ)}; simp)

lemma delta_ne_zero : deltaO ≠ 0 := by
  intro h
  have hd := IntermediatePrimes.deltaK_cubic
  have hk : IntermediatePrimes.deltaK = 0 := by
    have hc := congrArg (fun x : O => (x : K28Cubic.K)) h
    rw [IntermediatePrimes.delta_coe] at hc
    exact_mod_cast hc
  rw [hk] at hd
  norm_num [IntermediatePrimes.deltaC] at hd

lemma intValuation_delta_ramified : ramifiedTwo.intValuation deltaO = WithZero.exp (-1 : ℤ) := by
  have hmem : deltaO ∈ (ramifiedTwoOver : Ideal O) := delta_mem ramifiedTwoOver
  have hnot : ¬ ((ramifiedTwoOver : Ideal O) ^ (1 + 1) ∣ Ideal.span {deltaO}) := by
    intro hsq
    have hdQ : (simpleFiber : Ideal O) ∣ Ideal.span {deltaO} :=
      Ideal.dvd_span_singleton.mpr (delta_mem simpleFiber)
    have hc : IsCoprime ((ramifiedTwoOver : Ideal O) ^ (1 + 1)) (simpleFiber : Ideal O) :=
      (coprime_of_ne ramifiedTwoOver simpleFiber ramifiedTwoOver_ne_simple).pow_left
    have hd := hc.mul_dvd hsq hdQ
    have hn := Ideal.absNorm_dvd_absNorm_of_le (le_of_dvd hd)
    rw [map_mul, map_pow, Ideal.absNorm_span_singleton,
      (norm_eq_two ramifiedTwoOver simpleFiber ramifiedTwoOver_ne_simple).1,
      (norm_eq_two ramifiedTwoOver simpleFiber ramifiedTwoOver_ne_simple).2,
      K28PrimeTwo.norm_delta, Int.natAbs_neg] at hn
    norm_num [IntermediatePrimes.deltaC, pow_succ] at hn
  have hmult : multiplicity ramifiedTwo.asIdeal (Ideal.span {deltaO}) = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · simpa [ramifiedTwo_asIdeal] using Ideal.dvd_span_singleton.mpr hmem
    · simpa [ramifiedTwo_asIdeal] using hnot
  rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity
    ramifiedTwo delta_ne_zero, hmult]
  norm_num

#print sig intValuation_delta_ramified
#print sig intValuation_two_ramified
#print axioms intValuation_delta_ramified
#print axioms intValuation_two_ramified

end Elkies28.RamifiedTwoRepair
