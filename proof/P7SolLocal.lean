import K28SmallResidueTwo
import K28KummerWitnessData

/-! Normalize the original integral witness factors at the two actual primes over seven.
`theta` is used only in a characteristic-zero identity, never to select a local prime. -/

open Polynomial hiding eta
open NumberField IsDedekindDomain

namespace Elkies28.SevenLocalSquares

noncomputable section
open K28SmallResidueTwo.Seven K28PrimeSeven K28KummerWitnessData

abbrev O := 𝓞 K28Cubic.K
abbrev z (a : ℤ) : O := algebraMap ℤ O a

lemma liesOverOne : vOne.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) := primeOne.2.2
lemma liesOverTwo : vTwo.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) := primeTwo.2.2

lemma int_not_mem {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)})) (a : ℤ) (ha : ¬ (7 : ℤ) ∣ a) :
    z a ∉ v.asIdeal := by
  letI := hv
  intro h
  exact ha (Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(7 : ℤ)}) a).mpr h))

lemma seven_one_mem : (7 : O) ∈ vOne.asIdeal := by
  rw [vOne_eq_span]
  exact Ideal.subset_span (by simp)

lemma seven_two_mem : (7 : O) ∈ vTwo.asIdeal := by
  rw [vTwo_eq_span]
  exact Ideal.subset_span (by simp)

lemma int_pow_mem {v : HeightOneSpectrum O} (hp : (7 : O) ∈ v.asIdeal)
    {m : ℕ} {a : ℤ} (ha : (7 : ℤ)^m ∣ a) : z a ∈ v.asIdeal^m := by
  obtain ⟨d, rfl⟩ := ha
  simp only [z, map_mul, map_pow, map_ofNat]
  exact (v.asIdeal^m).mul_mem_right _ (Ideal.pow_mem_pow hp m)

lemma int_mem {v : HeightOneSpectrum O} (hp : (7 : O) ∈ v.asIdeal)
    {a : ℤ} (ha : (7 : ℤ) ∣ a) : z a ∈ v.asIdeal := by
  simpa only [pow_one] using (int_pow_mem hp (m := 1) (by simpa only [pow_one] using ha))

lemma cancel_pow {v : HeightOneSpectrum O} {x y : O} (m : ℕ)
    (hy : y ∉ v.asIdeal) (hxy : x * y ∈ v.asIdeal^m) : x ∈ v.asIdeal^m := by
  apply Ideal.dvd_span_singleton.mp
  have hY : ¬ v.asIdeal ∣ Ideal.span {y} := fun h => hy (Ideal.dvd_span_singleton.mp h)
  apply v.prime.pow_dvd_of_dvd_mul_right m hY
  rw [Ideal.span_singleton_mul_span_singleton]
  exact Ideal.dvd_span_singleton.mpr hxy

lemma eta_sub_three_mem : eta - 3 ∈ vOne.asIdeal := by
  have h : eta + 4 ∈ vOne.asIdeal := by
    rw [vOne_eq_span]
    exact Ideal.subset_span (by simp [Qone, aeval_def])
  convert vOne.asIdeal.sub_mem h seven_one_mem using 1 <;> ring

lemma etaQ_mem : eta^2 + 4 * eta + 1 ∈ vTwo.asIdeal := by
  rw [vTwo_eq_span]
  exact Ideal.subset_span (by simp [Qtwo, aeval_def])

lemma eta_sub_115_not_mem : eta - 115 ∉ vTwo.asIdeal := by
  intro h
  have h' : eta - 3 ∈ vTwo.asIdeal := by
    have h112 := int_mem seven_two_mem (a := 112) (by decide)
    norm_num only [z, map_ofNat] at h112
    convert vTwo.asIdeal.add_mem h h112 using 1 <;> ring
  have h22 : (22 : O) ∈ vTwo.asIdeal := by
    convert vTwo.asIdeal.sub_mem etaQ_mem
      (vTwo.asIdeal.mul_mem_right (eta+7) h') using 1 <;> ring
  exact int_not_mem liesOverTwo 22 (by decide) (by simpa only [z, map_ofNat] using h22)

lemma root_eta : eta^3 + eta^2 + z qB * eta + z qC = 0 := by
  apply RingOfIntegers.coe_injective (K := K28Cubic.K)
  change xi^3 + xi^2 + (qB : K28Cubic.K) * xi + qC = 0
  simpa only [qA, Int.cast_one, one_mul] using root_q_xi

/-- Exact lifted quadratic for the genuine degree-two place, to precision `7^3`.
The other factor is a unit at that place by `eta_sub_115_not_mem`. -/
lemma etaQl_mem : eta^2 + 116 * eta + 15 ∈ vTwo.asIdeal^3 := by
  have hb := int_pow_mem seven_two_mem (m := 3) (a := qB + 13325) (by decide)
  have hc := int_pow_mem seven_two_mem (m := 3) (a := qC + 1725) (by decide)
  apply cancel_pow 3 eta_sub_115_not_mem
  have he : (eta^2 + 116 * eta + 15) * (eta - 115) =
      -(z (qB + 13325) * eta + z (qC + 1725)) := by
    simp only [z, map_add, map_ofNat]
    linear_combination root_eta
  rw [he]
  exact (vTwo.asIdeal^3).neg_mem
    ((vTwo.asIdeal^3).add_mem ((vTwo.asIdeal^3).mul_mem_right _ hb) hc)

/-! Exact denominator certificate, reduced modulo the formal characteristic cubic.
This is the characteristic-zero identity also used in the odd-eleven replay. -/
def D : ℤ := -69043295714402138353376748510210837676894689434302674
def C0 : ℤ := -477846132838016545483767311994021463925059998869756371697804672685402165684154843
def C1 : ℤ := 1286292667421777548566287022027195060870

lemma eta_theta_identity : (D : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ =
    C0 + C1 * xi + xi^2 := by
  have hr := K28PrimeThree.root_cubic
  simp only [K28Cubic.cubA, K28Cubic.cubC] at hr
  simp only [D, C0, C1, xi, xiD, K28Cubic.c1, K28Cubic.k]
  field_simp
  linear_combination ((6873035683991893674993858498 : K28Cubic.K) -
    AdjoinRoot.root K28Cubic.hQ) * hr

lemma integralFactor_mul_D (a : ℤ) (n : ℕ) :
    integralFactor a n * z D = z a * z (D * K28Cubic.c1) -
      z ((n : ℤ) + 1) * (z (D * K28Cubic.k + C0) + z C1 * eta + eta^2) := by
  apply RingOfIntegers.coe_injective (K := K28Cubic.K)
  change (integralFactor a n : K28Cubic.K) * (D : K28Cubic.K) =
    (a : K28Cubic.K) * ((D * K28Cubic.c1 : ℤ) : K28Cubic.K) -
      (((n : ℤ) + 1 : ℤ) : K28Cubic.K) *
        (((D * K28Cubic.k + C0 : ℤ) : K28Cubic.K) + (C1 : K28Cubic.K) * xi + xi^2)
  rw [coe_integralFactor_value]
  push_cast
  linear_combination -((n : K28Cubic.K) + 1) * eta_theta_identity

lemma D_not_mem {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)})) : z D ∉ v.asIdeal :=
  int_not_mem hv D (by decide)

/-- Degree one: the original integral factor has normalized digit `n+1`. -/
lemma one_row (a : ℤ) (n : ℕ) : integralFactor a n - z ((n : ℤ) + 1) ∈ vOne.asIdeal := by
  rw [← pow_one vOne.asIdeal]
  apply cancel_pow 1 (D_not_mem liesOverOne)
  rw [pow_one, sub_mul, integralFactor_mul_D]
  have ha := int_mem seven_one_mem (a := D*K28Cubic.c1) (by decide)
  have hb := int_mem seven_one_mem (a := D*K28Cubic.k+C0+D+3*C1+9) (by decide)
  have he : z (D*K28Cubic.k+C0) + z C1 * eta + eta^2 + z D =
      z (D*K28Cubic.k+C0+D+3*C1+9) + (eta-3)*(eta+z C1+3) := by
    simp only [z, map_add, map_mul, map_ofNat]
    ring
  have hs := vOne.asIdeal.add_mem hb
    (vOne.asIdeal.mul_mem_right (eta + z C1 + 3) eta_sub_three_mem)
  rw [← he] at hs
  convert vOne.asIdeal.sub_mem (vOne.asIdeal.mul_mem_left (z a) ha)
    (vOne.asIdeal.mul_mem_left (z ((n : ℤ)+1)) hs) using 1 <;> ring

/-- Degree two: the original integral factor is `7^2` times the displayed
normalized digit modulo `P^3`, uniformly for all rows. -/
lemma two_row (a : ℤ) (n : ℕ) : integralFactor a n -
    (7 : O)^2 * (z (-3*a) + z (3*((n : ℤ)+1))*eta) ∈ vTwo.asIdeal^3 := by
  apply cancel_pow 3 (D_not_mem liesOverTwo)
  rw [sub_mul, integralFactor_mul_D]
  have ha := int_pow_mem seven_two_mem (m := 3) (a := D*K28Cubic.c1+147*D) (by decide)
  have hb := int_pow_mem seven_two_mem (m := 3) (a := D*K28Cubic.k+C0-15) (by decide)
  have hc := int_pow_mem seven_two_mem (m := 3) (a := C1-116+147*D) (by decide)
  have hs := (vTwo.asIdeal^3).add_mem
    ((vTwo.asIdeal^3).add_mem hb ((vTwo.asIdeal^3).mul_mem_right eta hc)) etaQl_mem
  convert (vTwo.asIdeal^3).sub_mem ((vTwo.asIdeal^3).mul_mem_left (z a) ha)
    ((vTwo.asIdeal^3).mul_mem_left (z ((n : ℤ)+1)) hs) using 1 <;>
      simp only [z, map_add, map_sub, map_mul, map_neg, map_ofNat] <;> ring

#print axioms one_row
#print axioms two_row

end
end Elkies28.SevenLocalSquares
