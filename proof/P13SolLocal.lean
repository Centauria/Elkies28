import K28SmallResidueThirteen
import PowerIdentity

/-! Explicit congruences for the original integral factors at the actual
maximal-order primes over thirteen. No prime is selected using `theta`. -/

open Polynomial hiding eta
open NumberField IsDedekindDomain

namespace Elkies28.ThirteenLocalSquares

noncomputable section

open K28SmallResidueTwo.Thirteen K28EtaGenerator K28KummerWitnessData
open ElevenFibreFinal (EtaD EtaB EtaC eta_theta_identity)

abbrev O := 𝓞 K28Cubic.K
abbrev z (a : ℤ) : O := algebraMap ℤ O a

lemma liesOverOne : vOne.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) := primeOne.2.2
lemma liesOverTwo : vTwo.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) := primeTwo.2.2

lemma int_not_mem {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)})) (a : ℤ) (ha : ¬ (13 : ℤ) ∣ a) :
    z a ∉ v.asIdeal := by
  letI := hv
  intro h
  exact ha (Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(13 : ℤ)}) a).mpr h))

lemma thirteen_mem {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)})) : (13 : O) ∈ v.asIdeal := by
  letI := hv
  simpa only [z, map_ofNat] using
    (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(13 : ℤ)}) 13).mp
      (Ideal.subset_span (Set.mem_singleton _))

lemma int_pow_mem {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}))
    {m : ℕ} {a : ℤ} (ha : (13 : ℤ)^m ∣ a) : z a ∈ v.asIdeal^m := by
  obtain ⟨d, rfl⟩ := ha
  simp only [z, map_mul, map_pow, map_ofNat]
  exact (v.asIdeal^m).mul_mem_right _ (Ideal.pow_mem_pow (thirteen_mem hv) m)

lemma int_mem {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}))
    {a : ℤ} (ha : (13 : ℤ) ∣ a) : z a ∈ v.asIdeal := by
  simpa only [pow_one] using (int_pow_mem hv (m := 1) (by simpa only [pow_one] using ha))

lemma cancel_pow {v : HeightOneSpectrum O} {x y : O} (m : ℕ)
    (hy : y ∉ v.asIdeal) (hxy : x * y ∈ v.asIdeal^m) : x ∈ v.asIdeal^m := by
  apply Ideal.dvd_span_singleton.mp
  have hY : ¬ v.asIdeal ∣ Ideal.span {y} := fun h => hy (Ideal.dvd_span_singleton.mp h)
  apply v.prime.pow_dvd_of_dvd_mul_right m hY
  rw [Ideal.span_singleton_mul_span_singleton]
  exact Ideal.dvd_span_singleton.mpr hxy

lemma eta_sub_four_mem : eta - 4 ∈ vOne.asIdeal := by
  have h : eta + 9 ∈ vOne.asIdeal := by
    rw [vOne_eq_span]
    exact Ideal.subset_span (by simp [Qone, aeval_def])
  convert vOne.asIdeal.sub_mem h (thirteen_mem liesOverOne) using 1 <;> ring

lemma etaQ_mem : eta^2 + 5 * eta + 5 ∈ vTwo.asIdeal := by
  rw [vTwo_eq_span]
  exact Ideal.subset_span (by simp [Qtwo, aeval_def])

lemma eta_sub_628_not_mem : eta - 628 ∉ vTwo.asIdeal := by
  intro h
  have h' : eta - 4 ∈ vTwo.asIdeal := by
    have h624 := int_mem liesOverTwo (a := 624) (by decide)
    norm_num only [z, map_ofNat] at h624
    convert vTwo.asIdeal.add_mem h h624 using 1 <;> ring
  have h41 : (41 : O) ∈ vTwo.asIdeal := by
    convert vTwo.asIdeal.sub_mem etaQ_mem
      (vTwo.asIdeal.mul_mem_right (eta+9) h') using 1 <;> ring
  exact int_not_mem liesOverTwo 41 (by decide) (by simpa only [z, map_ofNat] using h41)

lemma root_eta : eta^3 + eta^2 + z qB * eta + z qC = 0 := by
  apply RingOfIntegers.coe_injective (K := K28Cubic.K)
  change xi^3 + xi^2 + (qB : K28Cubic.K) * xi + qC = 0
  simpa only [qA, Int.cast_one, one_mul] using root_q_xi

/-- Lift `(X-4)` to `X-628` modulo thirteen cubed. Its value is a unit
at `vTwo`; cancel it at ideal depth 3 to isolate the other factor. -/
lemma etaQl_mem : eta^2 + 629 * eta + 1877 ∈ vTwo.asIdeal^3 := by
  have hb := int_pow_mem liesOverTwo (m := 3) (a := qB + 628*629 - 1877) (by decide)
  have hc := int_pow_mem liesOverTwo (m := 3) (a := qC + 628*1877) (by decide)
  apply cancel_pow 3 eta_sub_628_not_mem
  have he : (eta^2 + 629 * eta + 1877) * (eta - 628) =
      -(z (qB + 628*629 - 1877) * eta + z (qC + 628*1877)) := by
    simp only [z, map_add, map_sub, map_mul, map_ofNat]
    linear_combination root_eta
  rw [he]
  exact (vTwo.asIdeal^3).neg_mem
    ((vTwo.asIdeal^3).add_mem ((vTwo.asIdeal^3).mul_mem_right _ hb) hc)

lemma integralFactor_mul_D (a : ℤ) (n : ℕ) :
    integralFactor a n * z EtaD = z a * z (EtaD * K28Cubic.c1) -
      z ((n : ℤ) + 1) * (z (EtaD * K28Cubic.k + EtaC) + z EtaB * eta + eta^2) := by
  apply RingOfIntegers.coe_injective (K := K28Cubic.K)
  change (integralFactor a n : K28Cubic.K) * (EtaD : K28Cubic.K) =
    (a : K28Cubic.K) * ((EtaD * K28Cubic.c1 : ℤ) : K28Cubic.K) -
      (((n : ℤ) + 1 : ℤ) : K28Cubic.K) *
        (((EtaD * K28Cubic.k + EtaC : ℤ) : K28Cubic.K) + (EtaB : K28Cubic.K) * xi + xi^2)
  rw [coe_integralFactor_value]
  push_cast
  linear_combination -((n : K28Cubic.K) + 1) * eta_theta_identity

lemma D_not_mem {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)})) : z EtaD ∉ v.asIdeal :=
  int_not_mem hv EtaD (by decide)

/-- The actual degree-one residue of every original factor. -/
lemma one_row (a : ℤ) (n : ℕ) : integralFactor a n - z (3*((n : ℤ) + 1)) ∈ vOne.asIdeal := by
  rw [← pow_one vOne.asIdeal]
  apply cancel_pow 1 (D_not_mem liesOverOne)
  rw [pow_one, sub_mul, integralFactor_mul_D]
  have ha := int_mem liesOverOne (a := EtaD*K28Cubic.c1) (by decide)
  have hb := int_mem liesOverOne (a := EtaD*K28Cubic.k+EtaC+3*EtaD+4*EtaB+16) (by decide)
  have he : z (EtaD*K28Cubic.k+EtaC) + z EtaB * eta + eta^2 + 3*z EtaD =
      z (EtaD*K28Cubic.k+EtaC+3*EtaD+4*EtaB+16) + (eta-4)*(eta+z EtaB+4) := by
    simp only [z, map_add, map_mul, map_ofNat]
    ring
  have hs := vOne.asIdeal.add_mem hb
    (vOne.asIdeal.mul_mem_right (eta + z EtaB + 4) eta_sub_four_mem)
  rw [← he] at hs
  convert vOne.asIdeal.sub_mem (vOne.asIdeal.mul_mem_left (z a) ha)
    (vOne.asIdeal.mul_mem_left (z ((n : ℤ)+1)) hs) using 1 <;>
      simp only [z, map_mul, map_ofNat] <;> ring

/-- The degree-two factor is `13^2` times the stated digit modulo `vTwo^3`.
This belongs to the genuine quadratic place, not to a repeated theta root. -/
lemma two_row (a : ℤ) (n : ℕ) : integralFactor a n -
    (13 : O)^2 * (z (8*a + 2*((n : ℤ)+1)) + z (6*((n : ℤ)+1))*eta) ∈ vTwo.asIdeal^3 := by
  apply cancel_pow 3 (D_not_mem liesOverTwo)
  rw [sub_mul, integralFactor_mul_D]
  have ha := int_pow_mem liesOverTwo (m := 3)
    (a := EtaD*K28Cubic.c1 - 169*8*EtaD) (by decide)
  have hb := int_pow_mem liesOverTwo (m := 3)
    (a := EtaD*K28Cubic.k + EtaC - 1877 + 169*2*EtaD) (by decide)
  have hc := int_pow_mem liesOverTwo (m := 3) (a := EtaB - 629 + 169*6*EtaD) (by decide)
  have hs := (vTwo.asIdeal^3).add_mem
    ((vTwo.asIdeal^3).add_mem hb ((vTwo.asIdeal^3).mul_mem_right eta hc)) etaQl_mem
  convert (vTwo.asIdeal^3).sub_mem ((vTwo.asIdeal^3).mul_mem_left (z a) ha)
    ((vTwo.asIdeal^3).mul_mem_left (z ((n : ℤ)+1)) hs) using 1 <;>
      simp only [z, map_add, map_sub, map_mul, map_neg, map_ofNat] <;> ring

#print axioms etaQl_mem
#print axioms one_row
#print axioms two_row

end
end Elkies28.ThirteenLocalSquares
