import K28EvennessPrime11Root1

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28Evenness

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.ParityCertificate
open Elkies28.K28KummerWitnessData
open Elkies28.K28HenselBridge
open Elkies28.K28SmallResidueTwo

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

namespace Prime11Two

/-- The degree-two maximal-order prime above eleven. -/
def v : HeightOneSpectrum (𝓞 K28Cubic.K) := Eleven.vTwo

local instance : v.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) :=
  Eleven.primeTwo.2.2

lemma v_asIdeal : v.asIdeal = Ideal.span
    {(11 : 𝓞 K28Cubic.K), aeval Elkies28.K28EtaGenerator.eta Eleven.Qtwo} :=
  Eleven.vTwo_eq_span

lemma v_absNorm : v.asIdeal.absNorm = 121 := by
  letI : Eleven.vTwo.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) :=
    Eleven.primeTwo.2.2
  change Eleven.vTwo.asIdeal.absNorm = 121
  rw [← Ideal.natAbs_pow_inertiaDeg (11 : ℤ), Eleven.vTwo_inertia]
  norm_num

/-- Norm of an integral linear polynomial in theta, on the canonical basis. -/
lemma norm_linear (c b : ℤ) :
    Algebra.norm ℤ (algebraMap ℤ (𝓞 K28Cubic.K) c +
      algebraMap ℤ (𝓞 K28Cubic.K) b * theta) =
      c^3 + K28Cubic.cubA * c * b^2 - K28Cubic.cubC * b^3 := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ (((algebraMap ℤ (𝓞 K28Cubic.K) c +
      algebraMap ℤ (𝓞 K28Cubic.K) b * theta : 𝓞 K28Cubic.K) : K28Cubic.K)) =
    ((c^3 + K28Cubic.cubA * c * b^2 - K28Cubic.cubC * b^3 : ℤ) : ℚ)
  rw [Algebra.norm_eq_matrix_det cubicBasis]
  have hmul0 : (((algebraMap ℤ (𝓞 K28Cubic.K) c +
      algebraMap ℤ (𝓞 K28Cubic.K) b * theta : 𝓞 K28Cubic.K) : K28Cubic.K)) * cubicBasis 0 =
      (c : ℚ) • cubicBasis 0 + (b : ℚ) • cubicBasis 1 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
  have hmul1 : (((algebraMap ℤ (𝓞 K28Cubic.K) c +
      algebraMap ℤ (𝓞 K28Cubic.K) b * theta : 𝓞 K28Cubic.K) : K28Cubic.K)) * cubicBasis 1 =
      (c : ℚ) • cubicBasis 1 + (b : ℚ) • cubicBasis 2 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
    ring
  have hθ3 : (AdjoinRoot.root K28Cubic.hQ)^3 =
      -(K28Cubic.cubC : K28Cubic.K) -
        (K28Cubic.cubA : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ := by
    linear_combination root_cubic
  have hmul2 : (((algebraMap ℤ (𝓞 K28Cubic.K) c +
      algebraMap ℤ (𝓞 K28Cubic.K) b * theta : 𝓞 K28Cubic.K) : K28Cubic.K)) * cubicBasis 2 =
      (-(b : ℚ) * K28Cubic.cubC) • cubicBasis 0 +
        (-(b : ℚ) * K28Cubic.cubA) • cubicBasis 1 + (c : ℚ) • cubicBasis 2 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
    ring_nf
    rw [hθ3]
    ring
  have hmatrix : Algebra.leftMulMatrix cubicBasis
      (((algebraMap ℤ (𝓞 K28Cubic.K) c +
        algebraMap ℤ (𝓞 K28Cubic.K) b * theta : 𝓞 K28Cubic.K) : K28Cubic.K)) =
      !![(c : ℚ), 0, -(b : ℚ) * K28Cubic.cubC;
        (b : ℚ), (c : ℚ), -(b : ℚ) * K28Cubic.cubA;
        0, (b : ℚ), (c : ℚ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.leftMulMatrix_eq_repr_mul, theta_coe] at hmul0 hmul1 hmul2 ⊢
    all_goals simp [hmul0, hmul1, hmul2]
  rw [hmatrix, Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply]
  push_cast
  ring

lemma integralFactor_not_mem_of_norm_not_dvd (a : ℤ) (n : ℕ)
    (hnorm : ¬ (11 : ℤ) ∣ Algebra.norm ℤ (integralFactor a n)) :
    integralFactor a n ∉ v.asIdeal := by
  intro hm
  have hd := Ideal.absNorm_dvd_norm_of_mem hm
  rw [v_absNorm] at hd
  have hd' : (121 : ℤ) ∣ Algebra.norm ℤ (integralFactor a n) := by
    exact_mod_cast hd
  exact hnorm (dvd_trans (by norm_num : (11 : ℤ) ∣ 121) hd')

lemma integralFactor_count_zero_of_norm_not_dvd (a : ℤ) (n : ℕ)
    (hnorm : ¬ (11 : ℤ) ∣ Algebra.norm ℤ (integralFactor a n)) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor a n))) = 0 := by
  apply FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem
  exact integralFactor_not_mem_of_norm_not_dvd a n hnorm

/-- A linear integral factor with no vOne component and exact 11-adic norm
valuation two has multiplicity one at the degree-two prime vTwo.  This uses
only the genuine maximal-order prime pair and ideal norms, not a theta root. -/
lemma integralFactor_count_eq_one_of_norm_val_two (a : ℤ) (n : ℕ)
    (hroot : ¬(11 : ℤ) ∣ (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
      (-((n : ℤ) + 1)) * 1)
    (hnorm : (11 : ℤ) ∣ Algebra.norm ℤ (integralFactor a n))
    (hnorm3 : ¬(11 : ℤ)^3 ∣ Algebra.norm ℤ (integralFactor a n)) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor a n))) = 1 := by
  let x : 𝓞 K28Cubic.K := integralFactor a n
  have hx : x ≠ 0 := integralFactor_ne_zero a n
  have hI : (Ideal.span {x} : Ideal (𝓞 K28Cubic.K)) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hx
  have hvOne : x ∉ Prime11Root1.v.asIdeal := by
    rw [show x = integralFactor a n by rfl, Prime11Root1.integralFactor_eq_linear]
    exact Prime11Root1.linear_not_mem_of_not_int_dvd _ _ hroot
  have hxv : x ∈ v.asIdeal := by
    obtain ⟨P, hmax, hunder, hdvd⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (p := 11) (by norm_num)
        (Ideal.span {x}) (by
          simp only [Ideal.absNorm_span_singleton]
          exact Int.natAbs_dvd_natAbs.mpr hnorm)
    have hP : P ∈ (Ideal.span {(11 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
      ⟨hmax.isPrime, ⟨hunder.symm⟩⟩
    have hxP : x ∈ P := by simpa using Ideal.dvd_span_singleton.mp hdvd
    rw [Eleven.primesOverEleven_eq_pair] at hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact (hvOne hxP).elim
    · exact hxP
  have hdvd1 : v.asIdeal ^ 1 ∣ Ideal.span {x} := by
    simpa using Ideal.dvd_span_singleton.mpr hxv
  have hndvd2 : ¬v.asIdeal ^ 2 ∣ Ideal.span {x} := by
    intro hdvd
    have hnorm' := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
    rw [map_pow, v_absNorm, Ideal.absNorm_span_singleton] at hnorm'
    have hnorm'' : (121 : ℤ)^2 ∣ Algebra.norm ℤ x := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa using hnorm'
    exact hnorm3 (dvd_trans (by norm_num : (11 : ℤ)^3 ∣ 121^2) hnorm'')
  have hc1 : 1 ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors :=
    (HeightOneSpectrum.le_count_associates_iff_le_pow v hI 1).2
      (Ideal.dvd_iff_le.mp hdvd1)
  have hc2 : ¬2 ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors := by
    intro hc
    exact hndvd2 (Ideal.dvd_iff_le.mpr
      ((HeightOneSpectrum.le_count_associates_iff_le_pow v hI 2).1 hc))
  have hc : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors = 1 := by
    omega
  change FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K x)) = 1
  rw [← FractionalIdeal.coeIdeal_span_singleton (S := (𝓞 K28Cubic.K)⁰)
    (P := K28Cubic.K) x, FractionalIdeal.count_coeIdeal K28Cubic.K v hI, hc]
  norm_num

lemma count_integralProduct (data : List (ℤ × ℕ)) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct data))) =
      (data.map fun x => FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
          (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor x.1 x.2)))).sum := by
  unfold integralProduct
  have hne : ∀ x ∈ data.map (fun x => integralFactor x.1 x.2), x ≠ 0 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact integralFactor_ne_zero y.1 y.2
  rw [count_spanSingleton_list_prod v _ hne]
  simp only [List.map_map, Function.comp_def]

end Prime11Two

end

end Elkies28.K28Evenness
