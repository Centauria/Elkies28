import K28EvennessPrime29
import K28SmallResidueEleven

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

namespace Prime11Root1

/-- The degree-one maximal-order prime over eleven; no theta-index assumption. -/
def v : HeightOneSpectrum (𝓞 K28Cubic.K) := Eleven.vOne

local instance : v.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) :=
  Eleven.primeOne.2.2

local instance : v.asIdeal.LiesOver (Ideal.span {((11 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}))

lemma v_asIdeal : v.asIdeal = Ideal.span
    {(11 : 𝓞 K28Cubic.K), aeval Elkies28.K28EtaGenerator.eta Eleven.Qone} :=
  Eleven.vOne_eq_span

lemma v_ramification : v.asIdeal.ramificationIdx ℤ = 1 :=
  Eleven.vOne_ramification

/-- The norm of theta-1, computed on the canonical power basis. -/
lemma norm_theta_sub_one : Algebra.norm ℤ (theta - 1) =
    -1 - K28Cubic.cubA - K28Cubic.cubC := by
  rw [Algebra.norm_eq_iff ℤ (Sₘ := K28Cubic.K) (Rₘ := ℚ) le_rfl]
  change Algebra.norm ℚ ((theta : K28Cubic.K) - 1) =
    ((-1 - K28Cubic.cubA - K28Cubic.cubC : ℤ) : ℚ)
  rw [Algebra.norm_eq_matrix_det cubicBasis]
  have hmul0 : ((theta : K28Cubic.K) - 1) * cubicBasis 0 =
      (-1 : ℚ) • cubicBasis 0 + (1 : ℚ) • cubicBasis 1 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
    ring
  have hmul1 : ((theta : K28Cubic.K) - 1) * cubicBasis 1 =
      (-1 : ℚ) • cubicBasis 1 + (1 : ℚ) • cubicBasis 2 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
    ring
  have hmul2 : ((theta : K28Cubic.K) - 1) * cubicBasis 2 =
      (-K28Cubic.cubC : ℚ) • cubicBasis 0 +
        (-K28Cubic.cubA : ℚ) • cubicBasis 1 + (-1 : ℚ) • cubicBasis 2 := by
    simp [cubicBasis_apply, theta_coe, Algebra.smul_def]
    linear_combination root_cubic
  have hmatrix : Algebra.leftMulMatrix cubicBasis ((theta : K28Cubic.K) - 1) =
      !![(-1 : ℚ), 0, -K28Cubic.cubC;
        1, -1, -K28Cubic.cubA;
        0, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.leftMulMatrix_eq_repr_mul, theta_coe] at hmul0 hmul1 hmul2 ⊢
    all_goals simp [hmul0, hmul1, hmul2]
  rw [hmatrix, Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', Matrix.of_apply]
  push_cast
  ring

lemma theta_sub_one_mem : theta - algebraMap ℤ (𝓞 K28Cubic.K) 1 ∈ v.asIdeal := by
  obtain ⟨P, hmax, hmem, hdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (p := 11) (by norm_num)
      (Ideal.span {theta - 1}) (by
        simp only [Ideal.absNorm_span_singleton, norm_theta_sub_one]
        norm_num [K28Cubic.cubA, K28Cubic.cubC])
  have hP : P ∈ (Ideal.span {(11 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨hmax.isPrime, ⟨hmem.symm⟩⟩
  have hθ : theta - algebraMap ℤ (𝓞 K28Cubic.K) 1 ∈ P := by
    simpa using Ideal.dvd_span_singleton.mp hdvd
  rw [Eleven.primesOverEleven_eq_pair] at hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl
  · exact hθ
  · exfalso
    letI : Eleven.vTwo.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) :=
      Eleven.primeTwo.2.2
    have hθv : theta - algebraMap ℤ (𝓞 K28Cubic.K) 1 ∈ Eleven.vTwo.asIdeal := hθ
    have hdiv := Ideal.absNorm_dvd_norm_of_mem hθv
    have hnorm : Eleven.vTwo.asIdeal.absNorm = 121 := by
      rw [← Ideal.natAbs_pow_inertiaDeg (11 : ℤ), Eleven.vTwo_inertia]
      norm_num
    rw [hnorm, show algebraMap ℤ (𝓞 K28Cubic.K) (1 : ℤ) = 1 by simp,
      norm_theta_sub_one] at hdiv
    norm_num [K28Cubic.cubA, K28Cubic.cubC] at hdiv

lemma integralFactor_eq_linear (a : ℤ) (n : ℕ) :
    integralFactor a n =
      algebraMap ℤ (𝓞 K28Cubic.K) (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((n : ℤ) + 1)) * theta := by
  apply NumberField.RingOfIntegers.coe_injective
  change (integralFactor a n : K28Cubic.K) =
    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K)
      (algebraMap ℤ (𝓞 K28Cubic.K) (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((n : ℤ) + 1)) * theta)
  rw [coe_integralFactor_value]
  simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K28Cubic.K) K28Cubic.K,
    algebraMap_int_eq, eq_intCast, map_intCast, theta_coe]
  push_cast
  ring

lemma derivative_not_mem (r : ℤ) (h : ¬(11 : ℤ) ∣ K28Cubic.h.derivative.eval r) :
    aeval (algebraMap ℤ (𝓞 K28Cubic.K) r) K28Cubic.h.derivative ∉ v.asIdeal := by
  intro hm
  have hm' : algebraMap ℤ (𝓞 K28Cubic.K) (K28Cubic.h.derivative.eval r) ∈
      v.asIdeal := by
    simpa [aeval_def, Polynomial.eval_map] using hm
  have hd := int_pow_dvd_of_map_mem_pow v 11 (K28Cubic.h.derivative.eval r) 1
    v_ramification (by simpa using hm')
  exact h (by simpa using hd)

lemma integralFactor_count_eq (a : ℤ) (nf : ℕ) (r : ℤ) (e N : ℕ)
    (hr : (11 : ℤ) ∣ r - 1) (hN : (11 : ℤ) ^ N ∣ K28Cubic.h.eval r)
    (heN : e < N)
    (hc : (11 : ℤ) ^ e ∣ (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) +
      (-((nf : ℤ) + 1)) * r)
    (hnc : ¬(11 : ℤ) ^ (e + 1) ∣
      (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) + (-((nf : ℤ) + 1)) * r)
    (hder : ¬(11 : ℤ) ∣ K28Cubic.h.derivative.eval r) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor a nf))) = (e : ℤ) := by
  rw [integralFactor_eq_linear]
  apply k28_count_spanSingleton_linear_eq_natCast_of_int_pow_dvd
    v 11 (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) (-((nf : ℤ) + 1)) r 1 e N
    v_ramification theta_sub_one_mem (derivative_not_mem r hder)
  all_goals assumption

lemma linear_not_mem_of_not_int_dvd (a b : ℤ) (h : ¬(11 : ℤ) ∣ a + b * 1) :
    algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta ∉
      v.asIdeal := by
  intro hmem
  have hb : algebraMap ℤ (𝓞 K28Cubic.K) b *
      (theta - algebraMap ℤ (𝓞 K28Cubic.K) 1) ∈ v.asIdeal :=
    Ideal.mul_mem_left _ _ theta_sub_one_mem
  have hc : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 1) ∈ v.asIdeal := by
    have heq : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 1) =
        (algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta) -
          algebraMap ℤ (𝓞 K28Cubic.K) b *
            (theta - algebraMap ℤ (𝓞 K28Cubic.K) 1) := by
      simp only [map_add, map_mul]
      ring
    rw [heq]
    exact v.asIdeal.sub_mem hmem hb
  have hd := int_pow_dvd_of_map_mem_pow v 11 (a + b * 1) 1 v_ramification
    (by simpa using hc)
  exact h (by simpa using hd)

lemma integralFactor_count_zero (a : ℤ) (n : ℕ)
    (h : ¬(11 : ℤ) ∣ (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
      (-((n : ℤ) + 1)) * 1) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor a n))) = 0 := by
  rw [integralFactor_eq_linear]
  apply FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem
  exact linear_not_mem_of_not_int_dvd _ _ h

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

end Prime11Root1
end
end Elkies28.K28Evenness
