import K28EvennessPrime29

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28Evenness

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.K28KummerWitnessData


lemma integralProduct_flatten (chunks : List (List (ℤ × ℕ))) :
    integralProduct chunks.flatten = (chunks.map integralProduct).prod := by
  induction chunks with
  | nil => simp [integralProduct]
  | cons c cs ih =>
    simpa only [List.flatten_cons, integralProduct, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons] using congrArg (fun x => integralProduct c * x) ih

lemma count_integralProduct_flatten (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (chunks : List (List (ℤ × ℕ))) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chunks.flatten))) =
      (chunks.map fun data => FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
          (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct data)))).sum := by
  rw [integralProduct_flatten]
  have hne : ∀ x ∈ chunks.map integralProduct, x ≠ 0 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact integralProduct_ne_zero y
  rw [count_spanSingleton_list_prod v _ hne]
  simp only [List.map_map, Function.comp_def]


namespace Prime3Root2

noncomputable section


noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.ParityCertificate
open Elkies28.K28KummerWitnessData
open Elkies28.K28HenselBridge

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

abbrev IntPoly := Polynomial ℤ
abbrev ModPoly := Polynomial (ZMod 3)

lemma exponent_not_dvd : ¬ (3 : ℕ) ∣ NumberField.RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

def q : IntPoly := Polynomial.X - Polynomial.C 2

lemma q_map : q.map (Int.castRingHom (ZMod 3)) =
    Polynomial.X - Polynomial.C (2 : ZMod 3) := by
  rw [q, Polynomial.map_sub, map_X, map_C]
  norm_num

lemma hroot : (K28Cubic.h.map (Int.castRingHom (ZMod 3))).IsRoot (2 : ZMod 3) := by
  simp [Polynomial.IsRoot, K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  decide

lemma q_mem : q.map (Int.castRingHom (ZMod 3)) ∈
    NumberField.RingOfIntegers.monicFactorsMod theta 3 := by
  rw [q, Polynomial.map_sub, map_X, map_C]
  convert linearFactor_mem_monicFactorsMod 3 (2 : ZMod 3) hroot using 1
  norm_num

def v : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOverTheta 3 exponent_not_dvd (q.map (Int.castRingHom (ZMod 3))) q_mem

local instance : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 3)), q_mem⟩
  change P.1.LiesOver _
  exact P.2.2

local instance : v.asIdeal.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}))

lemma v_asIdeal : v.asIdeal = Ideal.span
    {(3 : 𝓞 K28Cubic.K), aeval K28PrimeThree.theta q} := by
  exact primeOverTheta_asIdeal_eq_span 3 exponent_not_dvd q q_mem

lemma hmap : K28Cubic.h.map (Int.castRingHom (ZMod 3)) =
    Polynomial.X ^ 3 + (2 : ModPoly) * Polynomial.X + 0 := by
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  rw [show (Int.castRingHom (ZMod 3)) K28Cubic.cubA = 2 by
    change (K28Cubic.cubA : ZMod 3) = 2
    norm_num [K28Cubic.cubA]
    decide]
  rw [show (Int.castRingHom (ZMod 3)) K28Cubic.cubC = 0 by
    change (K28Cubic.cubC : ZMod 3) = 0
    norm_num [K28Cubic.cubC]
    decide]
  simp only [Polynomial.C_ofNat, Polynomial.C_0]

lemma hmap_separable : (K28Cubic.h.map (Int.castRingHom (ZMod 3))).Separable := by
  have h3 : (3 : ModPoly) = 0 := by
    have h : (3 : ZMod 3) = 0 := by decide
    have hp := congrArg (Polynomial.C : ZMod 3 → ModPoly) h
    simpa only [Polynomial.C_ofNat, Polynomial.C_0] using hp
  rw [hmap]
  refine ⟨(0 : ModPoly),
    (2 : ModPoly), ?_⟩
  simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]
  simp only [Polynomial.C_ofNat]
  ring_nf
  linear_combination (1 + 2 * Polynomial.X ^ 2) * h3

lemma v_ramification : v.asIdeal.ramificationIdx ℤ = 1 := by
  change ((((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 3)), q_mem⟩).1 : Ideal (𝓞 K28Cubic.K))).ramificationIdx ℤ = 1
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    exponent_not_dvd q_mem, minpoly_theta]
  have hzero : K28Cubic.h.map (Int.castRingHom (ZMod 3)) ≠ 0 :=
    (K28Cubic.h_monic.map (Int.castRingHom (ZMod 3))).ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors
      (K28Cubic.h.map (Int.castRingHom (ZMod 3)))).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hzero).mp
      hmap_separable.squarefree
  rw [q_map, multiplicity_eq_count_normalizedFactors
    (Polynomial.irreducible_X_sub_C (2 : ZMod 3)),
    (Polynomial.monic_X_sub_C (2 : ZMod 3)).normalize_eq_self]
  apply Multiset.count_eq_one_of_mem hnodup
  rw [Polynomial.mem_normalizedFactors_iff hzero]
  exact ⟨Polynomial.irreducible_X_sub_C _, Polynomial.monic_X_sub_C _,
    Polynomial.dvd_iff_isRoot.mpr hroot⟩

lemma theta_sub_nine_mem : K28PrimeThree.theta - algebraMap ℤ (𝓞 K28Cubic.K) 2 ∈
    v.asIdeal := by
  rw [v_asIdeal]
  have hm : aeval K28PrimeThree.theta q ∈ Ideal.span
      {(3 : 𝓞 K28Cubic.K), aeval K28PrimeThree.theta q} :=
    Ideal.subset_span (by simp)
  simpa only [q, map_sub, aeval_X, aeval_C] using hm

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

lemma derivative_not_mem (r : ℤ) (h : ¬(3 : ℤ) ∣ K28Cubic.h.derivative.eval r) :
    aeval (algebraMap ℤ (𝓞 K28Cubic.K) r) K28Cubic.h.derivative ∉ v.asIdeal := by
  intro hm
  have hm' : algebraMap ℤ (𝓞 K28Cubic.K) (K28Cubic.h.derivative.eval r) ∈
      v.asIdeal := by
    simpa [aeval_def, Polynomial.eval_map] using hm
  have hd := int_pow_dvd_of_map_mem_pow v 3 (K28Cubic.h.derivative.eval r) 1
    v_ramification (by simpa using hm')
  exact h (by simpa using hd)

lemma integralFactor_count_eq (a : ℤ) (nf : ℕ) (r : ℤ) (e N : ℕ)
    (hr : (3 : ℤ) ∣ r - 2) (hN : (3 : ℤ) ^ N ∣ K28Cubic.h.eval r)
    (heN : e < N)
    (hc : (3 : ℤ) ^ e ∣ (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) +
      (-((nf : ℤ) + 1)) * r)
    (hnc : ¬(3 : ℤ) ^ (e + 1) ∣
      (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) + (-((nf : ℤ) + 1)) * r)
    (hder : ¬(3 : ℤ) ∣ K28Cubic.h.derivative.eval r) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor a nf))) = (e : ℤ) := by
  rw [integralFactor_eq_linear]
  apply k28_count_spanSingleton_linear_eq_natCast_of_int_pow_dvd
    v 3 (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) (-((nf : ℤ) + 1)) r 2 e N
    v_ramification theta_sub_nine_mem (derivative_not_mem r hder)
  all_goals assumption

lemma linear_not_mem_of_not_int_dvd (a b : ℤ) (h : ¬(3 : ℤ) ∣ a + b * 2) :
    algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta ∉
      v.asIdeal := by
  intro hmem
  have hb : algebraMap ℤ (𝓞 K28Cubic.K) b *
      (theta - algebraMap ℤ (𝓞 K28Cubic.K) 2) ∈ v.asIdeal :=
    Ideal.mul_mem_left _ _ theta_sub_nine_mem
  have hc : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 2) ∈ v.asIdeal := by
    have heq : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 2) =
        (algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta) -
          algebraMap ℤ (𝓞 K28Cubic.K) b *
            (theta - algebraMap ℤ (𝓞 K28Cubic.K) 2) := by
      simp only [map_add, map_mul]
      ring
    rw [heq]
    exact v.asIdeal.sub_mem hmem hb
  have hd := int_pow_dvd_of_map_mem_pow v 3 (a + b * 2) 1 v_ramification
    (by simpa using hc)
  exact h (by simpa using hd)

lemma integralFactor_count_zero (a : ℤ) (n : ℕ)
    (h : ¬(3 : ℤ) ∣ (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
      (-((n : ℤ) + 1)) * 2) :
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

end


end

end Prime3Root2
end
end Elkies28.K28Evenness
