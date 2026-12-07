import K28EvennessPrime29
import K28SmallRationalEnumeration
import K28LargeRamifiedDecompositions
import K28RepeatedRoots

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28Small48463.Simple
open Elkies28.K28Evenness Elkies28.K28RepeatedLiteral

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
  rw [Elkies28.K28Evenness.count_spanSingleton_list_prod v _ hne]
  simp only [List.map_map, Function.comp_def]


namespace Prime48463Root36551

noncomputable section


noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.ParityCertificate
open Elkies28.K28KummerWitnessData
open Elkies28.K28HenselBridge

local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

abbrev IntPoly := Polynomial ℤ
abbrev ModPoly := Polynomial (ZMod 48463)

lemma exponent_not_dvd : ¬ (48463 : ℕ) ∣ NumberField.RingOfIntegers.exponent theta :=
  Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent

def q : IntPoly := Polynomial.X - Polynomial.C 36551

lemma q_map : q.map (Int.castRingHom (ZMod 48463)) =
    Polynomial.X - Polynomial.C (36551 : ZMod 48463) := by
  rw [q, Polynomial.map_sub, map_X, map_C]
  norm_num

lemma hroot : (K28Cubic.h.map (Int.castRingHom (ZMod 48463))).IsRoot (36551 : ZMod 48463) := by
  simp [Polynomial.IsRoot, K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  decide

lemma q_mem : q.map (Int.castRingHom (ZMod 48463)) ∈
    NumberField.RingOfIntegers.monicFactorsMod theta 48463 := by
  rw [q, Polynomial.map_sub, map_X, map_C]
  convert linearFactor_mem_monicFactorsMod 48463 (36551 : ZMod 48463) hroot using 1
  norm_num

def v : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOverTheta 48463 exponent_not_dvd (q.map (Int.castRingHom (ZMod 48463))) q_mem

local instance : v.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 48463)), q_mem⟩
  change P.1.LiesOver _
  exact P.2.2

local instance : v.asIdeal.LiesOver (Ideal.span {((48463 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}))

lemma v_asIdeal : v.asIdeal = Ideal.span
    {(48463 : 𝓞 K28Cubic.K), aeval K28PrimeThree.theta q} := by
  exact primeOverTheta_asIdeal_eq_span 48463 exponent_not_dvd q q_mem

lemma hmap : K28Cubic.h.map (Int.castRingHom (ZMod 48463)) =
    Polynomial.X ^ 3 + (2940 : ModPoly) * Polynomial.X + 5823 := by
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  rw [show (Int.castRingHom (ZMod 48463)) K28Cubic.cubA = 2940 by
    change (K28Cubic.cubA : ZMod 48463) = 2940
    norm_num [K28Cubic.cubA]
    decide]
  rw [show (Int.castRingHom (ZMod 48463)) K28Cubic.cubC = 5823 by
    change (K28Cubic.cubC : ZMod 48463) = 5823
    norm_num [K28Cubic.cubC]
    decide]
  simp only [Polynomial.C_ofNat, Polynomial.C_0]

lemma hA : Int.castRingHom (ZMod 48463) K28Cubic.cubA = -3 * (5956 : ZMod 48463) ^ 2 := by
  change (K28Cubic.cubA : ZMod 48463) = _
  norm_num [K28Cubic.cubA]
  decide

lemma hC : Int.castRingHom (ZMod 48463) K28Cubic.cubC = 2 * (5956 : ZMod 48463) ^ 3 := by
  change (K28Cubic.cubC : ZMod 48463) = _
  norm_num [K28Cubic.cubC]
  decide

lemma hr : (3 : ZMod 48463) * (5956 : ZMod 48463) ≠ 0 := by decide

lemma v_ramification : v.asIdeal.ramificationIdx ℤ = 1 := by
  change ((((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 48463)), q_mem⟩).1 : Ideal (𝓞 K28Cubic.K))).ramificationIdx ℤ = 1
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    exponent_not_dvd q_mem, minpoly_theta]
  have hq : q.map (Int.castRingHom (ZMod 48463)) =
      Polynomial.X + Polynomial.C (2 * (5956 : ZMod 48463)) := by
    rw [q_map]
    have hcast : (36551 : ZMod 48463) = -(2 * (5956 : ZMod 48463)) := by decide
    rw [hcast]
    simp
  rw [hq, multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, Polynomial.C_neg, neg_neg] using
        (Polynomial.irreducible_X_sub_C (-(2 * (5956 : ZMod 48463))))),
    Elkies28.RepeatedFibre.normalized_hmap
      48463 5956 hA hC,
    (Polynomial.monic_X_add_C (2 * (5956 : ZMod 48463))).normalize_eq_self]
  have hne : (Polynomial.X + Polynomial.C 2 * Polynomial.C (5956 : ZMod 48463)) ≠
      Polynomial.X - Polynomial.C (5956 : ZMod 48463) := by
    intro heq
    have h0 := congrArg (fun f : (ZMod 48463)[X] => f.coeff 0) heq
    simp at h0
    apply hr
    linear_combination h0
  simp [Elkies28.K28RepeatedRoots.repeatedFactors, hne]

lemma theta_sub_root_mem : K28PrimeThree.theta - algebraMap ℤ (𝓞 K28Cubic.K) 36551 ∈
    v.asIdeal := by
  rw [v_asIdeal]
  have hm : aeval K28PrimeThree.theta q ∈ Ideal.span
      {(48463 : 𝓞 K28Cubic.K), aeval K28PrimeThree.theta q} :=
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

lemma derivative_not_mem (r : ℤ) (h : ¬(48463 : ℤ) ∣ K28Cubic.h.derivative.eval r) :
    aeval (algebraMap ℤ (𝓞 K28Cubic.K) r) K28Cubic.h.derivative ∉ v.asIdeal := by
  intro hm
  have hm' : algebraMap ℤ (𝓞 K28Cubic.K) (K28Cubic.h.derivative.eval r) ∈
      v.asIdeal := by
    simpa [aeval_def, Polynomial.eval_map] using hm
  have hd := int_pow_dvd_of_map_mem_pow v 48463 (K28Cubic.h.derivative.eval r) 1
    v_ramification (by simpa using hm')
  exact h (by simpa using hd)

lemma integralFactor_count_eq (a : ℤ) (nf : ℕ) (r : ℤ) (e N : ℕ)
    (hr : (48463 : ℤ) ∣ r - 36551) (hN : (48463 : ℤ) ^ N ∣ K28Cubic.h.eval r)
    (heN : e < N)
    (hc : (48463 : ℤ) ^ e ∣ (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) +
      (-((nf : ℤ) + 1)) * r)
    (hnc : ¬(48463 : ℤ) ^ (e + 1) ∣
      (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) + (-((nf : ℤ) + 1)) * r)
    (hder : ¬(48463 : ℤ) ∣ K28Cubic.h.derivative.eval r) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor a nf))) = (e : ℤ) := by
  rw [integralFactor_eq_linear]
  apply k28_count_spanSingleton_linear_eq_natCast_of_int_pow_dvd
    v 48463 (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) (-((nf : ℤ) + 1)) r 36551 e N
    v_ramification theta_sub_root_mem (derivative_not_mem r hder)
  all_goals assumption

lemma linear_not_mem_of_not_int_dvd (a b : ℤ) (h : ¬(48463 : ℤ) ∣ a + b * 36551) :
    algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta ∉
      v.asIdeal := by
  intro hmem
  have hb : algebraMap ℤ (𝓞 K28Cubic.K) b *
      (theta - algebraMap ℤ (𝓞 K28Cubic.K) 36551) ∈ v.asIdeal :=
    Ideal.mul_mem_left _ _ theta_sub_root_mem
  have hc : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 36551) ∈ v.asIdeal := by
    have heq : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 36551) =
        (algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta) -
          algebraMap ℤ (𝓞 K28Cubic.K) b *
            (theta - algebraMap ℤ (𝓞 K28Cubic.K) 36551) := by
      simp only [map_add, map_mul]
      ring
    rw [heq]
    exact v.asIdeal.sub_mem hmem hb
  have hd := int_pow_dvd_of_map_mem_pow v 48463 (a + b * 36551) 1 v_ramification
    (by simpa using hc)
  exact h (by simpa using hd)

lemma integralFactor_count_zero (a : ℤ) (n : ℕ)
    (h : ¬(48463 : ℤ) ∣ (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
      (-((n : ℤ) + 1)) * 36551) :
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
  rw [Elkies28.K28Evenness.count_spanSingleton_list_prod v _ hne]
  simp only [List.map_map, Function.comp_def]


open Elkies28.LargeRamifiedFactorCover Elkies28.K28ActualKummerCharacter
open Elkies28.K28SmallRamifiedScout Elkies28.K28Evenness
open Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

lemma prime_mem : v.asIdeal ∈ (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
  let Q := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 48463)), q_mem⟩
  change Q.1 ∈ (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K)
  exact Q.2

theorem ofK28_v_under : (ofK28 v).under (𝓞 ℚ) = place 48463 (by norm_num) := by
  apply ofK28_under_place
  exact prime_mem

theorem v_mem_smallKPlaces : v ∈ smallKPlaces := by
  apply (mem_smallKPlaces_iff_natGenerator_under v).2
  rw [ofK28_v_under, natGenerator_place]
  norm_num

/-- Decidable selection of precisely the factors that can meet this prime. -/
def selected (x : ℤ × ℕ) : Bool :=
  decide ((48463 : ℤ) ∣
    (x.1 * K28Cubic.c1 - ((x.2 : ℤ) + 1) * K28Cubic.k) +
      (-((x.2 : ℤ) + 1)) * 36551)

/-- All factors rejected by `selected` have count zero, so filtering does not
change the valuation count of the whole product. -/
theorem count_integralProduct_filter (data : List (ℤ × ℕ)) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct data))) =
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
          (integralProduct (data.filter selected)))) := by
  induction data with
  | nil => rfl
  | cons x xs ih =>
    simp only [count_integralProduct, List.map_cons, List.sum_cons] at ih
    by_cases hx : selected x = true
    · simp only [List.filter_cons, hx, if_pos, count_integralProduct,
        List.map_cons, List.sum_cons]
      rw [ih]
    · have hxfalse : selected x = false := Bool.eq_false_iff.mpr hx
      have hz : FractionalIdeal.count K28Cubic.K v
          (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
            (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor x.1 x.2))) = 0 := by
        apply integralFactor_count_zero
        exact of_decide_eq_false hxfalse
      simp only [List.filter_cons, hxfalse, Bool.false_eq_true, ↓reduceIte,
        count_integralProduct, List.map_cons, List.sum_cons, hz, zero_add]
      exact ih

#print axioms v_mem_smallKPlaces

end


end

end Prime48463Root36551
end
end Simple
end K28Small48463
end Elkies28
