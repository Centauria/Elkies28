import K28KummerWitnessData
import K28HenselBridge

/-!
Verified ordinary-prime even-valuation infrastructure.  Everything here is
checked directly against the actual K28 relation-factor data.
-/

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28Evenness

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.K28KummerWitness
open Elkies28.K28KummerWitnessData
open Elkies28.ParityCertificate

/-- For a nonzero algebraic integer, evenness of the requested valuation log is
exactly evenness of its principal-ideal count. -/
theorem even_log_valuation_coe_iff_even_count
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (x : 𝓞 K28Cubic.K) (hx : x ≠ 0) :
    Even (WithZero.log (v.valuation K28Cubic.K (x : K28Cubic.K))) ↔
      Even (FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
          (algebraMap (𝓞 K28Cubic.K) K28Cubic.K x))) := by
  let u : K28Cubic.Kˣ := Units.mk0 (x : K28Cubic.K)
    (by
      intro h
      apply hx
      apply IsFractionRing.injective (𝓞 K28Cubic.K) K28Cubic.K
      simpa using h)
  have hc := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation
    K28Cubic.K v u
  have hspan : (toPrincipalIdeal (𝓞 K28Cubic.K) K28Cubic.K u :
      FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) =
      FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K x) := by
    rw [coe_toPrincipalIdeal]
    rfl
  rw [hspan] at hc
  rw [show (v.valuation K28Cubic.K (x : K28Cubic.K)) =
    v.valuation K28Cubic.K (u : K28Cubic.K) from rfl]
  rw [show FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K x)) =
    -WithZero.log (v.valuation K28Cubic.K (u : K28Cubic.K)) from hc]
  exact ⟨fun ⟨k, hk⟩ => ⟨-k, by rw [hk]; ring⟩,
    fun ⟨k, hk⟩ => ⟨-k, by
      calc
        ((v.valuation K28Cubic.K) (u : K28Cubic.K)).log =
            -(-((v.valuation K28Cubic.K) (u : K28Cubic.K)).log) := by simp
        _ = -(k + k) := by rw [hk]
        _ = -k + -k := by ring⟩⟩

/-- Count of an explicitly listed product is the sum of the factor counts. -/
theorem count_spanSingleton_list_prod
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (xs : List (𝓞 K28Cubic.K))
    (hx : ∀ x ∈ xs, x ≠ 0) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K xs.prod)) =
      (xs.map fun x => FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
          (algebraMap (𝓞 K28Cubic.K) K28Cubic.K x))).sum := by
  induction xs with
  | nil => simp [FractionalIdeal.count_one]
  | cons x xs ih =>
      have hx0 : x ≠ 0 := hx x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ 0 := fun y hy => hx y (by simp [hy])
      have hprod : xs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hxs 0 h0 rfl)
      have hx0' : algebraMap (𝓞 K28Cubic.K) K28Cubic.K x ≠ 0 := by
        intro h
        apply hx0
        apply IsFractionRing.injective (𝓞 K28Cubic.K) K28Cubic.K
        simpa using h
      have hprod' : algebraMap (𝓞 K28Cubic.K) K28Cubic.K xs.prod ≠ 0 := by
        intro h
        apply hprod
        apply IsFractionRing.injective (𝓞 K28Cubic.K) K28Cubic.K
        simpa using h
      simp only [List.prod_cons, map_mul]
      rw [FractionalIdeal.count_mul K28Cubic.K v
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0')
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hprod'), ih hxs]
      simp

/-- The full even-valuation goal for an actual integral product reduces to
parity of the sum of its factor counts, prime by prime. -/
theorem even_log_integralProduct_of_even_count_sum
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (data : List (ℤ × ℕ))
    (hsum : Even ((data.map fun x => FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
          (integralFactor x.1 x.2)))).sum)) :
    Even (WithZero.log (v.valuation K28Cubic.K
      ((integralProduct data : 𝓞 K28Cubic.K) : K28Cubic.K))) := by
  apply (even_log_valuation_coe_iff_even_count v _ (integralProduct_ne_zero data)).2
  rw [integralProduct, count_spanSingleton_list_prod]
  · simpa only [List.map_map, Function.comp_def] using hsum
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact integralFactor_ne_zero y.1 y.2

end

namespace Demo29

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.ParityCertificate
open Elkies28.K28KummerWitnessData
open Elkies28.K28HenselBridge

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

abbrev IntPoly := Polynomial ℤ
abbrev ModPoly := Polynomial (ZMod 29)

lemma exponent_not_dvd : ¬ (29 : ℕ) ∣ NumberField.RingOfIntegers.exponent theta := by
  intro h
  have h' := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at h'
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at h'

def q : IntPoly := Polynomial.X - Polynomial.C 9

lemma q_map : q.map (Int.castRingHom (ZMod 29)) =
    Polynomial.X - Polynomial.C (9 : ZMod 29) := by
  rw [q, Polynomial.map_sub, map_X, map_C]
  norm_num

lemma hroot : (K28Cubic.h.map (Int.castRingHom (ZMod 29))).IsRoot (9 : ZMod 29) := by
  simp [Polynomial.IsRoot, K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  decide

lemma q_mem : q.map (Int.castRingHom (ZMod 29)) ∈
    NumberField.RingOfIntegers.monicFactorsMod theta 29 := by
  rw [q, Polynomial.map_sub, map_X, map_C]
  convert linearFactor_mem_monicFactorsMod 29 (9 : ZMod 29) hroot using 1
  norm_num

def v : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOverTheta 29 exponent_not_dvd (q.map (Int.castRingHom (ZMod 29))) q_mem

local instance : v.asIdeal.LiesOver (Ideal.span {(29 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 29)), q_mem⟩
  change P.1.LiesOver _
  exact P.2.2

local instance : v.asIdeal.LiesOver (Ideal.span {((29 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(29 : ℤ)}))

lemma v_asIdeal : v.asIdeal = Ideal.span
    {(29 : 𝓞 K28Cubic.K), aeval K28PrimeThree.theta q} := by
  exact primeOverTheta_asIdeal_eq_span 29 exponent_not_dvd q q_mem

lemma hmap : K28Cubic.h.map (Int.castRingHom (ZMod 29)) =
    Polynomial.X ^ 3 + (2 : ModPoly) * Polynomial.X + 7 := by
  simp only [K28Cubic.h, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  rw [show (Int.castRingHom (ZMod 29)) K28Cubic.cubA = 2 by
    change (K28Cubic.cubA : ZMod 29) = 2
    norm_num [K28Cubic.cubA]
    decide]
  rw [show (Int.castRingHom (ZMod 29)) K28Cubic.cubC = 7 by
    change (K28Cubic.cubC : ZMod 29) = 7
    norm_num [K28Cubic.cubC]
    decide]
  simp only [Polynomial.C_ofNat]

lemma hmap_separable : (K28Cubic.h.map (Int.castRingHom (ZMod 29))).Separable := by
  have h29 : (29 : ModPoly) = 0 := by
    have h : (29 : ZMod 29) = 0 := by decide
    have hp := congrArg (Polynomial.C : ZMod 29 → ModPoly) h
    simpa only [Polynomial.C_ofNat, Polynomial.C_0] using hp
  rw [hmap]
  refine ⟨(9 + 19 * Polynomial.X : ModPoly),
    (27 + 26 * Polynomial.X + 13 * Polynomial.X ^ 2 : ModPoly), ?_⟩
  simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]
  simp only [Polynomial.C_ofNat]
  ring_nf
  linear_combination (4 + 7 * Polynomial.X + 5 * Polynomial.X ^ 2 +
    3 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4) * h29

lemma v_ramification : v.asIdeal.ramificationIdx ℤ = 1 := by
  change ((((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 29)), q_mem⟩).1 : Ideal (𝓞 K28Cubic.K))).ramificationIdx ℤ = 1
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    exponent_not_dvd q_mem, minpoly_theta]
  have hzero : K28Cubic.h.map (Int.castRingHom (ZMod 29)) ≠ 0 :=
    (K28Cubic.h_monic.map (Int.castRingHom (ZMod 29))).ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors
      (K28Cubic.h.map (Int.castRingHom (ZMod 29)))).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hzero).mp
      hmap_separable.squarefree
  rw [q_map, multiplicity_eq_count_normalizedFactors
    (Polynomial.irreducible_X_sub_C (9 : ZMod 29)),
    (Polynomial.monic_X_sub_C (9 : ZMod 29)).normalize_eq_self]
  apply Multiset.count_eq_one_of_mem hnodup
  rw [Polynomial.mem_normalizedFactors_iff hzero]
  exact ⟨Polynomial.irreducible_X_sub_C _, Polynomial.monic_X_sub_C _,
    Polynomial.dvd_iff_isRoot.mpr hroot⟩

lemma theta_sub_nine_mem : K28PrimeThree.theta - algebraMap ℤ (𝓞 K28Cubic.K) 9 ∈
    v.asIdeal := by
  rw [v_asIdeal]
  have hm : aeval K28PrimeThree.theta q ∈ Ideal.span
      {(29 : 𝓞 K28Cubic.K), aeval K28PrimeThree.theta q} :=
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

lemma derivative_763_not_mem :
    aeval (algebraMap ℤ (𝓞 K28Cubic.K) 763) K28Cubic.h.derivative ∉ v.asIdeal := by
  intro hm
  have hm' : algebraMap ℤ (𝓞 K28Cubic.K) (K28Cubic.h.derivative.eval 763) ∈
      v.asIdeal := by
    simpa [aeval_def, Polynomial.eval_map] using hm
  have hd := int_pow_dvd_of_map_mem_pow v 29 (K28Cubic.h.derivative.eval 763) 1
    v_ramification (by simpa using hm')
  norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
    Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow] at hd

lemma derivative_not_mem (r : ℤ) (h : ¬(29 : ℤ) ∣ K28Cubic.h.derivative.eval r) :
    aeval (algebraMap ℤ (𝓞 K28Cubic.K) r) K28Cubic.h.derivative ∉ v.asIdeal := by
  intro hm
  have hm' : algebraMap ℤ (𝓞 K28Cubic.K) (K28Cubic.h.derivative.eval r) ∈
      v.asIdeal := by
    simpa [aeval_def, Polynomial.eval_map] using hm
  have hd := int_pow_dvd_of_map_mem_pow v 29 (K28Cubic.h.derivative.eval r) 1
    v_ramification (by simpa using hm')
  exact h (by simpa using hd)

lemma integralFactor_count_eq (a : ℤ) (nf : ℕ) (r : ℤ) (e N : ℕ)
    (hr : (29 : ℤ) ∣ r - 9) (hN : (29 : ℤ) ^ N ∣ K28Cubic.h.eval r)
    (heN : e < N)
    (hc : (29 : ℤ) ^ e ∣ (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) +
      (-((nf : ℤ) + 1)) * r)
    (hnc : ¬(29 : ℤ) ^ (e + 1) ∣
      (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) + (-((nf : ℤ) + 1)) * r)
    (hder : ¬(29 : ℤ) ∣ K28Cubic.h.derivative.eval r) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor a nf))) = (e : ℤ) := by
  rw [integralFactor_eq_linear]
  apply k28_count_spanSingleton_linear_eq_natCast_of_int_pow_dvd
    v 29 (a * K28Cubic.c1 - ((nf : ℤ) + 1) * K28Cubic.k) (-((nf : ℤ) + 1)) r 9 e N
    v_ramification theta_sub_nine_mem (derivative_not_mem r hder)
  all_goals assumption

lemma row24_count :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
          (integralFactor (-14786226944477) 2))) = 1 := by
  rw [integralFactor_eq_linear]
  have ha : (-14786226944477 : ℤ) * K28Cubic.c1 -
      ((2 : ℕ) + 1) * K28Cubic.k = -11256214013988999558741923747 := by
    norm_num [K28Cubic.c1, K28Cubic.k]
  have hb : -(((2 : ℕ) : ℤ) + 1) = -3 := by norm_num
  rw [ha, hb]
  apply k28_count_spanSingleton_linear_eq_natCast_of_int_pow_dvd
    v 29 (-11256214013988999558741923747) (-3) 763 9 1 2
    v_ramification theta_sub_nine_mem derivative_763_not_mem
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num
  · norm_num

lemma linear_not_mem_of_not_int_dvd (a b : ℤ) (h : ¬(29 : ℤ) ∣ a + b * 9) :
    algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta ∉
      v.asIdeal := by
  intro hmem
  have hb : algebraMap ℤ (𝓞 K28Cubic.K) b *
      (theta - algebraMap ℤ (𝓞 K28Cubic.K) 9) ∈ v.asIdeal :=
    Ideal.mul_mem_left _ _ theta_sub_nine_mem
  have hc : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 9) ∈ v.asIdeal := by
    have heq : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 9) =
        (algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta) -
          algebraMap ℤ (𝓞 K28Cubic.K) b *
            (theta - algebraMap ℤ (𝓞 K28Cubic.K) 9) := by
      simp only [map_add, map_mul]
      ring
    rw [heq]
    exact v.asIdeal.sub_mem hmem hb
  have hd := int_pow_dvd_of_map_mem_pow v 29 (a + b * 9) 1 v_ramification
    (by simpa using hc)
  exact h (by simpa using hd)

lemma integralFactor_count_zero (a : ℤ) (n : ℕ)
    (h : ¬(29 : ℤ) ∣ (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
      (-((n : ℤ) + 1)) * 9) :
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

end Demo29

end Elkies28.K28Evenness
