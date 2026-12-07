import K28EvennessPrime29
import Delta19SmallPrimes
import DeltaTransport

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28Evenness.Prime19Root15

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28KummerWitnessData
open Elkies28.K28Evenness.Delta19SmallPrimes
open Elkies28.ValuationCompleteness.Delta17
open Elkies28.IntermediatePrimes

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The genuine delta-Kummer prime over the simple delta-root 15. -/
noncomputable def v : HeightOneSpectrum (𝓞 K28Cubic.K) := v19DeltaRoot15

local instance : v.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_nineteen_dvd_exponent_delta).symm
      ⟨q15.map (Int.castRingHom (ZMod 19)), q15_mem⟩
  change P.val.LiesOver (Ideal.span {(19 : ℤ)})
  exact P.prop.2

local instance : v.asIdeal.LiesOver (Ideal.span {((19 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}))

lemma v_asIdeal : v.asIdeal = Ideal.span
    {(19 : 𝓞 K28Cubic.K), aeval delta q15} := v19DeltaRoot15_asIdeal

lemma nineteen_mem : (19 : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
  rw [v_asIdeal]
  exact Ideal.subset_span (by simp)

lemma delta_add_four_mem : delta + (4 : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
  rw [v_asIdeal]
  have hm : aeval delta q15 ∈ Ideal.span
      {(19 : 𝓞 K28Cubic.K), aeval delta q15} :=
    Ideal.subset_span (by simp)
  simpa only [q15, map_add, aeval_X, aeval_C, map_ofNat] using hm

lemma delta_sub_fifteen_mem : delta - (15 : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
  have h := v.asIdeal.sub_mem delta_add_four_mem nineteen_mem
  convert h using 1 <;> ring

/-- The polynomial transport is an identity in the maximal order. -/
theorem integral_delta_transport :
    (transportD : 𝓞 K28Cubic.K) * (theta : 𝓞 K28Cubic.K) =
      (transportC0 : 𝓞 K28Cubic.K) + (transportC1 : 𝓞 K28Cubic.K) * delta + delta ^ 2 := by
  apply NumberField.RingOfIntegers.coe_injective
  exact delta_transport

lemma delta_residue_mem :
    (transportD : 𝓞 K28Cubic.K) * theta - (transportC0 : 𝓞 K28Cubic.K) -
      15 * (transportC1 : 𝓞 K28Cubic.K) - 225 ∈ v.asIdeal := by
  let I := v.asIdeal
  have hd : delta - (15 : 𝓞 K28Cubic.K) ∈ I := delta_sub_fifteen_mem
  have hzero : (transportD : 𝓞 K28Cubic.K) * theta -
      ((transportC0 : 𝓞 K28Cubic.K) + (transportC1 : 𝓞 K28Cubic.K) * delta + delta ^ 2) ∈ I := by
    rw [integral_delta_transport]
    simpa using I.zero_mem
  have heq : (transportD : 𝓞 K28Cubic.K) * theta - (transportC0 : 𝓞 K28Cubic.K) -
      15 * (transportC1 : 𝓞 K28Cubic.K) - 225 =
      ((transportD : 𝓞 K28Cubic.K) * theta -
        ((transportC0 : 𝓞 K28Cubic.K) + (transportC1 : 𝓞 K28Cubic.K) * delta + delta ^ 2)) +
      (transportC1 : 𝓞 K28Cubic.K) * (delta - 15) + (delta - 15) * (delta + 15) := by
    ring
  rw [heq]
  exact I.add_mem (I.add_mem hzero (I.mul_mem_left _ hd))
    (I.mul_mem_right (delta + 15) hd)

/-- An explicit integral Bézout certificate identifies delta-root 15 with
original theta-root 18 in the residue field of the genuine prime. -/
theorem theta_sub_eighteen_mem_cast : theta - (18 : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
  let I := v.asIdeal
  let S : ℤ := transportC0 + 15 * transportC1 + 225
  let k : ℤ := (14 * transportD - 1) / 19
  let q : ℤ := (18 * transportD - S) / 19
  have hk : 14 * transportD - 19 * k = 1 := by
    norm_num [k, transportD]
  have hq : 18 * transportD - S = 19 * q := by
    norm_num [q, S, transportD, transportC0, transportC1]
  have hp : (19 : 𝓞 K28Cubic.K) ∈ I := nineteen_mem
  have hE : (transportD : 𝓞 K28Cubic.K) * theta - (S : 𝓞 K28Cubic.K) ∈ I := by
    dsimp [S]
    push_cast
    convert delta_residue_mem using 1 <;> ring
  have hc : ((18 * transportD - S : ℤ) : 𝓞 K28Cubic.K) ∈ I := by
    rw [hq]
    simpa only [Int.cast_mul, Int.cast_ofNat] using I.mul_mem_right (q : 𝓞 K28Cubic.K) hp
  have h19k : ((19 : ℤ) : 𝓞 K28Cubic.K) * (k : 𝓞 K28Cubic.K) ∈ I := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using I.mul_mem_right (k : 𝓞 K28Cubic.K) hp
  have hkt : ((19 : ℤ) : 𝓞 K28Cubic.K) * (k : 𝓞 K28Cubic.K) * theta ∈ I :=
    I.mul_mem_right theta h19k
  have hkconst : ((19 : ℤ) : 𝓞 K28Cubic.K) * (18 * k : 𝓞 K28Cubic.K) ∈ I := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using
      I.mul_mem_right ((18 * k : ℤ) : 𝓞 K28Cubic.K) hp
  have hid : theta - (18 : 𝓞 K28Cubic.K) =
      14 * ((transportD : 𝓞 K28Cubic.K) * theta - (S : 𝓞 K28Cubic.K)) -
        ((19 : ℤ) : 𝓞 K28Cubic.K) * (k : 𝓞 K28Cubic.K) * theta +
        ((19 : ℤ) : 𝓞 K28Cubic.K) * (18 * k : 𝓞 K28Cubic.K) -
        14 * ((18 * transportD - S : ℤ) : 𝓞 K28Cubic.K) := by
    push_cast
    have hk' : (14 : 𝓞 K28Cubic.K) * transportD - 19 * k = 1 := by exact_mod_cast hk
    calc
      theta - 18 = (14 * (transportD : 𝓞 K28Cubic.K) - 19 * k) * theta -
          18 * (14 * (transportD : 𝓞 K28Cubic.K) - 19 * k) := by rw [hk']; ring
      _ = _ := by ring
  rw [hid]
  exact I.sub_mem (I.add_mem (I.sub_mem (I.mul_mem_left _ hE) hkt) hkconst)
    (I.mul_mem_left _ hc)

lemma theta_sub_eighteen_mem : theta - algebraMap ℤ (𝓞 K28Cubic.K) 18 ∈ v.asIdeal := by
  simpa using theta_sub_eighteen_mem_cast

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

/-- For nonmembership only the LiesOver identity is needed; no unproved
ramification assertion is used. -/
lemma linear_not_mem_of_not_int_dvd (a b : ℤ) (h : ¬(19 : ℤ) ∣ a + b * 18) :
    algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta ∉
      v.asIdeal := by
  intro hmem
  have hb : algebraMap ℤ (𝓞 K28Cubic.K) b *
      (theta - algebraMap ℤ (𝓞 K28Cubic.K) 18) ∈ v.asIdeal :=
    Ideal.mul_mem_left _ _ theta_sub_eighteen_mem
  have hc : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 18) ∈ v.asIdeal := by
    have heq : algebraMap ℤ (𝓞 K28Cubic.K) (a + b * 18) =
        (algebraMap ℤ (𝓞 K28Cubic.K) a + algebraMap ℤ (𝓞 K28Cubic.K) b * theta) -
          algebraMap ℤ (𝓞 K28Cubic.K) b *
            (theta - algebraMap ℤ (𝓞 K28Cubic.K) 18) := by
      simp only [map_add, map_mul]
      ring
    rw [heq]
    exact v.asIdeal.sub_mem hmem hb
  have hz : (a + b * 18 : ℤ) ∈ Ideal.span {(19 : ℤ)} :=
    (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(19 : ℤ)}) (a + b * 18)).mpr
      (by simpa using hc)
  rw [Ideal.mem_span_singleton] at hz
  exact h hz

lemma integralFactor_count_zero (a : ℤ) (n : ℕ)
    (h : ¬(19 : ℤ) ∣ (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
      (-((n : ℤ) + 1)) * 18) :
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

lemma integralProduct_flatten (chunks : List (List (ℤ × ℕ))) :
    integralProduct chunks.flatten = (chunks.map integralProduct).prod := by
  induction chunks with
  | nil => simp [integralProduct]
  | cons c cs ih =>
    simpa only [List.flatten_cons, integralProduct, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons] using congrArg (fun x => integralProduct c * x) ih

lemma count_integralProduct_flatten (w : HeightOneSpectrum (𝓞 K28Cubic.K))
    (chunks : List (List (ℤ × ℕ))) :
    FractionalIdeal.count K28Cubic.K w
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chunks.flatten))) =
      (chunks.map fun data => FractionalIdeal.count K28Cubic.K w
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
          (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct data)))).sum := by
  rw [integralProduct_flatten]
  have hne : ∀ x ∈ chunks.map integralProduct, x ≠ 0 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact integralProduct_ne_zero y
  rw [count_spanSingleton_list_prod w _ hne]
  simp only [List.map_map, Function.comp_def]

lemma v_mem_smallKPlaces : v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces :=
  v19DeltaRoot15_mem_smallKPlaces

#print axioms theta_sub_eighteen_mem
#print axioms integralFactor_count_zero
#print axioms v_mem_smallKPlaces

end
end Elkies28.K28Evenness.Prime19Root15
