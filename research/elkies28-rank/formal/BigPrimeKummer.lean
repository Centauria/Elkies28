/-
Exact local Kummer--Dedekind data above 20650099 for the Elkies28 cubic.
No PARI computation, analytic input, or monogenicity at the other bad primes is used.
-/
import K28RepeatedLiteral

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.BigPrimeKummer

noncomputable section

open Elkies28.K28PrimeThree Elkies28.ExponentDiscriminant
open Elkies28.K28RepeatedRoots

/-- The ramified repeated root modulo 20650099. -/
def r : ℤ := 3215712
/-- The remaining simple root modulo 20650099. -/
def s : ℤ := 14218675

local instance : Fact (Nat.Prime 20650099) := ⟨by norm_num⟩

lemma hmap_repeated : K28Cubic.h.map (Int.castRingHom (ZMod 20650099)) =
    (repeatedFactors (r : ZMod 20650099)).prod :=
  h_map_repeated (r : ZMod 20650099) (by decide) (by decide)

lemma normalized_hmap : normalizedFactors
    (K28Cubic.h.map (Int.castRingHom (ZMod 20650099))) =
      repeatedFactors (r : ZMod 20650099) :=
  normalizedFactors_h_map_repeated (r : ZMod 20650099) (by decide) (by decide)

/-- Integral lifts of the two distinct modular factors. -/
def Qr : ℤ[X] := X - C r
def Qs : ℤ[X] := X - C s

lemma Qr_map : Qr.map (Int.castRingHom (ZMod 20650099)) =
    X - C (r : ZMod 20650099) := by simp [Qr]

lemma Qs_map : Qs.map (Int.castRingHom (ZMod 20650099)) =
    X + C (2 * (r : ZMod 20650099)) := by
  have hs : (s : ZMod 20650099) = -2 * (r : ZMod 20650099) := by decide
  simp [Qs]
  change X - C (s : ZMod 20650099) = X + C 2 * C (r : ZMod 20650099)
  rw [hs]
  simp only [C_ofNat, C_neg, C_mul]
  ring

lemma Qr_mem : Qr.map (Int.castRingHom (ZMod 20650099)) ∈
    RingOfIntegers.monicFactorsMod theta 20650099 := by
  change Qr.map (Int.castRingHom (ZMod 20650099)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 20650099)))).toFinset
  rw [minpoly_theta, normalized_hmap]
  simp [repeatedFactors, Qr, r]
  left
  rfl

lemma Qs_mem : Qs.map (Int.castRingHom (ZMod 20650099)) ∈
    RingOfIntegers.monicFactorsMod theta 20650099 := by
  change Qs.map (Int.castRingHom (ZMod 20650099)) ∈
    (normalizedFactors ((minpoly ℤ theta).map
      (Int.castRingHom (ZMod 20650099)))).toFinset
  rw [minpoly_theta, normalized_hmap, Qs_map]
  simp [repeatedFactors]

/-- The prime associated to the repeated factor. -/
noncomputable def ramifiedPrime :
    (Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    Big20650099.not_dvd_exponent).symm ⟨Qr.map _, Qr_mem⟩

/-- The prime associated to the simple factor. -/
noncomputable def simplePrime :
    (Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    Big20650099.not_dvd_exponent).symm ⟨Qs.map _, Qs_mem⟩

noncomputable def w : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := ramifiedPrime.1
  isPrime := ramifiedPrime.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) ramifiedPrime.2

noncomputable def u : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := simplePrime.1
  isPrime := simplePrime.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by simp) simplePrime.2

lemma w_eq_span : w.asIdeal = Ideal.span
    {(20650099 : 𝓞 K28Cubic.K), aeval theta Qr} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    Big20650099.not_dvd_exponent Qr_mem

lemma u_eq_span : u.asIdeal = Ideal.span
    {(20650099 : 𝓞 K28Cubic.K), aeval theta Qs} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    Big20650099.not_dvd_exponent Qs_mem

lemma factors_distinct : (X - C (r : ZMod 20650099)) ≠
    X + C (2 * (r : ZMod 20650099)) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  simp only [eval_sub, eval_X, eval_C, zero_sub, eval_add, zero_add] at h'
  have hr : (3 : ZMod 20650099) * (r : ZMod 20650099) ≠ 0 := by decide
  apply hr
  linear_combination -h'

lemma factors_distinct_mul : (X - (r : (ZMod 20650099)[X])) ≠
    X + C 2 * (r : (ZMod 20650099)[X]) := by
  intro h
  have h0 := congrArg (fun q : (ZMod 20650099)[X] => q.coeff 0) h
  simp at h0
  have hr : (3 : ZMod 20650099) * (r : ZMod 20650099) ≠ 0 := by decide
  apply hr
  linear_combination -h0

lemma hmap_ne_zero : K28Cubic.h.map (Int.castRingHom (ZMod 20650099)) ≠ 0 :=
  (K28Cubic.h_monic.map _).ne_zero

lemma w_ramification : w.asIdeal.ramificationIdx ℤ = 2 := by
  change ((ramifiedPrime.1 : Ideal (𝓞 K28Cubic.K))).ramificationIdx ℤ = 2
  dsimp only [ramifiedPrime]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    Big20650099.not_dvd_exponent Qr_mem, minpoly_theta, Qr_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _) hmap_ne_zero,
    normalized_hmap, (monic_X_sub_C (r : ZMod 20650099)).normalize_eq_self]
  simp [repeatedFactors, factors_distinct_mul]

lemma u_ramification : u.asIdeal.ramificationIdx ℤ = 1 := by
  change ((simplePrime.1 : Ideal (𝓞 K28Cubic.K))).ramificationIdx ℤ = 1
  dsimp only [simplePrime]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    Big20650099.not_dvd_exponent Qs_mem, minpoly_theta, Qs_map,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-(2 * (r : ZMod 20650099))))) hmap_ne_zero,
    normalized_hmap, (monic_X_add_C (2 * (r : ZMod 20650099))).normalize_eq_self]
  simp [repeatedFactors, (monic_X_sub_C _).normalize_eq_self,
    factors_distinct_mul, factors_distinct_mul.symm]

lemma w_inertia : w.asIdeal.inertiaDeg ℤ = 1 := by
  change ((ramifiedPrime.1 : Ideal (𝓞 K28Cubic.K))).inertiaDeg ℤ = 1
  dsimp only [ramifiedPrime]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    Big20650099.not_dvd_exponent Qr_mem, Qr_map, natDegree_X_sub_C]

lemma u_inertia : u.asIdeal.inertiaDeg ℤ = 1 := by
  change ((simplePrime.1 : Ideal (𝓞 K28Cubic.K))).inertiaDeg ℤ = 1
  dsimp only [simplePrime]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    Big20650099.not_dvd_exponent Qs_mem, Qs_map, natDegree_X_add_C]

end

end Elkies28.BigPrimeKummer

namespace Elkies28.BigPrimeKummer

noncomputable section

open Elkies28.K28PrimeThree Elkies28.ExponentDiscriminant
open Elkies28.K28RepeatedRoots

/-- The derivative as an element of the maximal order. -/
noncomputable def derivO : 𝓞 K28Cubic.K :=
  aeval theta (derivative (minpoly ℤ theta))

lemma aeval_Qr : aeval theta Qr = theta - (r : 𝓞 K28Cubic.K) := by
  simp [Qr]

lemma aeval_Qs : aeval theta Qs = theta - (s : 𝓞 K28Cubic.K) := by
  simp [Qs]

lemma p_mem_w : (20650099 : 𝓞 K28Cubic.K) ∈ w.asIdeal := by
  rw [w_eq_span]
  exact Ideal.subset_span (by simp)

lemma qr_mem_w : aeval theta Qr ∈ w.asIdeal := by
  rw [w_eq_span]
  exact Ideal.subset_span (by simp)

lemma qs_mem_u : aeval theta Qs ∈ u.asIdeal := by
  rw [u_eq_span]
  exact Ideal.subset_span (by simp)

lemma p_mem_simple : (20650099 : 𝓞 K28Cubic.K) ∈ u.asIdeal := by
  rw [u_eq_span]
  exact Ideal.subset_span (by simp)

lemma w_liesOver : w.asIdeal.LiesOver (Ideal.span {(20650099 : ℤ)}) :=
  ramifiedPrime.2.2

lemma u_liesOver : u.asIdeal.LiesOver (Ideal.span {(20650099 : ℤ)}) :=
  simplePrime.2.2

lemma p_mem_w_sq : (20650099 : 𝓞 K28Cubic.K) ∈ w.asIdeal ^ 2 := by
  letI : w.asIdeal.LiesOver (Ideal.span {(20650099 : ℤ)}) := w_liesOver
  have hle := Ideal.le_pow_ramificationIdx
    (p := Ideal.span {(20650099 : ℤ)}) (P := w.asIdeal)
  have he : (Ideal.span {(20650099 : ℤ)}).ramificationIdx' w.asIdeal = 2 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (by simp), w_ramification]
  rw [he] at hle
  apply hle
  rw [Ideal.map_span]
  exact Ideal.subset_span (by simp)

lemma deriv_r_dvd : (20650099 : ℤ) ∣ 3 * r ^ 2 + K28Cubic.cubA := by
  norm_num [r, K28Cubic.cubA]

lemma deriv_r_sq_not_dvd : ¬(20650099 : ℤ) ^ 2 ∣ 3 * r ^ 2 + K28Cubic.cubA := by
  norm_num [r, K28Cubic.cubA]

lemma deriv_s_not_dvd : ¬(20650099 : ℤ) ∣ 3 * s ^ 2 + K28Cubic.cubA := by
  norm_num [s, r, K28Cubic.cubA]

lemma six_r_not_dvd : ¬(20650099 : ℤ) ∣ 6 * r := by
  norm_num [r]

lemma deriv_eq_ramified : derivO = 3 * aeval theta Qr * (theta + (r : 𝓞 K28Cubic.K)) +
    ((3 * r ^ 2 + K28Cubic.cubA : ℤ) : 𝓞 K28Cubic.K) := by
  have h3 : (aeval theta) (3 : ℤ[X]) = 3 := aeval_natCast theta 3
  unfold derivO
  rw [minpoly_theta]
  simp [K28Cubic.h, Qr, derivative_add, derivative_mul, derivative_pow, h3]
  ring

lemma deriv_eq_simple : derivO = 3 * aeval theta Qs * (theta + (s : 𝓞 K28Cubic.K)) +
    ((3 * s ^ 2 + K28Cubic.cubA : ℤ) : 𝓞 K28Cubic.K) := by
  have h3 : (aeval theta) (3 : ℤ[X]) = 3 := aeval_natCast theta 3
  unfold derivO
  rw [minpoly_theta]
  simp [K28Cubic.h, Qs, derivative_add, derivative_mul, derivative_pow, h3]
  ring

lemma deriv_r_mem_w_sq : ((3 * r ^ 2 + K28Cubic.cubA : ℤ) : 𝓞 K28Cubic.K) ∈
    w.asIdeal ^ 2 := by
  obtain ⟨c, hc⟩ := deriv_r_dvd
  rw [hc]
  push_cast
  exact Ideal.mul_mem_right _ _ p_mem_w_sq

lemma qr_not_mem_w_sq : aeval theta Qr ∉ w.asIdeal ^ 2 := by
  intro hq
  have hgen : Ideal.span {(20650099 : 𝓞 K28Cubic.K), aeval theta Qr} ≤
      w.asIdeal ^ 2 := by
    rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact p_mem_w_sq
    · exact hq
  have hle : w.asIdeal ≤ w.asIdeal ^ 2 := w_eq_span ▸ hgen
  exact (Ideal.pow_lt_self w.asIdeal w.ne_bot w.isPrime.ne_top 2 (by omega)).2 hle

lemma unit_factor_not_mem_w : 3 * (theta + (r : 𝓞 K28Cubic.K)) ∉ w.asIdeal := by
  intro hf
  have h6 : ((6 * r : ℤ) : 𝓞 K28Cubic.K) ∈ w.asIdeal := by
    have hsub := Ideal.sub_mem w.asIdeal hf (Ideal.mul_mem_left w.asIdeal 3 qr_mem_w)
    convert hsub using 1
    rw [aeval_Qr]
    push_cast
    ring
  letI : w.asIdeal.LiesOver (Ideal.span {(20650099 : ℤ)}) := w_liesOver
  have hu : (6 * r : ℤ) ∈ Ideal.under ℤ w.asIdeal :=
    (Ideal.mem_under ℤ w.asIdeal).2 (by simpa using h6)
  rw [← Ideal.LiesOver.over (p := Ideal.span {(20650099 : ℤ)}) (P := w.asIdeal),
    Ideal.mem_span_singleton] at hu
  exact six_r_not_dvd hu

lemma deriv_s_not_mem_u : ((3 * s ^ 2 + K28Cubic.cubA : ℤ) : 𝓞 K28Cubic.K) ∉
    u.asIdeal := by
  intro hd
  letI : u.asIdeal.LiesOver (Ideal.span {(20650099 : ℤ)}) := u_liesOver
  have hu : (3 * s ^ 2 + K28Cubic.cubA : ℤ) ∈ Ideal.under ℤ u.asIdeal :=
    (Ideal.mem_under ℤ u.asIdeal).2 (by simpa using hd)
  rw [← Ideal.LiesOver.over (p := Ideal.span {(20650099 : ℤ)}) (P := u.asIdeal),
    Ideal.mem_span_singleton] at hu
  exact deriv_s_not_dvd hu

lemma deriv_mem_w : derivO ∈ w.asIdeal := by
  rw [deriv_eq_ramified]
  have hprod : 3 * aeval theta Qr * (theta + (r : 𝓞 K28Cubic.K)) ∈ w.asIdeal :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left w.asIdeal 3 qr_mem_w)
  exact Ideal.add_mem _ hprod (Ideal.pow_le_self (n := 2) (by omega) deriv_r_mem_w_sq)

lemma deriv_not_mem_w_sq : derivO ∉ w.asIdeal ^ 2 := by
  intro hd
  have hfirst : 3 * aeval theta Qr * (theta + (r : 𝓞 K28Cubic.K)) ∈ w.asIdeal ^ 2 := by
    rw [deriv_eq_ramified] at hd
    have hs := Ideal.sub_mem (w.asIdeal ^ 2) hd deriv_r_mem_w_sq
    convert hs using 1 <;> ring
  have hmul : aeval theta Qr * (3 * (theta + (r : 𝓞 K28Cubic.K))) ∈ w.asIdeal ^ 2 := by
    convert hfirst using 1 <;> ring
  rcases Ideal.IsMaximal.mem_pow_mul (I := w.asIdeal) hmul with hq | hf
  · exact qr_not_mem_w_sq hq
  · exact unit_factor_not_mem_w hf

lemma deriv_not_mem_u : derivO ∉ u.asIdeal := by
  intro hd
  apply deriv_s_not_mem_u
  rw [deriv_eq_simple] at hd
  have hprod : 3 * aeval theta Qs * (theta + (s : 𝓞 K28Cubic.K)) ∈ u.asIdeal :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left u.asIdeal 3 qs_mem_u)
  have hs := Ideal.sub_mem u.asIdeal hd hprod
  convert hs using 1 <;> ring

end

end Elkies28.BigPrimeKummer
