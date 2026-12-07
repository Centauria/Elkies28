import K28LargeRamifiedW
import CoreRamifiedAdapter
import BadPrimePlaces

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.LargeRamifiedUpperBound

noncomputable section

open Elkies28.K28PrimeThree Elkies28.ExponentDiscriminant
open Elkies28.K28RepeatedRoots Elkies28.RepeatedFibre

/-- The derivative has valuation one at the repeated prime and zero at the simple
prime of any of the explicitly verified repeated fibres. -/
theorem deriv_repeatedFibre_valuations
    (p : ℕ) [Fact p.Prime] (r : ℤ)
    (hA : Int.castRingHom (ZMod p) K28Cubic.cubA = -3 * (r : ZMod p) ^ 2)
    (hC : Int.castRingHom (ZMod p) K28Cubic.cubC = 2 * (r : ZMod p) ^ 3)
    (hexp : ¬ p ∣ RingOfIntegers.exponent theta)
    (hr : (3 : ZMod p) * (r : ZMod p) ≠ 0)
    (hderiv : (p : ℤ) ∣ 3 * r ^ 2 + K28Cubic.cubA)
    (hsix : ¬ (p : ℤ) ∣ 6 * r)
    (hderivs : ¬ (p : ℤ) ∣ 3 * (-2 * r) ^ 2 + K28Cubic.cubA) :
    Elkies28.BigPrimeKummer.derivO ∈ (RepeatedFibre.w p r hA hC hexp).asIdeal ∧
      Elkies28.BigPrimeKummer.derivO ∉ (RepeatedFibre.w p r hA hC hexp).asIdeal ^ 2 ∧
      Elkies28.BigPrimeKummer.derivO ∉ (RepeatedFibre.u p r hA hC hexp).asIdeal := by
  let w := RepeatedFibre.w p r hA hC hexp
  let u := RepeatedFibre.u p r hA hC hexp
  have hw_span : w.asIdeal =
      Ideal.span {(p : 𝓞 K28Cubic.K), aeval theta (RepeatedFibre.Qr r)} :=
    RepeatedFibre.w_eq_span p r hA hC hexp
  have hu_span : u.asIdeal =
      Ideal.span {(p : 𝓞 K28Cubic.K), aeval theta (RepeatedFibre.Qs r)} :=
    RepeatedFibre.u_eq_span p r hA hC hexp
  have hQr_aeval : aeval theta (RepeatedFibre.Qr r) = theta - (r : 𝓞 K28Cubic.K) := by
    unfold RepeatedFibre.Qr
    simp [algebraMap_int_eq]
  have hpw : (p : 𝓞 K28Cubic.K) ∈ w.asIdeal := by
    rw [hw_span]
    exact Ideal.subset_span (by simp)
  have hqr : aeval theta (RepeatedFibre.Qr r) ∈ w.asIdeal := by
    rw [hw_span]
    exact Ideal.subset_span (by simp)
  have hqs : aeval theta (RepeatedFibre.Qs r) ∈ u.asIdeal := by
    rw [hu_span]
    exact Ideal.subset_span (by simp)
  have hw_lies : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (RepeatedFibre.ramifiedPrime p r hA hC hexp).2.2
  have hu_lies : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (RepeatedFibre.simplePrime p r hA hC hexp).2.2
  have hpw2 : (p : 𝓞 K28Cubic.K) ∈ w.asIdeal ^ 2 := by
    letI : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hw_lies
    have hle := Ideal.le_pow_ramificationIdx
      (p := Ideal.span {(p : ℤ)}) (P := w.asIdeal)
    have he : (Ideal.span {(p : ℤ)}).ramificationIdx' w.asIdeal = 2 := by
      rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _
        (by simpa using (Fact.out : Nat.Prime p).ne_zero)]
      exact RepeatedFibre.w_ramification p r hA hC hexp hr
    rw [he] at hle
    apply hle
    rw [Ideal.map_span]
    exact Ideal.subset_span (by simp)
  have hderiv_eq_w : Elkies28.BigPrimeKummer.derivO =
      3 * aeval theta (RepeatedFibre.Qr r) * (theta + (r : 𝓞 K28Cubic.K)) +
        ((3 * r ^ 2 + K28Cubic.cubA : ℤ) : 𝓞 K28Cubic.K) := by
    have h3 : (aeval theta) (3 : ℤ[X]) = 3 := aeval_natCast theta 3
    have h2 : (aeval theta) (2 : ℤ[X]) = 2 := aeval_natCast theta 2
    unfold Elkies28.BigPrimeKummer.derivO
    rw [minpoly_theta]
    simp [K28Cubic.h, RepeatedFibre.Qr, derivative_add, derivative_mul,
      derivative_pow, h2, h3, algebraMap_int_eq, eq_intCast]
    ring
  have hderiv_eq_u : Elkies28.BigPrimeKummer.derivO =
      3 * aeval theta (RepeatedFibre.Qs r) * (theta + ((-2 * r : ℤ) : 𝓞 K28Cubic.K)) +
        ((3 * (-2 * r) ^ 2 + K28Cubic.cubA : ℤ) : 𝓞 K28Cubic.K) := by
    have h3 : (aeval theta) (3 : ℤ[X]) = 3 := aeval_natCast theta 3
    have h2 : (aeval theta) (2 : ℤ[X]) = 2 := aeval_natCast theta 2
    unfold Elkies28.BigPrimeKummer.derivO
    rw [minpoly_theta]
    simp [K28Cubic.h, RepeatedFibre.Qs, derivative_add, derivative_mul,
      derivative_pow, h2, h3, algebraMap_int_eq, eq_intCast]
    ring
  have hconst_w2 : ((3 * r ^ 2 + K28Cubic.cubA : ℤ) : 𝓞 K28Cubic.K) ∈
      w.asIdeal ^ 2 := by
    obtain ⟨c, hc⟩ := hderiv
    rw [hc]
    push_cast
    exact Ideal.mul_mem_right _ _ hpw2
  have hqr_not_w2 : aeval theta (RepeatedFibre.Qr r) ∉ w.asIdeal ^ 2 := by
    intro hq
    have hspan_w : Ideal.span {(p : 𝓞 K28Cubic.K), aeval theta (RepeatedFibre.Qr r)} ≤
        w.asIdeal ^ 2 := by
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hpw2
      · exact hq
    have hle : w.asIdeal ≤ w.asIdeal ^ 2 := hw_span ▸ hspan_w
    exact (Ideal.pow_lt_self w.asIdeal w.ne_bot w.isPrime.ne_top 2 (by omega)).2 hle
  have hunit_not_w : 3 * (theta + (r : 𝓞 K28Cubic.K)) ∉ w.asIdeal := by
    intro hf
    have h6 : ((6 * r : ℤ) : 𝓞 K28Cubic.K) ∈ w.asIdeal := by
      have hsub := Ideal.sub_mem w.asIdeal hf (Ideal.mul_mem_left w.asIdeal 3 hqr)
      convert hsub using 1
      rw [hQr_aeval]
      push_cast
      ring
    letI : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hw_lies
    have hu : (6 * r : ℤ) ∈ Ideal.under ℤ w.asIdeal :=
      (Ideal.mem_under ℤ w.asIdeal).2 (by simpa using h6)
    rw [← Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := w.asIdeal),
      Ideal.mem_span_singleton] at hu
    exact hsix hu
  have hconst_not_u : ((3 * (-2 * r) ^ 2 + K28Cubic.cubA : ℤ) : 𝓞 K28Cubic.K) ∉
      u.asIdeal := by
    intro hd
    letI : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hu_lies
    have hu : (3 * (-2 * r) ^ 2 + K28Cubic.cubA : ℤ) ∈ Ideal.under ℤ u.asIdeal :=
      (Ideal.mem_under ℤ u.asIdeal).2 (by simpa using hd)
    rw [← Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := u.asIdeal),
      Ideal.mem_span_singleton] at hu
    exact hderivs hu
  refine ⟨?_, ?_, ?_⟩
  · rw [hderiv_eq_w]
    have hprod : 3 * aeval theta (RepeatedFibre.Qr r) *
        (theta + (r : 𝓞 K28Cubic.K)) ∈ w.asIdeal :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left w.asIdeal 3 hqr)
    exact Ideal.add_mem _ hprod (Ideal.pow_le_self (n := 2) (by omega) hconst_w2)
  · intro hd
    have hfirst : 3 * aeval theta (RepeatedFibre.Qr r) *
        (theta + (r : 𝓞 K28Cubic.K)) ∈ w.asIdeal ^ 2 := by
      rw [hderiv_eq_w] at hd
      have hs := Ideal.sub_mem (w.asIdeal ^ 2) hd hconst_w2
      convert hs using 1 <;> ring
    have hmul : aeval theta (RepeatedFibre.Qr r) *
        (3 * (theta + (r : 𝓞 K28Cubic.K))) ∈ w.asIdeal ^ 2 := by
      convert hfirst using 1 <;> ring
    rcases Ideal.IsMaximal.mem_pow_mul (I := w.asIdeal) hmul with hq | hf
    · exact hqr_not_w2 hq
    · exact hunit_not_w hf
  · intro hd
    apply hconst_not_u
    rw [hderiv_eq_u] at hd
    have hprod : 3 * aeval theta (RepeatedFibre.Qs r) *
        (theta + ((-2 * r : ℤ) : 𝓞 K28Cubic.K)) ∈ u.asIdeal :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left u.asIdeal 3 hqs)
    have hs := Ideal.sub_mem u.asIdeal hd hprod
    convert hs using 1 <;> ring

set_option maxRecDepth 1000000 in
private theorem derivative_norm_key :
    (4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2).natAbs * 3 ^ 6 =
      2 ^ 8 * ElkiesBK.ΔZ := by
  norm_num [K28Cubic.cubA, K28Cubic.cubC, ElkiesBK.ΔZ, ElkiesBK.C,
    ElkiesBK.P1, ElkiesBK.P2]

set_option maxRecDepth 1000000 in
/-- Every prime below a prime divisor of the field derivative divides `2 * ΔZ`. -/
theorem under_absNorm_dvd_two_ΔZ_of_deriv_mem
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : Elkies28.BigPrimeKummer.derivO ∈ v.asIdeal) :
    (v.asIdeal.under ℤ).absNorm ∣ 2 * ElkiesBK.ΔZ := by
  let q := (v.asIdeal.under ℤ).absNorm
  have hq : q.Prime := Nat.absNorm_under_prime v.asIdeal
  have hle : Ideal.span {Elkies28.BigPrimeKummer.derivO} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 hv
  have hqv : q ∣ v.asIdeal.absNorm := Int.absNorm_under_dvd_absNorm v.asIdeal
  have hvd : v.asIdeal.absNorm ∣
      (Ideal.span {Elkies28.BigPrimeKummer.derivO}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  have hqN : q ∣ (4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2).natAbs := by
    have h := hqv.trans hvd
    rw [Ideal.absNorm_span_singleton] at h
    simpa only [Elkies28.BigPrimeKummer.derivO,
      Elkies28.K28PrimeThree.norm_derivative_int] using h
  obtain ⟨c, hc⟩ := hqN
  have hprod : q ∣ 2 ^ 8 * ElkiesBK.ΔZ := by
    refine ⟨3 ^ 6 * c, ?_⟩
    calc
      2 ^ 8 * ElkiesBK.ΔZ =
          (4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2).natAbs * 3 ^ 6 :=
        derivative_norm_key.symm
      _ = q * c * 3 ^ 6 := by rw [hc]
      _ = q * (3 ^ 6 * c) := by ring
  rcases (Nat.Prime.dvd_mul hq).1 hprod with hq2 | hqΔ
  · exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow hq2) _
  · exact dvd_mul_of_dvd_right hqΔ 2

namespace P1

local instance : Fact (Nat.Prime ElkiesBK.P1) := ⟨Elkies28.Pratt.prime_P1⟩

private theorem valuations :
    Elkies28.BigPrimeKummer.derivO ∈
        Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal ∧
      Elkies28.BigPrimeKummer.derivO ∉
        Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal ^ 2 ∧
      Elkies28.BigPrimeKummer.derivO ∉
        Elkies28.LargeRamifiedDecompositions.P1.u.asIdeal := by
  apply deriv_repeatedFibre_valuations ElkiesBK.P1
    Elkies28.LargeRamifiedDecompositions.P1.r
    Elkies28.LargeRamifiedDecompositions.P1.hA
    Elkies28.LargeRamifiedDecompositions.P1.hC
    Elkies28.K28RepeatedRoots.BigP1.not_dvd_exponent
    Elkies28.LargeRamifiedDecompositions.P1.hr
  · norm_num [Elkies28.LargeRamifiedDecompositions.P1.r, K28Cubic.cubA, ElkiesBK.P1]
  · norm_num [Elkies28.LargeRamifiedDecompositions.P1.r, ElkiesBK.P1]
  · norm_num [Elkies28.LargeRamifiedDecompositions.P1.r, K28Cubic.cubA, ElkiesBK.P1]

theorem deriv_mem_w :
    Elkies28.BigPrimeKummer.derivO ∈
      Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal := valuations.1

theorem deriv_not_mem_w_sq :
    Elkies28.BigPrimeKummer.derivO ∉
      Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal ^ 2 := valuations.2.1

theorem deriv_not_mem_u :
    Elkies28.BigPrimeKummer.derivO ∉
      Elkies28.LargeRamifiedDecompositions.P1.u.asIdeal := valuations.2.2

end P1

namespace P2

local instance : Fact (Nat.Prime ElkiesBK.P2) := ⟨Elkies28.Pratt.prime_P2⟩

private theorem valuations :
    Elkies28.BigPrimeKummer.derivO ∈
        Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal ∧
      Elkies28.BigPrimeKummer.derivO ∉
        Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal ^ 2 ∧
      Elkies28.BigPrimeKummer.derivO ∉
        Elkies28.LargeRamifiedDecompositions.P2.u.asIdeal := by
  apply deriv_repeatedFibre_valuations ElkiesBK.P2
    Elkies28.LargeRamifiedDecompositions.P2.r
    Elkies28.LargeRamifiedDecompositions.P2.hA
    Elkies28.LargeRamifiedDecompositions.P2.hC
    Elkies28.K28RepeatedRoots.BigP2.not_dvd_exponent
    Elkies28.LargeRamifiedDecompositions.P2.hr
  · norm_num [Elkies28.LargeRamifiedDecompositions.P2.r, K28Cubic.cubA, ElkiesBK.P2]
  · norm_num [Elkies28.LargeRamifiedDecompositions.P2.r, ElkiesBK.P2]
  · norm_num [Elkies28.LargeRamifiedDecompositions.P2.r, K28Cubic.cubA, ElkiesBK.P2]

theorem deriv_mem_w :
    Elkies28.BigPrimeKummer.derivO ∈
      Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal := valuations.1

theorem deriv_not_mem_w_sq :
    Elkies28.BigPrimeKummer.derivO ∉
      Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal ^ 2 := valuations.2.1

theorem deriv_not_mem_u :
    Elkies28.BigPrimeKummer.derivO ∉
      Elkies28.LargeRamifiedDecompositions.P2.u.asIdeal := valuations.2.2

end P2

end
end Elkies28.LargeRamifiedUpperBound

namespace Elkies28.LargeRamifiedUpperBound

noncomputable section

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors
open Elkies28.BigPrimeKummer Elkies28.LargeRamifiedDecompositions
open Elkies28.LargeRamifiedFactorCover Elkies28.FactorRingTransport
open Elkies28.K28RepeatedLiteral

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : DecidableEq (HeightOneSpectrum (𝓞 K28Cubic.K)) := Classical.decEq _

private lemma ofK28_injective : Function.Injective ofK28 := by
  exact factorHeightOneSpectrumEquiv_K28.symm.injective

private lemma ne_of_under_place_ne {v w : HeightOneSpectrum (𝓞 K28Cubic.K)}
    {p q : ℕ} {hp : p.Prime} {hq : q.Prime}
    (hv : (ofK28 v).under (𝓞 ℚ) = place p hp)
    (hw : (ofK28 w).under (𝓞 ℚ) = place q hq) (hpq : p ≠ q) : v ≠ w := by
  intro h
  have he : place p hp = place q hq := by rw [← hv, ← hw, h]
  have hn := congrArg Rat.HeightOneSpectrum.natGenerator he
  simp only [natGenerator_place] at hn
  exact hpq hn

private lemma w0_ne_w1 : BigPrimeKummer.w ≠ P1.w :=
  ne_of_under_place_ne ofK28_w20650099_under ofK28_wP1_under
    (by norm_num [ElkiesBK.P1])

private lemma w0_ne_w2 : BigPrimeKummer.w ≠ P2.w :=
  ne_of_under_place_ne ofK28_w20650099_under ofK28_wP2_under
    (by norm_num [ElkiesBK.P2])

private lemma w1_ne_w2 : P1.w ≠ P2.w :=
  ne_of_under_place_ne ofK28_wP1_under ofK28_wP2_under
    (by norm_num [ElkiesBK.P1, ElkiesBK.P2])

private lemma w0_ne_u0 : BigPrimeKummer.w ≠ BigPrimeKummer.u := by
  intro h
  exact BigPrimeKummer.deriv_not_mem_u (h ▸ BigPrimeKummer.deriv_mem_w)

private lemma w1_ne_u1 : P1.w ≠ P1.u := by
  intro h
  exact P1.deriv_not_mem_u (h ▸ P1.deriv_mem_w)

private lemma w2_ne_u2 : P2.w ≠ P2.u := by
  intro h
  exact P2.deriv_not_mem_u (h ▸ P2.deriv_mem_w)

private lemma w0_ne_u1 : BigPrimeKummer.w ≠ P1.u :=
  ne_of_under_place_ne ofK28_w20650099_under ofK28_uP1_under
    (by norm_num [ElkiesBK.P1])

private lemma w0_ne_u2 : BigPrimeKummer.w ≠ P2.u :=
  ne_of_under_place_ne ofK28_w20650099_under ofK28_uP2_under
    (by norm_num [ElkiesBK.P2])

private lemma w1_ne_u0 : P1.w ≠ BigPrimeKummer.u :=
  ne_of_under_place_ne ofK28_wP1_under ofK28_u20650099_under
    (by norm_num [ElkiesBK.P1])

private lemma w1_ne_u2 : P1.w ≠ P2.u :=
  ne_of_under_place_ne ofK28_wP1_under ofK28_uP2_under
    (by norm_num [ElkiesBK.P1, ElkiesBK.P2])

private lemma w2_ne_u0 : P2.w ≠ BigPrimeKummer.u :=
  ne_of_under_place_ne ofK28_wP2_under ofK28_u20650099_under
    (by norm_num [ElkiesBK.P2])

private lemma w2_ne_u1 : P2.w ≠ P1.u :=
  ne_of_under_place_ne ofK28_wP2_under ofK28_uP1_under
    (by norm_num [ElkiesBK.P1, ElkiesBK.P2])

private lemma derivO_ne_zero : BigPrimeKummer.derivO ≠ 0 := by
  intro h
  have hnorm : (4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2 : ℤ) = 0 := by
    rw [← Elkies28.K28PrimeThree.norm_derivative_int]
    change Algebra.norm ℤ BigPrimeKummer.derivO = 0
    rw [h]
    exact Algebra.norm_zero
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at hnorm

private noncomputable def derivKUnit : K28Cubic.Kˣ :=
  Units.mk0 (algebraMap (𝓞 K28Cubic.K) K28Cubic.K BigPrimeKummer.derivO) (by
    intro h
    apply derivO_ne_zero
    exact IsFractionRing.injective (𝓞 K28Cubic.K) K28Cubic.K
      (h.trans (map_zero (algebraMap (𝓞 K28Cubic.K) K28Cubic.K)).symm))

private lemma deriv_span_ne_zero :
    (Ideal.span {BigPrimeKummer.derivO} : Ideal (𝓞 K28Cubic.K)) ≠ 0 := by
  simpa only [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using derivO_ne_zero

private lemma count_deriv_eq_one {v : HeightOneSpectrum (𝓞 K28Cubic.K)}
    (hv : BigPrimeKummer.derivO ∈ v.asIdeal)
    (hv2 : BigPrimeKummer.derivO ∉ v.asIdeal ^ 2) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (derivKUnit : K28Cubic.K)) = 1 := by
  change FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K BigPrimeKummer.derivO)) = 1
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coeIdeal (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (v := v) deriv_span_ne_zero]
  norm_cast
  have h1 : 1 ≤ Associates.count (Associates.mk v.asIdeal)
      (Associates.mk (Ideal.span {BigPrimeKummer.derivO})).factors :=
    (HeightOneSpectrum.le_count_iff v derivO_ne_zero 1).2 (by simpa using hv)
  have h2 : ¬ 2 ≤ Associates.count (Associates.mk v.asIdeal)
      (Associates.mk (Ideal.span {BigPrimeKummer.derivO})).factors := by
    intro hc
    exact hv2 ((HeightOneSpectrum.le_count_iff v derivO_ne_zero 2).1 hc)
  omega

private lemma count_deriv_eq_zero {v : HeightOneSpectrum (𝓞 K28Cubic.K)}
    (hv : BigPrimeKummer.derivO ∉ v.asIdeal) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (derivKUnit : K28Cubic.K)) = 0 := by
  change FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K BigPrimeKummer.derivO)) = 0
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coeIdeal (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (v := v) deriv_span_ne_zero]
  norm_cast
  have h1 : ¬ 1 ≤ Associates.count (Associates.mk v.asIdeal)
      (Associates.mk (Ideal.span {BigPrimeKummer.derivO})).factors := by
    intro hc
    exact hv (by simpa using (HeightOneSpectrum.le_count_iff v derivO_ne_zero 1).1 hc)
  omega

private lemma count_three_ramified (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    FractionalIdeal.count K28Cubic.K v
      ((BigPrimeKummer.w.asIdeal * P1.w.asIdeal * P2.w.asIdeal : Ideal (𝓞 K28Cubic.K)) :
        FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) =
      (if BigPrimeKummer.w = v then 1 else 0) +
        (if P1.w = v then 1 else 0) + (if P2.w = v then 1 else 0) := by
  classical
  simp only [FractionalIdeal.coeIdeal_mul]
  rw [FractionalIdeal.count_mul K28Cubic.K v
      (mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr BigPrimeKummer.w.ne_bot)
        (FractionalIdeal.coeIdeal_ne_zero.mpr P1.w.ne_bot))
      (FractionalIdeal.coeIdeal_ne_zero.mpr P2.w.ne_bot),
    FractionalIdeal.count_mul K28Cubic.K v
      (FractionalIdeal.coeIdeal_ne_zero.mpr BigPrimeKummer.w.ne_bot)
      (FractionalIdeal.coeIdeal_ne_zero.mpr P1.w.ne_bot),
    FractionalIdeal.count_maximal, FractionalIdeal.count_maximal,
    FractionalIdeal.count_maximal]

private lemma ofK28_mem_fullPlaces_of_deriv_mem {v : HeightOneSpectrum (𝓞 K28Cubic.K)}
    (hv : BigPrimeKummer.derivO ∈ v.asIdeal) : ofK28 v ∈ fullPlaces := by
  let q := (v.asIdeal.under ℤ).absNorm
  have hq : q.Prime := Nat.absNorm_under_prime v.asIdeal
  have hprimes : v.asIdeal ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
    exact ⟨v.isPrime, Int.liesOver_span_absNorm v.asIdeal⟩
  have hunder : (ofK28 v).under (𝓞 ℚ) = place q hq :=
    ofK28_under_place q hq v hprimes
  have hqdiv : q ∣ 2 * ElkiesBK.ΔZ := under_absNorm_dvd_two_ΔZ_of_deriv_mem v hv
  have hbad : place q hq ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
    apply Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd.mpr
    simpa only [natGenerator_place] using hqdiv
  apply (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) (ofK28 v)).mpr
  rw [hunder]
  exact hbad

private noncomputable def ramifiedPrime0 (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    (Ideal (𝓞 K28Cubic.K))⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

private noncomputable def threeRamified0 : (Ideal (𝓞 K28Cubic.K))⁰ :=
  ramifiedPrime0 BigPrimeKummer.w * ramifiedPrime0 P1.w * ramifiedPrime0 P2.w

private lemma count_threeRamified0_eq_deriv (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∉ {w | ofK28 w ∈ smallPlaces}) :
    FractionalIdeal.count K28Cubic.K v
      ((threeRamified0 : Ideal (𝓞 K28Cubic.K)) : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) =
      FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (derivKUnit : K28Cubic.K)) := by
  change FractionalIdeal.count K28Cubic.K v
      ((BigPrimeKummer.w.asIdeal * P1.w.asIdeal * P2.w.asIdeal : Ideal (𝓞 K28Cubic.K)) :
        FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) = _
  by_cases hd : BigPrimeKummer.derivO ∈ v.asIdeal
  · have hvfull : ofK28 v ∈ fullPlaces := ofK28_mem_fullPlaces_of_deriv_mem hd
    have hvnew : ofK28 v ∈ newPlaces := by
      by_contra hn
      exact hv ⟨hvfull, hn⟩
    rw [newPlaces_eq_sixPlaces] at hvnew
    simp only [sixPlaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hvnew
    rcases hvnew with h | h | h | h | h | h
    · have hvv := ofK28_injective h
      subst v
      rw [count_three_ramified, count_deriv_eq_one BigPrimeKummer.deriv_mem_w
        BigPrimeKummer.deriv_not_mem_w_sq]
      simp [Ne.symm w0_ne_w1, Ne.symm w0_ne_w2]
    · have hvv := ofK28_injective h
      subst v
      rw [count_three_ramified, count_deriv_eq_zero BigPrimeKummer.deriv_not_mem_u]
      simp [w0_ne_u0, w1_ne_u0, w2_ne_u0]
    · have hvv := ofK28_injective h
      subst v
      rw [count_three_ramified, count_deriv_eq_one P1.deriv_mem_w P1.deriv_not_mem_w_sq]
      simp [w0_ne_w1, Ne.symm w1_ne_w2]
    · have hvv := ofK28_injective h
      subst v
      rw [count_three_ramified, count_deriv_eq_zero P1.deriv_not_mem_u]
      simp [w0_ne_u1, w1_ne_u1, w2_ne_u1]
    · have hvv := ofK28_injective h
      subst v
      rw [count_three_ramified, count_deriv_eq_one P2.deriv_mem_w P2.deriv_not_mem_w_sq]
      simp [w0_ne_w2, w1_ne_w2]
    · have hvv := ofK28_injective h
      subst v
      rw [count_three_ramified, count_deriv_eq_zero P2.deriv_not_mem_u]
      simp [w0_ne_u2, w1_ne_u2, w2_ne_u2]
  · have hw0 : BigPrimeKummer.w ≠ v := by
      intro h
      exact hd (h ▸ BigPrimeKummer.deriv_mem_w)
    have hw1 : P1.w ≠ v := by
      intro h
      exact hd (h ▸ P1.deriv_mem_w)
    have hw2 : P2.w ≠ v := by
      intro h
      exact hd (h ▸ P2.deriv_mem_w)
    rw [count_three_ramified, count_deriv_eq_zero hd]
    simp [hw0, hw1, hw2]

private lemma threeRamified0_mem_closure :
    ClassGroup.mk0 threeRamified0 ∈ Subgroup.closure
      (HeightOneSpectrum.classGroupMk '' {v | ofK28 v ∈ smallPlaces}) := by
  exact FractionalIdeal.mk0_mem_closure_of_count_eq
    (K := K28Cubic.K) (x := derivKUnit) count_threeRamified0_eq_deriv

private lemma factorClassGroupEquiv_symm_classGroupMk
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    factorClassGroupEquiv_K28.symm v.classGroupMk = (ofK28 v).classGroupMk := by
  apply factorClassGroupEquiv_K28.injective
  simp only [MulEquiv.apply_symm_apply, factorClassGroupEquiv_ofK28]

private noncomputable def smallExtension : ClassGroup (𝓞 K28Cubic.K) →*
    ClassGroup (smallPlaces.integer FactorField) :=
  (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)).comp
    factorClassGroupEquiv_K28.symm

private lemma smallExtension_classGroupMk (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    smallExtension v.classGroupMk =
      ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (ofK28 v).classGroupMk := by
  change ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
    (factorClassGroupEquiv_K28.symm v.classGroupMk) = _
  rw [factorClassGroupEquiv_symm_classGroupMk]

private lemma smallExtension_threeRamified0 : smallExtension (ClassGroup.mk0 threeRamified0) = 1 := by
  have hle : Subgroup.closure
      (HeightOneSpectrum.classGroupMk '' {v | ofK28 v ∈ smallPlaces}) ≤
      MonoidHom.ker smallExtension := by
    rw [Subgroup.closure_le]
    rintro x ⟨v, hv, rfl⟩
    change smallExtension v.classGroupMk = 1
    rw [smallExtension_classGroupMk, ← MonoidHom.mem_ker,
      IsDedekindDomain.SInteger.ker_extendedHom FactorField smallPlaces]
    exact Subgroup.subset_closure ⟨ofK28 v, hv, rfl⟩
  exact MonoidHom.mem_ker.mp (hle threeRamified0_mem_closure)

private lemma classGroup_mk0_threeRamified0 :
    ClassGroup.mk0 threeRamified0 =
      BigPrimeKummer.w.classGroupMk * P1.w.classGroupMk * P2.w.classGroupMk := by
  change ClassGroup.mk0
      (ramifiedPrime0 BigPrimeKummer.w * ramifiedPrime0 P1.w * ramifiedPrime0 P2.w) =
    ClassGroup.mk0 (ramifiedPrime0 BigPrimeKummer.w) *
      ClassGroup.mk0 (ramifiedPrime0 P1.w) * ClassGroup.mk0 (ramifiedPrime0 P2.w)
  rw [map_mul, map_mul]

private lemma extendedHom_three_ramified :
    ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (ofK28 BigPrimeKummer.w).classGroupMk *
      ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (ofK28 P1.w).classGroupMk *
      ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (ofK28 P2.w).classGroupMk = 1 := by
  have h := smallExtension_threeRamified0
  rw [classGroup_mk0_threeRamified0, map_mul, map_mul,
    smallExtension_classGroupMk, smallExtension_classGroupMk, smallExtension_classGroupMk] at h
  exact h

/-- The three actual ramified classes sum to zero in the small-localized class group modulo two. -/
theorem largeRamifiedClass_sum_eq_zero :
    largeRamifiedClass 0 + largeRamifiedClass 1 + largeRamifiedClass 2 = 0 := by
  have h := congrArg (fun x : ClassGroup (smallPlaces.integer FactorField) =>
    ClassRankMatrix.modTwoQuot (Additive (ClassGroup (smallPlaces.integer FactorField)))
      (Additive.ofMul x)) extendedHom_three_ramified
  simpa [largeRamifiedClass, vr] using h

/-- The third actual ramified class is the sum of the first two over `F₂`. -/
theorem largeRamifiedClass_two_eq_add :
    largeRamifiedClass 2 = largeRamifiedClass 0 + largeRamifiedClass 1 := by
  have hzneg := eq_neg_of_add_eq_zero_right largeRamifiedClass_sum_eq_zero
  simpa only [neg_add, ZModModule.neg_eq_self] using hzneg

/-- The actual three-generator ramified subspace has dimension at most two. -/
theorem finrank_largeRamifiedW_le_two : Module.finrank (ZMod 2) largeRamifiedW ≤ 2 := by
  have hbound := Elkies28.CoreExact.finrank_span_three_le_two
    (largeRamifiedClass 0) (largeRamifiedClass 1) (largeRamifiedClass 2)
    largeRamifiedClass_two_eq_add
  have hvec : ![largeRamifiedClass 0, largeRamifiedClass 1, largeRamifiedClass 2] =
      largeRamifiedClass := by
    funext i
    fin_cases i <;> rfl
  rw [largeRamifiedW, ← hvec]
  exact hbound

end
end Elkies28.LargeRamifiedUpperBound

#print sig Elkies28.LargeRamifiedUpperBound.largeRamifiedClass_sum_eq_zero
#print axioms Elkies28.LargeRamifiedUpperBound.largeRamifiedClass_sum_eq_zero
#print sig Elkies28.LargeRamifiedUpperBound.largeRamifiedClass_two_eq_add
#print axioms Elkies28.LargeRamifiedUpperBound.largeRamifiedClass_two_eq_add
#print sig Elkies28.LargeRamifiedUpperBound.finrank_largeRamifiedW_le_two
#print axioms Elkies28.LargeRamifiedUpperBound.finrank_largeRamifiedW_le_two

