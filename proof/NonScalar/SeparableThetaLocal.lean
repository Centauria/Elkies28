import K28Special
import NonScalar.RawArithmetic
import K28PrimeThree

/-!
# Exact local certificates at simple `theta`-Kummer places

This file is deliberately local: it does not factor the norm of a whole row and
uses no completed local field.  At an unramified prime `v` above an arbitrary
rational prime `p`, a finite simple-root Hensel approximation to `theta`, plus
the *linear* residue `s-b*r`, determines the exact `v`-adic order of `s-b*theta`.

The norm polynomial `s^3+A*s*b^2+C*b^3` is also recorded below.  It is not the
Hensel equation for `theta`; using it for that purpose would be incorrect.  In
particular, the derivative check here is `3*r^2+A`, the derivative of the
minimal polynomial `X^3+A*X+C` of `theta`.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.NonScalar.SeparableThetaLocal

noncomputable section

open Elkies28 Elkies28.K28PrimeThree Elkies28.K28Special Elkies28.GeneralKummer

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private abbrev O := 𝓞 K28Cubic.K

/-- An integral finite Hensel approximation and an exact residual digit.

`r0` labels the residue of `theta`; `r` is its lift to depth at least `e+1`.
The exact order is certified for every pair of integers `a,b`, including zero
and scalar-looking pairs, whenever all hypotheses hold. -/
structure ThetaLocalCertificate where
  r : ℤ
  quotient : ℤ
  e : ℕ
  d : ℤ
  depth : ℕ

/-- The integer residual of an arbitrary scaled raw row at an approximate root. -/
def thetaScaledResidue (a b r : ℤ) : ℤ :=
  (a * K28Cubic.c1 - b * K28Cubic.k) - b * r

/-- The exact integer norm, independently useful for cross-checking total support. -/
def thetaScaledNormResidue (a b r : ℤ) : ℤ :=
  RawArithmetic.rawLinearNorm (thetaScaledResidue a b r) b

/-- All finite arithmetic checks.  The first four clauses concern the actual
minimal polynomial of `theta`, not the norm polynomial. -/
def ThetaLocalCertificate.ValidAt (p : ℕ) [Fact p.Prime]
    (x : ThetaLocalCertificate) (r0 a b : ℤ) : Prop :=
  (p : ℤ) ∣ x.r - r0 ∧
  (p : ℤ) ^ x.depth ∣ x.r ^ 3 + K28Cubic.cubA * x.r + K28Cubic.cubC ∧
  x.e + 1 ≤ x.depth ∧
  ¬(p : ℤ) ∣ 3 * x.r ^ 2 + K28Cubic.cubA ∧
  thetaScaledResidue a b x.r = (p : ℤ) ^ x.e * x.d + (p : ℤ) ^ (x.e + 1) * x.quotient ∧
  ¬(p : ℤ) ^ (x.e + 1) ∣ (p : ℤ) ^ x.e * x.d

instance (p : ℕ) [Fact p.Prime] (x : ThetaLocalCertificate) (r0 a b : ℤ) :
    Decidable (x.ValidAt p r0 a b) := by
  unfold ThetaLocalCertificate.ValidAt
  infer_instance

/-- The explicit norm polynomial, kept separate from the Hensel certificate. -/
lemma thetaScaledNormResidue_eq (a b r : ℤ) :
    thetaScaledNormResidue a b r =
      thetaScaledResidue a b r ^ 3 +
        K28Cubic.cubA * thetaScaledResidue a b r * b ^ 2 + K28Cubic.cubC * b ^ 3 := rfl

lemma h_eval_arith (r : ℤ) : K28Cubic.h.eval r = r ^ 3 + K28Cubic.cubA * r + K28Cubic.cubC := by
  simp [K28Cubic.h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]

lemma h_derivative_eval_arith (r : ℤ) :
    K28Cubic.h.derivative.eval r = 3 * r ^ 2 + K28Cubic.cubA := by
  simp [K28Cubic.h, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow]

/-! Generic contraction and finite-Hensel lemmas.  They are public so generated
specializations need no private implementation details. -/

lemma prime_pow_dvd_span_of_int_pow_dvd (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (a : ℤ) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (hdvd : (p : ℤ) ^ n ∣ a) :
    v.asIdeal ^ n ∣ Ideal.span {algebraMap ℤ O a} := by
  have hpbot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [(Fact.out : p.Prime).ne_zero]
  have hle := Ideal.le_pow_ramificationIdx'
    (p := Ideal.span {(p : ℤ)}) (P := v.asIdeal)
  have he : (Ideal.span {(p : ℤ)} : Ideal ℤ).ramificationIdx' v.asIdeal = 1 :=
    (Ideal.ramificationIdx'_eq_ramificationIdx
      (Ideal.span {(p : ℤ)}) v.asIdeal hpbot).trans hram
  rw [he, pow_one] at hle
  have hP : v.asIdeal ∣ Ideal.map (algebraMap ℤ O) (Ideal.span {(p : ℤ)}) :=
    Ideal.dvd_iff_le.mpr hle
  have hPn := pow_dvd_pow_of_dvd hP n
  apply hPn.trans
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, ← map_pow]
  exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
    (map_dvd (algebraMap ℤ O) hdvd)

lemma int_pow_dvd_of_map_mem_pow (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (a : ℤ) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (ha : algebraMap ℤ O a ∈ v.asIdeal ^ n) : (p : ℤ) ^ n ∣ a := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out)
  let vp : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)},
      (Ideal.span_singleton_prime hp0).mpr hpprime,
      by simp [(Fact.out : p.Prime).ne_zero]⟩
  letI : v.asIdeal.LiesOver vp.asIdeal := by
    dsimp [vp]
    infer_instance
  have hval : v.intValuation (algebraMap ℤ O a) ≤ WithZero.exp (-(n : ℤ)) :=
    (v.intValuation_le_pow_iff_mem _ n).mpr ha
  have hlies := HeightOneSpectrum.intValuation_liesOver vp v a
  rw [hram, pow_one] at hlies
  have hval0 : vp.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by rwa [hlies]
  have ha0 : a ∈ vp.asIdeal ^ n := (vp.intValuation_le_pow_iff_mem a n).mp hval0
  change a ∈ (Ideal.span {(p : ℤ)}) ^ n at ha0
  rw [Ideal.span_singleton_pow] at ha0
  exact Ideal.mem_span_singleton.mp ha0

lemma sub_mem_pow_of_prime_pow_dvd_eval
    (v : HeightOneSpectrum O) (f : O[X]) (r θ : O) (n : ℕ)
    (hroot : f.eval θ = 0) (hθr : θ - r ∈ v.asIdeal)
    (hderiv : f.derivative.eval r ∉ v.asIdeal)
    (hpow : v.asIdeal ^ n ∣ Ideal.span {f.eval r}) : θ - r ∈ v.asIdeal ^ n := by
  let g := f /ₘ (X - C r)
  have hderivθ : f.derivative.eval θ ∉ v.asIdeal := by
    intro hθ
    apply hderiv
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub θ r f.derivative
    have hd : f.derivative.eval θ - f.derivative.eval r ∈ v.asIdeal := by
      rw [hc]
      exact v.asIdeal.mul_mem_right c hθr
    have := v.asIdeal.sub_mem hθ hd
    simpa only [sub_sub_cancel] using this
  have hg : g.eval θ ∉ v.asIdeal := by
    intro hmem
    apply hderivθ
    have hid := congrArg (Polynomial.eval θ)
      (Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f r)
    rw [← hid]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    exact v.asIdeal.add_mem hmem (v.asIdeal.mul_mem_right _ hθr)
  have hfactor : (θ - r) * g.eval θ = -f.eval r := by
    have hid := congrArg (Polynomial.eval θ)
      (Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic f r)
    simpa [g, hroot] using hid
  have hprod : v.asIdeal ^ n ∣ Ideal.span {θ - r} * Ideal.span {g.eval θ} := by
    rw [Ideal.span_singleton_mul_span_singleton, hfactor]
    simpa using hpow
  have hdvd : v.asIdeal ^ n ∣ Ideal.span {θ - r} :=
    v.prime.pow_dvd_of_dvd_mul_right n
      (by simpa only [Ideal.dvd_span_singleton] using hg) hprod
  exact Ideal.dvd_span_singleton.mp hdvd

lemma theta_sub_base_of_cong (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (r r0 : ℤ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hθ0 : theta - algebraMap ℤ O r0 ∈ v.asIdeal)
    (hsub : (p : ℤ) ∣ r - r0) : theta - algebraMap ℤ O r ∈ v.asIdeal := by
  have hp : algebraMap ℤ O (p : ℤ) ∈ v.asIdeal :=
    (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hr : algebraMap ℤ O r - algebraMap ℤ O r0 ∈ v.asIdeal := by
    obtain ⟨c, hc⟩ := hsub
    rw [← map_sub, hc, map_mul]
    exact v.asIdeal.mul_mem_right _ hp
  have ht := v.asIdeal.sub_mem hθ0 hr
  convert ht using 1 <;> ring

lemma derivative_not_mem (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (r : ℤ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hder : ¬(p : ℤ) ∣ 3 * r ^ 2 + K28Cubic.cubA) :
    aeval (algebraMap ℤ O r) K28Cubic.h.derivative ∉ v.asIdeal := by
  intro hmem
  apply hder
  rw [← h_derivative_eval_arith]
  have hm : algebraMap ℤ O (K28Cubic.h.derivative.eval r) ∈ v.asIdeal := by
    simpa only [aeval_def, Polynomial.eval_map, Polynomial.eval₂_at_apply] using hmem
  have hd := int_pow_dvd_of_map_mem_pow p v (K28Cubic.h.derivative.eval r) 1 hram
    (by simpa using hm)
  simpa using hd

/-- Genuine finite simple-root Hensel lifting at an arbitrary unramified place. -/
theorem theta_sub_mem_pow (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (r r0 : ℤ) (depth : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθ0 : theta - algebraMap ℤ O r0 ∈ v.asIdeal)
    (hder : ¬(p : ℤ) ∣ 3 * r ^ 2 + K28Cubic.cubA)
    (hsub : (p : ℤ) ∣ r - r0)
    (hdvd : (p : ℤ) ^ depth ∣ r ^ 3 + K28Cubic.cubA * r + K28Cubic.cubC) :
    theta - algebraMap ℤ O r ∈ v.asIdeal ^ depth := by
  apply sub_mem_pow_of_prime_pow_dvd_eval v
    (K28Cubic.h.map (algebraMap ℤ O)) (algebraMap ℤ O r) theta depth
  · have hroot : aeval theta K28Cubic.h = 0 := by
      rw [← minpoly_theta]
      exact minpoly.aeval ℤ theta
    simpa [aeval_def, Polynomial.eval_map] using hroot
  · exact theta_sub_base_of_cong p v r r0 hθ0 hsub
  · simpa only [Polynomial.derivative_map, aeval_def, Polynomial.eval_map,
      Polynomial.eval₂_at_apply] using derivative_not_mem p v r hram hder
  · simpa only [Polynomial.eval_map_apply, h_eval_arith] using
      (prime_pow_dvd_span_of_int_pow_dvd p v
        (r ^ 3 + K28Cubic.cubA * r + K28Cubic.cubC) depth hram hdvd)

/-- The numerator-only consequence, before any residual exactness check. -/
theorem scaledRaw_mem_pow_of_approx (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (r : ℤ) (depth : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθ : theta - algebraMap ℤ O r ∈ v.asIdeal ^ depth) (a b : ℤ)
    (hres : (p : ℤ) ^ depth ∣ thetaScaledResidue a b r) :
    K28RowSixteen.scaledRaw a b ∈ v.asIdeal ^ depth := by
  have hs : algebraMap ℤ O (thetaScaledResidue a b r) ∈ v.asIdeal ^ depth := by
    apply Ideal.dvd_span_singleton.mp
    exact prime_pow_dvd_span_of_int_pow_dvd p v _ depth hram hres
  have hb : algebraMap ℤ O b * (theta - algebraMap ℤ O r) ∈ v.asIdeal ^ depth :=
    Ideal.mul_mem_left _ _ hθ
  have hh := (v.asIdeal ^ depth).sub_mem hs hb
  convert hh using 1 <;>
    simp only [K28RowSixteen.scaledRaw, thetaScaledResidue, algebraMap_int_eq, eq_intCast] <;>
    push_cast <;> ring

lemma scaledRaw_mem_of_valid (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (r0 a b : ℤ) (cert : ThetaLocalCertificate)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθ0 : theta - algebraMap ℤ O r0 ∈ v.asIdeal)
    (valid : cert.ValidAt p r0 a b) :
    K28RowSixteen.scaledRaw a b - (p : O) ^ cert.e * (cert.d : O) ∈
      v.asIdeal ^ (cert.e + 1) := by
  rcases valid with ⟨hr, hh, hedepth, hder, hres, hd⟩
  have hθdepth := theta_sub_mem_pow p v cert.r r0 cert.depth hram hθ0 hder hr hh
  have hθ : theta - algebraMap ℤ O cert.r ∈ v.asIdeal ^ (cert.e + 1) :=
    Ideal.pow_le_pow_right hedepth hθdepth
  have hp : (p : O) ∈ v.asIdeal := by
    exact_mod_cast (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hpow : ((p : O) ^ (cert.e + 1)) * (cert.quotient : O) ∈
      v.asIdeal ^ (cert.e + 1) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp (cert.e + 1))
  have hmul : -(b : O) * (theta - algebraMap ℤ O cert.r) ∈ v.asIdeal ^ (cert.e + 1) := by
    simpa only [neg_mul, neg_neg] using
      (v.asIdeal ^ (cert.e + 1)).neg_mem (Ideal.mul_mem_left _ (b : O) hθ)
  rw [show K28RowSixteen.scaledRaw a b - (p : O) ^ cert.e * (cert.d : O) =
      (p : O) ^ (cert.e + 1) * (cert.quotient : O) -
        (b : O) * (theta - algebraMap ℤ O cert.r) by
    calc
      _ = ((thetaScaledResidue a b cert.r - (p : ℤ) ^ cert.e * cert.d : ℤ) : O) -
          (b : O) * (theta - algebraMap ℤ O cert.r) := by
        simp only [K28RowSixteen.scaledRaw, thetaScaledResidue, map_sub, map_mul,
          map_pow, algebraMap_int_eq, eq_intCast, Int.cast_sub, Int.cast_mul,
          Int.cast_natCast, Int.cast_pow]
        ring
      _ = _ := by
        rw [show thetaScaledResidue a b cert.r - (p : ℤ) ^ cert.e * cert.d =
            (p : ℤ) ^ (cert.e + 1) * cert.quotient by rw [hres]; ring]
        push_cast
        ring]
  convert Ideal.add_mem _ hpow hmul using 1 <;> ring

lemma exact_of_sub_mem_pow (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (z : O) (d : ℤ) (e : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hm : z - (p : O) ^ e * (d : O) ∈ v.asIdeal ^ (e + 1))
    (hd : ¬(p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ e * d) :
    z ∈ v.asIdeal ^ e ∧ z ∉ v.asIdeal ^ (e + 1) := by
  have hp : (p : O) ∈ v.asIdeal := by
    exact_mod_cast (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have ht : (p : O) ^ e * (d : O) ∈ v.asIdeal ^ e :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp e)
  constructor
  · have hm' : z - (p : O) ^ e * (d : O) ∈ v.asIdeal ^ e :=
      Ideal.pow_le_pow_right (Nat.le_succ e) hm
    have heq : z = (z - (p : O) ^ e * (d : O)) + (p : O) ^ e * (d : O) := by ring
    rw [heq]
    exact Ideal.add_mem _ hm' ht
  · intro hz
    have ht' : (p : O) ^ e * (d : O) ∈ v.asIdeal ^ (e + 1) := by
      have hsub := (v.asIdeal ^ (e + 1)).sub_mem hz hm
      convert hsub using 1 <;> ring
    apply hd
    apply int_pow_dvd_of_map_mem_pow p v ((p : ℤ) ^ e * d) (e + 1) hram
    convert ht' using 1 <;> simp only [map_mul, map_pow] <;> norm_cast

/-- Exact local order at a public arbitrary `HeightOneSpectrum`, with no index
hypothesis: unramified contraction is supplied directly. -/
theorem theta_exact (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (r0 a b : ℤ) (cert : ThetaLocalCertificate)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθ0 : theta - algebraMap ℤ O r0 ∈ v.asIdeal)
    (valid : cert.ValidAt p r0 a b) :
    K28RowSixteen.scaledRaw a b ∈ v.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ v.asIdeal ^ (cert.e + 1) := by
  exact exact_of_sub_mem_pow p v _ cert.d cert.e hram
    (scaledRaw_mem_of_valid p v r0 a b cert hram hθ0 valid) valid.2.2.2.2.2

/-- Ideal divisibility form, for consumers that do not need membership notation. -/
theorem theta_exact_ideal (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (r0 a b : ℤ) (cert : ThetaLocalCertificate)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθ0 : theta - algebraMap ℤ O r0 ∈ v.asIdeal)
    (valid : cert.ValidAt p r0 a b) :
    v.asIdeal ^ cert.e ∣ Ideal.span {K28RowSixteen.scaledRaw a b} ∧
      ¬v.asIdeal ^ (cert.e + 1) ∣ Ideal.span {K28RowSixteen.scaledRaw a b} := by
  simpa only [Ideal.dvd_span_singleton] using theta_exact p v r0 a b cert hram hθ0 valid

/-- In exponent zero, no Hensel lift at all is needed: a base simple derivative
and a nondivisible linear residue prove both membership and exclusion. -/
theorem theta_exact_zero_of_base (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (r0 a b : ℤ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθ0 : theta - algebraMap ℤ O r0 ∈ v.asIdeal)
    (hder : ¬(p : ℤ) ∣ 3 * r0 ^ 2 + K28Cubic.cubA)
    (hres : ¬(p : ℤ) ∣ thetaScaledResidue a b r0) :
    K28RowSixteen.scaledRaw a b ∈ v.asIdeal ^ 0 ∧
      K28RowSixteen.scaledRaw a b ∉ v.asIdeal ^ 1 := by
  constructor
  · simp
  · intro hz1
    have hz : K28RowSixteen.scaledRaw a b ∈ v.asIdeal := by simpa using hz1
    have hh := v.asIdeal.add_mem hz (v.asIdeal.mul_mem_left (algebraMap ℤ O b) hθ0)
    have hm : algebraMap ℤ O (thetaScaledResidue a b r0) ∈ v.asIdeal := by
      convert hh using 1 <;>
        simp only [K28RowSixteen.scaledRaw, thetaScaledResidue, map_add, map_sub, map_mul,
          algebraMap_int_eq, eq_intCast] <;> push_cast <;> ring
    apply hres
    have hd := int_pow_dvd_of_map_mem_pow p v _ 1 hram (by simpa using hm)
    simpa using hd

/-! ## Transport from an actual auxiliary Kummer place

The next three lemmas are independent of any particular auxiliary generator.
They turn its displayed quadratic expression for `D*theta`, together with a
Bezout inverse of `D` modulo `p`, into the requested base residue of `theta`.
-/

lemma kummer_aux_sub_mem (g : O) (p n : ℕ) [Fact p.Prime]
    (hexp : ¬p ∣ RingOfIntegers.exponent g) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod g p)
    (r k : ℤ) (hQlin : Q = K28Special.Qadd n) (hres : r + (n : ℤ) = (p : ℤ) * k) :
    g - algebraMap ℤ O r ∈
      (GeneralKummer.primeQ g p Q hexp hQ).asIdeal := by
  have hadd : g + algebraMap ℤ O (n : ℤ) ∈
      (GeneralKummer.primeQ g p Q hexp hQ).asIdeal := by
    rw [GeneralKummer.primeQ_eq_span g p Q hexp hQ]
    have hm : aeval g Q = g + algebraMap ℤ O (n : ℤ) := by
      rw [hQlin]
      simp [K28Special.Qadd, aeval_def]
    rw [← hm]
    exact Ideal.subset_span (by simp)
  letI : (GeneralKummer.primeQ g p Q hexp hQ).asIdeal.LiesOver
      (Ideal.span {(p : ℤ)}) := (GeneralKummer.primeQ_mem g p Q hexp hQ).2
  have hp : algebraMap ℤ O (p : ℤ) ∈
      (GeneralKummer.primeQ g p Q hexp hQ).asIdeal :=
    (Ideal.mem_of_liesOver _ (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hint : algebraMap ℤ O (r + (n : ℤ)) ∈
      (GeneralKummer.primeQ g p Q hexp hQ).asIdeal := by
    rw [hres, map_mul]
    exact Ideal.mul_mem_right _ _ hp
  have h := (GeneralKummer.primeQ g p Q hexp hQ).asIdeal.sub_mem hadd hint
  convert h using 1 <;> simp only [map_add, map_natCast] <;> ring

lemma quadratic_transport_root (g : O) (v : HeightOneSpectrum O)
    (D C B p r t c k q : ℤ)
    (htransport : algebraMap ℤ O D * theta = algebraMap ℤ O C +
      algebraMap ℤ O B * g + g ^ 2)
    (hp : algebraMap ℤ O p ∈ v.asIdeal) (hgr : g - algebraMap ℤ O r ∈ v.asIdeal)
    (hbez : c * D - p * k = 1)
    (hroot : t * D - (C + r * B + r ^ 2) = p * q) :
    theta - algebraMap ℤ O t ∈ v.asIdeal := by
  let S : ℤ := C + r * B + r ^ 2
  have hz : algebraMap ℤ O D * theta -
      (algebraMap ℤ O C + algebraMap ℤ O B * g + g ^ 2) ∈ v.asIdeal := by
    rw [htransport]
    simp
  have hE : algebraMap ℤ O D * theta - algebraMap ℤ O S ∈ v.asIdeal := by
    have heq : algebraMap ℤ O D * theta - algebraMap ℤ O S =
        (algebraMap ℤ O D * theta -
          (algebraMap ℤ O C + algebraMap ℤ O B * g + g ^ 2)) +
          algebraMap ℤ O B * (g - algebraMap ℤ O r) +
          (g - algebraMap ℤ O r) * (g + algebraMap ℤ O r) := by
      dsimp [S]
      push_cast
      ring
    rw [heq]
    exact v.asIdeal.add_mem (v.asIdeal.add_mem hz
      (v.asIdeal.mul_mem_left _ hgr)) (v.asIdeal.mul_mem_right _ hgr)
  have hcast {x : ℤ} (hx : p ∣ x) : algebraMap ℤ O x ∈ v.asIdeal := by
    obtain ⟨w, rfl⟩ := hx
    rw [map_mul]
    exact v.asIdeal.mul_mem_right _ hp
  have hc : algebraMap ℤ O (t * D - S) ∈ v.asIdeal := hcast ⟨q, hroot⟩
  have hpk : algebraMap ℤ O (p * k) * theta ∈ v.asIdeal :=
    v.asIdeal.mul_mem_right theta (hcast ⟨k, rfl⟩)
  have hpt : algebraMap ℤ O (p * (t * k)) ∈ v.asIdeal := hcast ⟨t * k, rfl⟩
  have hid : theta - algebraMap ℤ O t =
      algebraMap ℤ O c * (algebraMap ℤ O D * theta - algebraMap ℤ O S) -
      algebraMap ℤ O (p * k) * theta + algebraMap ℤ O (p * (t * k)) -
      algebraMap ℤ O c * algebraMap ℤ O (t * D - S) := by
    have hb0 : (c : O) * (D : O) - (p : O) * (k : O) = 1 := by
      exact_mod_cast hbez
    have hb : algebraMap ℤ O c * algebraMap ℤ O D - algebraMap ℤ O p * k = 1 := by
      simpa only [algebraMap_int_eq, eq_intCast] using hb0
    calc
      _ = (algebraMap ℤ O c * algebraMap ℤ O D - algebraMap ℤ O p * k) *
          (theta - algebraMap ℤ O t) := by rw [hb, one_mul]
      _ = _ := by push_cast; ring_nf; ac_rfl
  rw [hid]
  exact v.asIdeal.sub_mem (v.asIdeal.add_mem
    (v.asIdeal.sub_mem (v.asIdeal.mul_mem_left _ hE) hpk) hpt)
    (v.asIdeal.mul_mem_left _ hc)

/-- The common eta-to-theta transport used at the actual split primes 7,11,13. -/
def etaTransportD : ℤ := -69043295714402138353376748510210837676894689434302674
def etaTransportC : ℤ := -477846132838016545483767311994021463925059998869756371697804672685402165684154843
def etaTransportB : ℤ := 1286292667421777548566287022027195060870

lemma eta_transport :
    algebraMap ℤ O etaTransportD * theta = algebraMap ℤ O etaTransportC +
      algebraMap ℤ O etaTransportB * K28EtaGenerator.eta + K28EtaGenerator.eta ^ 2 := by
  apply NumberField.RingOfIntegers.coe_injective (K := K28Cubic.K)
  change (etaTransportD : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ =
    etaTransportC + etaTransportB * K28EtaGenerator.xi + K28EtaGenerator.xi ^ 2
  have hr := K28PrimeThree.root_cubic
  simp only [K28Cubic.cubA, K28Cubic.cubC] at hr
  simp only [etaTransportD, etaTransportC, etaTransportB,
    K28EtaGenerator.xi, K28EtaGenerator.xiD, K28Cubic.c1, K28Cubic.k,
    K28Cubic.cubA, K28Cubic.cubC]
  field_simp
  linear_combination ((6873035683991893674993858498 : K28Cubic.K) -
    AdjoinRoot.root K28Cubic.hQ) * hr

/-- The common delta-to-theta transport used at the actual simple places 17,19. -/
def deltaTransportD : ℤ := 19940222574194020891509784532781330498769598033972123130
def deltaTransportC : ℤ := -1145624259865341587244270293863431463061873870719891075124748548730480
def deltaTransportB : ℤ := -557236480787927473647634638168624423363056

lemma delta_transport :
    algebraMap ℤ O deltaTransportD * theta = algebraMap ℤ O deltaTransportC +
      algebraMap ℤ O deltaTransportB * IntermediatePrimes.delta + IntermediatePrimes.delta ^ 2 := by
  apply NumberField.RingOfIntegers.coe_injective (K := K28Cubic.K)
  change (deltaTransportD : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ =
    deltaTransportC + deltaTransportB * IntermediatePrimes.deltaK + IntermediatePrimes.deltaK ^ 2
  have hc1 : (K28Cubic.c1 : K28Cubic.K) ≠ 0 := by norm_num [K28Cubic.c1]
  unfold IntermediatePrimes.deltaK
  field_simp [hc1]
  have hr := root_cubic
  norm_num [K28Cubic.cubA, K28Cubic.cubC] at hr
  norm_num [deltaTransportD, deltaTransportC, deltaTransportB,
    IntermediatePrimes.deltaU, IntermediatePrimes.deltaV,
    K28Cubic.c1, K28Cubic.cubA, K28Cubic.cubC]
  linear_combination (-(AdjoinRoot.root K28Cubic.hQ + 57452932413502)) * hr

/-! ## The five actual simple retained places -/

lemma prime_mem (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum O)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] : algebraMap ℤ O (p : ℤ) ∈ v.asIdeal :=
  (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.subset_span (Set.mem_singleton _))

abbrev vSeven : HeightOneSpectrum O := K28Special.column008.prime
abbrev vEleven : HeightOneSpectrum O := K28Special.column009.prime
abbrev vThirteen : HeightOneSpectrum O := K28Special.column010.prime
abbrev vSeventeen : HeightOneSpectrum O := K28Special.column012.prime
abbrev vNineteen : HeightOneSpectrum O := K28Special.column013.prime

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : vSeven.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) := K28Special.column008.mem_primesOver.2
local instance : vEleven.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := K28Special.column009.mem_primesOver.2
local instance : vThirteen.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) := K28Special.column010.mem_primesOver.2
local instance : vSeventeen.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) := K28Special.column012.mem_primesOver.2
local instance : (Ideal.span {(7 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 7
local instance : (Ideal.span {(11 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 11
local instance : (Ideal.span {(13 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 13
local instance : (Ideal.span {(17 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 17
local instance : (Ideal.span {(19 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 19
local instance : vNineteen.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := K28Special.column013.mem_primesOver.2

lemma seven_aux_root : K28PrimeSeven.eta - algebraMap ℤ O (3 : ℤ) ∈ vSeven.asIdeal :=
  kummer_aux_sub_mem K28PrimeSeven.eta 7 4 K28PrimeSeven.not_seven_dvd_exponent_eta
    (K28Special.Qadd 4) K28Special.Seven.mem4 3 1 rfl (by norm_num)
lemma eleven_aux_root : K28EtaGenerator.eta - algebraMap ℤ O (-3 : ℤ) ∈ vEleven.asIdeal :=
  kummer_aux_sub_mem K28EtaGenerator.eta 11 3
    K28PrimeElevenThirteen.Eleven.not_dvd_exponent (K28Special.Qadd 3)
    K28Special.Eleven.mem3 (-3) 0 rfl (by norm_num)
lemma thirteen_aux_root : K28EtaGenerator.eta - algebraMap ℤ O (4 : ℤ) ∈ vThirteen.asIdeal :=
  kummer_aux_sub_mem K28EtaGenerator.eta 13 9
    K28PrimeElevenThirteen.Thirteen.not_dvd_exponent (K28Special.Qadd 9)
    K28Special.Thirteen.mem9 4 1 rfl (by norm_num)
lemma seventeen_aux_root : IntermediatePrimes.delta - algebraMap ℤ O (8 : ℤ) ∈ vSeventeen.asIdeal :=
  kummer_aux_sub_mem IntermediatePrimes.delta 17 9
    IntermediatePrimes.not_seventeen_dvd_exponent_delta (K28Special.Qadd 9)
    K28Special.Seventeen.mem9 8 1 rfl (by norm_num)
lemma nineteen_aux_root : IntermediatePrimes.delta - algebraMap ℤ O (15 : ℤ) ∈ vNineteen.asIdeal :=
  kummer_aux_sub_mem IntermediatePrimes.delta 19 4
    IntermediatePrimes.not_nineteen_dvd_exponent_delta (K28Special.Qadd 4)
    K28Special.Nineteen.mem4 15 1 rfl (by norm_num)

lemma seven_theta_root : theta - algebraMap ℤ O (4 : ℤ) ∈ vSeven.asIdeal := by
  apply quadratic_transport_root K28PrimeSeven.eta vSeven etaTransportD etaTransportC etaTransportB
    7 3 4 6 (-59179967755201832874322927294466432294481162372259435)
    68263733262573792211966758816835468723921083796892444617759374730965332337394504
  · exact eta_transport
  · letI : vSeven.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) := K28Special.column008.mem_primesOver.2
    exact prime_mem 7 vSeven
  · exact seven_aux_root
  · norm_num [etaTransportD]
  · norm_num [etaTransportD, etaTransportC, etaTransportB]

lemma eleven_theta_root : theta - algebraMap ℤ O (1 : ℤ) ∈ vEleven.asIdeal := by
  apply quadratic_transport_root K28EtaGenerator.eta vEleven etaTransportD etaTransportC etaTransportB
    11 (-3) 1 3 (-18829989740291492278193658684602955730062188027537093)
    43440557530728776862160664720452560746423792672216535320021775806324868894094070
  · exact eta_transport
  · letI : vEleven.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := K28Special.column009.mem_primesOver.2
    exact prime_mem 11 vEleven
  · exact eleven_aux_root
  · norm_num [etaTransportD]
  · norm_num [etaTransportD, etaTransportC, etaTransportB]

lemma thirteen_theta_root : theta - algebraMap ℤ O (11 : ℤ) ∈ vThirteen.asIdeal := by
  apply quadratic_transport_root K28EtaGenerator.eta vThirteen etaTransportD etaTransportC etaTransportB
    13 4 11 5 (-26555113736308514751298749427004168337267188243962567)
    36757394833693580421828254710349631620510102447072496228868553314728651778967841
  · exact eta_transport
  · letI : vThirteen.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) := K28Special.column010.mem_primesOver.2
    exact prime_mem 13 vThirteen
  · exact thirteen_aux_root
  · norm_num [etaTransportD]
  · norm_num [etaTransportD, etaTransportC, etaTransportB]

lemma seventeen_theta_root : theta - algebraMap ℤ O (4 : ℤ) ∈ vSeventeen.asIdeal := by
  apply quadratic_transport_root IntermediatePrimes.delta vSeventeen deltaTransportD deltaTransportC deltaTransportB
    17 8 4 5 5864771345351182615149936627288626617285175892344742097
    67389662345024785184386298494405255794319105013115485815639989654552
  · exact delta_transport
  · letI : vSeventeen.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) := K28Special.column012.mem_primesOver.2
    exact prime_mem 17 vSeventeen
  · exact seventeen_aux_root
  · norm_num [deltaTransportD]
  · norm_num [deltaTransportD, deltaTransportC, deltaTransportB]

lemma nineteen_theta_root : theta - algebraMap ℤ O (18 : ℤ) ∈ vNineteen.asIdeal := by
  apply quadratic_transport_root IntermediatePrimes.delta vNineteen deltaTransportD deltaTransportC deltaTransportB
    19 15 18 14 14692795580985068025322999129417822472777598551347880201
    60296013677142132171084515505159255315914528388599394758880336704865
  · exact delta_transport
  · letI : vNineteen.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := K28Special.column013.mem_primesOver.2
    exact prime_mem 19 vNineteen
  · exact nineteen_aux_root
  · norm_num [deltaTransportD]
  · norm_num [deltaTransportD, deltaTransportC, deltaTransportB]

lemma seven_ramification : vSeven.asIdeal.ramificationIdx ℤ = 1 := by
  change ((GeneralKummer.primeOverQ K28PrimeSeven.eta 7 (K28Special.Qadd 4)
    K28PrimeSeven.not_seven_dvd_exponent_eta K28Special.Seven.mem4).1 :
      Ideal O).ramificationIdx ℤ = 1
  have hQ : (K28Special.Qadd 4).map (Int.castRingHom (ZMod 7)) = X + C (4 : ZMod 7) := by
    simp [K28Special.Qadd, C_ofNat]
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    K28PrimeSeven.not_seven_dvd_exponent_eta K28Special.Seven.mem4,
    K28PrimeSeven.minpoly_eta, hQ,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, Polynomial.C_neg, neg_neg] using
        (Polynomial.irreducible_X_sub_C (-4 : ZMod 7))),
    K28PrimeSeven.normalizedFactors_q_map_seven,
    (Polynomial.monic_X_add_C (4 : ZMod 7)).normalize_eq_self]
  have hne : (Polynomial.X + Polynomial.C 4 : (ZMod 7)[X]) ≠ K28PrimeSeven.sevenQuadratic := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    have hl : (Polynomial.X + Polynomial.C 4 : (ZMod 7)[X]).natDegree = 1 := by compute_degree!
    rw [hl, K28PrimeSeven.sevenQuadratic_natDegree] at hd
    omega
  simp [K28PrimeSeven.sevenFactors, hne, hne.symm]

lemma eleven_ramification : vEleven.asIdeal.ramificationIdx ℤ = 1 := by
  change ((GeneralKummer.primeOverQ K28EtaGenerator.eta 11 (K28Special.Qadd 3)
    K28PrimeElevenThirteen.Eleven.not_dvd_exponent K28Special.Eleven.mem3).1 :
      Ideal O).ramificationIdx ℤ = 1
  have hQ : (K28Special.Qadd 3).map (Int.castRingHom (ZMod 11)) = X + C (3 : ZMod 11) := by
    simp [K28Special.Qadd, C_ofNat]
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    K28PrimeElevenThirteen.Eleven.not_dvd_exponent K28Special.Eleven.mem3,
    K28EtaGenerator.minpoly_eta, hQ,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, Polynomial.C_neg, neg_neg] using
        (Polynomial.irreducible_X_sub_C (-3 : ZMod 11))),
    K28PrimeElevenThirteen.Eleven.normalizedFactors_q,
    (Polynomial.monic_X_add_C (3 : ZMod 11)).normalize_eq_self]
  have hne : (Polynomial.X + Polynomial.C 3 : (ZMod 11)[X]) ≠
      K28PrimeElevenThirteen.Eleven.quadratic := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    have hl : (Polynomial.X + Polynomial.C 3 : (ZMod 11)[X]).natDegree = 1 := by compute_degree!
    rw [hl, K28PrimeElevenThirteen.Eleven.quadratic_natDegree] at hd
    omega
  simp [K28PrimeElevenThirteen.Eleven.factors, hne, hne.symm]

lemma thirteen_ramification : vThirteen.asIdeal.ramificationIdx ℤ = 1 := by
  change ((GeneralKummer.primeOverQ K28EtaGenerator.eta 13 (K28Special.Qadd 9)
    K28PrimeElevenThirteen.Thirteen.not_dvd_exponent K28Special.Thirteen.mem9).1 :
      Ideal O).ramificationIdx ℤ = 1
  have hQ : (K28Special.Qadd 9).map (Int.castRingHom (ZMod 13)) = X + C (9 : ZMod 13) := by
    simp [K28Special.Qadd, C_ofNat]
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    K28PrimeElevenThirteen.Thirteen.not_dvd_exponent K28Special.Thirteen.mem9,
    K28EtaGenerator.minpoly_eta, hQ,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, Polynomial.C_neg, neg_neg] using
        (Polynomial.irreducible_X_sub_C (-9 : ZMod 13))),
    K28PrimeElevenThirteen.Thirteen.normalizedFactors_q,
    (Polynomial.monic_X_add_C (9 : ZMod 13)).normalize_eq_self]
  have hne : (Polynomial.X + Polynomial.C 9 : (ZMod 13)[X]) ≠
      K28PrimeElevenThirteen.Thirteen.quadratic := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    have hl : (Polynomial.X + Polynomial.C 9 : (ZMod 13)[X]).natDegree = 1 := by compute_degree!
    rw [hl, K28PrimeElevenThirteen.Thirteen.quadratic_natDegree] at hd
    omega
  simp [K28PrimeElevenThirteen.Thirteen.factors, hne, hne.symm]

lemma seventeen_ramification : vSeventeen.asIdeal.ramificationIdx ℤ = 1 := by
  change ((GeneralKummer.primeOverQ IntermediatePrimes.delta 17 (K28Special.Qadd 9)
    IntermediatePrimes.not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem9).1 :
      Ideal O).ramificationIdx ℤ = 1
  have hQ : (K28Special.Qadd 9).map (Int.castRingHom (ZMod 17)) = X + C (9 : ZMod 17) := by
    simp [K28Special.Qadd, C_ofNat]
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    IntermediatePrimes.not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem9,
    IntermediatePrimes.minpoly_delta, hQ,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, Polynomial.C_neg, neg_neg] using
        (Polynomial.irreducible_X_sub_C (-9 : ZMod 17))),
    IntermediatePrimes.normalizedFactors_deltaPoly_seventeen,
    (Polynomial.monic_X_add_C (9 : ZMod 17)).normalize_eq_self]
  have hne : (Polynomial.X + Polynomial.C 4 : (ZMod 17)[X]) ≠ Polynomial.X + Polynomial.C 9 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    norm_num only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at hh
    exact (by decide : (4 : ZMod 17) ≠ 9) hh
  simp [IntermediatePrimes.seventeenFactors, hne, hne.symm]

lemma nineteen_ramification : vNineteen.asIdeal.ramificationIdx ℤ = 1 := by
  change ((GeneralKummer.primeOverQ IntermediatePrimes.delta 19 (K28Special.Qadd 4)
    IntermediatePrimes.not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem4).1 :
      Ideal O).ramificationIdx ℤ = 1
  have hQ : (K28Special.Qadd 4).map (Int.castRingHom (ZMod 19)) = X + C (4 : ZMod 19) := by
    simp [K28Special.Qadd, C_ofNat]
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    IntermediatePrimes.not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem4,
    IntermediatePrimes.minpoly_delta, hQ,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, Polynomial.C_neg, neg_neg] using
        (Polynomial.irreducible_X_sub_C (-4 : ZMod 19))),
    IntermediatePrimes.normalizedFactors_deltaPoly_nineteen,
    (Polynomial.monic_X_add_C (4 : ZMod 19)).normalize_eq_self]
  have hne : (4 : ZMod 19) ≠ 18 := by decide
  simp [IntermediatePrimes.nineteenFactors, hne, hne.symm]

/-- Exact order of any checked integral scaled row at each actual simple retained place. -/
theorem seven_exact (a b : ℤ) (cert : ThetaLocalCertificate)
    (valid : cert.ValidAt 7 4 a b) :
    K28RowSixteen.scaledRaw a b ∈ vSeven.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ vSeven.asIdeal ^ (cert.e + 1) := by
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  letI : vSeven.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) := K28Special.column008.mem_primesOver.2
  exact theta_exact 7 vSeven 4 a b cert seven_ramification seven_theta_root valid

theorem eleven_exact (a b : ℤ) (cert : ThetaLocalCertificate)
    (valid : cert.ValidAt 11 1 a b) :
    K28RowSixteen.scaledRaw a b ∈ vEleven.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ vEleven.asIdeal ^ (cert.e + 1) := by
  letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  letI : vEleven.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := K28Special.column009.mem_primesOver.2
  exact theta_exact 11 vEleven 1 a b cert eleven_ramification eleven_theta_root valid

theorem thirteen_exact (a b : ℤ) (cert : ThetaLocalCertificate)
    (valid : cert.ValidAt 13 11 a b) :
    K28RowSixteen.scaledRaw a b ∈ vThirteen.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ vThirteen.asIdeal ^ (cert.e + 1) := by
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  letI : vThirteen.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) := K28Special.column010.mem_primesOver.2
  exact theta_exact 13 vThirteen 11 a b cert thirteen_ramification thirteen_theta_root valid

theorem seventeen_exact (a b : ℤ) (cert : ThetaLocalCertificate)
    (valid : cert.ValidAt 17 4 a b) :
    K28RowSixteen.scaledRaw a b ∈ vSeventeen.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ vSeventeen.asIdeal ^ (cert.e + 1) := by
  letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  letI : vSeventeen.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) := K28Special.column012.mem_primesOver.2
  exact theta_exact 17 vSeventeen 4 a b cert seventeen_ramification seventeen_theta_root valid

theorem nineteen_exact (a b : ℤ) (cert : ThetaLocalCertificate)
    (valid : cert.ValidAt 19 18 a b) :
    K28RowSixteen.scaledRaw a b ∈ vNineteen.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ vNineteen.asIdeal ^ (cert.e + 1) := by
  letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  letI : vNineteen.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := K28Special.column013.mem_primesOver.2
  exact theta_exact 19 vNineteen 18 a b cert nineteen_ramification nineteen_theta_root valid

end
end Elkies28.NonScalar.SeparableThetaLocal
