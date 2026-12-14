import K28Special
import NonScalar.RawArithmetic

/-!
# Lightweight exact local certificates at five

The three places above five are the Kummer--Dedekind places of the integral
generator `eta` for the factors `X+2`, `X+3`, and `X+4`.  This file proves
finite simple-root Hensel congruences directly.  In particular, no completed
local field, Kummer witness data, or matrix-wide certificate is used.

An `EtaLocalCertificate` is meaningful for arbitrary integral `a,b`.  Its
checked arithmetic assertion uses `b`, not the old encoding `n+1`.  The public
`five_vTwo_exact`, `five_vThree_exact`, and `five_vFour_exact` theorems cancel
the common denominator `basisDen`, which is congruent to one modulo five.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.NonScalar.FiveLocal

noncomputable section

open Elkies28 Elkies28.K28PrimeThree Elkies28.K28PrimeFive
open Elkies28.K28Special Elkies28.GeneralKummer

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private abbrev O := 𝓞 K28Cubic.K

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `D*theta = C+B*eta+eta^2`, with all three coefficients integral. -/
def basisDen : ℤ := 5230988218979450344035818867738487706759578760811828636017440945759885024494436
def basisC : ℤ := -10461976437958900688071637735476975413519157521623657272034881891519770048988872
def basisB : ℤ := -285408176577074155876027850088370385791007719995434048

lemma theta_power_basis_identity :
    (basisDen : K28Cubic.K) * (AdjoinRoot.root K28Cubic.hQ) =
      (basisC : K28Cubic.K) + (basisB : K28Cubic.K) * xi + xi ^ 2 := by
  have hr := K28PrimeThree.root_cubic
  simp only [K28Cubic.cubA, K28Cubic.cubC] at hr
  simp only [basisDen, basisC, basisB, xi]
  field_simp
  linear_combination (-2 - AdjoinRoot.root K28Cubic.hQ) * hr

lemma theta_power_basis_identity_int :
    algebraMap ℤ O basisDen * theta =
      algebraMap ℤ O basisC + algebraMap ℤ O basisB * eta + eta ^ 2 := by
  apply RingOfIntegers.coe_injective (K := K28Cubic.K)
  change algebraMap ℤ K28Cubic.K basisDen *
      algebraMap O K28Cubic.K theta =
    algebraMap ℤ K28Cubic.K basisC + algebraMap ℤ K28Cubic.K basisB * xi + xi ^ 2
  simpa only [K28PrimeThree.theta_coe, eta_coe, algebraMap_int_eq, eq_intCast] using
    theta_power_basis_identity

/-- The explicit numerator used by a local certificate. -/
def fiveScaledFactor (a b : ℤ) : O :=
  algebraMap ℤ O (basisDen * (a * K28Cubic.c1 - b * K28Cubic.k)) +
    algebraMap ℤ O (-b) *
      (algebraMap ℤ O basisC + algebraMap ℤ O basisB * eta + eta ^ 2)

/-- The same expression after substituting an integer approximation to `eta`. -/
def fiveScaledResidue (a b r : ℤ) : ℤ :=
  basisDen * (a * K28Cubic.c1 - b * K28Cubic.k) +
    (-b) * (basisC + basisB * r + r ^ 2)

 lemma fiveScaledFactor_eq (a b : ℤ) :
    fiveScaledFactor a b = algebraMap ℤ O basisDen * K28RowSixteen.scaledRaw a b := by
  rw [K28RowSixteen.scaledRaw, fiveScaledFactor, ← theta_power_basis_identity_int]
  simp only [map_sub, map_mul, map_neg, algebraMap_int_eq, eq_intCast]
  push_cast
  ring

lemma q_eval_arith (r : ℤ) :
    q.eval r = r ^ 3 + qA * r ^ 2 + qB * r + qC := by
  simp [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul]

lemma q_derivative_eval_arith (r : ℤ) :
    q.derivative.eval r = 3 * r ^ 2 + 2 * qA * r + qB := by
  simp [q, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow]
  ring

/-- A finite simple-root Hensel certificate, valid at any of the three residues. -/
structure EtaLocalCertificate where
  r : ℤ
  quotient : ℤ
  e : ℕ
  d : ℤ
  depth : ℕ

/-- All numerical checks in a certificate.  Nothing here depends on `a,b` being
nonzero, so the interface also corrects scalar or zero rows by returning an
exact membership statement whenever its hypotheses hold. -/
def EtaLocalCertificate.ValidAt (x : EtaLocalCertificate) (r0 a b : ℤ) : Prop :=
  (5 : ℤ) ∣ x.r - r0 ∧
  (5 : ℤ) ^ x.depth ∣ x.r ^ 3 + qA * x.r ^ 2 + qB * x.r + qC ∧
  x.e + 1 ≤ x.depth ∧
  ¬(5 : ℤ) ∣ 3 * x.r ^ 2 + 2 * qA * x.r + qB ∧
  fiveScaledResidue a b x.r = 5 ^ x.e * x.d + 5 ^ (x.e + 1) * x.quotient ∧
  ¬(5 : ℤ) ^ (x.e + 1) ∣ 5 ^ x.e * x.d

instance (x : EtaLocalCertificate) (r0 a b : ℤ) : Decidable (x.ValidAt r0 a b) := by
  unfold EtaLocalCertificate.ValidAt
  infer_instance

/-! The following three elementary ideal lemmas are kept local to make the
dependency boundary explicit.  They use only Dedekind-domain and valuation APIs
already available below `K28Special`. -/

private lemma prime_pow_dvd_span_of_int_pow_dvd
    (v : HeightOneSpectrum O) (a : ℤ) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (hdvd : (5 : ℤ) ^ n ∣ a) :
    v.asIdeal ^ n ∣ Ideal.span {algebraMap ℤ O a} := by
  have hpbot : (Ideal.span {(5 : ℤ)} : Ideal ℤ) ≠ ⊥ := by simp
  have hle := Ideal.le_pow_ramificationIdx'
    (p := Ideal.span {(5 : ℤ)}) (P := v.asIdeal)
  have he : (Ideal.span {(5 : ℤ)} : Ideal ℤ).ramificationIdx' v.asIdeal = 1 :=
    (Ideal.ramificationIdx'_eq_ramificationIdx
      (Ideal.span {(5 : ℤ)}) v.asIdeal hpbot).trans hram
  rw [he, pow_one] at hle
  have hP : v.asIdeal ∣ Ideal.map (algebraMap ℤ O) (Ideal.span {(5 : ℤ)}) :=
    Ideal.dvd_iff_le.mpr hle
  have hPn := pow_dvd_pow_of_dvd hP n
  apply hPn.trans
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, ← map_pow]
  exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
    (map_dvd (algebraMap ℤ O) hdvd)

private lemma int_pow_dvd_of_map_mem_pow
    (v : HeightOneSpectrum O) (a : ℤ) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (ha : algebraMap ℤ O a ∈ v.asIdeal ^ n) : (5 : ℤ) ^ n ∣ a := by
  let vp : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(5 : ℤ)},
      (Ideal.span_singleton_prime (by norm_num : (5 : ℤ) ≠ 0)).mpr (by norm_num),
      by simp⟩
  have : v.asIdeal.LiesOver vp.asIdeal := by
    dsimp [vp]
    infer_instance
  have hval : v.intValuation (algebraMap ℤ O a) ≤ WithZero.exp (-(n : ℤ)) :=
    (v.intValuation_le_pow_iff_mem _ n).mpr ha
  have hlies := HeightOneSpectrum.intValuation_liesOver vp v a
  rw [hram, pow_one] at hlies
  have hval0 : vp.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by rwa [hlies]
  have ha0 : a ∈ vp.asIdeal ^ n := (vp.intValuation_le_pow_iff_mem a n).mp hval0
  change a ∈ (Ideal.span {(5 : ℤ)}) ^ n at ha0
  rw [Ideal.span_singleton_pow] at ha0
  exact Ideal.mem_span_singleton.mp ha0

private lemma sub_mem_pow_of_prime_pow_dvd_eval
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

private lemma eta_sub_mem_pow_aux
    (v : HeightOneSpectrum O) (r r0 : ℤ) (depth : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (heta0 : eta - algebraMap ℤ O r0 ∈ v.asIdeal)
    (hderiv : aeval (algebraMap ℤ O r) q.derivative ∉ v.asIdeal)
    (hsub : (5 : ℤ) ∣ r - r0)
    (hdvd : (5 : ℤ) ^ depth ∣ q.eval r) :
    eta - algebraMap ℤ O r ∈ v.asIdeal ^ depth := by
  have heta : eta - algebraMap ℤ O r ∈ v.asIdeal := by
    have hp : algebraMap ℤ O (5 : ℤ) ∈ v.asIdeal :=
      (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(5 : ℤ)}) (5 : ℤ)).mp
        (Ideal.subset_span (Set.mem_singleton _))
    have hr : algebraMap ℤ O r - algebraMap ℤ O r0 ∈ v.asIdeal := by
      obtain ⟨c, hc⟩ := hsub
      rw [← map_sub, hc, map_mul]
      exact v.asIdeal.mul_mem_right _ hp
    have ht := v.asIdeal.sub_mem heta0 hr
    convert ht using 1 <;> ring
  apply sub_mem_pow_of_prime_pow_dvd_eval v
    (q.map (algebraMap ℤ O)) (algebraMap ℤ O r) eta depth
  · have hroot : aeval eta q = 0 := by
      rw [← minpoly_eta]
      exact minpoly.aeval ℤ eta
    simpa [aeval_def, Polynomial.eval_map] using hroot
  · exact heta
  · simpa [aeval_def, Polynomial.eval_map] using hderiv
  · simpa only [Polynomial.eval_map_apply] using
      (prime_pow_dvd_span_of_int_pow_dvd v (q.eval r) depth hram hdvd)

private lemma fiveFactors_nodup :
    (normalizedFactors (q.map (Int.castRingHom (ZMod 5)))).Nodup := by
  rw [normalizedFactors_q_map_five]
  have h23 : (X + C 2 : (ZMod 5)[X]) ≠ X + C 3 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (2 : ZMod 5) ≠ 3) h'
  have h24 : (X + C 2 : (ZMod 5)[X]) ≠ X + C 4 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (2 : ZMod 5) ≠ 4) h'
  have h34 : (X + C 3 : (ZMod 5)[X]) ≠ X + C 4 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
    exact (by decide : (3 : ZMod 5) ≠ 4) h'
  unfold fiveFactors
  refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using
      (not_or_intro h23 h24)
  · simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using h34
  · simp

/-- Every simple normalized linear eta-factor gives an unramified place. -/
private lemma primeQ_ramification (n : ℕ) (res : ZMod 5)
    (hQ : (Qadd n).map (Int.castRingHom (ZMod 5)) ∈
      RingOfIntegers.monicFactorsMod eta 5)
    (hroot : (q.map (Int.castRingHom (ZMod 5))).IsRoot res)
    (hlin : (Qadd n).map (Int.castRingHom (ZMod 5)) = X - C res) :
    (primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ).asIdeal.ramificationIdx ℤ = 1 := by
  change ((((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_five_dvd_exponent_eta).symm
    ⟨(Qadd n).map (Int.castRingHom (ZMod 5)), hQ⟩).1 : Ideal O)).ramificationIdx ℤ = 1
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_five_dvd_exponent_eta hQ, minpoly_eta, hlin,
    multiplicity_eq_count_normalizedFactors (Polynomial.irreducible_X_sub_C res),
    (Polynomial.monic_X_sub_C res).normalize_eq_self]
  apply Multiset.count_eq_one_of_mem fiveFactors_nodup
  have hzero : q.map (Int.castRingHom (ZMod 5)) ≠ 0 :=
    (q_monic.map (Int.castRingHom (ZMod 5))).ne_zero
  rw [Polynomial.mem_normalizedFactors_iff hzero]
  exact ⟨Polynomial.irreducible_X_sub_C _, Polynomial.monic_X_sub_C _,
    Polynomial.dvd_iff_isRoot.mpr hroot⟩

private lemma eta_add_mem (n : ℕ)
    (hQ : (Qadd n).map (Int.castRingHom (ZMod 5)) ∈
      RingOfIntegers.monicFactorsMod eta 5) :
    eta + algebraMap ℤ O (n : ℤ) ∈
      (primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ).asIdeal := by
  rw [GeneralKummer.primeQ_eq_span K28PrimeFive.eta 5 (Qadd n)
    K28PrimeFive.not_five_dvd_exponent_eta hQ]
  have hm : aeval eta (Qadd n) = eta + algebraMap ℤ O (n : ℤ) := by
    simp [Qadd, aeval_def]
  rw [← hm]
  exact Ideal.subset_span (by simp)

private lemma eta_sub_mem (n : ℕ) (r0 : ℤ)
    (hQ : (Qadd n).map (Int.castRingHom (ZMod 5)) ∈
      RingOfIntegers.monicFactorsMod eta 5)
    (hres : (5 : ℤ) ∣ r0 + n) :
    eta - algebraMap ℤ O r0 ∈
      (primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ).asIdeal := by
  letI : (primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ).asIdeal.LiesOver
      (Ideal.span {(5 : ℤ)}) :=
    (GeneralKummer.primeQ_mem eta 5 (Qadd n) not_five_dvd_exponent_eta hQ).2
  have hp : algebraMap ℤ O (5 : ℤ) ∈
      (primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ).asIdeal :=
    (Ideal.mem_of_liesOver _ (Ideal.span {(5 : ℤ)}) (5 : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hint : algebraMap ℤ O (r0 + n) ∈
      (primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ).asIdeal := by
    obtain ⟨c, hc⟩ := hres
    rw [hc, map_mul]
    exact Ideal.mul_mem_right _ _ hp
  have h := (primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ).asIdeal.sub_mem
    (eta_add_mem n hQ) hint
  convert h using 1 <;> simp only [map_add, map_natCast] <;> ring

private lemma derivative_not_mem
    (v : HeightOneSpectrum O) (r : ℤ)
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hder : ¬(5 : ℤ) ∣ q.derivative.eval r) :
    aeval (algebraMap ℤ O r) q.derivative ∉ v.asIdeal := by
  intro hmem
  apply hder
  have hm : algebraMap ℤ O (q.derivative.eval r) ∈ v.asIdeal := by
    simpa only [aeval_def, Polynomial.eval_map, Polynomial.eval₂_at_apply] using hmem
  have hd := int_pow_dvd_of_map_mem_pow v (q.derivative.eval r) 1 hram
    (by simpa using hm)
  simpa using hd

/-- Generic Hensel lifting at an unramified place selected by an eta-factor. -/
lemma eta_sub_mem_pow
    (v : HeightOneSpectrum O) (n : ℕ) (r0 r : ℤ) (depth : ℕ)
    (hQ : (Qadd n).map (Int.castRingHom (ZMod 5)) ∈
      RingOfIntegers.monicFactorsMod eta 5)
    (hv : v = primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ)
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hres : (5 : ℤ) ∣ r0 + n)
    (hder : ¬(5 : ℤ) ∣ q.derivative.eval r)
    (hsub : (5 : ℤ) ∣ r - r0)
    (hdvd : (5 : ℤ) ^ depth ∣ q.eval r) :
    eta - algebraMap ℤ O r ∈ v.asIdeal ^ depth := by
  subst v
  exact eta_sub_mem_pow_aux _ r r0 depth hram (eta_sub_mem n r0 hQ hres)
    (derivative_not_mem _ r hram hder) hsub hdvd

private lemma scaledFactor_mem_of_valid
    (v : HeightOneSpectrum O) (n : ℕ) (r0 a b : ℤ) (cert : EtaLocalCertificate)
    (hQ : (Qadd n).map (Int.castRingHom (ZMod 5)) ∈
      RingOfIntegers.monicFactorsMod eta 5)
    (hv : v = primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ)
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hres : (5 : ℤ) ∣ r0 + n) (valid : cert.ValidAt r0 a b) :
    fiveScaledFactor a b - (5 : O) ^ cert.e * (cert.d : O) ∈ v.asIdeal ^ (cert.e + 1) := by
  rcases valid with ⟨hr, hq, hedepth, hder, hF, hd⟩
  have heta_depth := eta_sub_mem_pow v n r0 cert.r cert.depth hQ hv hram hres
    (by rw [q_derivative_eval_arith]; exact hder) hr (by rw [q_eval_arith]; exact hq)
  have heta : eta - algebraMap ℤ O cert.r ∈ v.asIdeal ^ (cert.e + 1) :=
    Ideal.pow_le_pow_right hedepth heta_depth
  have hp : (5 : O) ∈ v.asIdeal :=
    (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(5 : ℤ)}) (5 : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hpow : ((5 : O) ^ (cert.e + 1)) * (cert.quotient : O) ∈
      v.asIdeal ^ (cert.e + 1) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp (cert.e + 1))
  have hmul : algebraMap ℤ O (-b) *
      (algebraMap ℤ O basisB + eta + algebraMap ℤ O cert.r) *
      (eta - algebraMap ℤ O cert.r) ∈ v.asIdeal ^ (cert.e + 1) :=
    Ideal.mul_mem_left _ _ heta
  rw [show fiveScaledFactor a b - (5 : O) ^ cert.e * (cert.d : O) =
      (5 : O) ^ (cert.e + 1) * (cert.quotient : O) +
        algebraMap ℤ O (-b) *
          (algebraMap ℤ O basisB + eta + algebraMap ℤ O cert.r) *
          (eta - algebraMap ℤ O cert.r) by
    calc
      _ = ((fiveScaledResidue a b cert.r - 5 ^ cert.e * cert.d : ℤ) : O) +
          algebraMap ℤ O (-b) *
            (algebraMap ℤ O basisB + eta + algebraMap ℤ O cert.r) *
            (eta - algebraMap ℤ O cert.r) := by
        simp only [fiveScaledFactor, fiveScaledResidue, map_add, map_sub, map_mul,
          map_pow, algebraMap_int_eq, eq_intCast, Int.cast_add, Int.cast_sub,
          Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
        ring
      _ = _ := by
        rw [show fiveScaledResidue a b cert.r - 5 ^ cert.e * cert.d =
            5 ^ (cert.e + 1) * cert.quotient by rw [hF]; ring]
        push_cast
        ring]
  exact Ideal.add_mem _ hpow hmul

private lemma exact_of_sub_mem_pow
    (v : HeightOneSpectrum O) (z : O) (d : ℤ) (e : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hm : z - (5 : O) ^ e * (d : O) ∈ v.asIdeal ^ (e + 1))
    (hd : ¬(5 : ℤ) ^ (e + 1) ∣ 5 ^ e * d) :
    z ∈ v.asIdeal ^ e ∧ z ∉ v.asIdeal ^ (e + 1) := by
  have hp : (5 : O) ∈ v.asIdeal :=
    (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(5 : ℤ)}) (5 : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have ht : (5 : O) ^ e * (d : O) ∈ v.asIdeal ^ e :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp e)
  constructor
  · have hm' : z - (5 : O) ^ e * (d : O) ∈ v.asIdeal ^ e :=
      Ideal.pow_le_pow_right (Nat.le_succ e) hm
    have heq : z = (z - (5 : O) ^ e * (d : O)) + (5 : O) ^ e * (d : O) := by ring
    rw [heq]
    exact Ideal.add_mem _ hm' ht
  · intro hz
    have ht' : (5 : O) ^ e * (d : O) ∈ v.asIdeal ^ (e + 1) := by
      have hsub := (v.asIdeal ^ (e + 1)).sub_mem hz hm
      convert hsub using 1 <;> ring
    apply hd
    apply int_pow_dvd_of_map_mem_pow v (5 ^ e * d) (e + 1) hram
    convert ht' using 1 <;> simp only [map_mul, map_pow] <;> norm_cast

private lemma exact_of_mul_left_not_mem
    (v : HeightOneSpectrum O) {D x z : O} {e : ℕ}
    (hD : D ∉ v.asIdeal) (heq : z = D * x)
    (hz : z ∈ v.asIdeal ^ e ∧ z ∉ v.asIdeal ^ (e + 1)) :
    x ∈ v.asIdeal ^ e ∧ x ∉ v.asIdeal ^ (e + 1) := by
  constructor
  · apply (v.intValuation_le_pow_iff_mem x e).mp
    have hle := (v.intValuation_le_pow_iff_mem z e).mpr hz.1
    rw [heq, map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr hD, one_mul] at hle
    exact hle
  · intro hx
    apply hz.2
    rw [heq]
    exact Ideal.mul_mem_left _ D hx

private lemma basisDen_not_mem
    (v : HeightOneSpectrum O) [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1) :
    algebraMap ℤ O basisDen ∉ v.asIdeal := by
  intro h
  have hd := int_pow_dvd_of_map_mem_pow v basisDen 1 hram (by simpa using h)
  norm_num [basisDen] at hd

/-- Exact order of an arbitrary checked row at a specified unramified eta-place. -/
theorem five_exact
    (v : HeightOneSpectrum O) (n : ℕ) (r0 a b : ℤ) (cert : EtaLocalCertificate)
    (hQ : (Qadd n).map (Int.castRingHom (ZMod 5)) ∈
      RingOfIntegers.monicFactorsMod eta 5)
    (hv : v = primeQ eta 5 (Qadd n) not_five_dvd_exponent_eta hQ)
    [v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hres : (5 : ℤ) ∣ r0 + n) (valid : cert.ValidAt r0 a b) :
    K28RowSixteen.scaledRaw a b ∈ v.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ v.asIdeal ^ (cert.e + 1) := by
  apply exact_of_mul_left_not_mem v (basisDen_not_mem v hram) (fiveScaledFactor_eq a b)
  exact exact_of_sub_mem_pow v (fiveScaledFactor a b) cert.d cert.e hram
    (scaledFactor_mem_of_valid v n r0 a b cert hQ hv hram hres valid) valid.2.2.2.2.2

/-! Specialization to the actual raw columns 6, 7, and 5. -/

abbrev vTwo : HeightOneSpectrum O := column006.prime
abbrev vThree : HeightOneSpectrum O := column007.prime
abbrev vFour : HeightOneSpectrum O := column005.prime

instance : vTwo.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}) := column006.mem_primesOver.2
instance : vThree.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}) := column007.mem_primesOver.2
instance : vFour.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}) := column005.mem_primesOver.2

lemma vTwo_ramification : vTwo.asIdeal.ramificationIdx ℤ = 1 := by
  apply primeQ_ramification 2 3 Five.mem2
  · rw [q_map_five]
    simp [fiveFactors, IsRoot]
    decide
  · rw [Qadd_map, sub_eq_add_neg, ← C_neg]
    congr 1

lemma vThree_ramification : vThree.asIdeal.ramificationIdx ℤ = 1 := by
  apply primeQ_ramification 3 2 Five.mem3
  · rw [q_map_five]
    simp [fiveFactors, IsRoot]
    decide
  · rw [Qadd_map, sub_eq_add_neg, ← C_neg]
    congr 1

lemma vFour_ramification : vFour.asIdeal.ramificationIdx ℤ = 1 := by
  apply primeQ_ramification 4 1 Five.mem4
  · rw [q_map_five]
    simp [fiveFactors, IsRoot]
    decide
  · rw [Qadd_map, sub_eq_add_neg, ← C_neg]
    congr 1

/-- Exact order at raw column 6 (`eta ≡ 3`). -/
theorem five_vTwo_exact (a b : ℤ) (cert : EtaLocalCertificate)
    (valid : cert.ValidAt 3 a b) :
    K28RowSixteen.scaledRaw a b ∈ vTwo.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ vTwo.asIdeal ^ (cert.e + 1) :=
  five_exact vTwo 2 3 a b cert Five.mem2 rfl vTwo_ramification (by norm_num) valid

/-- Exact order at raw column 7 (`eta ≡ 2`). -/
theorem five_vThree_exact (a b : ℤ) (cert : EtaLocalCertificate)
    (valid : cert.ValidAt 2 a b) :
    K28RowSixteen.scaledRaw a b ∈ vThree.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ vThree.asIdeal ^ (cert.e + 1) :=
  five_exact vThree 3 2 a b cert Five.mem3 rfl vThree_ramification (by norm_num) valid

/-- Exact order at raw column 5 (`eta ≡ 1`). -/
theorem five_vFour_exact (a b : ℤ) (cert : EtaLocalCertificate)
    (valid : cert.ValidAt 1 a b) :
    K28RowSixteen.scaledRaw a b ∈ vFour.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ vFour.asIdeal ^ (cert.e + 1) :=
  five_exact vFour 4 1 a b cert Five.mem4 rfl vFour_ramification (by norm_num) valid

/-- Row 16 has exact pattern `0,3,3`: independently checked finite data. -/
def row16CertTwo : EtaLocalCertificate where
  r := 3
  quotient := -4585829954730374675336256047683986739018902708396109318736812595454813392286227797502713928328665574627912
  e := 0
  d := 3
  depth := 1

def row16CertThree : EtaLocalCertificate where
  r := 527
  quotient := -36686639637842997402690048381471893912151221667168635263679258544666220676540308290290264245756880425562
  e := 3
  d := 1
  depth := 4

def row16CertFour : EtaLocalCertificate where
  r := 21
  quotient := -36686639637842997402690048381471893912151221667168866330139015343902817908687739834954600645606988728524
  e := 3
  d := 3
  depth := 4

lemma row16CertTwo_valid : row16CertTwo.ValidAt 3 (-14788602452739) 1 := by
  decide +kernel
lemma row16CertThree_valid : row16CertThree.ValidAt 2 (-14788602452739) 1 := by
  decide +kernel
lemma row16CertFour_valid : row16CertFour.ValidAt 1 (-14788602452739) 1 := by
  decide +kernel

/-- Exact valuation zero at raw column 6 for zero-based relation row 16. -/
theorem row16_five_vTwo_exact :
    K28RowSixteen.scaledRaw (-14788602452739) 1 ∈ vTwo.asIdeal ^ 0 ∧
      K28RowSixteen.scaledRaw (-14788602452739) 1 ∉ vTwo.asIdeal ^ 1 := by
  simpa only [row16CertTwo] using
    five_vTwo_exact (-14788602452739) 1 row16CertTwo row16CertTwo_valid

/-- Exact valuation three at raw column 7 for zero-based relation row 16. -/
theorem row16_five_vThree_exact :
    K28RowSixteen.scaledRaw (-14788602452739) 1 ∈ vThree.asIdeal ^ 3 ∧
      K28RowSixteen.scaledRaw (-14788602452739) 1 ∉ vThree.asIdeal ^ 4 := by
  simpa only [row16CertThree] using
    five_vThree_exact (-14788602452739) 1 row16CertThree row16CertThree_valid

/-- Exact valuation three at raw column 5 for zero-based relation row 16. -/
theorem row16_five_vFour_exact :
    K28RowSixteen.scaledRaw (-14788602452739) 1 ∈ vFour.asIdeal ^ 3 ∧
      K28RowSixteen.scaledRaw (-14788602452739) 1 ∉ vFour.asIdeal ^ 4 := by
  simpa only [row16CertFour] using
    five_vFour_exact (-14788602452739) 1 row16CertFour row16CertFour_valid

/-- The global norm independently records total five-adic exponent six, not three. -/
theorem row16_norm_five_pow_six_dvd :
    (5 : ℤ) ^ 6 ∣ Algebra.norm ℤ
      (K28RowSixteen.scaledRaw (-14788602452739) 1) := by
  rw [RawArithmetic.norm_scaledRaw]
  norm_num [RawArithmetic.rawLinearNorm, K28Cubic.c1, K28Cubic.k,
    K28Cubic.cubA, K28Cubic.cubC]

theorem row16_norm_not_five_pow_seven_dvd :
    ¬(5 : ℤ) ^ 7 ∣ Algebra.norm ℤ
      (K28RowSixteen.scaledRaw (-14788602452739) 1) := by
  rw [RawArithmetic.norm_scaledRaw]
  norm_num [RawArithmetic.rawLinearNorm, K28Cubic.c1, K28Cubic.k,
    K28Cubic.cubA, K28Cubic.cubC]

#print axioms five_vTwo_exact
#print axioms five_vThree_exact
#print axioms five_vFour_exact
#print axioms row16_five_vTwo_exact
#print axioms row16_five_vThree_exact
#print axioms row16_five_vFour_exact
#print axioms row16_norm_five_pow_six_dvd
#print axioms row16_norm_not_five_pow_seven_dvd

end
end Elkies28.NonScalar.FiveLocal
