import NonScalar.LeadingCoefficient
import NonScalar.RawArithmetic
import NonScalar.TwoFibreCount
import RawKummer

/-!
# Exact valuations at the retained places above two and three

The dyadic certificate in this file is deliberately about arbitrary integral
coefficients.  It factors out the power of two common to `a*c1-b*k` and `b`,
proves the exact order at the simple dyadic prime from the two-prime ideal
factorization, and then uses the full dyadic fibre and the norm to determine
the order at the ramified shifted prime.  No row is built into the statement.

The three split places above three use the generic `RawKummer` theorem: `c1`
is prime to three, so its count disappears there.  A separate residue lemma
also covers the zero entries, including rows where the corresponding signed
source coordinate is absent.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.NonScalar.Special23Local

noncomputable section

open Elkies28 Elkies28.K28PrimeThree
open Elkies28.K28Special Elkies28.K28Special.Two
open Elkies28.K28DyadicRelation Elkies28.K28RawPrincipalRelations
open Elkies28.K28CompactRoot Elkies28.K28RawKummer

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private abbrev O := 𝓞 K28Cubic.K

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : dyadicThetaIdeal.IsPrime := isPrime_dyadicThetaIdeal
local instance : thetaAddOneIdeal.IsPrime := thetaAddOneIdeal_mem.1
local instance : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 2

/-- The two retained primes above two are distinct. -/
theorem dyadicThetaPrime_ne_thetaAddOnePrime' :
    dyadicThetaPrime ≠ thetaAddOnePrime := by
  intro h
  have hi : dyadicThetaIdeal = thetaAddOneIdeal := congrArg HeightOneSpectrum.asIdeal h
  have ht : theta ∈ thetaAddOneIdeal := by
    rw [← hi]
    exact theta_mem_dyadicThetaIdeal
  have hsub := thetaAddOneIdeal.sub_mem thetaAddOne_mem ht
  have hone : (1 : O) ∈ thetaAddOneIdeal := by simpa using hsub
  exact thetaAddOnePrime.isPrime.ne_top (thetaAddOneIdeal.eq_top_iff_one.mpr hone)

private theorem dyadicThetaIdeal_ne_thetaAddOneIdeal' :
    dyadicThetaIdeal ≠ thetaAddOneIdeal := by
  intro h
  exact dyadicThetaPrime_ne_thetaAddOnePrime' (HeightOneSpectrum.ext h)

private theorem primesOver_two_eq_pair :
    ((Ideal.span {(2 : ℤ)}).primesOver O : Set (Ideal O)) =
      {dyadicThetaIdeal, thetaAddOneIdeal} := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact dyadicThetaIdeal_mem_primesOver_two
    · exact thetaAddOneIdeal_mem
  · rw [← Nat.card_coe_set_eq, Elkies28.K28PrimeTwo.card_primesOver_two,
      Set.ncard_pair dyadicThetaIdeal_ne_thetaAddOneIdeal']
  · exact IsDedekindDomain.primesOver_finite (Ideal.span {(2 : ℤ)}) O

/-- Every height-one place over two is one of the two actual retained columns. -/
theorem primesOver_two_complete (w : HeightOneSpectrum O)
    (hw : w.asIdeal.under ℤ = Ideal.span {(2 : ℤ)}) :
    w = dyadicThetaPrime ∨ w = thetaAddOnePrime := by
  have hm : w.asIdeal ∈ (Ideal.span {(2 : ℤ)}).primesOver O :=
    ⟨w.isPrime, ⟨hw.symm⟩⟩
  rw [primesOver_two_eq_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h
  · exact Or.inl (HeightOneSpectrum.ext h)
  · exact Or.inr (HeightOneSpectrum.ext h)

/-- The ramified dyadic prime has inertia degree one. -/
theorem thetaAddOnePrime_absNorm' : thetaAddOnePrime.asIdeal.absNorm = 2 := by
  have hn := congrArg Ideal.absNorm Elkies28.NonScalar.span_two_eq_sq_mul
  rw [← Nat.cast_ofNat] at hn
  letI : thetaAddOneIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := thetaAddOneIdeal_mem.2
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, K28Cubic.finrank_K,
    map_mul, map_pow, absNorm_dyadicThetaIdeal] at hn
  change thetaAddOneIdeal.absNorm = 2
  norm_num at hn ⊢
  nlinarith

private theorem scaled_eq_mul_linear {a b s : ℤ} (hs : a * K28Cubic.c1 - b * K28Cubic.k = s) :
    Elkies28.K28RowSixteen.scaledRaw a b =
      (s : O) - (b : O) * theta := by
  simp only [Elkies28.K28RowSixteen.scaledRaw, hs, map_intCast]

/-- A primitive dyadic numerator after removing its exact common power of two. -/
structure DyadicCertificate (a b : ℤ) where
  e : ℕ
  s0 : ℤ
  b0 : ℤ
  hs : a * K28Cubic.c1 - b * K28Cubic.k = 2 ^ e * s0
  hb : b = 2 ^ e * b0
  hsodd : ¬(2 : ℤ) ∣ s0

private theorem scaled_eq_two_pow_mul (a b : ℤ) (c : DyadicCertificate a b) :
    Elkies28.K28RowSixteen.scaledRaw a b = (2 : O) ^ c.e *
      ((c.s0 : O) - (c.b0 : O) * theta) := by
  have hb : (b : O) = (((2 ^ c.e * c.b0 : ℤ) : O)) := congrArg (fun z : ℤ => (z : O)) c.hb
  rw [Elkies28.K28RowSixteen.scaledRaw, c.hs, hb]
  push_cast
  ring

private theorem linear_not_mem_dyadic (c : DyadicCertificate a b) :
    (c.s0 : O) - (c.b0 : O) * theta ∉ dyadicThetaIdeal := by
  intro hx
  have hbt : (c.b0 : O) * theta ∈ dyadicThetaIdeal :=
    dyadicThetaIdeal.mul_mem_left _ theta_mem_dyadicThetaIdeal
  have hsO : (c.s0 : O) ∈ dyadicThetaIdeal := by
    have h := dyadicThetaIdeal.add_mem hx hbt
    convert h using 1 <;> ring
  have hu : c.s0 ∈ dyadicThetaIdeal.under ℤ := (Ideal.mem_under ℤ _).2 (by simpa using hsO)
  have hunder : dyadicThetaIdeal.under ℤ = Ideal.span {(2 : ℤ)} :=
    dyadicThetaIdeal_mem_primesOver_two.2.over.symm
  rw [hunder, Ideal.mem_span_singleton] at hu
  exact c.hsodd hu

/-- The exact order at the simple dyadic prime is the common power of two in
the numerator, not a putative ramification-free exponent zero or one. -/
theorem scaledRaw_dyadic_exact (a b : ℤ) (c : DyadicCertificate a b) :
    Elkies28.K28RowSixteen.scaledRaw a b ∈ dyadicThetaIdeal ^ c.e ∧
      Elkies28.K28RowSixteen.scaledRaw a b ∉ dyadicThetaIdeal ^ (c.e + 1) := by
  let x0 : O := (c.s0 : O) - (c.b0 : O) * theta
  have hfac : Ideal.span {(2 : O) ^ c.e} = dyadicThetaIdeal ^ c.e *
      thetaAddOneIdeal ^ (2 * c.e) := by
    rw [← Ideal.span_singleton_pow, Elkies28.NonScalar.span_two_eq_sq_mul, mul_pow, ← pow_mul]
    ac_rfl
  constructor
  · rw [scaled_eq_two_pow_mul a b c]
    exact (dyadicThetaIdeal ^ c.e).mul_mem_right _
      (Ideal.pow_mem_pow two_mem_dyadicThetaIdeal c.e)
  · intro hx
    have hd : dyadicThetaIdeal ^ (c.e + 1) ∣
        Ideal.span {(2 : O) ^ c.e} * Ideal.span {x0} := by
      rw [Ideal.span_singleton_mul_span_singleton]
      apply Ideal.dvd_span_singleton.mpr
      rw [← scaled_eq_two_pow_mul a b c]
      exact hx
    rw [hfac] at hd
    have hd' : dyadicThetaIdeal ∣ thetaAddOneIdeal ^ (2 * c.e) * Ideal.span {x0} := by
      apply (mul_dvd_mul_iff_left (pow_ne_zero c.e dyadicThetaPrime.ne_bot)).mp
      simpa only [pow_succ, mul_assoc, dyadicThetaPrime] using hd
    rcases dyadicThetaPrime.prime.dvd_or_dvd hd' with hother | hres
    · have hdiv : dyadicThetaIdeal ∣ thetaAddOneIdeal :=
        dyadicThetaPrime.prime.dvd_of_dvd_pow hother
      have heq : dyadicThetaPrime = thetaAddOnePrime := HeightOneSpectrum.ext
        (thetaAddOnePrime.isMaximal.eq_of_le dyadicThetaPrime.isPrime.ne_top
          (Ideal.dvd_iff_le.mp hdiv)).symm
      exact dyadicThetaPrime_ne_thetaAddOnePrime' heq
    · exact linear_not_mem_dyadic c (Ideal.dvd_span_singleton.mp hres)

/-- Once the simple-prime order and the total two-adic norm order are known,
full-fibre counting gives the exact shifted-prime order. -/
theorem scaledRaw_thetaAddOne_exact (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (c : DyadicCertificate a b) (j : ℕ)
    (hN : 2 ^ (c.e + 20 + j) ∣
      (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm)
    (hN1 : ¬2 ^ (c.e + 20 + j + 1) ∣
      (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm) :
    Elkies28.K28RowSixteen.scaledRaw a b ∈ thetaAddOneIdeal ^ (20 + j) ∧
      Elkies28.K28RowSixteen.scaledRaw a b ∉ thetaAddOneIdeal ^ (20 + j + 1) := by
  have h := K28NonScalar.twoFibre_count_residual_of_dvd_norm
    dyadicThetaPrime thetaAddOnePrime (x := Elkies28.K28RowSixteen.scaledRaw a b)
    (fP := 1) (fQ := 1) (a := c.e) (b := 20 + j)
    Nat.prime_two dyadicThetaPrime_ne_thetaAddOnePrime' primesOver_two_complete
    (by simpa using absNorm_dyadicThetaIdeal)
    (by simpa using thetaAddOnePrime_absNorm') (by norm_num)
    (scaledRaw_ne_zero hab) (scaledRaw_dyadic_exact a b c).1
    (scaledRaw_dyadic_exact a b c).2 (by simpa [Nat.add_assoc] using hN)
    (by simpa [Nat.add_assoc] using hN1)
  exact h

private theorem multiplicity_pow_mul_of_not_dvd (v : HeightOneSpectrum O)
    (J : Ideal O) (n : ℕ) (hJ : ¬v.asIdeal ∣ J) :
    multiplicity v.asIdeal (v.asIdeal ^ n * J) = n := by
  apply multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl)
  intro hd
  apply hJ
  rw [pow_succ] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero n v.prime.ne_zero)).mp hd

/-- The odd part of `c1`; all remaining factors are irrelevant above two. -/
def c1Odd : ℤ := 62522585125

private theorem c1_eq_two_pow_mul_odd : K28Cubic.c1 = 2 ^ 10 * c1Odd := by
  norm_num [K28Cubic.c1, c1Odd]

private theorem c1Odd_not_mem (v : HeightOneSpectrum O)
    (hv : v.asIdeal.under ℤ = Ideal.span {(2 : ℤ)}) :
    (c1Odd : O) ∉ v.asIdeal := by
  intro hx
  have hu : c1Odd ∈ v.asIdeal.under ℤ := (Ideal.mem_under ℤ _).2 (by simpa using hx)
  rw [hv, Ideal.mem_span_singleton] at hu
  norm_num [c1Odd] at hu

private theorem span_c1_dyadic_factorization :
    Ideal.span {(K28Cubic.c1 : O)} = dyadicThetaIdeal ^ 10 *
      (thetaAddOneIdeal ^ 20 * Ideal.span {(c1Odd : O)}) := by
  have hc1 : (K28Cubic.c1 : O) = (2 : O) ^ 10 * (c1Odd : O) := by
    norm_num [K28Cubic.c1, c1Odd]
  rw [hc1]
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
  rw [Elkies28.NonScalar.span_two_eq_sq_mul, mul_pow, ← pow_mul]
  ring

private theorem span_c1_thetaAddOne_factorization :
    Ideal.span {(K28Cubic.c1 : O)} = thetaAddOneIdeal ^ 20 *
      (dyadicThetaIdeal ^ 10 * Ideal.span {(c1Odd : O)}) := by
  have hc1 : (K28Cubic.c1 : O) = (2 : O) ^ 10 * (c1Odd : O) := by
    norm_num [K28Cubic.c1, c1Odd]
  rw [hc1]
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
  rw [Elkies28.NonScalar.span_two_eq_sq_mul, mul_pow, ← pow_mul]
  ring

/-- The denominator has exact order ten at the simple dyadic prime. -/
theorem multiplicity_c1_dyadic :
    multiplicity dyadicThetaIdeal (Ideal.span {(K28Cubic.c1 : O)}) = 10 := by
  rw [span_c1_dyadic_factorization]
  apply multiplicity_pow_mul_of_not_dvd dyadicThetaPrime _ 10
  intro hd
  rcases dyadicThetaPrime.prime.dvd_or_dvd hd with hother | hu
  · have hdiv := dyadicThetaPrime.prime.dvd_of_dvd_pow hother
    apply dyadicThetaPrime_ne_thetaAddOnePrime'
    exact HeightOneSpectrum.ext (thetaAddOnePrime.isMaximal.eq_of_le
      dyadicThetaPrime.isPrime.ne_top (Ideal.dvd_iff_le.mp hdiv)).symm
  · exact c1Odd_not_mem dyadicThetaPrime dyadicThetaIdeal_mem_primesOver_two.2.over.symm
      (Ideal.dvd_span_singleton.mp hu)

/-- The denominator has exact order twenty at the ramified shifted prime. -/
theorem multiplicity_c1_thetaAddOne :
    multiplicity thetaAddOneIdeal (Ideal.span {(K28Cubic.c1 : O)}) = 20 := by
  rw [span_c1_thetaAddOne_factorization]
  apply multiplicity_pow_mul_of_not_dvd thetaAddOnePrime _ 20
  intro hd
  rcases thetaAddOnePrime.prime.dvd_or_dvd hd with hother | hu
  · have hdiv := thetaAddOnePrime.prime.dvd_of_dvd_pow hother
    apply dyadicThetaPrime_ne_thetaAddOnePrime'
    symm
    exact HeightOneSpectrum.ext (dyadicThetaPrime.isMaximal.eq_of_le
      thetaAddOnePrime.isPrime.ne_top (Ideal.dvd_iff_le.mp hdiv)).symm
  · exact c1Odd_not_mem thetaAddOnePrime thetaAddOneIdeal_mem.2.over.symm
      (Ideal.dvd_span_singleton.mp hu)

private theorem count_c1_of_multiplicity (v : HeightOneSpectrum O) (n : ℕ)
    (hm : multiplicity v.asIdeal (Ideal.span {(K28Cubic.c1 : O)}) = n) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton O⁰ (c1Unit : K28Cubic.K)) = (n : ℤ) := by
  have hJ : Ideal.span {(K28Cubic.c1 : O)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast c1_ne_zero
  change FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton O⁰ (K28Cubic.c1 : K28Cubic.K)) = (n : ℤ)
  have hspaneq : ((Ideal.span {(K28Cubic.c1 : O)} :
      Ideal O) : FractionalIdeal O⁰ K28Cubic.K) =
        FractionalIdeal.spanSingleton O⁰ (K28Cubic.c1 : K28Cubic.K) :=
    FractionalIdeal.coeIdeal_span_singleton (K28Cubic.c1 : O)
  rw [← hspaneq, K28RawKummer.count_coeIdeal_eq_multiplicity _ _ hJ, hm]


/-- Multiplication by `c1` adds the denominator count, with no factor `b`. -/
theorem raw_count_of_scaled_count (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (v : HeightOneSpectrum O) (s c : ℤ)
    (hs : scaledRawExponents a b hab v = s)
    (hc : FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton O⁰ (c1Unit : K28Cubic.K)) = c) :
    rawPrincipalExponents a b hab v = s - c := by
  have hc0 : FractionalIdeal.spanSingleton O⁰ (c1Unit : K28Cubic.K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
  have hr0 : FractionalIdeal.spanSingleton O⁰ (rawUnit a b hab : K28Cubic.K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
  have hprod : FractionalIdeal.spanSingleton O⁰ (scaledRawUnit a b hab : K28Cubic.K) =
      FractionalIdeal.spanSingleton O⁰ (c1Unit : K28Cubic.K) *
        FractionalIdeal.spanSingleton O⁰ (rawUnit a b hab : K28Cubic.K) := by
    rw [← map_mul]
    rfl
  have hmul := congrArg (FractionalIdeal.count K28Cubic.K v) hprod
  rw [FractionalIdeal.count_mul K28Cubic.K _ hc0 hr0, hc,
    spanSingleton_scaledRawUnit] at hmul
  rw [rawPrincipalExponents_apply]
  change FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton O⁰ (rawUnit a b hab : K28Cubic.K)) = s - c
  rw [scaledRawExponents_apply] at hs
  rw [hs] at hmul
  omega

private theorem scaled_count_of_exact (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (v : HeightOneSpectrum O) (n : ℕ)
    (hm : Elkies28.K28RowSixteen.scaledRaw a b ∈ v.asIdeal ^ n)
    (hm1 : Elkies28.K28RowSixteen.scaledRaw a b ∉ v.asIdeal ^ (n + 1)) :
    scaledRawExponents a b hab v = (n : ℤ) := by
  have hJ : Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact scaledRaw_ne_zero hab
  rw [scaledRawExponents_apply, K28RawKummer.count_coeIdeal_eq_multiplicity _ _ hJ]
  exact_mod_cast multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_span_singleton.mpr hm)
    (fun hd => hm1 (Ideal.dvd_span_singleton.mp hd))


private theorem scaled_count_of_not_mem (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (v : HeightOneSpectrum O) (hnot : Elkies28.K28RowSixteen.scaledRaw a b ∉ v.asIdeal) :
    scaledRawExponents a b hab v = 0 := by
  have hJ : Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact scaledRaw_ne_zero hab
  rw [scaledRawExponents_apply, K28RawKummer.count_coeIdeal_eq_multiplicity _ _ hJ]
  norm_cast
  apply multiplicity_eq_zero_of_not_dvd
  intro hd
  exact hnot (Ideal.dvd_span_singleton.mp hd)

/-- Exact genuine raw exponent at the simple retained dyadic coordinate. -/
theorem raw_dyadic_exponent (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (c : DyadicCertificate a b) :
    rawPrincipalExponents a b hab dyadicThetaPrime = (c.e : ℤ) - 10 := by
  apply raw_count_of_scaled_count a b hab dyadicThetaPrime (c.e : ℤ) 10
  · exact scaled_count_of_exact a b hab dyadicThetaPrime c.e
      (scaledRaw_dyadic_exact a b c).1 (scaledRaw_dyadic_exact a b c).2
  · exact count_c1_of_multiplicity dyadicThetaPrime 10 multiplicity_c1_dyadic

/-- Exact genuine raw exponent at the ramified retained dyadic coordinate. -/
theorem raw_thetaAddOne_exponent (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (c : DyadicCertificate a b) (j : ℕ)
    (hN : 2 ^ (c.e + 20 + j) ∣
      (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm)
    (hN1 : ¬2 ^ (c.e + 20 + j + 1) ∣
      (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm) :
    rawPrincipalExponents a b hab thetaAddOnePrime = j := by
  have hraw : rawPrincipalExponents a b hab thetaAddOnePrime = (20 + j : ℕ) - (20 : ℤ) := by
    apply raw_count_of_scaled_count a b hab thetaAddOnePrime (20 + j : ℕ) 20
    · exact scaled_count_of_exact a b hab thetaAddOnePrime (20 + j)
        (scaledRaw_thetaAddOne_exact a b hab c j hN hN1).1
        (scaledRaw_thetaAddOne_exact a b hab c j hN hN1).2
    · exact count_c1_of_multiplicity thetaAddOnePrime 20 multiplicity_c1_thetaAddOne
  push_cast at hraw
  omega

/-- The same raw exponent statement from an already established exact local order. -/
theorem raw_thetaAddOne_exponent_of_exact (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (j : ℕ)
    (hm : Elkies28.K28RowSixteen.scaledRaw a b ∈ thetaAddOneIdeal ^ (20 + j) ∧
      Elkies28.K28RowSixteen.scaledRaw a b ∉ thetaAddOneIdeal ^ (20 + j + 1)) :
    rawPrincipalExponents a b hab thetaAddOnePrime = j := by
  have hraw : rawPrincipalExponents a b hab thetaAddOnePrime =
      (20 + j : ℕ) - (20 : ℤ) := by
    apply raw_count_of_scaled_count a b hab thetaAddOnePrime (20 + j : ℕ) 20
    · exact scaled_count_of_exact a b hab thetaAddOnePrime (20 + j) hm.1 hm.2
    · exact count_c1_of_multiplicity thetaAddOnePrime 20 multiplicity_c1_thetaAddOne
  push_cast at hraw
  omega

/-- Raw model certificates for the three actual translated roots `2,1,0`. -/
def cert002 : RootCert where
  original := ⟨2, by decide⟩
  p := 3
  hp := by norm_num
  r := 1
  t := 2
  hrt := by
    push_cast
    norm_num [K28Cubic.c1, K28Cubic.k]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub
      (-3436517841996010860624097249 : ℤ) 2 3).2 (by decide)
  hc1 := by decide
  hpExp := not_three_dvd_exponent
  ht := by decide

def cert003 : RootCert where
  original := ⟨3, by decide⟩
  p := 3
  hp := by norm_num
  r := 2
  t := 1
  hrt := by
    push_cast
    norm_num [K28Cubic.c1, K28Cubic.k]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub
      (-3436517841996074883751265249 : ℤ) 1 3).2 (by decide)
  hc1 := by decide
  hpExp := not_three_dvd_exponent
  ht := by decide

def cert004 : RootCert where
  original := ⟨4, by decide⟩
  p := 3
  hp := by norm_num
  r := 0
  t := 0
  hrt := by
    push_cast
    norm_num [K28Cubic.c1, K28Cubic.k]
    decide
  hc1 := by decide
  hpExp := not_three_dvd_exponent
  ht := by decide

private theorem primeOfRoot_integerRoot (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta)
    (ht : Elkies28.K28RawSegment.hEval p (t : ZMod p) = 0) :
    primeOfRoot p (t : ZMod p) hp ht =
      Elkies28.K28GlobalPrime.prime p t hp ht := by
  apply HeightOneSpectrum.ext
  change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
    ⟨X - C (t : ZMod p), linear_mem_monicFactorsMod p (t : ZMod p) ht⟩).1 =
      ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
    ⟨(Elkies28.K28GlobalPrime.linearLift t).map (Int.castRingHom (ZMod p)),
      Elkies28.K28GlobalPrime.linearLift_mem p t ht⟩).1
  have hsub : (⟨X - C (t : ZMod p),
      linear_mem_monicFactorsMod p (t : ZMod p) ht⟩ :
      RingOfIntegers.monicFactorsMod theta p) =
    ⟨(Elkies28.K28GlobalPrime.linearLift t).map (Int.castRingHom (ZMod p)),
      Elkies28.K28GlobalPrime.linearLift_mem p t ht⟩ :=
    Subtype.ext (Elkies28.K28GlobalPrime.linearLift_map p t).symm
  rw [hsub]

theorem primeOfCert002 : primeOfCert cert002 = column002.prime := by
  exact primeOfRoot_integerRoot 3 2 not_three_dvd_exponent cert002.ht

theorem primeOfCert003 : primeOfCert cert003 = column003.prime := by
  exact primeOfRoot_integerRoot 3 1 not_three_dvd_exponent cert003.ht

theorem primeOfCert004 : primeOfCert cert004 = column004.prime := by
  exact primeOfRoot_integerRoot 3 0 not_three_dvd_exponent cert004.ht

private theorem theta_sub_mem_globalPrime_three (t : ℤ)
    (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0) :
    theta - (t : O) ∈
      (Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht).asIdeal := by
  change theta - (t : O) ∈
    (Elkies28.K28GlobalPrime.primeOver 3 t not_three_dvd_exponent ht).1
  rw [Elkies28.K28GlobalPrime.primeOver_eq_span 3 t not_three_dvd_exponent ht]
  apply Ideal.subset_span
  simp [Elkies28.K28GlobalPrime.linearLift]

private theorem globalPrime_three_under (t : ℤ)
    (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0) :
    (Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht).asIdeal.under ℤ =
      Ideal.span {(3 : ℤ)} := by
  exact (Elkies28.K28GlobalPrime.primeOver 3 t not_three_dvd_exponent ht).2.2.over.symm


private theorem scaled_not_mem_globalPrime_three (a b t : ℤ)
    (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0)
    (hres : ¬(3 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k - b * t) :
    Elkies28.K28RowSixteen.scaledRaw a b ∉
      (Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht).asIdeal := by
  rw [scaled_eq_mul_linear rfl]
  intro hx
  have bt : (b : O) * (theta - (t : O)) ∈
      (Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht).asIdeal :=
    (Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht).asIdeal.mul_mem_left _
      (theta_sub_mem_globalPrime_three t ht)
  have hs := (Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht).asIdeal.add_mem hx bt
  have hint : ((a * K28Cubic.c1 - b * K28Cubic.k - b * t : ℤ) : O) ∈
      (Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht).asIdeal := by
    convert hs using 1 <;> push_cast <;> ring
  have hu : (a * K28Cubic.c1 - b * K28Cubic.k - b * t : ℤ) ∈
      (Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht).asIdeal.under ℤ := by
    exact (Ideal.mem_under ℤ _).2 hint
  rw [globalPrime_three_under t ht, Ideal.mem_span_singleton] at hu
  exact hres hu

/-- Zero valuation at an unoccupied actual place above three. -/
theorem raw_three_exponent_zero (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (cert : RootCert) (t : ℤ) (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0)
    (hprime : primeOfCert cert =
      Elkies28.K28GlobalPrime.prime 3 t not_three_dvd_exponent ht)
    (hres : ¬(3 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k - b * t) :
    rawPrincipalExponents a b hab (primeOfCert cert) = 0 := by
  have hnot := scaled_not_mem_globalPrime_three a b t ht hres
  have hscaled : scaledRawExponents a b hab (primeOfCert cert) = 0 :=
    scaled_count_of_not_mem a b hab (primeOfCert cert) (by simpa only [hprime] using hnot)
  have hc := count_c1Unit_primeOfCert cert
  have h := raw_count_of_scaled_count a b hab (primeOfCert cert) 0 0 hscaled hc
  simpa using h

end
end Elkies28.NonScalar.Special23Local
