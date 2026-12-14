import NonScalar.RamifiedScaledLocal
import K28All48463Certificate
import K28AbsNormCount
import RawKummer

/-!
# Exact local certificates at the two places above 48463

The repeated place is handled by the two-prime-fibre norm certificate.  The
simple place uses the finite simple-root Hensel certificate.  Both places are
identified semantically with raw columns 4899 and 4900 through their Kummer
span presentations, not through their labels.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.NonScalar.Large48463Local

noncomputable section

open Elkies28 Elkies28.K28PrimeThree Elkies28.K28Special
open Elkies28.NonScalar.SeparableThetaLocal
open Elkies28.NonScalar.RamifiedScaledLocal
open Elkies28.K28RawPrincipalRelations Elkies28.K28RawKummer

set_option maxRecDepth 100000

private abbrev O := 𝓞 K28Cubic.K

local notation "w" => Elkies28.K28Small48463.Ramified.Prime48463Root5956.w
local notation "v" => Elkies28.K28Small48463.Simple.Prime48463Root36551.v

local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩
local instance : (w).asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) :=
  Elkies28.K28Small48463.Ramified.Prime48463Root5956.w_liesOver
local instance : (v).asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) :=
  Elkies28.K28Small48463.Simple.Prime48463Root36551.prime_mem.2

/-! ## Semantic identification with the raw columns -/

/-- Raw column 4899 is the actual repeated-root maximal-order prime. -/
theorem raw4899_prime_eq : K28Special.column4899.prime = w := by
  apply HeightOneSpectrum.ext
  refine (Elkies28.K28GlobalPrime.primeOver_eq_span 48463 5956
    Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent (by decide)).trans ?_
  rw [Elkies28.K28Small48463.Ramified.Prime48463Root5956.w_eq_span]
  rfl

/-- Raw column 4900 is the actual simple-root maximal-order prime. -/
theorem raw4900_prime_eq : K28Special.column4900.prime = v := by
  apply HeightOneSpectrum.ext
  refine (Elkies28.K28GlobalPrime.primeOver_eq_span 48463 36551
    Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent (by decide)).trans ?_
  rw [Elkies28.K28Small48463.Simple.Prime48463Root36551.v_asIdeal]
  rfl

lemma raw4899_absNorm : K28Special.column4899.prime.asIdeal.absNorm = 48463 := by
  letI : K28Special.column4899.prime.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) :=
    K28Special.column4899.mem_primesOver.2
  have hi : K28Special.column4899.prime.asIdeal.inertiaDeg ℤ = 1 := by
    change (Elkies28.K28GlobalPrime.prime 48463 5956 _ _).asIdeal.inertiaDeg ℤ = 1
    exact Elkies28.K28GlobalPrime.prime_inertia 48463 5956 _ _
  have h := Ideal.pow_inertiaDeg 48463 K28Special.column4899.prime.asIdeal
  rw [hi] at h
  simpa using h.symm

lemma raw4900_absNorm : K28Special.column4900.prime.asIdeal.absNorm = 48463 := by
  letI : K28Special.column4900.prime.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) :=
    K28Special.column4900.mem_primesOver.2
  have hi : K28Special.column4900.prime.asIdeal.inertiaDeg ℤ = 1 := by
    change (Elkies28.K28GlobalPrime.prime 48463 36551 _ _).asIdeal.inertiaDeg ℤ = 1
    exact Elkies28.K28GlobalPrime.prime_inertia 48463 36551 _ _
  have h := Ideal.pow_inertiaDeg 48463 K28Special.column4900.prime.asIdeal
  rw [hi] at h
  simpa using h.symm

lemma ramified_absNorm : (w).asIdeal.absNorm = 48463 := by
  rw [← raw4899_prime_eq]
  exact raw4899_absNorm

lemma simple_absNorm : (v).asIdeal.absNorm = 48463 := by
  rw [← raw4900_prime_eq]
  exact raw4900_absNorm

lemma ramified_ne_simple : w ≠ v := by
  intro h
  exact Elkies28.K28Small48463.All48463.ramified_ne_simple
    (congrArg HeightOneSpectrum.asIdeal h)

lemma raw4899_ne_raw4900 : K28Special.column4899.prime ≠ K28Special.column4900.prime := by
  rw [raw4899_prime_eq, raw4900_prime_eq]
  exact ramified_ne_simple

/-! ## Exact scaled-row orders -/

/-- Exact order at the actual repeated place.  This accepts arbitrary `a,b` and
arbitrary certificate exponent, including zero, subject only to `ValidAt`. -/
theorem large48463_exact (a b : ℤ) (cert : RamifiedNormCertificate)
    (valid : cert.ValidAt 48463 a b 36551) :
    K28RowSixteen.scaledRaw a b ∈ (w).asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ (w).asIdeal ^ (cert.e + 1) := by
  letI : (v).asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) :=
    Elkies28.K28Small48463.Simple.Prime48463Root36551.prime_mem.2
  exact exact_of_two_prime_fibre 48463 w v a b 36551 cert ramified_absNorm
    Elkies28.K28Small48463.All48463.primesOver_eq_pair
    Elkies28.K28Small48463.Simple.Prime48463Root36551.v_ramification
    Elkies28.K28Small48463.Simple.Prime48463Root36551.theta_sub_root_mem valid

/-- The repeated-place certificate transported to raw column 4899. -/
theorem column4899_exact (a b : ℤ) (cert : RamifiedNormCertificate)
    (valid : cert.ValidAt 48463 a b 36551) :
    K28RowSixteen.scaledRaw a b ∈ K28Special.column4899.prime.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ K28Special.column4899.prime.asIdeal ^ (cert.e + 1) := by
  rw [raw4899_prime_eq]
  exact large48463_exact a b cert valid

theorem raw4899_mem_of_ramified_mem {a b : ℤ} {e : ℕ}
    (h : K28RowSixteen.scaledRaw a b ∈ (w).asIdeal ^ e) :
    K28RowSixteen.scaledRaw a b ∈ K28Special.column4899.prime.asIdeal ^ e := by
  rwa [raw4899_prime_eq]

theorem raw4899_not_mem_of_ramified_not_mem {a b : ℤ} {e : ℕ}
    (h : K28RowSixteen.scaledRaw a b ∉ (w).asIdeal ^ e) :
    K28RowSixteen.scaledRaw a b ∉ K28Special.column4899.prime.asIdeal ^ e := by
  rwa [raw4899_prime_eq]

/-- Exact order at the actual simple place. -/
theorem large48463_simple_exact (a b : ℤ) (cert : ThetaLocalCertificate)
    (valid : cert.ValidAt 48463 36551 a b) :
    K28RowSixteen.scaledRaw a b ∈ (v).asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ (v).asIdeal ^ (cert.e + 1) := by
  letI : (v).asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) :=
    Elkies28.K28Small48463.Simple.Prime48463Root36551.prime_mem.2
  exact theta_exact 48463 v 36551 a b cert
    Elkies28.K28Small48463.Simple.Prime48463Root36551.v_ramification
    Elkies28.K28Small48463.Simple.Prime48463Root36551.theta_sub_root_mem valid

/-- The simple-place certificate transported to raw column 4900. -/
theorem column4900_exact (a b : ℤ) (cert : ThetaLocalCertificate)
    (valid : cert.ValidAt 48463 36551 a b) :
    K28RowSixteen.scaledRaw a b ∈ K28Special.column4900.prime.asIdeal ^ cert.e ∧
      K28RowSixteen.scaledRaw a b ∉ K28Special.column4900.prime.asIdeal ^ (cert.e + 1) := by
  rw [raw4900_prime_eq]
  exact large48463_simple_exact a b cert valid

theorem raw4900_mem_of_simple_mem {a b : ℤ} {e : ℕ}
    (h : K28RowSixteen.scaledRaw a b ∈ (v).asIdeal ^ e) :
    K28RowSixteen.scaledRaw a b ∈ K28Special.column4900.prime.asIdeal ^ e := by
  rwa [raw4900_prime_eq]

theorem raw4900_not_mem_of_simple_not_mem {a b : ℤ} {e : ℕ}
    (h : K28RowSixteen.scaledRaw a b ∉ (v).asIdeal ^ e) :
    K28RowSixteen.scaledRaw a b ∉ K28Special.column4900.prime.asIdeal ^ e := by
  rwa [raw4900_prime_eq]

lemma simple_derivative_not_dvd :
    ¬(48463 : ℤ) ∣ 3 * 36551 ^ 2 + K28Cubic.cubA := by
  norm_num [K28Cubic.cubA]

/-- Exponent zero at the simple place needs only the actual base digit. -/
theorem large48463_simple_exact_zero (a b : ℤ)
    (hres : ¬(48463 : ℤ) ∣ thetaScaledResidue a b 36551) :
    K28RowSixteen.scaledRaw a b ∈ (v).asIdeal ^ 0 ∧
      K28RowSixteen.scaledRaw a b ∉ (v).asIdeal ^ 1 := by
  letI : (v).asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) :=
    Elkies28.K28Small48463.Simple.Prime48463Root36551.prime_mem.2
  exact theta_exact_zero_of_base 48463 v 36551 a b
    Elkies28.K28Small48463.Simple.Prime48463Root36551.v_ramification
    Elkies28.K28Small48463.Simple.Prime48463Root36551.theta_sub_root_mem
    simple_derivative_not_dvd hres

theorem column4900_exact_zero (a b : ℤ)
    (hres : ¬(48463 : ℤ) ∣ thetaScaledResidue a b 36551) :
    K28RowSixteen.scaledRaw a b ∈ K28Special.column4900.prime.asIdeal ^ 0 ∧
      K28RowSixteen.scaledRaw a b ∉ K28Special.column4900.prime.asIdeal ^ 1 := by
  rw [raw4900_prime_eq]
  exact large48463_simple_exact_zero a b hres

theorem large48463_simple_not_mem (a b : ℤ)
    (hres : ¬(48463 : ℤ) ∣ thetaScaledResidue a b 36551) :
    K28RowSixteen.scaledRaw a b ∉ (v).asIdeal := by
  intro hm
  exact (large48463_simple_exact_zero a b hres).2 (by simpa using hm)

theorem column4900_not_mem (a b : ℤ)
    (hres : ¬(48463 : ℤ) ∣ thetaScaledResidue a b 36551) :
    K28RowSixteen.scaledRaw a b ∉ K28Special.column4900.prime.asIdeal := by
  rw [raw4900_prime_eq]
  exact large48463_simple_not_mem a b hres

/-! ## Zero raw/scaled correction -/

lemma not_dvd_c1 : ¬(48463 : ℤ) ∣ K28Cubic.c1 := by
  norm_num [K28Cubic.c1]

/-- Any place over 48463 excludes the leading coefficient. -/
lemma c1_not_mem (P : HeightOneSpectrum O)
    [P.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)})] :
    (K28Cubic.c1 : O) ∉ P.asIdeal := by
  intro hm
  apply not_dvd_c1
  have hz : K28Cubic.c1 ∈ Ideal.span {(48463 : ℤ)} :=
    (Ideal.mem_of_liesOver P.asIdeal (Ideal.span {(48463 : ℤ)}) K28Cubic.c1).mpr
      (by simpa using hm)
  exact Ideal.mem_span_singleton.mp hz

lemma c1_count_zero (P : HeightOneSpectrum O) (hc1 : (K28Cubic.c1 : O) ∉ P.asIdeal) :
    FractionalIdeal.count K28Cubic.K P
      (FractionalIdeal.spanSingleton O⁰ (c1Unit : K28Cubic.K)) = 0 := by
  change FractionalIdeal.count K28Cubic.K P
    (FractionalIdeal.spanSingleton O⁰ (K28Cubic.c1 : K28Cubic.K)) = 0
  rw [show (K28Cubic.c1 : K28Cubic.K) =
    algebraMap O K28Cubic.K (K28Cubic.c1 : O) by simp]
  exact K28AbsNormCount.count_spanSingleton_algebraMap_eq_zero_of_notMem P hc1

/-- Multiplication by `c1` adds its denominator count, with no factor `b`. -/
theorem raw_count_of_scaled_count (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (P : HeightOneSpectrum O) (s c : ℤ)
    (hs : scaledRawExponents a b hab P = s)
    (hc : FractionalIdeal.count K28Cubic.K P
      (FractionalIdeal.spanSingleton O⁰ (c1Unit : K28Cubic.K)) = c) :
    rawPrincipalExponents a b hab P = s - c := by
  have hc0 : FractionalIdeal.spanSingleton O⁰ (c1Unit : K28Cubic.K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
  have hr0 : FractionalIdeal.spanSingleton O⁰ (rawUnit a b hab : K28Cubic.K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
  have hprod : FractionalIdeal.spanSingleton O⁰ (scaledRawUnit a b hab : K28Cubic.K) =
      FractionalIdeal.spanSingleton O⁰ (c1Unit : K28Cubic.K) *
        FractionalIdeal.spanSingleton O⁰ (rawUnit a b hab : K28Cubic.K) := by
    rw [← map_mul]
    rfl
  have hmul := congrArg (FractionalIdeal.count K28Cubic.K P) hprod
  rw [FractionalIdeal.count_mul K28Cubic.K _ hc0 hr0, hc,
    spanSingleton_scaledRawUnit] at hmul
  rw [rawPrincipalExponents_apply]
  change FractionalIdeal.count K28Cubic.K P
    (FractionalIdeal.spanSingleton O⁰ (rawUnit a b hab : K28Cubic.K)) = s - c
  rw [scaledRawExponents_apply] at hs
  rw [hs] at hmul
  omega

lemma scaled_count_of_exact (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (P : HeightOneSpectrum O) (n : ℕ)
    (hm : K28RowSixteen.scaledRaw a b ∈ P.asIdeal ^ n)
    (hm1 : K28RowSixteen.scaledRaw a b ∉ P.asIdeal ^ (n + 1)) :
    scaledRawExponents a b hab P = (n : ℤ) := by
  have hJ : Ideal.span {K28RowSixteen.scaledRaw a b} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact scaledRaw_ne_zero hab
  rw [scaledRawExponents_apply, K28RawKummer.count_coeIdeal_eq_multiplicity _ _ hJ]
  exact_mod_cast multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_span_singleton.mpr hm)
    (fun hd => hm1 (Ideal.dvd_span_singleton.mp hd))

/-- At any place over 48463 the raw exponent equals the scaled exponent: the
`c1` correction is exactly zero. -/
theorem raw_exponent_of_exact (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (P : HeightOneSpectrum O) (e : ℕ)
    [P.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)})]
    (hm : K28RowSixteen.scaledRaw a b ∈ P.asIdeal ^ e)
    (hm1 : K28RowSixteen.scaledRaw a b ∉ P.asIdeal ^ (e + 1)) :
    rawPrincipalExponents a b hab P = (e : ℤ) := by
  have h := raw_count_of_scaled_count a b hab P (e : ℤ) 0
    (scaled_count_of_exact a b hab P e hm hm1)
    (c1_count_zero P (c1_not_mem P))
  simpa using h

theorem large48463_raw_exponent (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (cert : RamifiedNormCertificate) (valid : cert.ValidAt 48463 a b 36551) :
    rawPrincipalExponents a b hab w = (cert.e : ℤ) := by
  exact raw_exponent_of_exact a b hab w cert.e
    (large48463_exact a b cert valid).1 (large48463_exact a b cert valid).2

theorem column4899_raw_exponent (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (cert : RamifiedNormCertificate) (valid : cert.ValidAt 48463 a b 36551) :
    rawPrincipalExponents a b hab K28Special.column4899.prime = (cert.e : ℤ) := by
  rw [raw4899_prime_eq]
  exact large48463_raw_exponent a b hab cert valid

theorem large48463_simple_raw_exponent (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (cert : ThetaLocalCertificate) (valid : cert.ValidAt 48463 36551 a b) :
    rawPrincipalExponents a b hab v = (cert.e : ℤ) := by
  exact raw_exponent_of_exact a b hab v cert.e
    (large48463_simple_exact a b cert valid).1 (large48463_simple_exact a b cert valid).2

theorem column4900_raw_exponent (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (cert : ThetaLocalCertificate) (valid : cert.ValidAt 48463 36551 a b) :
    rawPrincipalExponents a b hab K28Special.column4900.prime = (cert.e : ℤ) := by
  rw [raw4900_prime_eq]
  exact large48463_simple_raw_exponent a b hab cert valid

theorem large48463_simple_raw_exponent_zero (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hres : ¬(48463 : ℤ) ∣ thetaScaledResidue a b 36551) :
    rawPrincipalExponents a b hab v = 0 := by
  exact raw_exponent_of_exact a b hab v 0
    (large48463_simple_exact_zero a b hres).1 (large48463_simple_exact_zero a b hres).2

theorem column4900_raw_exponent_zero (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hres : ¬(48463 : ℤ) ∣ thetaScaledResidue a b 36551) :
    rawPrincipalExponents a b hab K28Special.column4900.prime = 0 := by
  rw [raw4900_prime_eq]
  exact large48463_simple_raw_exponent_zero a b hab hres

end
end Elkies28.NonScalar.Large48463Local
