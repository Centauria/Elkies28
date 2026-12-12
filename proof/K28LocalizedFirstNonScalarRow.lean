import K28LocalizedPrincipalRelations
import K28ValuationAtoms
import K28LocalizedNonScalarPilot
import K28LinearFactorNorm
import K28AbsNormCount
import K28NormParityPrime
import K28SmallBadLocalization
import K28SparseMain
import K28LocalizedObstruction
import K28LocalizedFirstNonScalarRowSupport
import K28Audit.AxiomCheck

/-!
# The first non-scalar row after the genuine small-prime localization

The finite family consists only of the twelve genuinely non-small simple
factors.  Deleted factors in the nine rational fibres cancel after transport.
All other factors have vanishing scaled and leading-coefficient valuations.
Thus there is no global ordinary-prime injectivity or outside-parity assumption.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedFirstNonScalarRow
noncomputable section
open scoped Classical
open Elkies28.K28OrdinaryPresentation Elkies28.K28PrimeThree
open Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28ValuationAtoms Elkies28.K28RootDatum
open Elkies28.K28LinearFactorNorm Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedPrincipalRelations Elkies28.K28TwoLocal
open Elkies28.K28SmallLocalization Elkies28.FactorRingTransport
open Elkies28.K28NormParity Elkies28.K28AbsNormCount
open Elkies28.PackedCSR

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

private def a0 : ℤ := -14793034398038
private def b0 : ℤ := 3
private theorem hab0 : a0 ≠ 0 ∨ b0 ≠ 0 := Or.inr (by decide : b0 ≠ 0)
private def u0 : ℤ := a0 * K28Cubic.c1 - b0 * K28Cubic.k
private def rowIntegral : 𝓞 K28Cubic.K := (u0 : 𝓞 K28Cubic.K) - (b0 : 𝓞 K28Cubic.K) * theta
private theorem rowIntegral_eq_scaled : rowIntegral = Elkies28.K28RowSixteen.scaledRaw a0 b0 := rfl
private theorem norm_rowIntegral : Algebra.norm ℤ rowIntegral = linearNorm u0 b0 :=
  norm_sub_mul_theta u0 b0

/-- All nineteen rational prime factors, with their certified exponents. -/
private def rowNormNat : ℕ := 2^21 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 *
  619^1 * 2203^1 * 7193^1 * 7283^1 * 8747^1 * 16607^1 * 25153^1 * 112663^1 *
  256181^1 * 277883^1 * 385141^1 * 570233^1

private theorem norm_eq_neg_rowNormNat : Algebra.norm ℤ rowIntegral = -(rowNormNat : ℤ) := by
  rw [norm_rowIntegral]
  norm_num [u0, a0, b0, rowNormNat, linearNorm, K28Cubic.c1, K28Cubic.k,
    K28Cubic.cubA, K28Cubic.cubC]

private theorem absNorm_scaled : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a0 b0}).absNorm =
    rowNormNat := by
  rw [Ideal.absNorm_span_singleton, ← rowIntegral_eq_scaled, norm_eq_neg_rowNormNat]
  simp

private theorem under_eq_span_below (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    v.asIdeal.under ℤ = Ideal.span {(below v : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

/-- Local aliases for the independently verified datum/retained-column table. -/
private def datum : Fin 12 → Datum :=
  K28LocalizedFirstNonScalarRowSupport.firstRowDatum
private def rawCoord : Fin 12 → Fin 92945 :=
  K28FirstRowRaw.rawCoord
private def retained : Fin 12 → Fin 92638 :=
  K28LocalizedFirstNonScalarRowSupport.firstRowRetained

private theorem rawCoord_eq (i : Fin 12) : (datum i).rawColumn = (rawCoord i).val :=
  K28LocalizedFirstNonScalarRowSupport.firstRowDatum_rawColumn i

private theorem datum_hcol (i : Fin 12) : (datum i).rawColumn < 92945 := by
  rw [rawCoord_eq]
  exact (rawCoord i).isLt

private def cert (i : Fin 12) : RootCert := certOfDatum (datum i) (datum_hcol i)
private def datumPrime : Fin 12 → ℕ :=
  K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime

private theorem datum_prime (i : Fin 12) : (datum i).rationalPrime = datumPrime i :=
  K28LocalizedFirstNonScalarRowSupport.firstRowDatum_rationalPrime i
private theorem cert_p (i : Fin 12) : (cert i).p = datumPrime i := datum_prime i

private theorem cert_hb (i : Fin 12) : ¬((cert i).p : ℤ) ∣ b0 := by
  rw [cert_p]
  fin_cases i <;> norm_num [b0, datumPrime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime]

private theorem cert_hr (i : Fin 12) :
    (a0 : ZMod (cert i).p) + (b0 : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;> norm_num [cert, datum, certOfDatum, a0, b0] <;> decide +kernel

private theorem raw_at_cert (i : Fin 12) : rawPrincipalExponents a0 b0 hab0
    (_root_.Elkies28.K28CompactRoot.primeOfCert (cert i)) = 1 := by
  apply rawPrincipalExponents_primeOfCert_of_norm a0 b0 hab0 (cert i) (cert_hb i) (cert_hr i) 1
  · rw [cert_p, ← rowIntegral_eq_scaled, norm_eq_neg_rowNormNat]
    fin_cases i <;> norm_num [rowNormNat, datumPrime,
      K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime]
  · rw [cert_p, ← rowIntegral_eq_scaled, norm_eq_neg_rowNormNat]
    fin_cases i <;> norm_num [rowNormNat, datumPrime,
      K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime]

/-- Original raw lookup, carried by the separately checked actual table. -/
private theorem rawPrime_eq (i : Fin 12) : rawPrime (rawCoord i) = (datum i).primeIdeal :=
  K28LocalizedFirstNonScalarRowSupport.firstRowRawPrime_eq i

private theorem keep_eq (i : Fin 12) : FullData.keep (retained i) = rawCoord i :=
  K28LocalizedFirstNonScalarRowSupport.firstRowKeep_eq i

/-- Actual retained prime, not merely a numerical label or a guessed prime. -/
theorem ordinaryPrime_eq (i : Fin 12) : ordinaryPrime (retained i) = (datum i).primeIdeal :=
  K28LocalizedFirstNonScalarRowSupport.firstRowOrdinaryPrime_eq i

private theorem raw_at_ordinary (i : Fin 12) :
    rawPrincipalExponents a0 b0 hab0 (ordinaryPrime (retained i)) = 1 := by
  rw [ordinaryPrime_eq, ← primeOfCert_certOfDatum (datum i) (datum_hcol i)]
  exact raw_at_cert i

private theorem matrix_entry (i : Fin 12) :
    FullData.A.row (0 : Fin 149155) (retained i) = (1 : ℤ) := by
  fin_cases i <;> decide +kernel

private theorem ordinary_injective : Function.Injective (fun i => ordinaryPrime (retained i)) :=
  K28LocalizedFirstNonScalarRowSupport.firstRowOrdinary_injective

private theorem prime_dvd_pow_eq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : n ≠ 0) :
    p ∣ q ^ n ↔ p = q := by
  constructor
  · intro h
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
  · intro h
    rw [h]
    exact dvd_pow_self q hn

private theorem prime_dvd_rowNormNat {p : ℕ} (hp : p.Prime) (h : p ∣ rowNormNat) :
    p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
    p = 619 ∨ p = 2203 ∨ p = 7193 ∨ p = 7283 ∨ p = 8747 ∨ p = 16607 ∨ p = 25153 ∨
    p = 112663 ∨ p = 256181 ∨ p = 277883 ∨ p = 385141 ∨ p = 570233 := by
  simpa only [rowNormNat, hp.dvd_mul,
    prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 619) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 2203) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 7193) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 7283) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 8747) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 16607) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 25153) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 112663) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 256181) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 277883) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 385141) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 570233) (n := 1) (by norm_num) (by decide), or_assoc] using h

private theorem scaled_zero_of_not_mem (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hm : Elkies28.K28RowSixteen.scaledRaw a0 b0 ∉ v.asIdeal) :
    scaledRawExponents a0 b0 hab0 v = 0 := by
  rw [scaledRawExponents_apply, FractionalIdeal.coeIdeal_span_singleton]
  exact count_spanSingleton_algebraMap_eq_zero_of_notMem v hm

private theorem scaled_zero_of_under_not_dvd (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ)
    (hunder : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)}) (hp : ¬p ∣ rowNormNat) :
    scaledRawExponents a0 b0 hab0 v = 0 := by
  rw [scaledRawExponents_apply, FractionalIdeal.coeIdeal_span_singleton]
  exact count_spanSingleton_algebraMap_eq_zero_of_not_dvd_absNorm v p hunder
    (by rw [absNorm_scaled]; exact hp)

private theorem count_c1_zero_of_not_dvd (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ)
    (hunder : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)}) (hp : ¬p ∣ K28Cubic.c1.natAbs) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K)) = 0 := by
  change FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (K28Cubic.c1 : K28Cubic.K)) = 0
  rw [← map_intCast (algebraMap (𝓞 K28Cubic.K) K28Cubic.K) K28Cubic.c1]
  apply count_spanSingleton_algebraMap_eq_zero_of_not_dvd_absNorm v p hunder
  rw [show (K28Cubic.c1 : 𝓞 K28Cubic.K) = (K28Cubic.c1.natAbs : 𝓞 K28Cubic.K) by
    rw [Nat.cast_natAbs, abs_of_pos K28Cubic.c1_pos]]
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, K28Cubic.finrank_K]
  have hbelow : below v = p := by
    change (v.asIdeal.under ℤ).absNorm = p
    rw [hunder, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
  have hprime : p.Prime := by
    rw [← hbelow]
    exact below_prime v
  simpa only [pow_three, hprime.dvd_mul, not_or] using And.intro hp (And.intro hp hp)

private theorem c1_prime_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ K28Cubic.c1.natAbs) :
    p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  have hfactor : K28Cubic.c1.natAbs = 2^10 * 5^3 * 7^2 * 11^1 * 13^2 * 17^2 * 19^1 := by decide
  rw [hfactor] at h
  simpa only [hp.dvd_mul,
    prime_dvd_pow_eq hp (q := 2) (n := 10) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 5) (n := 3) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 7) (n := 2) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 11) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 13) (n := 2) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 17) (n := 2) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 19) (n := 1) (by norm_num) (by decide), or_assoc] using h

private theorem small_of_prime (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hv : below v = p)
    (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 48463) :
    factorHeightOneSpectrumEquiv_K28.symm v ∈ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [← smallBadPlaces_eq_smallPlaces]
  letI : Fact p.Prime := ⟨hp⟩
  have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    rw [← hv]
    exact (under_eq_span_below v).symm
  apply transported_mem_smallBadPlaces p hp v hover
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [smallRationalPrimes, natGenerator_rationalPlace]

private theorem below_datum (d : Datum) : below d.primeIdeal = d.rationalPrime := by
  change (d.primeIdeal.asIdeal.under ℤ).absNorm = d.rationalPrime
  rw [← d.primeIdeal_mem.2.over, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

private theorem scaled_mem_eq_selected (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) (hp : p.Prime)
    (hv : below v = p) (hm : Elkies28.K28RowSixteen.scaledRaw a0 b0 ∈ v.asIdeal)
    (h : p = (datum i).rationalPrime) : v = ordinaryPrime (retained i) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hexp : ¬p ∣ NumberField.RingOfIntegers.exponent theta := by
    letI : Fact (datum i).rationalPrime.Prime := ⟨(datum i).prime⟩
    exact h ▸ (datum i).exponent
  have hb : ¬(p : ℤ) ∣ b0 := by
    have h' := cert_hb i
    rw [show (cert i).p = p by
      calc
        _ = datumPrime i := cert_p i
        _ = (datum i).rationalPrime := (datum_prime i).symm
        _ = p := h.symm] at h'
    exact h'
  obtain ⟨_, hunique⟩ := norm_and_unique_of_linear_mem p hexp v hv u0 b0 hb
    (show (u0 : 𝓞 K28Cubic.K) - (b0 : 𝓞 K28Cubic.K) * theta ∈ v.asIdeal by exact hm)
  have hdatum_mem : (u0 : 𝓞 K28Cubic.K) - (b0 : 𝓞 K28Cubic.K) * theta ∈
      (datum i).primeIdeal.asIdeal := by
    have hc : scaledRawExponents a0 b0 hab0
        (_root_.Elkies28.K28CompactRoot.primeOfCert (cert i)) = 1 := by
      have hc' := raw_at_cert i
      rw [rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit,
        _root_.Elkies28.K28RawKummer.count_c1Unit_primeOfCert, sub_zero] at hc'
      exact hc'
    have hm' : Elkies28.K28RowSixteen.scaledRaw a0 b0 ∈
        (_root_.Elkies28.K28CompactRoot.primeOfCert (cert i)).asIdeal := by
      by_contra hnot
      have hz := count_spanSingleton_algebraMap_eq_zero_of_notMem
        (_root_.Elkies28.K28CompactRoot.primeOfCert (cert i)) hnot
      rw [scaledRawExponents_apply, FractionalIdeal.coeIdeal_span_singleton, hz] at hc
      norm_num at hc
    change Elkies28.K28RowSixteen.scaledRaw a0 b0 ∈
      (_root_.Elkies28.K28CompactRoot.primeOfCert (certOfDatum (datum i) (datum_hcol i))).asIdeal at hm'
    rw [primeOfCert_certOfDatum] at hm'
    exact hm'
  calc
    v = (datum i).primeIdeal := (hunique ((datum i).primeIdeal)
      (by rw [below_datum, h]) hdatum_mem).symm
    _ = ordinaryPrime (retained i) := (ordinaryPrime_eq i).symm

private theorem char_zero_of_raw_factor (χ : Character)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) (hp : p.Prime) (hv : below v = p)
    (h : p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19) :
    primeCharacter χ v = 0 := by
  apply primeCharacter_eq_zero_of_smallPlace χ v
  apply small_of_prime p hp v hv
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Every unsupported place cancels genuinely: either it is transported small, or
both the scaled element and the fixed leading coefficient have exact count zero. -/
theorem outside_cancellation (χ : Character) (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∉ Set.range (fun i => ordinaryPrime (retained i))) :
    ((rawPrincipalExponents a0 b0 hab0 v : ZMod 2) • primeCharacter χ v) = 0 := by
  let p := below v
  have hp : p.Prime := below_prime v
  have hover : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    simpa only [p] using under_eq_span_below v
  by_cases hs : p ∣ K28Cubic.c1.natAbs
  · have hc := char_zero_of_raw_factor χ v p hp rfl (c1_prime_dvd hp hs)
    rw [hc]
    simp
  have hc0 := count_c1_zero_of_not_dvd v p hover hs
  have finish (hscaled : scaledRawExponents a0 b0 hab0 v = 0) :
      ((rawPrincipalExponents a0 b0 hab0 v : ZMod 2) • primeCharacter χ v) = 0 := by
    rw [rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit, hscaled, hc0]
    simp
  by_cases hn : p ∣ rowNormNat
  · rcases prime_dvd_rowNormNat hp hn with hs2 | hs5 | hs7 | hs11 | hs13 | hs17 | hs19 |
      hs619 | hs2203 | hs7193 | hs7283 | hs8747 | hs16607 | hs25153 | hs112663 |
      hs256181 | hs277883 | hs385141 | hs570233
    · have hc := char_zero_of_raw_factor χ v p hp rfl (Or.inl hs2)
      rw [hc]
      simp
    · have hc := char_zero_of_raw_factor χ v p hp rfl (Or.inr (Or.inl hs5))
      rw [hc]
      simp
    · have hc := char_zero_of_raw_factor χ v p hp rfl (Or.inr (Or.inr (Or.inl hs7)))
      rw [hc]
      simp
    · have hc := char_zero_of_raw_factor χ v p hp rfl (Or.inr (Or.inr (Or.inr (Or.inl hs11))))
      rw [hc]
      simp
    · have hc := char_zero_of_raw_factor χ v p hp rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs13)))))
      rw [hc]
      simp
    · have hc := char_zero_of_raw_factor χ v p hp rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs17))))))
      rw [hc]
      simp
    · have hc := char_zero_of_raw_factor χ v p hp rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs19))))))
      rw [hc]
      simp
    all_goals
      by_cases hm : Elkies28.K28RowSixteen.scaledRaw a0 b0 ∈ v.asIdeal
      swap
      · exact finish (scaled_zero_of_not_mem v hm)
    · exfalso
      apply hv
      exact ⟨0, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs619)).symm⟩
    · exfalso
      apply hv
      exact ⟨1, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs2203)).symm⟩
    · exfalso
      apply hv
      exact ⟨2, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs7193)).symm⟩
    · exfalso
      apply hv
      exact ⟨3, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs7283)).symm⟩
    · exfalso
      apply hv
      exact ⟨4, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs8747)).symm⟩
    · exfalso
      apply hv
      exact ⟨5, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs16607)).symm⟩
    · exfalso
      apply hv
      exact ⟨6, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs25153)).symm⟩
    · exfalso
      apply hv
      exact ⟨7, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs112663)).symm⟩
    · exfalso
      apply hv
      exact ⟨8, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs256181)).symm⟩
    · exfalso
      apply hv
      exact ⟨9, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs277883)).symm⟩
    · exfalso
      apply hv
      exact ⟨10, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs385141)).symm⟩
    · exfalso
      apply hv
      exact ⟨11, (scaled_mem_eq_selected v p hp rfl hm (by simpa [datumPrime, datum_prime, K28LocalizedFirstNonScalarRowSupport.firstRowRationalPrime] using hs570233)).symm⟩
  · exact finish (scaled_zero_of_under_not_dvd v p hover hn)

-- The actual raw CSR and zero-extension evaluation are supplied by the
-- separately compiled raw and support modules.

/-- Full first original non-scalar row after the actual mod-two localization. -/
theorem firstNonScalarLocalizedRow (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (0 : Fin 149155) = 0 := by
  change (∑ j, ((FullData.A (0 : Fin 149155) j : ZMod 2) • characterEvaluation χ j) = 0)
  simp only [Int.cast_smul_eq_zsmul (ZMod 2)]
  change (∑ j, FullData.A.row (0 : Fin 149155) j • characterEvaluation χ j) = 0
  let row : Fin 12 → ℤ := fun i => FullData.A.row (0 : Fin 149155) (retained i)
  have hprincipal := rawPrincipalExponents_mem_ker a0 b0 hab0
  have hparity (i : Fin 12) :
      (rawPrincipalExponents a0 b0 hab0 (ordinaryPrime (retained i)) : ZMod 2) =
        (row i : ZMod 2) := by
    rw [raw_at_ordinary]
    simp only [row, matrix_entry, Int.cast_one]
  have hrelation := row_relation_of_principal_modTwo χ
    (fun i => ordinaryPrime (retained i)) ordinary_injective row
    (rawPrincipalExponents a0 b0 hab0) hprincipal
    (fun v _ hn => outside_cancellation χ v hn) hparity
  have hselected : ∑ i : Fin 12, primeCharacter χ (rawPrime (rawCoord i)) = 0 := by
    calc
      _ = ∑ i, (row i : ZMod 2) • primeCharacter χ (ordinaryPrime (retained i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [row, matrix_entry, Int.cast_one, one_smul, rawPrime_eq, ordinaryPrime_eq]
      _ = 0 := by simpa only [primeCharacter] using hrelation
  calc
    (∑ j, FullData.A.row (0 : Fin 149155) j • characterEvaluation χ j) =
        ∑ i : Fin 12, primeCharacter χ (rawPrime (rawCoord i)) := by
      simpa only [K28FirstRowRaw.rawEval, rawCoord] using
        K28LocalizedFirstNonScalarRowSupport.first_row_character_sum_eq_selected χ
    _ = 0 := hselected

#print sig ordinaryPrime_eq
#print sig outside_cancellation
#print sig firstNonScalarLocalizedRow
#print axioms ordinaryPrime_eq
#print axioms outside_cancellation
#print axioms firstNonScalarLocalizedRow

assert_axioms_only ordinaryPrime_eq
assert_axioms_only outside_cancellation
assert_axioms_only firstNonScalarLocalizedRow

end
end Elkies28.K28LocalizedFirstNonScalarRow

#print sig Elkies28.K28LocalizedFirstNonScalarRow.ordinaryPrime_eq
#print sig Elkies28.K28LocalizedFirstNonScalarRow.outside_cancellation
#print sig Elkies28.K28LocalizedFirstNonScalarRow.firstNonScalarLocalizedRow
