import K28LocalizedSparseRow
import K28LocalizedFiniteSparseSupport
import K28NonScalarOutsideCertificate
import KrylovData.Tables.PivotRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# Next controlled non-scalar localized row, source row 2

The actual 23 nonzero raw entries comprise 9 small-prime entries
and 14 selected root datums.  Raw and retained coordinates are related only by
literal FullData.keep lookups.  This file was generated from the bounded exact
row-batch discovery record; no source-row-1 arithmetic literal is reused.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedNextRow

noncomputable section
open scoped Classical
open Elkies28.K28OrdinaryPresentation Elkies28.K28PrimeThree
open Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28ValuationAtoms Elkies28.K28RootDatum
open Elkies28.K28LinearFactorNorm Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedPrincipalRelations Elkies28.K28TwoLocal Elkies28.K28CertifiedRowKernel
open Elkies28.K28SmallLocalization Elkies28.FactorRingTransport
open Elkies28.K28NormParity Elkies28.K28NonScalarOutsideCertificate
open Elkies28.K28LocalizedSparseRow Elkies28.PackedCSR

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

private def a2 : ℤ := -14792407431942
private def b2 : ℤ := 5
private theorem hab2 : a2 ≠ 0 ∨ b2 ≠ 0 := Or.inr (by decide : b2 ≠ 0)

/-- The actual 23-entry signed-field encoding of source matrix row 2. -/
private def nextRowEntries : List Entry :=
  [(0,2), (1,21), (4,4), (6,5), (8,5), (9,3), (10,5), (12,5), (13,3), (18,2),
    (24,2), (33,2), (85,2), (126,2), (201,2), (253,2), (567,2), (864,2), (6318,2), (15665,2),
    (56406,2), (63083,2), (70561,2)]

/-- Raw coordinates of the 14 non-small selected factors. -/
def nextRowRawCoord : Fin 14 → Fin 92945 :=
  ![18, 24, 33, 85, 126, 201, 253, 567, 864, 6318, 15665, 56406, 63083, 70561]

/-- Actual retained coordinates; nontrivial lookups are raw 56406 → retained 56388, raw 63083 → retained 63043, raw 70561 → retained 70476. -/
def nextRowRetained : Fin 14 → Fin 92638 :=
  ![18, 24, 33, 85, 126, 201, 253, 567, 864, 6318, 15665, 56388, 63043, 70476]

/-- Actual root-labelled raw datums for all 14 selected factors. -/
def nextRowDatum : Fin 14 → Datum :=
  ![Elkies28.K28R000.datum003, Elkies28.K28R000.datum009, Elkies28.K28R000.datum018,
    Elkies28.K28R000.datum070, Elkies28.K28R000.datum111, Elkies28.K28R000.datum186,
    Elkies28.K28R001.datum038, Elkies28.K28R002.datum152, Elkies28.K28R004.datum049,
    Elkies28.K28R031.datum101, Elkies28.K28R078.datum048, Elkies28.K28Z008.datum989,
    Elkies28.K28Z015.datum666, Elkies28.K28Z023.datum144]

/-- The exact rational primes, read from the root datums and checked below. -/
private def nextRowRationalPrime : Fin 14 → ℕ :=
  ![41, 59, 107, 409, 641, 1063, 1459, 4211, 6679, 63649, 170669, 700471, 790693, 891707]

/-- Exact complete absolute norm, including every prime multiplicity. -/
private def nextRowNormNat : ℕ :=
  2^21 * 3^2 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 *
    41^1 * 59^1 * 107^1 * 409^1 * 641^1 * 1063^1 * 1459^1 * 4211^1 *
    6679^1 * 63649^1 * 170669^1 * 700471^1 * 790693^1 * 891707^1

private def rowIntegral : 𝓞 K28Cubic.K :=
  (((a2 * K28Cubic.c1 - b2 * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (b2 : 𝓞 K28Cubic.K) * theta

private theorem rowIntegral_eq_scaled : rowIntegral = Elkies28.K28RowSixteen.scaledRaw a2 b2 := rfl

private theorem norm_rowIntegral : Algebra.norm ℤ rowIntegral = -(nextRowNormNat : ℤ) := by
  rw [rowIntegral, norm_sub_mul_theta]
  norm_num [a2, b2, nextRowNormNat, linearNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem norm_scaled : Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a2 b2) =
    -(nextRowNormNat : ℤ) := by
  rw [← rowIntegral_eq_scaled]
  exact norm_rowIntegral

private theorem absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a2 b2}).absNorm = nextRowNormNat := by
  rw [Ideal.absNorm_span_singleton, ← rowIntegral_eq_scaled, norm_rowIntegral]
  simp

private theorem datum_rawColumn (i : Fin 14) :
    (nextRowDatum i).rawColumn = (nextRowRawCoord i).val := by
  fin_cases i <;> rfl

private theorem datum_hcol (i : Fin 14) : (nextRowDatum i).rawColumn < 92945 := by
  rw [datum_rawColumn]
  exact (nextRowRawCoord i).isLt

private def cert (i : Fin 14) : RootCert := certOfDatum (nextRowDatum i) (datum_hcol i)

private theorem datum_prime (i : Fin 14) :
    (nextRowDatum i).rationalPrime = nextRowRationalPrime i := by
  fin_cases i <;> rfl

private theorem cert_p (i : Fin 14) : (cert i).p = nextRowRationalPrime i := datum_prime i

private theorem cert_hb (i : Fin 14) : ¬((cert i).p : ℤ) ∣ b2 := by
  rw [cert_p]
  fin_cases i <;> norm_num [b2, nextRowRationalPrime]

private theorem cert_hr (i : Fin 14) :
    (a2 : ZMod (cert i).p) + (b2 : ZMod (cert i).p) * (cert i).r = 0 := by
  fin_cases i <;> norm_num [cert, nextRowDatum, certOfDatum, a2, b2] <;> decide +kernel

private theorem datum_norm_dvd (i : Fin 14) : (nextRowDatum i).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a2 b2)).natAbs := by
  rw [norm_scaled, datum_prime i]
  fin_cases i <;> norm_num [nextRowNormNat, nextRowRationalPrime]

private theorem datum_hb (i : Fin 14) : ¬((nextRowDatum i).rationalPrime : ℤ) ∣ b2 :=
  cert_hb i

private theorem datum_hr (i : Fin 14) : (a2 : ZMod (nextRowDatum i).rationalPrime) +
    (b2 : ZMod (nextRowDatum i).rationalPrime) *
      ((nextRowDatum i).rawRoot : ZMod (nextRowDatum i).rationalPrime) = 0 :=
  cert_hr i

/-- Every selected datum has the actual root/membership property needed by the
sparse certificate. -/
private theorem datum_mem (i : Fin 14) : Elkies28.K28RowSixteen.scaledRaw a2 b2 ∈
    (nextRowDatum i).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd a2 b2 hab2 (nextRowDatum i) (datum_hcol i)
    (datum_hb i) (datum_hr i) (datum_norm_dvd i)

private theorem raw_at_cert (i : Fin 14) : rawPrincipalExponents a2 b2 hab2
    (primeOfCert (cert i)) = 1 := by
  apply rawPrincipalExponents_primeOfCert_of_norm a2 b2 hab2 (cert i)
    (cert_hb i) (cert_hr i) 1
  · rw [cert_p, norm_scaled]
    fin_cases i <;> norm_num [nextRowNormNat, nextRowRationalPrime]
  · rw [cert_p, norm_scaled]
    fin_cases i <;> norm_num [nextRowNormNat, nextRowRationalPrime]

private theorem raw_at_datum (i : Fin 14) :
    rawPrincipalExponents a2 b2 hab2 (nextRowDatum i).primeIdeal = 1 := by
  rw [← primeOfCert_certOfDatum (nextRowDatum i) (datum_hcol i)]
  exact raw_at_cert i

/-- This equality looks up the actual original raw datum, not just its label. -/
private theorem rawPrime_eq (i : Fin 14) :
    rawPrime (nextRowRawCoord i) = (nextRowDatum i).primeIdeal := by
  fin_cases i <;> rfl

private theorem keep_eq (i : Fin 14) :
    FullData.keep (nextRowRetained i) = nextRowRawCoord i := by
  fin_cases i <;> decide +kernel

/-- Identification of the actual retained ordinary prime with the raw datum. -/
theorem nextRowOrdinaryPrime_eq (i : Fin 14) :
    ordinaryPrime (nextRowRetained i) = (nextRowDatum i).primeIdeal := by
  rw [ordinaryPrime, keep_eq]
  exact rawPrime_eq i

private theorem rationalPrime_inj {i j : Fin 14}
    (h : (nextRowDatum i).primeIdeal = (nextRowDatum j).primeIdeal) :
    (nextRowDatum i).rationalPrime = (nextRowDatum j).rationalPrime := by
  have hu : Ideal.span {((nextRowDatum i).rationalPrime : ℤ)} =
      Ideal.span {((nextRowDatum j).rationalPrime : ℤ)} := by
    calc
      _ = (nextRowDatum i).primeIdeal.asIdeal.under ℤ :=
        (nextRowDatum i).primeIdeal_mem.2.over
      _ = (nextRowDatum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (nextRowDatum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Only injectivity of this actual 14-element family is asserted. -/
private theorem ordinary_injective :
    Function.Injective (fun i => ordinaryPrime (nextRowRetained i)) := by
  intro i j h
  have hp : (nextRowDatum i).rationalPrime = (nextRowDatum j).rationalPrime := by
    apply rationalPrime_inj
    rw [← nextRowOrdinaryPrime_eq i, ← nextRowOrdinaryPrime_eq j]
    exact h
  rw [datum_prime i, datum_prime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [nextRowRationalPrime] at hp <;> rfl

/-- Norm-admitting rational primes, supplied by exact finite arithmetic. -/
private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ nextRowNormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (nextRowDatum i).rationalPrime := by
  have hc : p ∣ K28Cubic.c1.natAbs ↔
      p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    have hf : K28Cubic.c1.natAbs = 2^10 * 5^3 * 7^2 * 11^1 * 13^2 * 17^2 * 19^1 := by decide
    rw [hf]
    simpa only [hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 10) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 1) (by norm_num) (by decide), or_assoc]
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 41 ∨
      p = 59 ∨
      p = 107 ∨
      p = 409 ∨
      p = 641 ∨
      p = 1063 ∨
      p = 1459 ∨
      p = 4211 ∨
      p = 6679 ∨
      p = 63649 ∨
      p = 170669 ∨
      p = 700471 ∨
      p = 790693 ∨
      p = 891707 := by
    simpa only [nextRowNormNat, hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 41) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 59) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 107) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 409) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 641) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1063) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1459) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 4211) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 6679) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 63649) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 170669) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 700471) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 790693) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 891707) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 41),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 107),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 409),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 641),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1063),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1459),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 4211),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 6679),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 63649),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 170669),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 700471),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 790693),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 891707), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inl (hc.mpr (by norm_num))
  · exact Or.inr (Or.inr ⟨0, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨1, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨2, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨3, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨4, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨5, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨6, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨7, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨8, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨9, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨10, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨11, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨12, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)
  · exact Or.inr (Or.inr ⟨13, by rw [datum_prime]; norm_num [nextRowRationalPrime]⟩)

private theorem smallNine_cover {p : ℕ} (hp : p.Prime) (h : p ∣ nextRowNormNat) :
    SmallNine p ∨ ∃ i, p = (nextRowDatum i).rationalPrime := by
  rcases prime_cover p hp h with hc | rfl | hs
  · exact Or.inl (smallNine_of_c1_dvd hp hc)
  · exact Or.inl (by simp [SmallNine])
  · exact Or.inr hs

/-- Exact source-row CSR equality, including the signs of the small entries. -/
private theorem nextRow_decode : decode 131072 32 (FullData.rowCode 2) = nextRowEntries := by
  decide +kernel

/-- Selected raw coefficients are all exactly the raw fractional valuation one. -/
private theorem selected_coeff (j : Fin 14) : lookup nextRowEntries
    (FullData.keep (nextRowRetained j)).val =
      (rawPrincipalExponents a2 b2 hab2 (nextRowDatum j).primeIdeal : ℤ) := by
  rw [keep_eq, raw_at_datum]
  fin_cases j <;> decide +kernel

private theorem below_raw (c : Fin 92945) :
    below (rawPrime c) = (rawData.get (Fin.cast rawData_length.symm c)).rationalPrime := by
  change ((rawData.get (Fin.cast rawData_length.symm c)).prime.asIdeal.under ℤ).absNorm = _
  rw [← (rawData.get (Fin.cast rawData_length.symm c)).mem_primesOver.2.over,
    Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- The other 9 nonzero raw entries, with their real small rational primes. -/
private def nextRowBad : Fin 9 → Fin 92945 :=
  ![0, 1, 4, 6, 8, 9, 10, 12, 13]
private def nextRowBadPrime : Fin 9 → ℕ :=
  ![2, 2, 3, 5, 7, 11, 13, 17, 19]

private theorem nextRowBad_certified (j : Fin 9) : (nextRowBadPrime j).Prime ∧
    below (rawPrime (nextRowBad j)) = nextRowBadPrime j ∧ SmallNine (nextRowBadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [nextRowBadPrime], ?_, by norm_num [nextRowBadPrime, SmallNine]⟩ <;>
    rw [below_raw] <;> rfl

private theorem nextRowEntries_bound : ∀ e ∈ nextRowEntries, e.1 < 92945 := by
  decide +kernel

/-- The exact finite support partition.  Every selected disjunct uses the
actual `keep` certificate; none is an assumed raw=retained equality. -/
private theorem nextRowEntries_support : ∀ e ∈ nextRowEntries,
    (∃ j, e.1 = (FullData.keep (nextRowRetained j)).val) ∨
      (∃ j, e.1 = (nextRowBad j).val) := by
  intro e he
  simp only [nextRowEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · exact Or.inr ⟨8, rfl⟩
  · refine Or.inl ⟨0, ?_⟩
    rw [keep_eq (0 : Fin 14)]; rfl
  · refine Or.inl ⟨1, ?_⟩
    rw [keep_eq (1 : Fin 14)]; rfl
  · refine Or.inl ⟨2, ?_⟩
    rw [keep_eq (2 : Fin 14)]; rfl
  · refine Or.inl ⟨3, ?_⟩
    rw [keep_eq (3 : Fin 14)]; rfl
  · refine Or.inl ⟨4, ?_⟩
    rw [keep_eq (4 : Fin 14)]; rfl
  · refine Or.inl ⟨5, ?_⟩
    rw [keep_eq (5 : Fin 14)]; rfl
  · refine Or.inl ⟨6, ?_⟩
    rw [keep_eq (6 : Fin 14)]; rfl
  · refine Or.inl ⟨7, ?_⟩
    rw [keep_eq (7 : Fin 14)]; rfl
  · refine Or.inl ⟨8, ?_⟩
    rw [keep_eq (8 : Fin 14)]; rfl
  · refine Or.inl ⟨9, ?_⟩
    rw [keep_eq (9 : Fin 14)]; rfl
  · refine Or.inl ⟨10, ?_⟩
    rw [keep_eq (10 : Fin 14)]; rfl
  · refine Or.inl ⟨11, ?_⟩
    rw [keep_eq (11 : Fin 14)]; rfl
  · refine Or.inl ⟨12, ?_⟩
    rw [keep_eq (12 : Fin 14)]; rfl
  · refine Or.inl ⟨13, ?_⟩
    rw [keep_eq (13 : Fin 14)]; rfl

/-- The localized row relation is for actual source matrix row 2. -/
theorem localizedNextRow (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (2 : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    a2 b2 hab2 nextRowNormNat absNorm_scaled nextRowDatum nextRowRetained
    nextRowOrdinaryPrime_eq ordinary_injective datum_mem cert_hb smallNine_cover
    (2 : Fin 149155) nextRowEntries nextRow_decode selected_coeff
    nextRowBad nextRowBadPrime nextRowBad_certified nextRowEntries_bound nextRowEntries_support χ

/-- Independent literal lookup through the actual pivot certifiedRow branch. -/
theorem certifiedRow_4720 : certifiedRow (4720 : Fin 92618) = (2 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.pivotRow 4720 = 2
  decide +kernel

/-- The same true source-row equation at its independent certified position. -/
theorem localizedNextRow_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (4720 : Fin 92618)) = 0 := by
  rw [certifiedRow_4720]
  exact localizedNextRow χ

assert_axioms_only nextRowOrdinaryPrime_eq
assert_axioms_only localizedNextRow
assert_axioms_only certifiedRow_4720
assert_axioms_only localizedNextRow_at_certifiedIndex

#print nextRowOrdinaryPrime_eq
#print localizedNextRow
#print certifiedRow_4720
#print localizedNextRow_at_certifiedIndex

end
end Elkies28.K28LocalizedNextRow
