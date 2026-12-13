import K28UniformCSRPrincipalRelations
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# Four literal residual-row localized matrix relations (slots 31,34,35,36)

Only source rows 70298, 56179, 38939 and 124919 are treated, at certified
positions 83449, 83452, 83453 and 83454 respectively.  The proofs use actual
rawData/ofDatum entries and finite RootCert families.  Coefficients are grouped
by `finiteExponents`; each concrete selected-prime family is proved injective
from its own pairwise-distinct rational primes.  There is no retained-coordinate
family, global raw-prime injectivity, family quantification, generation or rank
statement here.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ResidualRowBatchFour

noncomputable section
open scoped Classical

open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover
open Elkies28.PackedCSR Elkies28.K28OrdinaryPresentation
open Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28UniversalPrincipalRelations Elkies28.K28ValuationAtoms
open Elkies28.K28RawKummer Elkies28.K28NonScalarOutsideCertificate
open Elkies28.K28LocalizedMod2Characters Elkies28.K28LocalizedPrincipalRelations
open Elkies28.K28LocalizedSparseRow Elkies28.K28LocalizedFiniteSparseSupport
open Elkies28.K28NormParity Elkies28.K28TwoLocal Elkies28.ClassRankMatrix
open Elkies28.K28RootDatum Elkies28.K28LinearFactorNorm Elkies28.K28CertifiedRowKernel
open Elkies28.K28SmallLocalization Elkies28.K28UniformCSRPrincipalRelations
open Elkies28.K28PrimeThree

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Finite decoded support in original raw coordinates. -/
private theorem smallRawCoordinate_of_original_support {n m : ℕ}
    (es : List Entry) (selected : Fin n → Fin 92945)
    (bad : Fin m → Fin 92945) (badPrime : Fin m → ℕ)
    (hbad : ∀ j, (badPrime j).Prime ∧
      below (rawPrime (bad j)) = badPrime j ∧ SmallNine (badPrime j))
    (hbound : ∀ e ∈ es, e.1 < 92945)
    (hsupport : ∀ e ∈ es, (∃ j, e.1 = (selected j).val) ∨
      (∃ j, e.1 = (bad j).val))
    (c : Fin 92945) (hc : lookup es c.val ≠ 0)
    (hout : c ∉ Set.range selected) : SmallRawCoordinate c := by
  obtain ⟨e, he, hcol⟩ := mem_of_lookup_ne_zero hc
  have hbe := hbound e he
  have hce : c = (⟨e.1, hbe⟩ : Fin 92945) := Fin.ext hcol.symm
  subst c
  rcases hsupport e he with hselected | hsmall
  · exact (hout (by
      obtain ⟨j, hj⟩ := hselected
      exact ⟨j, Fin.ext hj.symm⟩)).elim
  · obtain ⟨j, hj⟩ := hsmall
    have hcj : (⟨e.1, hbe⟩ : Fin 92945) = bad j := Fin.ext hj
    exact ⟨badPrime j, (hbad j).1, by simpa only [hcj] using (hbad j).2.1,
      (hbad j).2.2⟩

namespace Source70298

/-- Producer values rebuilt from RelationInput.txt line 70299. -/
private def row70298A : ℤ := 770062298009
private def row70298B : ℤ := 3
private theorem row70298hab : row70298A ≠ 0 ∨ row70298B ≠ 0 :=
  Or.inr (by decide : row70298B ≠ 0)

/-- Exact 19-entry signed-field encoding of actual source row 70298. -/
private def row70298Entries : List Entry :=
  [(1,21), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (14,2), (96,2), (387,2), (2689,2),
    (4579,2), (6199,2), (14611,2), (14705,2), (16184,2), (34017,2), (60485,2), (65974,2)]

/-- Original raw coordinates of the 11 selected root certificates. -/
def row70298RawCoord : Fin 11 → Fin 92945 :=
  ![96, 387, 2689, 4579, 6199, 14611, 14705, 16184, 34017, 60485, 65974]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row70298Datum : Fin 11 → Datum :=
  ![Elkies28.K28R000.datum081, Elkies28.K28R001.datum172, Elkies28.K28R013.datum074,
    Elkies28.K28R022.datum164, Elkies28.K28R030.datum182, Elkies28.K28R072.datum194,
    Elkies28.K28R073.datum088, Elkies28.K28R080.datum167, Elkies28.K28Q041.datum200,
    Elkies28.K28Z013.datum068, Elkies28.K28Z018.datum557]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row70298RationalPrime : Fin 11 → ℕ :=
  ![467, 2663, 24181, 44963, 62299, 158617, 159721, 176933, 403877, 756727, 829657]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row70298NormNat : ℕ :=
  2^20 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 * 19^3 *
    467^1 * 2663^1 * 24181^1 * 44963^1 * 62299^1 * 158617^1 * 159721^1 *
    176933^1 * 403877^1 * 756727^1 * 829657^1

private def row70298Integral : 𝓞 K28Cubic.K :=
  (((row70298A * K28Cubic.c1 - row70298B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row70298B : 𝓞 K28Cubic.K) * theta

private theorem row70298Integral_eq_scaled :
    row70298Integral = Elkies28.K28RowSixteen.scaledRaw row70298A row70298B := rfl

private theorem row70298norm_algebraic :
    Algebra.norm ℤ row70298Integral = (row70298NormNat : ℤ) := by
  rw [row70298Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row70298A, row70298B, row70298NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row70298norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row70298A row70298B) = (row70298NormNat : ℤ) := by
  rw [← row70298Integral_eq_scaled]
  exact row70298norm_algebraic

private theorem row70298absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row70298A row70298B}).absNorm =
      row70298NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row70298Integral_eq_scaled, row70298norm_algebraic]
  simp

private theorem row70298datum_rawColumn (j : Fin 11) :
    (row70298Datum j).rawColumn = (row70298RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row70298datum_hcol (j : Fin 11) : (row70298Datum j).rawColumn < 92945 := by
  rw [row70298datum_rawColumn]
  exact (row70298RawCoord j).isLt

private def row70298cert (j : Fin 11) : RootCert :=
  certOfDatum (row70298Datum j) (row70298datum_hcol j)

private theorem row70298cert_original (j : Fin 11) :
    (row70298cert j).original = row70298RawCoord j := by
  apply Fin.ext
  exact row70298datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row70298rawData_at (j : Fin 11) :
    rawData.get (Fin.cast rawData_length.symm (row70298RawCoord j)) =
      K28Column.ofDatum (row70298Datum j) := by
  fin_cases j <;> rfl

private theorem row70298rawPrime_eq (j : Fin 11) :
    rawPrime (row70298RawCoord j) = (row70298Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row70298RawCoord j))).prime = _
  rw [row70298rawData_at]
  rfl

private theorem row70298hprime (j : Fin 11) :
    rawPrime (row70298cert j).original = primeOfCert (row70298cert j) := by
  rw [row70298cert_original, row70298rawPrime_eq]
  exact (primeOfCert_certOfDatum (row70298Datum j) (row70298datum_hcol j)).symm

private theorem row70298datum_prime (j : Fin 11) :
    (row70298Datum j).rationalPrime = row70298RationalPrime j := by
  fin_cases j <;> rfl

private theorem row70298cert_p (j : Fin 11) :
    (row70298cert j).p = row70298RationalPrime j := row70298datum_prime j

private theorem row70298hb (j : Fin 11) : ¬((row70298cert j).p : ℤ) ∣ row70298B := by
  rw [row70298cert_p]
  fin_cases j <;> norm_num [row70298B, row70298RationalPrime]

private theorem row70298hr (j : Fin 11) :
    (row70298A : ZMod (row70298cert j).p) + (row70298B : ZMod (row70298cert j).p) * (row70298cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row70298cert, row70298Datum, certOfDatum, row70298A, row70298B] <;> decide +kernel

private theorem row70298datum_norm_dvd (j : Fin 11) : (row70298Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row70298A row70298B)).natAbs := by
  rw [row70298norm_scaled, row70298datum_prime j]
  fin_cases j <;> norm_num [row70298NormNat, row70298RationalPrime]

private theorem row70298datum_hb (j : Fin 11) :
    ¬((row70298Datum j).rationalPrime : ℤ) ∣ row70298B := row70298hb j

private theorem row70298datum_hr (j : Fin 11) :
    (row70298A : ZMod (row70298Datum j).rationalPrime) +
      (row70298B : ZMod (row70298Datum j).rationalPrime) *
        ((row70298Datum j).rawRoot : ZMod (row70298Datum j).rationalPrime) = 0 := row70298hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row70298datum_mem (j : Fin 11) :
    Elkies28.K28RowSixteen.scaledRaw row70298A row70298B ∈
      (row70298Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row70298A row70298B row70298hab
    (row70298Datum j) (row70298datum_hcol j) (row70298datum_hb j) (row70298datum_hr j) (row70298datum_norm_dvd j)

private def row70298Exponent : Fin 11 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row70298raw_at_cert (j : Fin 11) :
    rawPrincipalExponents row70298A row70298B row70298hab (primeOfCert (row70298cert j)) = row70298Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row70298A row70298B row70298hab (row70298cert j)
    (row70298hb j) (row70298hr j) (row70298Exponent j)
  · rw [row70298cert_p, row70298norm_scaled]
    fin_cases j <;> norm_num [row70298NormNat, row70298RationalPrime, row70298Exponent]
  · rw [row70298cert_p, row70298norm_scaled]
    fin_cases j <;> norm_num [row70298NormNat, row70298RationalPrime, row70298Exponent]

private theorem row70298RawCoord_injective : Function.Injective row70298RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row70298RawCoord] at hv <;> rfl

private theorem row70298hcoord : Function.Injective (fun j => (row70298cert j).original) := by
  intro j l h
  apply row70298RawCoord_injective
  rw [← row70298cert_original j, ← row70298cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row70298RationalPrime_injective : Function.Injective row70298RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row70298RationalPrime] at h <;> rfl

private theorem row70298selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row70298cert j)) := by
  intro j l h
  apply row70298RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row70298cert_p] using ha

private theorem row70298cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row70298NormNat) :
    SmallNine p ∨ ∃ j, p = (row70298cert j).p := by
  have hfactor : p = 2 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 467 ∨
      p = 2663 ∨
      p = 24181 ∨
      p = 44963 ∨
      p = 62299 ∨
      p = 158617 ∨
      p = 159721 ∨
      p = 176933 ∨
      p = 403877 ∨
      p = 756727 ∨
      p = 829657 := by
    simpa only [
      row70298NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 20) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 467) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 2663) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 24181) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 44963) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 62299) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 158617) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 159721) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 176933) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 403877) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 756727) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 829657) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 467),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2663),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 24181),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 44963),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 62299),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 158617),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 159721),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 176933),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 403877),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 756727),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 829657), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row70298cert_p]; norm_num [row70298RationalPrime]⟩

private theorem row70298decode :
    decode 131072 32 (FullData.rowCode 70298) = row70298Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row70298parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row70298cert j))) :
    (rawPrincipalExponents row70298A row70298B row70298hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row70298cert j))
        (fun j => lookup row70298Entries (row70298cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row70298raw_at_cert, finiteExponents_apply_of_injective row70298selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row70298Bad : Fin 8 → Fin 92945 :=
  ![1, 6, 8, 9, 10, 12, 13, 14]
private def row70298BadPrime : Fin 8 → ℕ :=
  ![2, 5, 7, 11, 13, 17, 19, 19]

private theorem row70298Bad_certified (j : Fin 8) :
    (row70298BadPrime j).Prime ∧ below (rawPrime (row70298Bad j)) = row70298BadPrime j ∧
      SmallNine (row70298BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row70298BadPrime], ?_, by norm_num [row70298BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row70298Entries_bound : ∀ e ∈ row70298Entries, e.1 < 92945 := by
  decide +kernel

private theorem row70298Entries_support : ∀ e ∈ row70298Entries,
    (∃ j, e.1 = (row70298RawCoord j).val) ∨ (∃ j, e.1 = (row70298Bad j).val) := by
  intro e he
  simp only [row70298Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inl ⟨5, rfl⟩
  · exact Or.inl ⟨6, rfl⟩
  · exact Or.inl ⟨7, rfl⟩
  · exact Or.inl ⟨8, rfl⟩
  · exact Or.inl ⟨9, rfl⟩
  · exact Or.inl ⟨10, rfl⟩

private theorem row70298small (c : Fin 92945)
    (hc : lookup row70298Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row70298cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row70298Entries row70298RawCoord row70298Bad row70298BadPrime
    row70298Bad_certified row70298Entries_bound row70298Entries_support c hc
  simpa only [row70298cert_original] using hout

/-- Actual localized matrix relation for source row 70298 at residual slot 31. -/
theorem localizedResidualRow70298 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (70298 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row70298A row70298B row70298hab row70298NormNat row70298absNorm_scaled row70298cert row70298hprime row70298hcoord
    row70298hb row70298hr row70298cover (70298 : Fin 149155) row70298Entries row70298decode row70298parity row70298small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 31. -/
theorem certifiedRow_83449 : certifiedRow (83449 : Fin 92618) = (70298 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 31 = 70298
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83449. -/
theorem localizedResidualRow70298_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83449 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83449]
  exact localizedResidualRow70298 χ

assert_axioms_only localizedResidualRow70298
assert_axioms_only certifiedRow_83449
assert_axioms_only localizedResidualRow70298_at_certifiedIndex

#print sig localizedResidualRow70298
#print sig certifiedRow_83449
#print sig localizedResidualRow70298_at_certifiedIndex
#print axioms localizedResidualRow70298
#print axioms certifiedRow_83449
#print axioms localizedResidualRow70298_at_certifiedIndex

end Source70298

namespace Source56179

/-- Producer values rebuilt from RelationInput.txt line 56180. -/
private def row56179A : ℤ := -2153960460751
private def row56179B : ℤ := 1
private theorem row56179hab : row56179A ≠ 0 ∨ row56179B ≠ 0 :=
  Or.inr (by decide : row56179B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 56179. -/
private def row56179Entries : List Entry :=
  [(1,21), (2,4), (5,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (16,2), (29,2), (244,2),
    (781,2), (976,2), (1260,2), (1486,2), (18289,2), (32078,2), (34952,2), (64963,2), (76821,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row56179RawCoord : Fin 12 → Fin 92945 :=
  ![16, 29, 244, 781, 976, 1260, 1486, 18289, 32078, 34952, 64963, 76821]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row56179Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum001, Elkies28.K28R000.datum014, Elkies28.K28R001.datum029,
    Elkies28.K28R003.datum166, Elkies28.K28R004.datum161, Elkies28.K28R006.datum045,
    Elkies28.K28R007.datum071, Elkies28.K28Q002.datum072, Elkies28.K28Q036.datum261,
    Elkies28.K28Q043.datum335, Elkies28.K28Z017.datum546, Elkies28.K28Z029.datum404]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row56179RationalPrime : Fin 12 → ℕ :=
  ![31, 101, 1321, 6053, 7643, 10427, 12619, 203549, 377749, 415201, 816919, 977521]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row56179NormNat : ℕ :=
  2^20 * 3^2 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 31^1 * 101^1 * 1321^1 * 6053^1 * 7643^1 * 10427^1 *
    12619^1 * 203549^1 * 377749^1 * 415201^1 * 816919^1 * 977521^1

private def row56179Integral : 𝓞 K28Cubic.K :=
  (((row56179A * K28Cubic.c1 - row56179B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row56179B : 𝓞 K28Cubic.K) * theta

private theorem row56179Integral_eq_scaled :
    row56179Integral = Elkies28.K28RowSixteen.scaledRaw row56179A row56179B := rfl

private theorem row56179norm_algebraic :
    Algebra.norm ℤ row56179Integral = (row56179NormNat : ℤ) := by
  rw [row56179Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row56179A, row56179B, row56179NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row56179norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row56179A row56179B) = (row56179NormNat : ℤ) := by
  rw [← row56179Integral_eq_scaled]
  exact row56179norm_algebraic

private theorem row56179absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row56179A row56179B}).absNorm =
      row56179NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row56179Integral_eq_scaled, row56179norm_algebraic]
  simp

private theorem row56179datum_rawColumn (j : Fin 12) :
    (row56179Datum j).rawColumn = (row56179RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row56179datum_hcol (j : Fin 12) : (row56179Datum j).rawColumn < 92945 := by
  rw [row56179datum_rawColumn]
  exact (row56179RawCoord j).isLt

private def row56179cert (j : Fin 12) : RootCert :=
  certOfDatum (row56179Datum j) (row56179datum_hcol j)

private theorem row56179cert_original (j : Fin 12) :
    (row56179cert j).original = row56179RawCoord j := by
  apply Fin.ext
  exact row56179datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row56179rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row56179RawCoord j)) =
      K28Column.ofDatum (row56179Datum j) := by
  fin_cases j <;> rfl

private theorem row56179rawPrime_eq (j : Fin 12) :
    rawPrime (row56179RawCoord j) = (row56179Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row56179RawCoord j))).prime = _
  rw [row56179rawData_at]
  rfl

private theorem row56179hprime (j : Fin 12) :
    rawPrime (row56179cert j).original = primeOfCert (row56179cert j) := by
  rw [row56179cert_original, row56179rawPrime_eq]
  exact (primeOfCert_certOfDatum (row56179Datum j) (row56179datum_hcol j)).symm

private theorem row56179datum_prime (j : Fin 12) :
    (row56179Datum j).rationalPrime = row56179RationalPrime j := by
  fin_cases j <;> rfl

private theorem row56179cert_p (j : Fin 12) :
    (row56179cert j).p = row56179RationalPrime j := row56179datum_prime j

private theorem row56179hb (j : Fin 12) : ¬((row56179cert j).p : ℤ) ∣ row56179B := by
  rw [row56179cert_p]
  fin_cases j <;> norm_num [row56179B, row56179RationalPrime]

private theorem row56179hr (j : Fin 12) :
    (row56179A : ZMod (row56179cert j).p) + (row56179B : ZMod (row56179cert j).p) * (row56179cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row56179cert, row56179Datum, certOfDatum, row56179A, row56179B] <;> decide +kernel

private theorem row56179datum_norm_dvd (j : Fin 12) : (row56179Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row56179A row56179B)).natAbs := by
  rw [row56179norm_scaled, row56179datum_prime j]
  fin_cases j <;> norm_num [row56179NormNat, row56179RationalPrime]

private theorem row56179datum_hb (j : Fin 12) :
    ¬((row56179Datum j).rationalPrime : ℤ) ∣ row56179B := row56179hb j

private theorem row56179datum_hr (j : Fin 12) :
    (row56179A : ZMod (row56179Datum j).rationalPrime) +
      (row56179B : ZMod (row56179Datum j).rationalPrime) *
        ((row56179Datum j).rawRoot : ZMod (row56179Datum j).rationalPrime) = 0 := row56179hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row56179datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row56179A row56179B ∈
      (row56179Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row56179A row56179B row56179hab
    (row56179Datum j) (row56179datum_hcol j) (row56179datum_hb j) (row56179datum_hr j) (row56179datum_norm_dvd j)

private def row56179Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row56179raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row56179A row56179B row56179hab (primeOfCert (row56179cert j)) = row56179Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row56179A row56179B row56179hab (row56179cert j)
    (row56179hb j) (row56179hr j) (row56179Exponent j)
  · rw [row56179cert_p, row56179norm_scaled]
    fin_cases j <;> norm_num [row56179NormNat, row56179RationalPrime, row56179Exponent]
  · rw [row56179cert_p, row56179norm_scaled]
    fin_cases j <;> norm_num [row56179NormNat, row56179RationalPrime, row56179Exponent]

private theorem row56179RawCoord_injective : Function.Injective row56179RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row56179RawCoord] at hv <;> rfl

private theorem row56179hcoord : Function.Injective (fun j => (row56179cert j).original) := by
  intro j l h
  apply row56179RawCoord_injective
  rw [← row56179cert_original j, ← row56179cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row56179RationalPrime_injective : Function.Injective row56179RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row56179RationalPrime] at h <;> rfl

private theorem row56179selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row56179cert j)) := by
  intro j l h
  apply row56179RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row56179cert_p] using ha

private theorem row56179cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row56179NormNat) :
    SmallNine p ∨ ∃ j, p = (row56179cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 31 ∨
      p = 101 ∨
      p = 1321 ∨
      p = 6053 ∨
      p = 7643 ∨
      p = 10427 ∨
      p = 12619 ∨
      p = 203549 ∨
      p = 377749 ∨
      p = 415201 ∨
      p = 816919 ∨
      p = 977521 := by
    simpa only [
      row56179NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 20) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 31) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 101) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1321) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 6053) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7643) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 10427) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 12619) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 203549) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 377749) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 415201) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 816919) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 977521) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 101),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1321),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 6053),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7643),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 10427),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 12619),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 203549),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 377749),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 415201),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 816919),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 977521), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row56179cert_p]; norm_num [row56179RationalPrime]⟩

private theorem row56179decode :
    decode 131072 32 (FullData.rowCode 56179) = row56179Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row56179parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row56179cert j))) :
    (rawPrincipalExponents row56179A row56179B row56179hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row56179cert j))
        (fun j => lookup row56179Entries (row56179cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row56179raw_at_cert, finiteExponents_apply_of_injective row56179selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row56179Bad : Fin 9 → Fin 92945 :=
  ![1, 2, 5, 6, 8, 9, 10, 12, 13]
private def row56179BadPrime : Fin 9 → ℕ :=
  ![2, 3, 5, 5, 7, 11, 13, 17, 19]

private theorem row56179Bad_certified (j : Fin 9) :
    (row56179BadPrime j).Prime ∧ below (rawPrime (row56179Bad j)) = row56179BadPrime j ∧
      SmallNine (row56179BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row56179BadPrime], ?_, by norm_num [row56179BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row56179Entries_bound : ∀ e ∈ row56179Entries, e.1 < 92945 := by
  decide +kernel

private theorem row56179Entries_support : ∀ e ∈ row56179Entries,
    (∃ j, e.1 = (row56179RawCoord j).val) ∨ (∃ j, e.1 = (row56179Bad j).val) := by
  intro e he
  simp only [row56179Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · exact Or.inr ⟨8, rfl⟩
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inl ⟨5, rfl⟩
  · exact Or.inl ⟨6, rfl⟩
  · exact Or.inl ⟨7, rfl⟩
  · exact Or.inl ⟨8, rfl⟩
  · exact Or.inl ⟨9, rfl⟩
  · exact Or.inl ⟨10, rfl⟩
  · exact Or.inl ⟨11, rfl⟩

private theorem row56179small (c : Fin 92945)
    (hc : lookup row56179Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row56179cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row56179Entries row56179RawCoord row56179Bad row56179BadPrime
    row56179Bad_certified row56179Entries_bound row56179Entries_support c hc
  simpa only [row56179cert_original] using hout

/-- Actual localized matrix relation for source row 56179 at residual slot 34. -/
theorem localizedResidualRow56179 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (56179 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row56179A row56179B row56179hab row56179NormNat row56179absNorm_scaled row56179cert row56179hprime row56179hcoord
    row56179hb row56179hr row56179cover (56179 : Fin 149155) row56179Entries row56179decode row56179parity row56179small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 34. -/
theorem certifiedRow_83452 : certifiedRow (83452 : Fin 92618) = (56179 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 34 = 56179
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83452. -/
theorem localizedResidualRow56179_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83452 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83452]
  exact localizedResidualRow56179 χ

assert_axioms_only localizedResidualRow56179
assert_axioms_only certifiedRow_83452
assert_axioms_only localizedResidualRow56179_at_certifiedIndex

#print sig localizedResidualRow56179
#print sig certifiedRow_83452
#print sig localizedResidualRow56179_at_certifiedIndex
#print axioms localizedResidualRow56179
#print axioms certifiedRow_83452
#print axioms localizedResidualRow56179_at_certifiedIndex

end Source56179

namespace Source38939

/-- Producer values rebuilt from RelationInput.txt line 38940. -/
private def row38939A : ℤ := -5359952575851
private def row38939B : ℤ := 2
private theorem row38939hab : row38939A ≠ 0 ∨ row38939B ≠ 0 :=
  Or.inr (by decide : row38939B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 38939. -/
private def row38939Entries : List Entry :=
  [(1,19), (4,2), (6,7), (7,2), (8,5), (9,3), (10,5), (12,5), (13,3), (16,2), (50,2), (62,2),
    (684,2), (1415,2), (3275,2), (5197,2), (11750,2), (20151,2), (21235,2), (67875,2), (83758,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row38939RawCoord : Fin 12 → Fin 92945 :=
  ![16, 50, 62, 684, 1415, 3275, 5197, 11750, 20151, 21235, 67875, 83758]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row38939Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum001, Elkies28.K28R000.datum035, Elkies28.K28R000.datum047,
    Elkies28.K28R003.datum069, Elkies28.K28R007.datum000, Elkies28.K28R016.datum060,
    Elkies28.K28R025.datum180, Elkies28.K28R058.datum133, Elkies28.K28Q006.datum334,
    Elkies28.K28Q009.datum218, Elkies28.K28Z020.datum458, Elkies28.K28Z036.datum341]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row38939RationalPrime : Fin 12 → ℕ :=
  ![31, 211, 271, 5279, 11939, 30553, 51413, 125003, 226451, 239947, 855901, 1073399]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row38939NormNat : ℕ :=
  2^21 * 3^1 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 31^1 * 211^1 * 271^1 * 5279^1 * 11939^1 * 30553^1 *
    51413^1 * 125003^1 * 226451^1 * 239947^1 * 855901^1 * 1073399^1

private def row38939Integral : 𝓞 K28Cubic.K :=
  (((row38939A * K28Cubic.c1 - row38939B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row38939B : 𝓞 K28Cubic.K) * theta

private theorem row38939Integral_eq_scaled :
    row38939Integral = Elkies28.K28RowSixteen.scaledRaw row38939A row38939B := rfl

private theorem row38939norm_algebraic :
    Algebra.norm ℤ row38939Integral = (row38939NormNat : ℤ) := by
  rw [row38939Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row38939A, row38939B, row38939NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row38939norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row38939A row38939B) = (row38939NormNat : ℤ) := by
  rw [← row38939Integral_eq_scaled]
  exact row38939norm_algebraic

private theorem row38939absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row38939A row38939B}).absNorm =
      row38939NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row38939Integral_eq_scaled, row38939norm_algebraic]
  simp

private theorem row38939datum_rawColumn (j : Fin 12) :
    (row38939Datum j).rawColumn = (row38939RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row38939datum_hcol (j : Fin 12) : (row38939Datum j).rawColumn < 92945 := by
  rw [row38939datum_rawColumn]
  exact (row38939RawCoord j).isLt

private def row38939cert (j : Fin 12) : RootCert :=
  certOfDatum (row38939Datum j) (row38939datum_hcol j)

private theorem row38939cert_original (j : Fin 12) :
    (row38939cert j).original = row38939RawCoord j := by
  apply Fin.ext
  exact row38939datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row38939rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row38939RawCoord j)) =
      K28Column.ofDatum (row38939Datum j) := by
  fin_cases j <;> rfl

private theorem row38939rawPrime_eq (j : Fin 12) :
    rawPrime (row38939RawCoord j) = (row38939Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row38939RawCoord j))).prime = _
  rw [row38939rawData_at]
  rfl

private theorem row38939hprime (j : Fin 12) :
    rawPrime (row38939cert j).original = primeOfCert (row38939cert j) := by
  rw [row38939cert_original, row38939rawPrime_eq]
  exact (primeOfCert_certOfDatum (row38939Datum j) (row38939datum_hcol j)).symm

private theorem row38939datum_prime (j : Fin 12) :
    (row38939Datum j).rationalPrime = row38939RationalPrime j := by
  fin_cases j <;> rfl

private theorem row38939cert_p (j : Fin 12) :
    (row38939cert j).p = row38939RationalPrime j := row38939datum_prime j

private theorem row38939hb (j : Fin 12) : ¬((row38939cert j).p : ℤ) ∣ row38939B := by
  rw [row38939cert_p]
  fin_cases j <;> norm_num [row38939B, row38939RationalPrime]

private theorem row38939hr (j : Fin 12) :
    (row38939A : ZMod (row38939cert j).p) + (row38939B : ZMod (row38939cert j).p) * (row38939cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row38939cert, row38939Datum, certOfDatum, row38939A, row38939B] <;> decide +kernel

private theorem row38939datum_norm_dvd (j : Fin 12) : (row38939Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row38939A row38939B)).natAbs := by
  rw [row38939norm_scaled, row38939datum_prime j]
  fin_cases j <;> norm_num [row38939NormNat, row38939RationalPrime]

private theorem row38939datum_hb (j : Fin 12) :
    ¬((row38939Datum j).rationalPrime : ℤ) ∣ row38939B := row38939hb j

private theorem row38939datum_hr (j : Fin 12) :
    (row38939A : ZMod (row38939Datum j).rationalPrime) +
      (row38939B : ZMod (row38939Datum j).rationalPrime) *
        ((row38939Datum j).rawRoot : ZMod (row38939Datum j).rationalPrime) = 0 := row38939hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row38939datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row38939A row38939B ∈
      (row38939Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row38939A row38939B row38939hab
    (row38939Datum j) (row38939datum_hcol j) (row38939datum_hb j) (row38939datum_hr j) (row38939datum_norm_dvd j)

private def row38939Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row38939raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row38939A row38939B row38939hab (primeOfCert (row38939cert j)) = row38939Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row38939A row38939B row38939hab (row38939cert j)
    (row38939hb j) (row38939hr j) (row38939Exponent j)
  · rw [row38939cert_p, row38939norm_scaled]
    fin_cases j <;> norm_num [row38939NormNat, row38939RationalPrime, row38939Exponent]
  · rw [row38939cert_p, row38939norm_scaled]
    fin_cases j <;> norm_num [row38939NormNat, row38939RationalPrime, row38939Exponent]

private theorem row38939RawCoord_injective : Function.Injective row38939RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row38939RawCoord] at hv <;> rfl

private theorem row38939hcoord : Function.Injective (fun j => (row38939cert j).original) := by
  intro j l h
  apply row38939RawCoord_injective
  rw [← row38939cert_original j, ← row38939cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row38939RationalPrime_injective : Function.Injective row38939RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row38939RationalPrime] at h <;> rfl

private theorem row38939selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row38939cert j)) := by
  intro j l h
  apply row38939RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row38939cert_p] using ha

private theorem row38939cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row38939NormNat) :
    SmallNine p ∨ ∃ j, p = (row38939cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 31 ∨
      p = 211 ∨
      p = 271 ∨
      p = 5279 ∨
      p = 11939 ∨
      p = 30553 ∨
      p = 51413 ∨
      p = 125003 ∨
      p = 226451 ∨
      p = 239947 ∨
      p = 855901 ∨
      p = 1073399 := by
    simpa only [
      row38939NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 31) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 211) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 271) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5279) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11939) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 30553) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 51413) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 125003) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 226451) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 239947) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 855901) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1073399) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 211),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 271),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5279),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11939),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 30553),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 51413),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 125003),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 226451),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 239947),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 855901),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1073399), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row38939cert_p]; norm_num [row38939RationalPrime]⟩

private theorem row38939decode :
    decode 131072 32 (FullData.rowCode 38939) = row38939Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row38939parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row38939cert j))) :
    (rawPrincipalExponents row38939A row38939B row38939hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row38939cert j))
        (fun j => lookup row38939Entries (row38939cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row38939raw_at_cert, finiteExponents_apply_of_injective row38939selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row38939Bad : Fin 9 → Fin 92945 :=
  ![1, 4, 6, 7, 8, 9, 10, 12, 13]
private def row38939BadPrime : Fin 9 → ℕ :=
  ![2, 3, 5, 5, 7, 11, 13, 17, 19]

private theorem row38939Bad_certified (j : Fin 9) :
    (row38939BadPrime j).Prime ∧ below (rawPrime (row38939Bad j)) = row38939BadPrime j ∧
      SmallNine (row38939BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row38939BadPrime], ?_, by norm_num [row38939BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row38939Entries_bound : ∀ e ∈ row38939Entries, e.1 < 92945 := by
  decide +kernel

private theorem row38939Entries_support : ∀ e ∈ row38939Entries,
    (∃ j, e.1 = (row38939RawCoord j).val) ∨ (∃ j, e.1 = (row38939Bad j).val) := by
  intro e he
  simp only [row38939Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · exact Or.inr ⟨8, rfl⟩
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inl ⟨5, rfl⟩
  · exact Or.inl ⟨6, rfl⟩
  · exact Or.inl ⟨7, rfl⟩
  · exact Or.inl ⟨8, rfl⟩
  · exact Or.inl ⟨9, rfl⟩
  · exact Or.inl ⟨10, rfl⟩
  · exact Or.inl ⟨11, rfl⟩

private theorem row38939small (c : Fin 92945)
    (hc : lookup row38939Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row38939cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row38939Entries row38939RawCoord row38939Bad row38939BadPrime
    row38939Bad_certified row38939Entries_bound row38939Entries_support c hc
  simpa only [row38939cert_original] using hout

/-- Actual localized matrix relation for source row 38939 at residual slot 35. -/
theorem localizedResidualRow38939 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (38939 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row38939A row38939B row38939hab row38939NormNat row38939absNorm_scaled row38939cert row38939hprime row38939hcoord
    row38939hb row38939hr row38939cover (38939 : Fin 149155) row38939Entries row38939decode row38939parity row38939small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 35. -/
theorem certifiedRow_83453 : certifiedRow (83453 : Fin 92618) = (38939 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 35 = 38939
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83453. -/
theorem localizedResidualRow38939_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83453 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83453]
  exact localizedResidualRow38939 χ

assert_axioms_only localizedResidualRow38939
assert_axioms_only certifiedRow_83453
assert_axioms_only localizedResidualRow38939_at_certifiedIndex

#print sig localizedResidualRow38939
#print sig certifiedRow_83453
#print sig localizedResidualRow38939_at_certifiedIndex
#print axioms localizedResidualRow38939
#print axioms certifiedRow_83453
#print axioms localizedResidualRow38939_at_certifiedIndex

end Source38939

namespace Source124919

/-- Producer values rebuilt from RelationInput.txt line 124920. -/
private def row124919A : ℤ := 12276907167422
private def row124919B : ℤ := 1
private theorem row124919hab : row124919A ≠ 0 ∨ row124919B ≠ 0 :=
  Or.inr (by decide : row124919B ≠ 0)

/-- Exact 24-entry signed-field encoding of actual source row 124919. -/
private def row124919Entries : List Entry :=
  [(0,2), (1,21), (2,2), (6,7), (7,4), (8,5), (9,3), (10,5), (12,5), (13,3), (14,2), (27,2),
    (37,2), (101,2), (143,2), (482,2), (694,2), (736,2), (2115,2), (2117,2), (2988,2), (30268,2),
    (33863,2), (64493,2)]

/-- Original raw coordinates of the 13 selected root certificates. -/
def row124919RawCoord : Fin 13 → Fin 92945 :=
  ![27, 37, 101, 143, 482, 694, 736, 2115, 2117, 2988, 30268, 33863, 64493]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row124919Datum : Fin 13 → Datum :=
  ![Elkies28.K28R000.datum012, Elkies28.K28R000.datum022, Elkies28.K28R000.datum086,
    Elkies28.K28R000.datum128, Elkies28.K28R002.datum067, Elkies28.K28R003.datum079,
    Elkies28.K28R003.datum121, Elkies28.K28R010.datum100, Elkies28.K28R010.datum102,
    Elkies28.K28R014.datum173, Elkies28.K28Q032.datum051, Elkies28.K28Q041.datum046,
    Elkies28.K28Z017.datum076]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row124919RationalPrime : Fin 13 → ℕ :=
  ![83, 131, 509, 751, 3539, 5347, 5779, 18457, 18521, 27697, 354251, 401519, 810401]

/-- Exact absolute ideal norm; the algebraic norm below retains sign -1. -/
private def row124919NormNat : ℕ :=
  2^21 * 3^1 * 5^8 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^3 * 83^1 * 131^1 * 509^1 * 751^1 * 3539^1 * 5347^1 *
    5779^1 * 18457^1 * 18521^1 * 27697^1 * 354251^1 * 401519^1 * 810401^1

private def row124919Integral : 𝓞 K28Cubic.K :=
  (((row124919A * K28Cubic.c1 - row124919B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row124919B : 𝓞 K28Cubic.K) * theta

private theorem row124919Integral_eq_scaled :
    row124919Integral = Elkies28.K28RowSixteen.scaledRaw row124919A row124919B := rfl

private theorem row124919norm_algebraic :
    Algebra.norm ℤ row124919Integral = -(row124919NormNat : ℤ) := by
  rw [row124919Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row124919A, row124919B, row124919NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row124919norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row124919A row124919B) = -(row124919NormNat : ℤ) := by
  rw [← row124919Integral_eq_scaled]
  exact row124919norm_algebraic

private theorem row124919absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row124919A row124919B}).absNorm =
      row124919NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row124919Integral_eq_scaled, row124919norm_algebraic]
  simp

private theorem row124919datum_rawColumn (j : Fin 13) :
    (row124919Datum j).rawColumn = (row124919RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row124919datum_hcol (j : Fin 13) : (row124919Datum j).rawColumn < 92945 := by
  rw [row124919datum_rawColumn]
  exact (row124919RawCoord j).isLt

private def row124919cert (j : Fin 13) : RootCert :=
  certOfDatum (row124919Datum j) (row124919datum_hcol j)

private theorem row124919cert_original (j : Fin 13) :
    (row124919cert j).original = row124919RawCoord j := by
  apply Fin.ext
  exact row124919datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row124919rawData_at (j : Fin 13) :
    rawData.get (Fin.cast rawData_length.symm (row124919RawCoord j)) =
      K28Column.ofDatum (row124919Datum j) := by
  fin_cases j <;> rfl

private theorem row124919rawPrime_eq (j : Fin 13) :
    rawPrime (row124919RawCoord j) = (row124919Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row124919RawCoord j))).prime = _
  rw [row124919rawData_at]
  rfl

private theorem row124919hprime (j : Fin 13) :
    rawPrime (row124919cert j).original = primeOfCert (row124919cert j) := by
  rw [row124919cert_original, row124919rawPrime_eq]
  exact (primeOfCert_certOfDatum (row124919Datum j) (row124919datum_hcol j)).symm

private theorem row124919datum_prime (j : Fin 13) :
    (row124919Datum j).rationalPrime = row124919RationalPrime j := by
  fin_cases j <;> rfl

private theorem row124919cert_p (j : Fin 13) :
    (row124919cert j).p = row124919RationalPrime j := row124919datum_prime j

private theorem row124919hb (j : Fin 13) : ¬((row124919cert j).p : ℤ) ∣ row124919B := by
  rw [row124919cert_p]
  fin_cases j <;> norm_num [row124919B, row124919RationalPrime]

private theorem row124919hr (j : Fin 13) :
    (row124919A : ZMod (row124919cert j).p) + (row124919B : ZMod (row124919cert j).p) * (row124919cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row124919cert, row124919Datum, certOfDatum, row124919A, row124919B] <;> decide +kernel

private theorem row124919datum_norm_dvd (j : Fin 13) : (row124919Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row124919A row124919B)).natAbs := by
  rw [row124919norm_scaled, row124919datum_prime j]
  fin_cases j <;> norm_num [row124919NormNat, row124919RationalPrime]

private theorem row124919datum_hb (j : Fin 13) :
    ¬((row124919Datum j).rationalPrime : ℤ) ∣ row124919B := row124919hb j

private theorem row124919datum_hr (j : Fin 13) :
    (row124919A : ZMod (row124919Datum j).rationalPrime) +
      (row124919B : ZMod (row124919Datum j).rationalPrime) *
        ((row124919Datum j).rawRoot : ZMod (row124919Datum j).rationalPrime) = 0 := row124919hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row124919datum_mem (j : Fin 13) :
    Elkies28.K28RowSixteen.scaledRaw row124919A row124919B ∈
      (row124919Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row124919A row124919B row124919hab
    (row124919Datum j) (row124919datum_hcol j) (row124919datum_hb j) (row124919datum_hr j) (row124919datum_norm_dvd j)

private def row124919Exponent : Fin 13 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row124919raw_at_cert (j : Fin 13) :
    rawPrincipalExponents row124919A row124919B row124919hab (primeOfCert (row124919cert j)) = row124919Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row124919A row124919B row124919hab (row124919cert j)
    (row124919hb j) (row124919hr j) (row124919Exponent j)
  · rw [row124919cert_p, row124919norm_scaled]
    fin_cases j <;> norm_num [row124919NormNat, row124919RationalPrime, row124919Exponent]
  · rw [row124919cert_p, row124919norm_scaled]
    fin_cases j <;> norm_num [row124919NormNat, row124919RationalPrime, row124919Exponent]

private theorem row124919RawCoord_injective : Function.Injective row124919RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row124919RawCoord] at hv <;> rfl

private theorem row124919hcoord : Function.Injective (fun j => (row124919cert j).original) := by
  intro j l h
  apply row124919RawCoord_injective
  rw [← row124919cert_original j, ← row124919cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row124919RationalPrime_injective : Function.Injective row124919RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row124919RationalPrime] at h <;> rfl

private theorem row124919selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row124919cert j)) := by
  intro j l h
  apply row124919RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row124919cert_p] using ha

private theorem row124919cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row124919NormNat) :
    SmallNine p ∨ ∃ j, p = (row124919cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 83 ∨
      p = 131 ∨
      p = 509 ∨
      p = 751 ∨
      p = 3539 ∨
      p = 5347 ∨
      p = 5779 ∨
      p = 18457 ∨
      p = 18521 ∨
      p = 27697 ∨
      p = 354251 ∨
      p = 401519 ∨
      p = 810401 := by
    simpa only [
      row124919NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 8) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 83) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 131) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 509) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 751) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3539) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5347) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5779) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 18457) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 18521) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 27697) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 354251) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 401519) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 810401) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 83),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 131),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 509),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 751),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3539),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5347),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5779),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 18457),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 18521),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 27697),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 354251),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 401519),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 810401), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩
  · exact Or.inr ⟨12, by rw [row124919cert_p]; norm_num [row124919RationalPrime]⟩

private theorem row124919decode :
    decode 131072 32 (FullData.rowCode 124919) = row124919Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row124919parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row124919cert j))) :
    (rawPrincipalExponents row124919A row124919B row124919hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row124919cert j))
        (fun j => lookup row124919Entries (row124919cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row124919raw_at_cert, finiteExponents_apply_of_injective row124919selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row124919Bad : Fin 11 → Fin 92945 :=
  ![0, 1, 2, 6, 7, 8, 9, 10, 12, 13, 14]
private def row124919BadPrime : Fin 11 → ℕ :=
  ![2, 2, 3, 5, 5, 7, 11, 13, 17, 19, 19]

private theorem row124919Bad_certified (j : Fin 11) :
    (row124919BadPrime j).Prime ∧ below (rawPrime (row124919Bad j)) = row124919BadPrime j ∧
      SmallNine (row124919BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row124919BadPrime], ?_, by norm_num [row124919BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row124919Entries_bound : ∀ e ∈ row124919Entries, e.1 < 92945 := by
  decide +kernel

private theorem row124919Entries_support : ∀ e ∈ row124919Entries,
    (∃ j, e.1 = (row124919RawCoord j).val) ∨ (∃ j, e.1 = (row124919Bad j).val) := by
  intro e he
  simp only [row124919Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · exact Or.inr ⟨8, rfl⟩
  · exact Or.inr ⟨9, rfl⟩
  · exact Or.inr ⟨10, rfl⟩
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inl ⟨5, rfl⟩
  · exact Or.inl ⟨6, rfl⟩
  · exact Or.inl ⟨7, rfl⟩
  · exact Or.inl ⟨8, rfl⟩
  · exact Or.inl ⟨9, rfl⟩
  · exact Or.inl ⟨10, rfl⟩
  · exact Or.inl ⟨11, rfl⟩
  · exact Or.inl ⟨12, rfl⟩

private theorem row124919small (c : Fin 92945)
    (hc : lookup row124919Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row124919cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row124919Entries row124919RawCoord row124919Bad row124919BadPrime
    row124919Bad_certified row124919Entries_bound row124919Entries_support c hc
  simpa only [row124919cert_original] using hout

/-- Actual localized matrix relation for source row 124919 at residual slot 36. -/
theorem localizedResidualRow124919 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (124919 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row124919A row124919B row124919hab row124919NormNat row124919absNorm_scaled row124919cert row124919hprime row124919hcoord
    row124919hb row124919hr row124919cover (124919 : Fin 149155) row124919Entries row124919decode row124919parity row124919small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 36. -/
theorem certifiedRow_83454 : certifiedRow (83454 : Fin 92618) = (124919 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 36 = 124919
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83454. -/
theorem localizedResidualRow124919_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83454 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83454]
  exact localizedResidualRow124919 χ

assert_axioms_only localizedResidualRow124919
assert_axioms_only certifiedRow_83454
assert_axioms_only localizedResidualRow124919_at_certifiedIndex

#print sig localizedResidualRow124919
#print sig certifiedRow_83454
#print sig localizedResidualRow124919_at_certifiedIndex
#print axioms localizedResidualRow124919
#print axioms certifiedRow_83454
#print axioms localizedResidualRow124919_at_certifiedIndex

end Source124919

end
end Elkies28.K28ResidualRowBatchFour
