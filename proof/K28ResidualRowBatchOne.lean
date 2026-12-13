import K28UniformCSRPrincipalRelations
import KrylovData.Tables.ResidualRow
import K28CertifiedRowKernel
import K28Audit.AxiomCheck

/-!
# Four literal residual-row localized matrix relations (slots 19--22)

Only source rows 100165, 67279, 62450 and 86721 are treated, at certified
positions 83437, 83438, 83439 and 83440 respectively.  The proofs use actual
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

namespace Elkies28.K28ResidualRowBatchOne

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

namespace Source100165

/-- Producer values rebuilt from RelationInput.txt line 100166. -/
private def row100165A : ℤ := 6465532596293
private def row100165B : ℤ := 2
private theorem row100165hab : row100165A ≠ 0 ∨ row100165B ≠ 0 :=
  Or.inr (by decide : row100165B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 100165. -/
private def row100165Entries : List Entry :=
  [(1,19), (3,8), (5,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (22,2), (206,2), (522,2),
    (686,2), (988,2), (1607,2), (2489,2), (3014,2), (4506,2), (31770,2), (39414,2), (58489,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row100165RawCoord : Fin 12 → Fin 92945 :=
  ![22, 206, 522, 686, 988, 1607, 2489, 3014, 4506, 31770, 39414, 58489]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row100165Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum007, Elkies28.K28R000.datum191, Elkies28.K28R002.datum107,
    Elkies28.K28R003.datum071, Elkies28.K28R004.datum173, Elkies28.K28R007.datum192,
    Elkies28.K28R012.datum074, Elkies28.K28R014.datum199, Elkies28.K28R022.datum091,
    Elkies28.K28Q035.datum353, Elkies28.K28Q054.datum397, Elkies28.K28Z011.datum072]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row100165RationalPrime : Fin 12 → ℕ :=
  ![59, 1093, 3803, 5297, 7727, 13613, 22291, 27983, 44087, 373553, 473141, 728839]

/-- Exact absolute ideal norm; the algebraic norm below retains sign -1. -/
private def row100165NormNat : ℕ :=
  2^21 * 3^4 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^2 * 59^1 * 1093^1 * 3803^1 * 5297^1 * 7727^1 * 13613^1 *
    22291^1 * 27983^1 * 44087^1 * 373553^1 * 473141^1 * 728839^1

private def row100165Integral : 𝓞 K28Cubic.K :=
  (((row100165A * K28Cubic.c1 - row100165B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row100165B : 𝓞 K28Cubic.K) * theta

private theorem row100165Integral_eq_scaled :
    row100165Integral = Elkies28.K28RowSixteen.scaledRaw row100165A row100165B := rfl

private theorem row100165norm_algebraic :
    Algebra.norm ℤ row100165Integral = -(row100165NormNat : ℤ) := by
  rw [row100165Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row100165A, row100165B, row100165NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row100165norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row100165A row100165B) = -(row100165NormNat : ℤ) := by
  rw [← row100165Integral_eq_scaled]
  exact row100165norm_algebraic

private theorem row100165absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row100165A row100165B}).absNorm =
      row100165NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row100165Integral_eq_scaled, row100165norm_algebraic]
  simp

private theorem row100165datum_rawColumn (j : Fin 12) :
    (row100165Datum j).rawColumn = (row100165RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row100165datum_hcol (j : Fin 12) : (row100165Datum j).rawColumn < 92945 := by
  rw [row100165datum_rawColumn]
  exact (row100165RawCoord j).isLt

private def row100165cert (j : Fin 12) : RootCert :=
  certOfDatum (row100165Datum j) (row100165datum_hcol j)

private theorem row100165cert_original (j : Fin 12) :
    (row100165cert j).original = row100165RawCoord j := by
  apply Fin.ext
  exact row100165datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row100165rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row100165RawCoord j)) =
      K28Column.ofDatum (row100165Datum j) := by
  fin_cases j <;> rfl

private theorem row100165rawPrime_eq (j : Fin 12) :
    rawPrime (row100165RawCoord j) = (row100165Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row100165RawCoord j))).prime = _
  rw [row100165rawData_at]
  rfl

private theorem row100165hprime (j : Fin 12) :
    rawPrime (row100165cert j).original = primeOfCert (row100165cert j) := by
  rw [row100165cert_original, row100165rawPrime_eq]
  exact (primeOfCert_certOfDatum (row100165Datum j) (row100165datum_hcol j)).symm

private theorem row100165datum_prime (j : Fin 12) :
    (row100165Datum j).rationalPrime = row100165RationalPrime j := by
  fin_cases j <;> rfl

private theorem row100165cert_p (j : Fin 12) :
    (row100165cert j).p = row100165RationalPrime j := row100165datum_prime j

private theorem row100165hb (j : Fin 12) : ¬((row100165cert j).p : ℤ) ∣ row100165B := by
  rw [row100165cert_p]
  fin_cases j <;> norm_num [row100165B, row100165RationalPrime]

private theorem row100165hr (j : Fin 12) :
    (row100165A : ZMod (row100165cert j).p) + (row100165B : ZMod (row100165cert j).p) * (row100165cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row100165cert, row100165Datum, certOfDatum, row100165A, row100165B] <;> decide +kernel

private theorem row100165datum_norm_dvd (j : Fin 12) : (row100165Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row100165A row100165B)).natAbs := by
  rw [row100165norm_scaled, row100165datum_prime j]
  fin_cases j <;> norm_num [row100165NormNat, row100165RationalPrime]

private theorem row100165datum_hb (j : Fin 12) :
    ¬((row100165Datum j).rationalPrime : ℤ) ∣ row100165B := row100165hb j

private theorem row100165datum_hr (j : Fin 12) :
    (row100165A : ZMod (row100165Datum j).rationalPrime) +
      (row100165B : ZMod (row100165Datum j).rationalPrime) *
        ((row100165Datum j).rawRoot : ZMod (row100165Datum j).rationalPrime) = 0 := row100165hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row100165datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row100165A row100165B ∈
      (row100165Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row100165A row100165B row100165hab
    (row100165Datum j) (row100165datum_hcol j) (row100165datum_hb j) (row100165datum_hr j) (row100165datum_norm_dvd j)

private def row100165Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row100165raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row100165A row100165B row100165hab (primeOfCert (row100165cert j)) = row100165Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row100165A row100165B row100165hab (row100165cert j)
    (row100165hb j) (row100165hr j) (row100165Exponent j)
  · rw [row100165cert_p, row100165norm_scaled]
    fin_cases j <;> norm_num [row100165NormNat, row100165RationalPrime, row100165Exponent]
  · rw [row100165cert_p, row100165norm_scaled]
    fin_cases j <;> norm_num [row100165NormNat, row100165RationalPrime, row100165Exponent]

private theorem row100165RawCoord_injective : Function.Injective row100165RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row100165RawCoord] at hv <;> rfl

private theorem row100165hcoord : Function.Injective (fun j => (row100165cert j).original) := by
  intro j l h
  apply row100165RawCoord_injective
  rw [← row100165cert_original j, ← row100165cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row100165RationalPrime_injective : Function.Injective row100165RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row100165RationalPrime] at h <;> rfl

private theorem row100165selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row100165cert j)) := by
  intro j l h
  apply row100165RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row100165cert_p] using ha

private theorem row100165cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row100165NormNat) :
    SmallNine p ∨ ∃ j, p = (row100165cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 59 ∨
      p = 1093 ∨
      p = 3803 ∨
      p = 5297 ∨
      p = 7727 ∨
      p = 13613 ∨
      p = 22291 ∨
      p = 27983 ∨
      p = 44087 ∨
      p = 373553 ∨
      p = 473141 ∨
      p = 728839 := by
    simpa only [
      row100165NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 7) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 59) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1093) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3803) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5297) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7727) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13613) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 22291) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 27983) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 44087) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 373553) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 473141) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 728839) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1093),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3803),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5297),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7727),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13613),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 22291),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 27983),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 44087),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 373553),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 473141),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 728839), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row100165cert_p]; norm_num [row100165RationalPrime]⟩

private theorem row100165decode :
    decode 131072 32 (FullData.rowCode 100165) = row100165Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row100165parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row100165cert j))) :
    (rawPrincipalExponents row100165A row100165B row100165hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row100165cert j))
        (fun j => lookup row100165Entries (row100165cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row100165raw_at_cert, finiteExponents_apply_of_injective row100165selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row100165Bad : Fin 9 → Fin 92945 :=
  ![1, 3, 5, 6, 8, 9, 10, 12, 13]
private def row100165BadPrime : Fin 9 → ℕ :=
  ![2, 3, 5, 5, 7, 11, 13, 17, 19]

private theorem row100165Bad_certified (j : Fin 9) :
    (row100165BadPrime j).Prime ∧ below (rawPrime (row100165Bad j)) = row100165BadPrime j ∧
      SmallNine (row100165BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row100165BadPrime], ?_, by norm_num [row100165BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row100165Entries_bound : ∀ e ∈ row100165Entries, e.1 < 92945 := by
  decide +kernel

private theorem row100165Entries_support : ∀ e ∈ row100165Entries,
    (∃ j, e.1 = (row100165RawCoord j).val) ∨ (∃ j, e.1 = (row100165Bad j).val) := by
  intro e he
  simp only [row100165Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row100165small (c : Fin 92945)
    (hc : lookup row100165Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row100165cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row100165Entries row100165RawCoord row100165Bad row100165BadPrime
    row100165Bad_certified row100165Entries_bound row100165Entries_support c hc
  simpa only [row100165cert_original] using hout

/-- Actual localized matrix relation for source row 100165 at residual slot 19. -/
theorem localizedResidualRow100165 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (100165 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row100165A row100165B row100165hab row100165NormNat row100165absNorm_scaled row100165cert row100165hprime row100165hcoord
    row100165hb row100165hr row100165cover (100165 : Fin 149155) row100165Entries row100165decode row100165parity row100165small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 19. -/
theorem certifiedRow_83437 : certifiedRow (83437 : Fin 92618) = (100165 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 19 = 100165
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83437. -/
theorem localizedResidualRow100165_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83437 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83437]
  exact localizedResidualRow100165 χ

assert_axioms_only localizedResidualRow100165
assert_axioms_only certifiedRow_83437
assert_axioms_only localizedResidualRow100165_at_certifiedIndex

#print sig localizedResidualRow100165
#print sig certifiedRow_83437
#print sig localizedResidualRow100165_at_certifiedIndex
#print axioms localizedResidualRow100165
#print axioms certifiedRow_83437
#print axioms localizedResidualRow100165_at_certifiedIndex

end Source100165

namespace Source67279

/-- Producer values rebuilt from RelationInput.txt line 67280. -/
private def row67279A : ℤ := 134833190984
private def row67279B : ℤ := 3
private theorem row67279hab : row67279A ≠ 0 ∨ row67279B ≠ 0 :=
  Or.inr (by decide : row67279B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 67279. -/
private def row67279Entries : List Entry :=
  [(0,2), (1,21), (6,7), (8,5), (9,3), (10,5), (11,2), (12,5), (13,3), (120,2), (153,2), (232,2),
    (645,2), (1777,2), (3761,2), (8654,2), (10212,2), (10805,2), (16661,2), (26342,2), (44652,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row67279RawCoord : Fin 12 → Fin 92945 :=
  ![120, 153, 232, 645, 1777, 3761, 8654, 10212, 10805, 16661, 26342, 44652]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row67279Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum105, Elkies28.K28R000.datum138, Elkies28.K28R001.datum017,
    Elkies28.K28R003.datum030, Elkies28.K28R008.datum162, Elkies28.K28R018.datum146,
    Elkies28.K28R043.datum037, Elkies28.K28R050.datum195, Elkies28.K28R053.datum188,
    Elkies28.K28R083.datum044, Elkies28.K28Q022.datum125, Elkies28.K28Q068.datum035]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row67279RationalPrime : Fin 12 → ℕ :=
  ![613, 797, 1259, 4903, 15277, 35839, 88853, 107621, 114641, 183119, 304331, 541993]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row67279NormNat : ℕ :=
  2^21 * 5^6 * 7^4 * 11^2 * 13^4 * 17^5 * 19^2 *
    613^1 * 797^1 * 1259^1 * 4903^1 * 15277^1 * 35839^1 * 88853^1 *
    107621^1 * 114641^1 * 183119^1 * 304331^1 * 541993^1

private def row67279Integral : 𝓞 K28Cubic.K :=
  (((row67279A * K28Cubic.c1 - row67279B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row67279B : 𝓞 K28Cubic.K) * theta

private theorem row67279Integral_eq_scaled :
    row67279Integral = Elkies28.K28RowSixteen.scaledRaw row67279A row67279B := rfl

private theorem row67279norm_algebraic :
    Algebra.norm ℤ row67279Integral = (row67279NormNat : ℤ) := by
  rw [row67279Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row67279A, row67279B, row67279NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row67279norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row67279A row67279B) = (row67279NormNat : ℤ) := by
  rw [← row67279Integral_eq_scaled]
  exact row67279norm_algebraic

private theorem row67279absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row67279A row67279B}).absNorm =
      row67279NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row67279Integral_eq_scaled, row67279norm_algebraic]
  simp

private theorem row67279datum_rawColumn (j : Fin 12) :
    (row67279Datum j).rawColumn = (row67279RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row67279datum_hcol (j : Fin 12) : (row67279Datum j).rawColumn < 92945 := by
  rw [row67279datum_rawColumn]
  exact (row67279RawCoord j).isLt

private def row67279cert (j : Fin 12) : RootCert :=
  certOfDatum (row67279Datum j) (row67279datum_hcol j)

private theorem row67279cert_original (j : Fin 12) :
    (row67279cert j).original = row67279RawCoord j := by
  apply Fin.ext
  exact row67279datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row67279rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row67279RawCoord j)) =
      K28Column.ofDatum (row67279Datum j) := by
  fin_cases j <;> rfl

private theorem row67279rawPrime_eq (j : Fin 12) :
    rawPrime (row67279RawCoord j) = (row67279Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row67279RawCoord j))).prime = _
  rw [row67279rawData_at]
  rfl

private theorem row67279hprime (j : Fin 12) :
    rawPrime (row67279cert j).original = primeOfCert (row67279cert j) := by
  rw [row67279cert_original, row67279rawPrime_eq]
  exact (primeOfCert_certOfDatum (row67279Datum j) (row67279datum_hcol j)).symm

private theorem row67279datum_prime (j : Fin 12) :
    (row67279Datum j).rationalPrime = row67279RationalPrime j := by
  fin_cases j <;> rfl

private theorem row67279cert_p (j : Fin 12) :
    (row67279cert j).p = row67279RationalPrime j := row67279datum_prime j

private theorem row67279hb (j : Fin 12) : ¬((row67279cert j).p : ℤ) ∣ row67279B := by
  rw [row67279cert_p]
  fin_cases j <;> norm_num [row67279B, row67279RationalPrime]

private theorem row67279hr (j : Fin 12) :
    (row67279A : ZMod (row67279cert j).p) + (row67279B : ZMod (row67279cert j).p) * (row67279cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row67279cert, row67279Datum, certOfDatum, row67279A, row67279B] <;> decide +kernel

private theorem row67279datum_norm_dvd (j : Fin 12) : (row67279Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row67279A row67279B)).natAbs := by
  rw [row67279norm_scaled, row67279datum_prime j]
  fin_cases j <;> norm_num [row67279NormNat, row67279RationalPrime]

private theorem row67279datum_hb (j : Fin 12) :
    ¬((row67279Datum j).rationalPrime : ℤ) ∣ row67279B := row67279hb j

private theorem row67279datum_hr (j : Fin 12) :
    (row67279A : ZMod (row67279Datum j).rationalPrime) +
      (row67279B : ZMod (row67279Datum j).rationalPrime) *
        ((row67279Datum j).rawRoot : ZMod (row67279Datum j).rationalPrime) = 0 := row67279hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row67279datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row67279A row67279B ∈
      (row67279Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row67279A row67279B row67279hab
    (row67279Datum j) (row67279datum_hcol j) (row67279datum_hb j) (row67279datum_hr j) (row67279datum_norm_dvd j)

private def row67279Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row67279raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row67279A row67279B row67279hab (primeOfCert (row67279cert j)) = row67279Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row67279A row67279B row67279hab (row67279cert j)
    (row67279hb j) (row67279hr j) (row67279Exponent j)
  · rw [row67279cert_p, row67279norm_scaled]
    fin_cases j <;> norm_num [row67279NormNat, row67279RationalPrime, row67279Exponent]
  · rw [row67279cert_p, row67279norm_scaled]
    fin_cases j <;> norm_num [row67279NormNat, row67279RationalPrime, row67279Exponent]

private theorem row67279RawCoord_injective : Function.Injective row67279RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row67279RawCoord] at hv <;> rfl

private theorem row67279hcoord : Function.Injective (fun j => (row67279cert j).original) := by
  intro j l h
  apply row67279RawCoord_injective
  rw [← row67279cert_original j, ← row67279cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row67279RationalPrime_injective : Function.Injective row67279RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row67279RationalPrime] at h <;> rfl

private theorem row67279selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row67279cert j)) := by
  intro j l h
  apply row67279RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row67279cert_p] using ha

private theorem row67279cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row67279NormNat) :
    SmallNine p ∨ ∃ j, p = (row67279cert j).p := by
  have hfactor : p = 2 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 613 ∨
      p = 797 ∨
      p = 1259 ∨
      p = 4903 ∨
      p = 15277 ∨
      p = 35839 ∨
      p = 88853 ∨
      p = 107621 ∨
      p = 114641 ∨
      p = 183119 ∨
      p = 304331 ∨
      p = 541993 := by
    simpa only [
      row67279NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 5) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 613) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 797) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 1259) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 4903) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 15277) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 35839) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 88853) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 107621) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 114641) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 183119) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 304331) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 541993) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 613),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 797),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1259),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 4903),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 15277),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 35839),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 88853),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 107621),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 114641),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 183119),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 304331),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 541993), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row67279cert_p]; norm_num [row67279RationalPrime]⟩

private theorem row67279decode :
    decode 131072 32 (FullData.rowCode 67279) = row67279Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row67279parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row67279cert j))) :
    (rawPrincipalExponents row67279A row67279B row67279hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row67279cert j))
        (fun j => lookup row67279Entries (row67279cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row67279raw_at_cert, finiteExponents_apply_of_injective row67279selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row67279Bad : Fin 9 → Fin 92945 :=
  ![0, 1, 6, 8, 9, 10, 11, 12, 13]
private def row67279BadPrime : Fin 9 → ℕ :=
  ![2, 2, 5, 7, 11, 13, 17, 17, 19]

private theorem row67279Bad_certified (j : Fin 9) :
    (row67279BadPrime j).Prime ∧ below (rawPrime (row67279Bad j)) = row67279BadPrime j ∧
      SmallNine (row67279BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row67279BadPrime], ?_, by norm_num [row67279BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row67279Entries_bound : ∀ e ∈ row67279Entries, e.1 < 92945 := by
  decide +kernel

private theorem row67279Entries_support : ∀ e ∈ row67279Entries,
    (∃ j, e.1 = (row67279RawCoord j).val) ∨ (∃ j, e.1 = (row67279Bad j).val) := by
  intro e he
  simp only [row67279Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row67279small (c : Fin 92945)
    (hc : lookup row67279Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row67279cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row67279Entries row67279RawCoord row67279Bad row67279BadPrime
    row67279Bad_certified row67279Entries_bound row67279Entries_support c hc
  simpa only [row67279cert_original] using hout

/-- Actual localized matrix relation for source row 67279 at residual slot 20. -/
theorem localizedResidualRow67279 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (67279 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row67279A row67279B row67279hab row67279NormNat row67279absNorm_scaled row67279cert row67279hprime row67279hcoord
    row67279hb row67279hr row67279cover (67279 : Fin 149155) row67279Entries row67279decode row67279parity row67279small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 20. -/
theorem certifiedRow_83438 : certifiedRow (83438 : Fin 92618) = (67279 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 20 = 67279
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83438. -/
theorem localizedResidualRow67279_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83438 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83438]
  exact localizedResidualRow67279 χ

assert_axioms_only localizedResidualRow67279
assert_axioms_only certifiedRow_83438
assert_axioms_only localizedResidualRow67279_at_certifiedIndex

#print sig localizedResidualRow67279
#print sig certifiedRow_83438
#print sig localizedResidualRow67279_at_certifiedIndex
#print axioms localizedResidualRow67279
#print axioms certifiedRow_83438
#print axioms localizedResidualRow67279_at_certifiedIndex

end Source67279

namespace Source62450

/-- Producer values rebuilt from RelationInput.txt line 62451. -/
private def row62450A : ℤ := -878846180425
private def row62450B : ℤ := 2
private theorem row62450hab : row62450A ≠ 0 ∨ row62450B ≠ 0 :=
  Or.inr (by decide : row62450B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 62450. -/
private def row62450Entries : List Entry :=
  [(1,19), (3,4), (6,7), (8,5), (9,3), (10,5), (11,2), (12,5), (13,3), (14,2), (20,2), (25,2),
    (2173,2), (4600,2), (11419,2), (11584,2), (13618,2), (14063,2), (17796,2), (55001,2),
    (67299,2)]

/-- Original raw coordinates of the 11 selected root certificates. -/
def row62450RawCoord : Fin 11 → Fin 92945 :=
  ![20, 25, 2173, 4600, 11419, 11584, 13618, 14063, 17796, 55001, 67299]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row62450Datum : Fin 11 → Datum :=
  ![Elkies28.K28R000.datum005, Elkies28.K28R000.datum010, Elkies28.K28R010.datum158,
    Elkies28.K28R022.datum185, Elkies28.K28R057.datum002, Elkies28.K28R057.datum167,
    Elkies28.K28R068.datum001, Elkies28.K28R070.datum046, Elkies28.K28Q000.datum379,
    Elkies28.K28Z007.datum584, Elkies28.K28Z019.datum882]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row62450RationalPrime : Fin 11 → ℕ :=
  ![43, 67, 19181, 45197, 121081, 123007, 146933, 151717, 197359, 681839, 847657]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row62450NormNat : ℕ :=
  2^21 * 3^2 * 5^6 * 7^4 * 11^2 * 13^4 * 17^5 *
    19^3 * 43^1 * 67^1 * 19181^1 * 45197^1 * 121081^1 * 123007^1 *
    146933^1 * 151717^1 * 197359^1 * 681839^1 * 847657^1

private def row62450Integral : 𝓞 K28Cubic.K :=
  (((row62450A * K28Cubic.c1 - row62450B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row62450B : 𝓞 K28Cubic.K) * theta

private theorem row62450Integral_eq_scaled :
    row62450Integral = Elkies28.K28RowSixteen.scaledRaw row62450A row62450B := rfl

private theorem row62450norm_algebraic :
    Algebra.norm ℤ row62450Integral = (row62450NormNat : ℤ) := by
  rw [row62450Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row62450A, row62450B, row62450NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row62450norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row62450A row62450B) = (row62450NormNat : ℤ) := by
  rw [← row62450Integral_eq_scaled]
  exact row62450norm_algebraic

private theorem row62450absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row62450A row62450B}).absNorm =
      row62450NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row62450Integral_eq_scaled, row62450norm_algebraic]
  simp

private theorem row62450datum_rawColumn (j : Fin 11) :
    (row62450Datum j).rawColumn = (row62450RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row62450datum_hcol (j : Fin 11) : (row62450Datum j).rawColumn < 92945 := by
  rw [row62450datum_rawColumn]
  exact (row62450RawCoord j).isLt

private def row62450cert (j : Fin 11) : RootCert :=
  certOfDatum (row62450Datum j) (row62450datum_hcol j)

private theorem row62450cert_original (j : Fin 11) :
    (row62450cert j).original = row62450RawCoord j := by
  apply Fin.ext
  exact row62450datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row62450rawData_at (j : Fin 11) :
    rawData.get (Fin.cast rawData_length.symm (row62450RawCoord j)) =
      K28Column.ofDatum (row62450Datum j) := by
  fin_cases j <;> rfl

private theorem row62450rawPrime_eq (j : Fin 11) :
    rawPrime (row62450RawCoord j) = (row62450Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row62450RawCoord j))).prime = _
  rw [row62450rawData_at]
  rfl

private theorem row62450hprime (j : Fin 11) :
    rawPrime (row62450cert j).original = primeOfCert (row62450cert j) := by
  rw [row62450cert_original, row62450rawPrime_eq]
  exact (primeOfCert_certOfDatum (row62450Datum j) (row62450datum_hcol j)).symm

private theorem row62450datum_prime (j : Fin 11) :
    (row62450Datum j).rationalPrime = row62450RationalPrime j := by
  fin_cases j <;> rfl

private theorem row62450cert_p (j : Fin 11) :
    (row62450cert j).p = row62450RationalPrime j := row62450datum_prime j

private theorem row62450hb (j : Fin 11) : ¬((row62450cert j).p : ℤ) ∣ row62450B := by
  rw [row62450cert_p]
  fin_cases j <;> norm_num [row62450B, row62450RationalPrime]

private theorem row62450hr (j : Fin 11) :
    (row62450A : ZMod (row62450cert j).p) + (row62450B : ZMod (row62450cert j).p) * (row62450cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row62450cert, row62450Datum, certOfDatum, row62450A, row62450B] <;> decide +kernel

private theorem row62450datum_norm_dvd (j : Fin 11) : (row62450Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row62450A row62450B)).natAbs := by
  rw [row62450norm_scaled, row62450datum_prime j]
  fin_cases j <;> norm_num [row62450NormNat, row62450RationalPrime]

private theorem row62450datum_hb (j : Fin 11) :
    ¬((row62450Datum j).rationalPrime : ℤ) ∣ row62450B := row62450hb j

private theorem row62450datum_hr (j : Fin 11) :
    (row62450A : ZMod (row62450Datum j).rationalPrime) +
      (row62450B : ZMod (row62450Datum j).rationalPrime) *
        ((row62450Datum j).rawRoot : ZMod (row62450Datum j).rationalPrime) = 0 := row62450hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row62450datum_mem (j : Fin 11) :
    Elkies28.K28RowSixteen.scaledRaw row62450A row62450B ∈
      (row62450Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row62450A row62450B row62450hab
    (row62450Datum j) (row62450datum_hcol j) (row62450datum_hb j) (row62450datum_hr j) (row62450datum_norm_dvd j)

private def row62450Exponent : Fin 11 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row62450raw_at_cert (j : Fin 11) :
    rawPrincipalExponents row62450A row62450B row62450hab (primeOfCert (row62450cert j)) = row62450Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row62450A row62450B row62450hab (row62450cert j)
    (row62450hb j) (row62450hr j) (row62450Exponent j)
  · rw [row62450cert_p, row62450norm_scaled]
    fin_cases j <;> norm_num [row62450NormNat, row62450RationalPrime, row62450Exponent]
  · rw [row62450cert_p, row62450norm_scaled]
    fin_cases j <;> norm_num [row62450NormNat, row62450RationalPrime, row62450Exponent]

private theorem row62450RawCoord_injective : Function.Injective row62450RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row62450RawCoord] at hv <;> rfl

private theorem row62450hcoord : Function.Injective (fun j => (row62450cert j).original) := by
  intro j l h
  apply row62450RawCoord_injective
  rw [← row62450cert_original j, ← row62450cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row62450RationalPrime_injective : Function.Injective row62450RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row62450RationalPrime] at h <;> rfl

private theorem row62450selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row62450cert j)) := by
  intro j l h
  apply row62450RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row62450cert_p] using ha

private theorem row62450cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row62450NormNat) :
    SmallNine p ∨ ∃ j, p = (row62450cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 43 ∨
      p = 67 ∨
      p = 19181 ∨
      p = 45197 ∨
      p = 121081 ∨
      p = 123007 ∨
      p = 146933 ∨
      p = 151717 ∨
      p = 197359 ∨
      p = 681839 ∨
      p = 847657 := by
    simpa only [
      row62450NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 5) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 43) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 67) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19181) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 45197) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 121081) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 123007) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 146933) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 151717) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 197359) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 681839) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 847657) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 43),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19181),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 45197),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 121081),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 123007),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 146933),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 151717),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 197359),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 681839),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 847657), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row62450cert_p]; norm_num [row62450RationalPrime]⟩

private theorem row62450decode :
    decode 131072 32 (FullData.rowCode 62450) = row62450Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row62450parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row62450cert j))) :
    (rawPrincipalExponents row62450A row62450B row62450hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row62450cert j))
        (fun j => lookup row62450Entries (row62450cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row62450raw_at_cert, finiteExponents_apply_of_injective row62450selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row62450Bad : Fin 10 → Fin 92945 :=
  ![1, 3, 6, 8, 9, 10, 11, 12, 13, 14]
private def row62450BadPrime : Fin 10 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 17, 19, 19]

private theorem row62450Bad_certified (j : Fin 10) :
    (row62450BadPrime j).Prime ∧ below (rawPrime (row62450Bad j)) = row62450BadPrime j ∧
      SmallNine (row62450BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row62450BadPrime], ?_, by norm_num [row62450BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row62450Entries_bound : ∀ e ∈ row62450Entries, e.1 < 92945 := by
  decide +kernel

private theorem row62450Entries_support : ∀ e ∈ row62450Entries,
    (∃ j, e.1 = (row62450RawCoord j).val) ∨ (∃ j, e.1 = (row62450Bad j).val) := by
  intro e he
  simp only [row62450Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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
  · exact Or.inr ⟨9, rfl⟩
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

private theorem row62450small (c : Fin 92945)
    (hc : lookup row62450Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row62450cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row62450Entries row62450RawCoord row62450Bad row62450BadPrime
    row62450Bad_certified row62450Entries_bound row62450Entries_support c hc
  simpa only [row62450cert_original] using hout

/-- Actual localized matrix relation for source row 62450 at residual slot 21. -/
theorem localizedResidualRow62450 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (62450 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row62450A row62450B row62450hab row62450NormNat row62450absNorm_scaled row62450cert row62450hprime row62450hcoord
    row62450hb row62450hr row62450cover (62450 : Fin 149155) row62450Entries row62450decode row62450parity row62450small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 21. -/
theorem certifiedRow_83439 : certifiedRow (83439 : Fin 92618) = (62450 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 21 = 62450
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83439. -/
theorem localizedResidualRow62450_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83439 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83439]
  exact localizedResidualRow62450 χ

assert_axioms_only localizedResidualRow62450
assert_axioms_only certifiedRow_83439
assert_axioms_only localizedResidualRow62450_at_certifiedIndex

#print sig localizedResidualRow62450
#print sig certifiedRow_83439
#print sig localizedResidualRow62450_at_certifiedIndex
#print axioms localizedResidualRow62450
#print axioms certifiedRow_83439
#print axioms localizedResidualRow62450_at_certifiedIndex

end Source62450

namespace Source86721

/-- Producer values rebuilt from RelationInput.txt line 86722. -/
private def row86721A : ℤ := 3678003034451
private def row86721B : ℤ := 2
private theorem row86721hab : row86721A ≠ 0 ∨ row86721B ≠ 0 :=
  Or.inr (by decide : row86721B ≠ 0)

/-- Exact 21-entry signed-field encoding of actual source row 86721. -/
private def row86721Entries : List Entry :=
  [(1,19), (3,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3), (14,2), (17,2), (21,2), (730,2),
    (877,2), (1096,2), (7270,2), (8322,2), (10607,2), (14045,2), (14779,2), (32311,2), (37999,2)]

/-- Original raw coordinates of the 12 selected root certificates. -/
def row86721RawCoord : Fin 12 → Fin 92945 :=
  ![17, 21, 730, 877, 1096, 7270, 8322, 10607, 14045, 14779, 32311, 37999]

/-- Actual raw root datums; no retained-coordinate family is used. -/
def row86721Datum : Fin 12 → Datum :=
  ![Elkies28.K28R000.datum002, Elkies28.K28R000.datum006, Elkies28.K28R003.datum115,
    Elkies28.K28R004.datum062, Elkies28.K28R005.datum081, Elkies28.K28R036.datum053,
    Elkies28.K28R041.datum105, Elkies28.K28R052.datum190, Elkies28.K28R070.datum028,
    Elkies28.K28R073.datum162, Elkies28.K28Q037.datum094, Elkies28.K28Q051.datum182]

/-- The selected rational primes are pairwise distinct locally in this row. -/
private def row86721RationalPrime : Fin 12 → ℕ :=
  ![41, 47, 5657, 6763, 8803, 73721, 85103, 112223, 151573, 160697, 380909, 454859]

/-- Exact absolute ideal norm; the algebraic norm below retains sign 1. -/
private def row86721NormNat : ℕ :=
  2^21 * 3^1 * 5^6 * 7^4 * 11^2 * 13^4 * 17^4 *
    19^3 * 41^1 * 47^1 * 5657^1 * 6763^1 * 8803^1 * 73721^1 *
    85103^1 * 112223^1 * 151573^1 * 160697^1 * 380909^1 * 454859^1

private def row86721Integral : 𝓞 K28Cubic.K :=
  (((row86721A * K28Cubic.c1 - row86721B * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K)) -
    (row86721B : 𝓞 K28Cubic.K) * theta

private theorem row86721Integral_eq_scaled :
    row86721Integral = Elkies28.K28RowSixteen.scaledRaw row86721A row86721B := rfl

private theorem row86721norm_algebraic :
    Algebra.norm ℤ row86721Integral = (row86721NormNat : ℤ) := by
  rw [row86721Integral, norm_sub_mul_theta]
  norm_num [linearNorm, row86721A, row86721B, row86721NormNat,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

private theorem row86721norm_scaled :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row86721A row86721B) = (row86721NormNat : ℤ) := by
  rw [← row86721Integral_eq_scaled]
  exact row86721norm_algebraic

private theorem row86721absNorm_scaled :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw row86721A row86721B}).absNorm =
      row86721NormNat := by
  rw [Ideal.absNorm_span_singleton, ← row86721Integral_eq_scaled, row86721norm_algebraic]
  simp

private theorem row86721datum_rawColumn (j : Fin 12) :
    (row86721Datum j).rawColumn = (row86721RawCoord j).val := by
  fin_cases j <;> rfl

private theorem row86721datum_hcol (j : Fin 12) : (row86721Datum j).rawColumn < 92945 := by
  rw [row86721datum_rawColumn]
  exact (row86721RawCoord j).isLt

private def row86721cert (j : Fin 12) : RootCert :=
  certOfDatum (row86721Datum j) (row86721datum_hcol j)

private theorem row86721cert_original (j : Fin 12) :
    (row86721cert j).original = row86721RawCoord j := by
  apply Fin.ext
  exact row86721datum_rawColumn j

/-- Literal rawData/get identity, not an inference from a numerical label. -/
private theorem row86721rawData_at (j : Fin 12) :
    rawData.get (Fin.cast rawData_length.symm (row86721RawCoord j)) =
      K28Column.ofDatum (row86721Datum j) := by
  fin_cases j <;> rfl

private theorem row86721rawPrime_eq (j : Fin 12) :
    rawPrime (row86721RawCoord j) = (row86721Datum j).primeIdeal := by
  change (rawData.get (Fin.cast rawData_length.symm (row86721RawCoord j))).prime = _
  rw [row86721rawData_at]
  rfl

private theorem row86721hprime (j : Fin 12) :
    rawPrime (row86721cert j).original = primeOfCert (row86721cert j) := by
  rw [row86721cert_original, row86721rawPrime_eq]
  exact (primeOfCert_certOfDatum (row86721Datum j) (row86721datum_hcol j)).symm

private theorem row86721datum_prime (j : Fin 12) :
    (row86721Datum j).rationalPrime = row86721RationalPrime j := by
  fin_cases j <;> rfl

private theorem row86721cert_p (j : Fin 12) :
    (row86721cert j).p = row86721RationalPrime j := row86721datum_prime j

private theorem row86721hb (j : Fin 12) : ¬((row86721cert j).p : ℤ) ∣ row86721B := by
  rw [row86721cert_p]
  fin_cases j <;> norm_num [row86721B, row86721RationalPrime]

private theorem row86721hr (j : Fin 12) :
    (row86721A : ZMod (row86721cert j).p) + (row86721B : ZMod (row86721cert j).p) * (row86721cert j).r = 0 := by
  fin_cases j <;>
    norm_num [row86721cert, row86721Datum, certOfDatum, row86721A, row86721B] <;> decide +kernel

private theorem row86721datum_norm_dvd (j : Fin 12) : (row86721Datum j).rationalPrime ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw row86721A row86721B)).natAbs := by
  rw [row86721norm_scaled, row86721datum_prime j]
  fin_cases j <;> norm_num [row86721NormNat, row86721RationalPrime]

private theorem row86721datum_hb (j : Fin 12) :
    ¬((row86721Datum j).rationalPrime : ℤ) ∣ row86721B := row86721hb j

private theorem row86721datum_hr (j : Fin 12) :
    (row86721A : ZMod (row86721Datum j).rationalPrime) +
      (row86721B : ZMod (row86721Datum j).rationalPrime) *
        ((row86721Datum j).rawRoot : ZMod (row86721Datum j).rationalPrime) = 0 := row86721hr j

/-- Actual scaled-membership evidence at each raw datum. -/
private theorem row86721datum_mem (j : Fin 12) :
    Elkies28.K28RowSixteen.scaledRaw row86721A row86721B ∈
      (row86721Datum j).primeIdeal.asIdeal := by
  exact scaledRaw_mem_datum_of_norm_dvd row86721A row86721B row86721hab
    (row86721Datum j) (row86721datum_hcol j) (row86721datum_hb j) (row86721datum_hr j) (row86721datum_norm_dvd j)

private def row86721Exponent : Fin 12 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem row86721raw_at_cert (j : Fin 12) :
    rawPrincipalExponents row86721A row86721B row86721hab (primeOfCert (row86721cert j)) = row86721Exponent j := by
  apply rawPrincipalExponents_primeOfCert_of_norm row86721A row86721B row86721hab (row86721cert j)
    (row86721hb j) (row86721hr j) (row86721Exponent j)
  · rw [row86721cert_p, row86721norm_scaled]
    fin_cases j <;> norm_num [row86721NormNat, row86721RationalPrime, row86721Exponent]
  · rw [row86721cert_p, row86721norm_scaled]
    fin_cases j <;> norm_num [row86721NormNat, row86721RationalPrime, row86721Exponent]

private theorem row86721RawCoord_injective : Function.Injective row86721RawCoord := by
  intro j l h
  have hv := congrArg Fin.val h
  fin_cases j <;> fin_cases l <;> norm_num [row86721RawCoord] at hv <;> rfl

private theorem row86721hcoord : Function.Injective (fun j => (row86721cert j).original) := by
  intro j l h
  apply row86721RawCoord_injective
  rw [← row86721cert_original j, ← row86721cert_original l]
  exact h

/-- This injectivity is only for the concrete selected family in this row. -/
private theorem row86721RationalPrime_injective : Function.Injective row86721RationalPrime := by
  intro j l h
  fin_cases j <;> fin_cases l <;> norm_num [row86721RationalPrime] at h <;> rfl

private theorem row86721selectedPrime_injective :
    Function.Injective (fun j => primeOfCert (row86721cert j)) := by
  intro j l h
  apply row86721RationalPrime_injective
  have ha := congrArg
    (fun v : HeightOneSpectrum (𝓞 K28Cubic.K) => v.asIdeal.absNorm) h
  simpa only [primeOfCert_absNorm, row86721cert_p] using ha

private theorem row86721cover {p : ℕ}
    (hp : p.Prime) (h : p ∣ row86721NormNat) :
    SmallNine p ∨ ∃ j, p = (row86721cert j).p := by
  have hfactor : p = 2 ∨
      p = 3 ∨
      p = 5 ∨
      p = 7 ∨
      p = 11 ∨
      p = 13 ∨
      p = 17 ∨
      p = 19 ∨
      p = 41 ∨
      p = 47 ∨
      p = 5657 ∨
      p = 6763 ∨
      p = 8803 ∨
      p = 73721 ∨
      p = 85103 ∨
      p = 112223 ∨
      p = 151573 ∨
      p = 160697 ∨
      p = 380909 ∨
      p = 454859 := by
    simpa only [
      row86721NormNat,
      hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 21) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 3) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 6) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 4) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 41) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 47) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5657) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 6763) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 8803) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 73721) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 85103) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 112223) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 151573) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 160697) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 380909) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 454859) (n := 1) (by norm_num) (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 41),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 47),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5657),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 6763),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 8803),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 73721),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 85103),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 112223),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 151573),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 160697),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 380909),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 454859), or_assoc] using h
  rcases hfactor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inl (by norm_num [SmallNine])
  · exact Or.inr ⟨0, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨1, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨2, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨3, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨4, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨5, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨6, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨7, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨8, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨9, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨10, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩
  · exact Or.inr ⟨11, by rw [row86721cert_p]; norm_num [row86721RationalPrime]⟩

private theorem row86721decode :
    decode 131072 32 (FullData.rowCode 86721) = row86721Entries := by
  decide +kernel

/-- Aggregate fibre coefficients are evaluated by `finiteExponents` under the
locally proved selected-prime injectivity, not by a pointwise duplicate shortcut. -/
private theorem row86721parity (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Set.range (fun j => primeOfCert (row86721cert j))) :
    (rawPrincipalExponents row86721A row86721B row86721hab v : ZMod 2) =
      (finiteExponents (fun j => primeOfCert (row86721cert j))
        (fun j => lookup row86721Entries (row86721cert j).original.val) v : ZMod 2) := by
  obtain ⟨j, rfl⟩ := hv
  rw [row86721raw_at_cert, finiteExponents_apply_of_injective row86721selectedPrime_injective]
  fin_cases j <;> decide +kernel

private def row86721Bad : Fin 9 → Fin 92945 :=
  ![1, 3, 6, 8, 9, 10, 12, 13, 14]
private def row86721BadPrime : Fin 9 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19, 19]

private theorem row86721Bad_certified (j : Fin 9) :
    (row86721BadPrime j).Prime ∧ below (rawPrime (row86721Bad j)) = row86721BadPrime j ∧
      SmallNine (row86721BadPrime j) := by
  fin_cases j <;>
    refine ⟨by norm_num [row86721BadPrime], ?_, by norm_num [row86721BadPrime, SmallNine]⟩ <;>
    rw [below_rawPrime] <;> rfl

private theorem row86721Entries_bound : ∀ e ∈ row86721Entries, e.1 < 92945 := by
  decide +kernel

private theorem row86721Entries_support : ∀ e ∈ row86721Entries,
    (∃ j, e.1 = (row86721RawCoord j).val) ∨ (∃ j, e.1 = (row86721Bad j).val) := by
  intro e he
  simp only [row86721Entries, List.mem_cons, List.not_mem_nil, or_false] at he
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

private theorem row86721small (c : Fin 92945)
    (hc : lookup row86721Entries c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => (row86721cert j).original)) : SmallRawCoordinate c := by
  apply smallRawCoordinate_of_original_support row86721Entries row86721RawCoord row86721Bad row86721BadPrime
    row86721Bad_certified row86721Entries_bound row86721Entries_support c hc
  simpa only [row86721cert_original] using hout

/-- Actual localized matrix relation for source row 86721 at residual slot 22. -/
theorem localizedResidualRow86721 : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (86721 : Fin 149155) = 0 := by
  intro χ
  exact Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
    row86721A row86721B row86721hab row86721NormNat row86721absNorm_scaled row86721cert row86721hprime row86721hcoord
    row86721hb row86721hr row86721cover (86721 : Fin 149155) row86721Entries row86721decode row86721parity row86721small χ

/-- Literal source-to-certificate bridge rebuilt from ResidualRow slot 22. -/
theorem certifiedRow_83440 : certifiedRow (83440 : Fin 92618) = (86721 : Fin 149155) := by
  apply Fin.ext
  change KrylovData.residualRow 22 = 86721
  decide +kernel

/-- Transport of the same actual row equation to literal certified position 83440. -/
theorem localizedResidualRow86721_at_certifiedIndex : ∀ χ : Character,
    Amod.mulVec (characterEvaluation χ) (certifiedRow (83440 : Fin 92618)) = 0 := by
  intro χ
  rw [certifiedRow_83440]
  exact localizedResidualRow86721 χ

assert_axioms_only localizedResidualRow86721
assert_axioms_only certifiedRow_83440
assert_axioms_only localizedResidualRow86721_at_certifiedIndex

#print sig localizedResidualRow86721
#print sig certifiedRow_83440
#print sig localizedResidualRow86721_at_certifiedIndex
#print axioms localizedResidualRow86721
#print axioms certifiedRow_83440
#print axioms localizedResidualRow86721_at_certifiedIndex

end Source86721

end
end Elkies28.K28ResidualRowBatchOne
